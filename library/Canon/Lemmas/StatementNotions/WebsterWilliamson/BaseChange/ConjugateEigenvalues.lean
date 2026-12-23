import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.IntegralSummands
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.WeightPart
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Eigenvalues on an integral summand

Let `A` be an algebraic closure of the fraction field of `O`, and `T` a functor to the modules over
`O` with an endomorphism `φ`. An idempotent `e` of the extension of scalars of a category to `A` is
a direct summand of a matrix `g` over `O`, up to a denominator. The eigenvalues of `φ` on the image
of `g` are conjugate to eigenvalues on the image of `e`.

## Main definitions

* `WebsterWilliamson.ScalarExtension.extendMap T f`: the linear map that a map of the extension of
  scalars induces.

## Main results

* `WebsterWilliamson.exists_sum_conjugate_smul_ne_zero`: the conjugates of linearly independent
  elements.
* `WebsterWilliamson.ScalarExtension.exists_eigenvector`: the eigenvalues.
-/

open CategoryTheory Idempotents Limits TensorProduct StatementNotions.WebsterWilliamson

universe v

namespace WebsterWilliamson

/-- Let the elements `b` of an algebraic closure be linearly independent. A vector whose
combinations with the conjugates of `b` all vanish is zero. -/
theorem exists_sum_conjugate_smul_ne_zero {O A T : Type*} [CommRing O] [Field A] [CharZero A]
    [Algebra O A] [FaithfulSMul O A] [Algebra.IsAlgebraic O A] [IsAlgClosed A] [AddCommGroup T]
    [Module A T] {n : ℕ} {b : Fin n → A} (hb : LinearIndependent O b) {t : Fin n → T} (ht : t ≠ 0) :
    ∃ σ : A ≃ₐ[O] A, ∑ j, σ (b j) • t j ≠ 0 := by
  have := IsDomain.of_faithfulSMul O A
  let K := FractionRing O
  let : Algebra K A := FractionRing.liftAlgebra O A
  have : CharZero K := (algebraMap K A).charZero
  have : Algebra.IsAlgebraic K A :=
    IsFractionRing.comap_isAlgebraic_iff.1 ‹Algebra.IsAlgebraic O A›
  have : IsAlgClosure K A := ⟨inferInstance, inferInstance⟩
  have : IsGalois K A := inferInstance
  have hK : LinearIndependent K b := (LinearIndependent.iff_fractionRing O K).1 hb
  have hF : LinearIndependent (FixedPoints.subfield (A ≃ₐ[K] A) A) b := by
    refine linearIndependent_iff'.2 fun s g hg i hi ↦ ?_
    have h (j) : ∃ x : K, algebraMap K A x = g j :=
      IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed _).2 (g j).2)
    choose x hx using h
    have h₀ := linearIndependent_iff'.1 hK s x (by
      simp_rw [Algebra.smul_def, hx]
      exact hg) i hi
    exact Subtype.ext ((hx i).symm.trans (by rw [h₀, map_zero]; rfl))
  have key : LinearIndependent A (MulAction.toFun (A ≃ₐ[K] A) A ∘ b) := by
    refine (linearIndepOn_range_iff hb.injective _).1 ?_
    have := FixedPoints.linearIndependent_smul_of_linearIndependent (A ≃ₐ[K] A) A
      (s := Finset.univ.map ⟨b, hb.injective⟩) (by simpa using hF.linearIndepOn_id)
    simpa using this
  by_contra! h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ht
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual A T, f (t i) ≠ 0 := by
    by_contra! h
    exact hi ((Module.forall_dual_apply_eq_zero_iff A (t i)).1 h)
  refine hf (Fintype.linearIndependent_iff.1 key (fun j ↦ f (t j)) (funext fun σ ↦ ?_) i)
  have := congrArg f (h (σ.restrictScalars O))
  simpa [mul_comm] using this


section

variable {O A B W W' : Type*} [CommRing O] [CommRing A] [Algebra O A] [CommRing B] [Algebra O B]
  [AddCommGroup W] [Module O W] [AddCommGroup W'] [Module O W'] (σ : A →ₐ[O] B)

theorem rTensor_algHom_smul (a : A) (x : A ⊗[O] W) :
    σ.toLinearMap.rTensor W (a • x) = σ a • σ.toLinearMap.rTensor W x := by
  induction x with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | tmul c w => simp [smul_tmul']

theorem baseChange_rTensor_algHom (f : W →ₗ[O] W') (x : A ⊗[O] W) :
    f.baseChange B (σ.toLinearMap.rTensor W x) = σ.toLinearMap.rTensor W' (f.baseChange A x) := by
  induction x with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul c w => rfl

end


instance {O A : Type} [CommRing O] [CommRing A] [Algebra O A] :
    (baseChangeFunctor.{v} O A).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext (LinearMap.baseChange_add f.hom g.hom)

namespace ScalarExtension

variable {O A : Type} [CommRing O] {C : Type*} [Category* C] [Preadditive C] [Linear O C]
  (T : C ⥤ ModuleCat.{v} O) [T.Additive] [T.Linear O]

section

variable [CommRing A] [Algebra O A]

variable (A) in
/-- The extension of a functor to the modules over a ring. -/
noncomputable abbrev extendModule : ScalarExtension O A C ⥤ ModuleCat.{v} A :=
  lift (T ⋙ baseChangeFunctor O A) fun _ _ r f ↦ by
    rw [Functor.comp_map, Functor.map_smul, Functor.comp_map]
    refine ModuleCat.hom_ext ((LinearMap.baseChange_smul r (T.map f).hom).trans ?_)
    exact (algebraMap_smul A r _).symm

/-- The linear map that a map of the extension of scalars induces. -/
noncomputable def extendMap {X Y : ScalarExtension O A C} (f : X ⟶ Y) :
    A ⊗[O] T.obj X.obj →ₗ[A] A ⊗[O] T.obj Y.obj :=
  ((extendModule A T).map f).hom

variable {X Y Z : ScalarExtension O A C}

theorem extendMap_id (x : A ⊗[O] T.obj X.obj) : extendMap T (𝟙 X) x = x :=
  congr(($((extendModule A T).map_id X)).hom x)

theorem extendMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : A ⊗[O] T.obj X.obj) :
    extendMap T (f ≫ g) x = extendMap T g (extendMap T f x) :=
  congr(($((extendModule A T).map_comp f g)).hom x)

theorem extendMap_homMk (a : A) (f : X.obj ⟶ Y.obj) :
    extendMap T (homMk a f) = a • (T.map f).hom.baseChange A := rfl

theorem extendMap_of {X Y : C} (f : X ⟶ Y) :
    extendMap T ((of O A C).map f) = (T.map f).hom.baseChange A :=
  (extendMap_homMk T 1 f).trans (one_smul A _)

theorem extendMap_add (f g : X ⟶ Y) : extendMap T (f + g) = extendMap T f + extendMap T g :=
  congrArg ModuleCat.Hom.hom ((extendModule A T).map_add (f := f) (g := g))

theorem extendMap_smul (a : A) (f : X ⟶ Y) : extendMap T (a • f) = a • extendMap T f := by
  induction f using hom_induction with
  | add f g hf hg => rw [smul_add, extendMap_add, extendMap_add, hf, hg, smul_add]
  | homMk b f => exact (mul_smul a b ((T.map f).hom.baseChange A))

theorem baseChange_extendMap (φ : T ⟶ T) (f : X ⟶ Y) (x : A ⊗[O] T.obj X.obj) :
    (φ.app Y.obj).hom.baseChange A (extendMap T f x) =
      extendMap T f ((φ.app X.obj).hom.baseChange A x) := by
  induction f using hom_induction with
  | add f g hf hg =>
    rw [extendMap_add, LinearMap.add_apply, map_add, hf, hg, LinearMap.add_apply]
  | homMk a f =>
    have h := congrArg (fun f ↦ f.hom.baseChange A x) (φ.naturality f)
    simp only [ModuleCat.hom_comp, LinearMap.baseChange_comp, LinearMap.comp_apply] at h
    rw [extendMap_homMk, LinearMap.smul_apply, map_smul, h, LinearMap.smul_apply]

theorem extendMap_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    extendMap T (∑ i ∈ s, f i) = ∑ i ∈ s, extendMap T (f i) := by
  rw [extendMap, Functor.map_sum, ModuleCat.hom_sum]
  rfl

end

section

variable [Field A] [Algebra O A] [HasFiniteBiproducts C]

theorem extendMap_vecπ {X : ScalarExtension O A C} {n : ℕ} (b : Fin n → A)
    (y : A ⊗[O] T.obj (⨁ fun _ : Fin n ↦ X.obj)) : extendMap T (vecπ X b) y =
      ∑ j, b j • (T.map (biproduct.π (fun _ : Fin n ↦ X.obj) j)).hom.baseChange A y :=
  (LinearMap.congr_fun (extendMap_sum T _ _) y).trans (LinearMap.sum_apply _ _ _)

/-- An idempotent endomorphism that is a direct summand of an integral matrix has the eigenvalues
of the matrix, up to conjugation. -/
theorem exists_eigenvector [CharZero A] [FaithfulSMul O A] [Algebra.IsAlgebraic O A]
    [IsAlgClosed A] (φ : T ⟶ T) {X : ScalarExtension O A C} {e : X ⟶ X} {n : ℕ} {N : O}
    {b : Fin n → A} {g : (⨁ fun _ : Fin n ↦ X.obj) ⟶ ⨁ fun _ : Fin n ↦ X.obj}
    (hN : algebraMap O A N ≠ 0) (hb : LinearIndependent O b)
    (hg : (of O A C).map g ≫ vecπ X b = vecπ X b ≫ (algebraMap O A N • e)) {α : A}
    {w : A ⊗[O] T.obj (⨁ fun _ : Fin n ↦ X.obj)} (hw : w ≠ 0)
    (hgw : (T.map g).hom.baseChange A w = algebraMap O A N • w)
    (hα : (φ.app _).hom.baseChange A w = α • w) :
    ∃ (σ : A ≃ₐ[O] A) (u : A ⊗[O] T.obj X.obj), u ≠ 0 ∧
      extendMap T e u = u ∧ (φ.app X.obj).hom.baseChange A u = σ α • u := by
  let t (j : Fin n) := (T.map (biproduct.π (fun _ : Fin n ↦ X.obj) j)).hom.baseChange A w
  have ht : t ≠ 0 := fun h ↦ hw <| by
    have h₁ : LinearMap.id = ∑ j, (T.map (biproduct.ι (fun _ : Fin n ↦ X.obj) j)).hom ∘ₗ
        (T.map (biproduct.π (fun _ : Fin n ↦ X.obj) j)).hom := by
      simp_rw [← ModuleCat.hom_comp, ← T.map_comp, ← ModuleCat.hom_sum, ← T.map_sum,
        biproduct.total, T.map_id]
      rfl
    have h₂ := congrArg (LinearMap.baseChangeHom O A _ _ · w) h₁
    simp only [map_sum, LinearMap.sum_apply, LinearMap.baseChangeHom_apply,
      LinearMap.baseChange_id, LinearMap.baseChange_comp, LinearMap.comp_apply,
      LinearMap.id_apply] at h₂
    rw [h₂]
    exact Finset.sum_eq_zero fun j _ ↦ (congrArg _ (congrFun h j)).trans (map_zero _)
  obtain ⟨τ, hτ⟩ := exists_sum_conjugate_smul_ne_zero hb ht
  let σ := (τ.symm : A →ₐ[O] A)
  let y := σ.toLinearMap.rTensor _ w
  have hy (j : Fin n) : b j • (T.map (biproduct.π (fun _ : Fin n ↦ X.obj) j)).hom.baseChange A y =
      σ.toLinearMap.rTensor _ (τ (b j) • t j) := by
    rw [rTensor_algHom_smul, baseChange_rTensor_algHom]
    exact congrArg (· • _) (τ.symm_apply_apply _).symm
  refine ⟨τ.symm, extendMap T (vecπ X b) y, fun h ↦ hτ ?_, ?_, ?_⟩
  · rw [extendMap_vecπ] at h
    simp_rw [hy, ← map_sum] at h
    have := congrArg ((τ : A →ₐ[O] A).toLinearMap.rTensor _) h
    rw [← LinearMap.rTensor_comp_apply, map_zero] at this
    have h₁ : (τ : A →ₐ[O] A).toLinearMap ∘ₗ σ.toLinearMap = .id :=
      LinearMap.ext τ.apply_symm_apply
    rwa [h₁, LinearMap.rTensor_id_apply] at this
  · have h₁ : extendMap T (vecπ X b) ((T.map g).hom.baseChange A y) =
        algebraMap O A N • extendMap T e (extendMap T (vecπ X b) y) := by
      refine (congrArg (extendMap T (vecπ X b))
        (LinearMap.congr_fun (extendMap_of T g) y)).symm.trans ((extendMap_comp ..).symm.trans
          ((congrArg (extendMap T · y) hg).trans ((extendMap_comp ..).trans ?_)))
      rw [extendMap_smul]
      rfl
    rw [baseChange_rTensor_algHom, hgw, rTensor_algHom_smul, σ.commutes, map_smul] at h₁
    exact ((isUnit_iff_ne_zero.2 hN).smul_left_cancel.1 h₁).symm
  · have h₁ : (φ.app _).hom.baseChange A y = σ α • y := by
      rw [baseChange_rTensor_algHom, hα, rTensor_algHom_smul]
    exact (baseChange_extendMap T φ _ y).trans ((congrArg _ h₁).trans (map_smul _ _ _))

end

/-- A flat extension of scalars preserves epimorphisms. -/
theorem epi_of_map {R A C : Type*} [CommRing R] [CommRing A] [Algebra R A] [Module.Flat R A]
    [Category* C] [Preadditive C] [Linear R C] {X Y : C} (p : X ⟶ Y) [Epi p] :
    Epi ((of R A C).map p) where
  left_cancellation {Z} f g h := by
    have h₁ (f : (of R A C).obj Y ⟶ Z) : (of R A C).map p ≫ f =
        (Linear.leftComp R Z.obj p).lTensor A f := by
      induction f using hom_induction with
      | add f g hf hg => rw [Preadditive.comp_add, hf, hg]; exact (map_add _ _ _).symm
      | homMk a f => exact congrArg (homMk · (p ≫ f)) (one_mul a)
    rw [h₁, h₁] at h
    exact Module.Flat.lTensor_preserves_injective_linearMap (Linear.leftComp R Z.obj p)
      (fun _ _ ↦ (cancel_epi p).1) h

/-- Let `e` be an idempotent endomorphism in an extension of scalars. It factors through an object
`L` of the original category, and the eigenvalues on `L` are conjugate to eigenvalues on the image
of `e`. -/
theorem exists_factorisation {R A : Type} {C : Type*} [CommRing R] [Field A] [CharZero A]
    [Algebra R A] [FaithfulSMul R A] [Algebra.IsAlgebraic R A] [IsAlgClosed A] [Module.Flat R A]
    [Category* C] [Abelian C] [Linear R C] [HasFiniteBiproducts C] {X : C}
    {e : (of R A C).obj X ⟶ (of R A C).obj X}
    (he : e ≫ e = e) : ∃ (n : ℕ) (L : C) (i : L ⟶ ⨁ fun _ : Fin n ↦ X), Mono i ∧
      (∃ (s : (of R A C).obj X ⟶ (of R A C).obj L) (t : (of R A C).obj L ⟶ (of R A C).obj X),
        s ≫ t = e) ∧
      ∀ (T : C ⥤ ModuleCat.{v} R) [T.Additive] [T.Linear R] [T.PreservesMonomorphisms] (φ : T ⟶ T)
        {α : A} {v : A ⊗[R] T.obj L}, v ≠ 0 → (φ.app L).hom.baseChange A v = α • v →
          ∃ (σ : A ≃ₐ[R] A) (u : A ⊗[R] T.obj X), u ≠ 0 ∧ extendMap T e u = u ∧
            (φ.app X).hom.baseChange A u = σ α • u := by
  obtain ⟨n, N, b, c, φ, g, hN, hφ, hcb, h₁, h₂⟩ := exists_matrix e
  have hb : LinearIndependent R b := Fintype.linearIndependent_iff.2 fun r hr i ↦ by
    have := congrArg (φ i) hr
    simp only [map_sum, map_smul, hφ, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, map_zero] at this
    exact FaithfulSMul.algebraMap_injective R A ((Algebra.algebraMap_eq_smul_one _).trans
      (this.trans (map_zero _).symm))
  let a := algebraMap R A N
  let p := Abelian.factorThruImage g
  let i := Abelian.image.ι g
  have hpi : p ≫ i = g := Abelian.image.fac g
  have hgg : (of R A C).map (g ≫ g) = (of R A C).map (N • g) := by
    refine of_map_eq_of_comp_vecπ hφ ?_
    rw [CategoryTheory.Functor.map_comp, Category.assoc, h₂, of_map_smul, Linear.smul_comp,
      reassoc_of% h₂, h₂, Linear.comp_smul, Linear.smul_comp, he, Linear.comp_smul]
  have hig : (of R A C).map (i ≫ g) = (of R A C).map (N • i) := by
    have := epi_of_map (A := A) (R := R) p
    rw [← cancel_epi ((of R A C).map p), ← Functor.map_comp, ← Functor.map_comp,
      reassoc_of% hpi, hgg, Linear.comp_smul, hpi]
  refine ⟨n, Abelian.image g, i, inferInstance, ⟨vecι _ c ≫ (of R A C).map p,
    a⁻¹ • (of R A C).map i ≫ vecπ _ b, ?_⟩, fun T _ _ _ ψ α v hv hα ↦ ?_⟩
  · rw [Linear.comp_smul, Category.assoc, ← Functor.map_comp_assoc, hpi, reassoc_of% h₁,
      hcb, Linear.smul_comp, Category.comp_id, smul_smul, inv_mul_cancel₀ hN, one_smul]
  · have h (f : Abelian.image g ⟶ ⨁ fun _ : Fin n ↦ X) :
        extendMap T ((of R A C).map f) v = (T.map f).hom.baseChange A v :=
      LinearMap.congr_fun (extendMap_of T f) v
    refine exists_eigenvector T ψ hN hb h₂ (w := (T.map i).hom.baseChange A v) ?_ ?_ ?_
    · exact fun h ↦ hv (Module.Flat.lTensor_preserves_injective_linearMap (T.map i).hom
        ((ModuleCat.mono_iff_injective _).1 inferInstance) (h.trans (map_zero _).symm))
    · have h' := (h _).symm.trans ((congrArg (extendMap T · v) hig).trans (h _))
      rw [T.map_comp, ModuleCat.hom_comp, LinearMap.baseChange_comp, Functor.map_smul,
        ModuleCat.hom_smul, LinearMap.baseChange_smul] at h'
      exact h'.trans (algebraMap_smul A N _).symm
    · rw [← h]
      exact (baseChange_extendMap T ψ _ v).trans ((congrArg _ hα).trans (map_smul _ _ _))

section

variable {R A : Type} {C : Type*} [CommRing R] [Field A] [Algebra R A] [Category* C] [Preadditive C]
  [Linear R C] (T : C ⥤ ModuleCat.{v} R) [T.Additive] [T.Linear R] (φ : T ⟶ T)

/-- The eigenvalues of an endomorphism of a functor on an object of the idempotent completion of an
extension of scalars. The object is the image of an idempotent endomorphism, and the value of the
functor is the image of the induced map. -/
def eigenvalues (M : Karoubi (ScalarExtension R A C)) : Set A :=
  {α | ∃ v ∈ LinearMap.range (extendMap T M.p),
    Module.End.HasEigenvector ((φ.app M.X.obj).hom.baseChange A) α v}

variable {T φ} {M M' : Karoubi (ScalarExtension R A C)}

theorem mem_eigenvalues {α : A} {X : ScalarExtension R A C} {v : A ⊗[R] T.obj X.obj} (hv : v ≠ 0)
    (hα : (φ.app X.obj).hom.baseChange A v = α • v) (i : X ⟶ M.X) (hi : i ≫ M.p = i) {r : M.X ⟶ X}
    (hr : extendMap T (i ≫ r) v = v) : α ∈ eigenvalues T φ M := by
  refine ⟨extendMap T i v, ⟨extendMap T i v, ?_⟩, Module.End.hasEigenvector_iff.2
    ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h₀ ↦ hv ?_⟩⟩
  · rw [← extendMap_comp, hi]
  · rw [baseChange_extendMap, hα, map_smul]
  · rw [← hr, extendMap_comp, h₀, map_zero]

/-- The eigenvalues on a direct summand. -/
theorem eigenvalues_subset (r : Retract M M') : eigenvalues T φ M ⊆ eigenvalues T φ M' := by
  rintro α ⟨_, ⟨v, rfl⟩, hα⟩
  refine mem_eigenvalues hα.2 hα.apply_eq_smul r.i.f (Karoubi.comp_p _) (r := r.r.f) ?_
  have h₁ : r.i.f ≫ r.r.f = M.p := congrArg Karoubi.Hom.f r.retract
  rw [h₁, ← extendMap_comp, M.idem]

/-- The eigenvalues on an object of the original category. -/
theorem mem_eigenvalues_of_iff {X : C} {α : A} :
    α ∈ eigenvalues T φ ((of R A C ⋙ toKaroubi _).obj X) ↔
      Module.End.HasEigenvalue ((φ.app X).hom.baseChange A) α := by
  refine ⟨fun ⟨_, _, hv⟩ ↦ Module.End.hasEigenvalue_of_hasEigenvector hv, fun h ↦ ?_⟩
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  exact ⟨v, ⟨v, extendMap_id T v⟩, hv⟩

end

/-- Let `M` be a direct summand of an object `X` of the original category. It is a direct summand of
a subobject `L` of a power of `X`, and the eigenvalues on `L` are conjugate to those on `M`. -/
theorem exists_subobject {R A : Type} {C : Type*} [CommRing R] [Field A] [CharZero A] [Algebra R A]
    [FaithfulSMul R A] [Algebra.IsAlgebraic R A] [IsAlgClosed A] [Module.Flat R A] [Category* C]
    [Abelian C] [Linear R C] [HasFiniteBiproducts C] {X : C} {M : Karoubi (ScalarExtension R A C)}
    (r : Retract M ((of R A C ⋙ toKaroubi _).obj X)) :
    ∃ (n : ℕ) (L : C) (i : L ⟶ ⨁ fun _ : Fin n ↦ X), Mono i ∧
      Nonempty (Retract M ((of R A C ⋙ toKaroubi _).obj L)) ∧
      ∀ (T : C ⥤ ModuleCat.{v} R) [T.Additive] [T.Linear R] [T.PreservesMonomorphisms] (φ : T ⟶ T)
        {α : A}, Module.End.HasEigenvalue ((φ.app L).hom.baseChange A) α →
          ∃ σ : A ≃ₐ[R] A, σ α ∈ eigenvalues T φ M := by
  let e : (of R A C).obj X ⟶ (of R A C).obj X := (r.r ≫ r.i).f
  have he : e ≫ e = e := congrArg Karoubi.Hom.f
    (show (r.r ≫ r.i) ≫ r.r ≫ r.i = r.r ≫ r.i by rw [Category.assoc, r.retract_assoc])
  obtain ⟨n, L, i, hi, ⟨s, t, hst⟩, h⟩ := exists_factorisation.{v} he
  refine ⟨n, L, i, hi, ⟨⟨r.i ≫ (toKaroubi _).map s, (toKaroubi _).map t ≫ r.r, ?_⟩⟩,
    fun T _ _ _ φ α hα ↦ ?_⟩
  · have h₁ : (toKaroubi _).map s ≫ (toKaroubi _).map t = r.r ≫ r.i := Karoubi.hom_ext _ _ hst
    rw [Category.assoc, reassoc_of% h₁, r.retract_assoc, r.retract]
  · obtain ⟨v, hv⟩ := hα.exists_hasEigenvector
    obtain ⟨σ, u, hu, heu, hσ⟩ := h T φ hv.2 hv.apply_eq_smul
    exact ⟨σ, mem_eigenvalues hu hσ r.r.f (Karoubi.comp_p _) (r := r.i.f) heu⟩

end ScalarExtension

end WebsterWilliamson
