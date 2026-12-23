/-
The grading by `ℂ / 2ℤ` of the weight modules of the unrolled quantum group of `sl(2)` and the
one-dimensional modules `σ ^ k`.
-/
import Canon.RelativeModular.Grading
import Canon.ModifiedTrace
import Canon.QuantumGroup.UnrolledSimple
import Canon.Lemmas.QuantumGroup.UnrolledDuality
import Canon.Lemmas.QuantumGroup.UnrolledSimplicity
import Canon.Lemmas.QuantumGroup.UnrolledUniversal
import Canon.Lemmas.QuantumGroup.UnrolledTwist
import Canon.Lemmas.QuantumGroup.Eigenbasis
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Trace

/-!
# The grading of the weight modules of `U_q^H sl(2)` and the modules `σ ^ k`

The category of weight modules of the unrolled quantum group at `q = exp (π i / r)` is graded by
`ℂ / 2ℤ` through the classes of the weights, and the one-dimensional modules `σ ^ k` form a free
realisation of `ℤ` in its degree `0`.

## Main results

* `CategoryTheory.Discrete.nonempty_monoidal_functor`: objects `σ z` indexed by an additive
  monoid, with associative and unital isomorphisms `σ s ⊗ σ t ≅ σ (s + t)`, are the values of a
  monoidal functor on the discrete monoidal category of the monoid.
* `ModifiedTrace.IsSimple.tensor_of_iso`: tensoring with an invertible object preserves the
  objects whose endomorphisms are the scalars.
* `QuantumGroup.UnrolledSl2.WeightModuleB.isGrading_hasDegree`: the classes `hasDegree r g` form
  a grading: degrees add under tensor products, change sign under duals, and there are no
  non-zero morphisms between modules of different degrees.
* `QuantumGroup.UnrolledSl2.WeightModuleB.isSimple_tensorUnit`: the endomorphisms of the unit
  object are the scalars.
* `QuantumGroup.UnrolledSl2.WeightModuleB.nonempty_monoidal_sigmaModule`: `k ↦ σ ^ k` is a
  monoidal functor, through the isomorphisms `σ ^ s ⊗ σ ^ t ≅ σ ^ (s + t)`, `v ⊗ w ↦ w₀ v`.
* `QuantumGroup.UnrolledSl2.WeightModuleB.hom_app_sigmaModule_of_ribbonSum`: the twist of
  `σ ^ k` is the identity when `4` does not divide `r`.
* `QuantumGroup.UnrolledSl2.WeightModuleB.sigmaModule_free`: for `k ≠ 0`, tensoring with `σ ^ k`
  preserves the modules whose endomorphisms are the scalars and moves each of them to a module
  that is not isomorphic to it.
-/

open CategoryTheory MonoidalCategory

section Discrete

universe v u w

/-- The functor on a discrete category sends each morphism to the transport along the equality
of its ends. -/
theorem CategoryTheory.Discrete.functor_map_eq_eqToHom {C : Type u} [Category.{v} C]
    {Z : Type w} (σ : Z → C) {X Y : Discrete Z} (f : X ⟶ Y) :
    (Discrete.functor σ).map f = eqToHom (congrArg σ (Discrete.eq_of_hom f)) := by
  obtain rfl : X = Y := Discrete.ext (Discrete.eq_of_hom f)
  rw [Subsingleton.elim f (𝟙 X), CategoryTheory.Functor.map_id]
  rfl

/-- A family of objects `σ z` indexed by an additive monoid, with isomorphisms `𝟙 ≅ σ 0` and
`σ s ⊗ σ t ≅ σ (s + t)` that are associative and unital, is a monoidal functor on the discrete
monoidal category of the monoid. -/
theorem CategoryTheory.Discrete.nonempty_monoidal_functor {C : Type u} [Category.{v} C]
    [MonoidalCategory C] {Z : Type w} [AddMonoid Z] (σ : Z → C) (ε : 𝟙_ C ≅ σ 0)
    (μ : ∀ s t : Z, σ s ⊗ σ t ≅ σ (s + t))
    (assoc : ∀ s t u : Z, (μ s t).hom ▷ σ u ≫ (μ (s + t) u).hom ≫
        eqToHom (congrArg σ (add_assoc s t u)) =
      (α_ (σ s) (σ t) (σ u)).hom ≫ σ s ◁ (μ t u).hom ≫ (μ s (t + u)).hom)
    (left_unit : ∀ s : Z, (λ_ (σ s)).hom =
      ε.hom ▷ σ s ≫ (μ 0 s).hom ≫ eqToHom (congrArg σ (zero_add s)))
    (right_unit : ∀ s : Z, (ρ_ (σ s)).hom =
      σ s ◁ ε.hom ≫ (μ s 0).hom ≫ eqToHom (congrArg σ (add_zero s))) :
    Nonempty (Discrete.functor σ).Monoidal := by
  refine ⟨Functor.CoreMonoidal.toMonoidal
    { εIso := ε
      μIso := fun X Y => μ X.as Y.as
      μIso_hom_natural_left := fun {X Y} f X' => ?_
      μIso_hom_natural_right := fun {X Y} X' f => ?_
      associativity := fun X Y Z => ?_
      left_unitality := fun X => ?_
      right_unitality := fun X => ?_ }⟩
  · obtain rfl : X = Y := Discrete.ext (Discrete.eq_of_hom f)
    rw [Subsingleton.elim f (𝟙 X)]
    simp
  · obtain rfl : X = Y := Discrete.ext (Discrete.eq_of_hom f)
    rw [Subsingleton.elim f (𝟙 X)]
    simp
  · rw [Discrete.functor_map_eq_eqToHom]
    exact assoc X.as Y.as Z.as
  · rw [Discrete.functor_map_eq_eqToHom]
    exact left_unit X.as
  · rw [Discrete.functor_map_eq_eqToHom]
    exact right_unit X.as

end Discrete

section Invertible

universe w' v' u'

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C]

/-- Tensoring on the left with an object that has a right inverse up to isomorphism is
faithful: a morphism `g` is recovered from `Z' ◁ g` when `Z ⊗ Z' ≅ 𝟙`. -/
theorem CategoryTheory.MonoidalCategory.eq_of_whiskerLeft_eq_of_iso {Z Z' : C}
    (e : Z ⊗ Z' ≅ 𝟙_ C) {X Y : C} {g g' : X ⟶ Y} (h : Z' ◁ g = Z' ◁ g') : g = g' := by
  have key : ∀ f : X ⟶ Y, f = (λ_ X).inv ≫ e.inv ▷ X ≫ (α_ Z Z' X).hom ≫ Z ◁ Z' ◁ f ≫
      (α_ Z Z' Y).inv ≫ e.hom ▷ Y ≫ (λ_ Y).hom := by
    intro f
    have h1 : (α_ Z Z' X).hom ≫ Z ◁ Z' ◁ f ≫ (α_ Z Z' Y).inv = (Z ⊗ Z') ◁ f := by
      rw [tensor_whiskerLeft]
    have h2 : e.inv ▷ X ≫ (Z ⊗ Z') ◁ f = 𝟙_ C ◁ f ≫ e.inv ▷ Y := (whisker_exchange e.inv f).symm
    calc f = (λ_ X).inv ≫ 𝟙_ C ◁ f ≫ (λ_ Y).hom := by simp
      _ = (λ_ X).inv ≫ (𝟙_ C ◁ f ≫ e.inv ▷ Y) ≫ e.hom ▷ Y ≫ (λ_ Y).hom := by simp
      _ = (λ_ X).inv ≫ e.inv ▷ X ≫ (α_ Z Z' X).hom ≫ Z ◁ Z' ◁ f ≫
          (α_ Z Z' Y).inv ≫ e.hom ▷ Y ≫ (λ_ Y).hom := by
        rw [← h2, ← h1]
        simp only [Category.assoc]
  rw [key g, key g', h]

variable (k : Type w') [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- Tensoring with an object invertible up to isomorphism preserves the objects whose
endomorphisms are the scalars. -/
theorem ModifiedTrace.IsSimple.tensor_of_iso {Z Z' V : C} (e : Z' ⊗ Z ≅ 𝟙_ C)
    (e' : Z ⊗ Z' ≅ 𝟙_ C) (hV : ModifiedTrace.IsSimple k V) :
    ModifiedTrace.IsSimple k (Z ⊗ V) := by
  have key : ∀ a : k, (λ_ V).inv ≫ e.inv ▷ V ≫ (α_ Z' Z V).hom ≫ Z' ◁ (a • 𝟙 (Z ⊗ V)) ≫
      (α_ Z' Z V).inv ≫ e.hom ▷ V ≫ (λ_ V).hom = a • 𝟙 V := by
    intro a
    simp [MonoidalLinear.whiskerLeft_smul]
  constructor
  · intro a b hab
    apply hV.1
    change a • 𝟙 V = b • 𝟙 V
    rw [← key a, ← key b]
    change a • 𝟙 (Z ⊗ V) = b • 𝟙 (Z ⊗ V) at hab
    rw [hab]
  · intro f
    obtain ⟨a, ha⟩ := hV.2 ((λ_ V).inv ≫ e.inv ▷ V ≫ (α_ Z' Z V).hom ≫ Z' ◁ f ≫
      (α_ Z' Z V).inv ≫ e.hom ▷ V ≫ (λ_ V).hom)
    refine ⟨a, ?_⟩
    change a • 𝟙 V = _ at ha
    change a • 𝟙 (Z ⊗ V) = f
    apply eq_of_whiskerLeft_eq_of_iso e'
    have h1 : ∀ g : Z ⊗ V ⟶ Z ⊗ V, Z' ◁ g = (α_ Z' Z V).inv ≫ e.hom ▷ V ≫ (λ_ V).hom ≫
        ((λ_ V).inv ≫ e.inv ▷ V ≫ (α_ Z' Z V).hom ≫ Z' ◁ g ≫
          (α_ Z' Z V).inv ≫ e.hom ▷ V ≫ (λ_ V).hom) ≫
        (λ_ V).inv ≫ e.inv ▷ V ≫ (α_ Z' Z V).hom := by
      intro g
      simp
    rw [h1 (a • 𝟙 (Z ⊗ V)), h1 f, key a, ha]

end Invertible

namespace QuantumGroup

namespace UnrolledSl2

namespace WeightModuleB

open scoped TensorProduct

variable {r : ℕ} [NeZero r]


/-- The tensor product of modules of degrees `g` and `h` has degree `g + h`. -/
theorem hasDegree_tensor {g h : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {V W : WeightModuleB r}
    (hV : hasDegree r g V) (hW : hasDegree r h W) : hasDegree r (g + h) (V ⊗ W) := by
  intro μ hμ
  obtain ⟨ι, _, b, wt, hb⟩ :=
    Module.End.exists_basis_of_iSup_eigenspace (V.obj.ρ H) V.iSup_eigenspace
  obtain ⟨κ, _, c, wt', hc⟩ :=
    Module.End.exists_basis_of_iSup_eigenspace (W.obj.ρ H) W.iSup_eigenspace
  have hT : (V ⊗ W).obj.ρ H = TensorProduct.map (V.obj.ρ H) LinearMap.id +
      TensorProduct.map LinearMap.id (W.obj.ρ H) := tensorRep_H V.obj.ρ W.obj.ρ
  rw [hT] at hμ
  obtain ⟨p, hp⟩ := Module.End.exists_eq_of_hasEigenvalue_of_basis _ (b.tensorProduct c)
    (fun p => wt p.1 + wt' p.2)
    (Module.End.map_add_map_tensorProduct_basis _ _ b c wt wt' hb hc) hμ
  have h1 := hV (wt p.1) (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 (hb p.1), b.ne_zero p.1⟩)
  have h2 := hW (wt' p.2) (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 (hc p.2), c.ne_zero p.2⟩)
  rw [← hp, ← h1, ← h2]
  rfl

/-- The dual of a module of degree `g` has degree `-g`. -/
theorem hasDegree_dual {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {V : WeightModuleB r}
    (hV : hasDegree r g V) : hasDegree r (-g) (Vᘁ : WeightModuleB r) := by
  intro μ hμ
  classical
  obtain ⟨ι, _, b, wt, hb⟩ :=
    Module.End.exists_basis_of_iSup_eigenspace (V.obj.ρ H) V.iSup_eigenspace
  obtain ⟨i, hi⟩ := Module.End.exists_eq_of_hasEigenvalue_of_basis
    ((Vᘁ : WeightModuleB r).obj.ρ H) b.dualBasis (fun i => -wt i)
    (fun i => dualRep_H_dualBasis V.obj.ρ b wt hb i) hμ
  have h1 := hV (wt i) (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 (hb i), b.ne_zero i⟩)
  rw [← hi, ← h1]
  rfl

omit [NeZero r] in
/-- A morphism between modules of different degrees is zero. -/
theorem eq_zero_of_hasDegree_of_ne {g h : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {V W : WeightModuleB r} (hV : hasDegree r g V) (hW : hasDegree r h W) (hgh : g ≠ h)
    (f : V ⟶ W) : f = 0 := by
  obtain ⟨ι, _, b, wt, hb⟩ :=
    Module.End.exists_basis_of_iSup_eigenspace (V.obj.ρ H) V.iSup_eigenspace
  apply ObjectProperty.hom_ext
  apply Hopf.FDRep.hom_ext
  refine b.ext fun i => ?_
  by_contra hne
  have hfi : W.obj.ρ H (f.hom.1 (b i)) = wt i • f.hom.1 (b i) := by
    have := LinearMap.congr_fun (f.hom.2 H) (b i)
    simp only [LinearMap.comp_apply] at this
    rw [← this, hb i, map_smul]
  have h1 := hV (wt i) (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 (hb i), b.ne_zero i⟩)
  have h2 := hW (wt i) (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 hfi, hne⟩)
  exact hgh (h1.symm.trans h2)

/-- The classes of weight modules of a given degree form a grading of the category. -/
theorem isGrading_hasDegree : RelativeModular.IsGrading (hasDegree r) where
  tensor_mem := hasDegree_tensor
  rightDual_mem := hasDegree_dual
  eq_zero_of_ne := eq_zero_of_hasDegree_of_ne

/-- The endomorphisms of the unit object are the scalars. -/
theorem isSimple_tensorUnit : ModifiedTrace.IsSimple ℂ (𝟙_ (WeightModuleB r)) := by
  have ha : ∀ c : ℂ, (c • 𝟙 (𝟙_ (WeightModuleB r))).hom.1 (1 : ℂ) = c := fun c => mul_one c
  constructor
  · intro a b hab
    have h := congrArg (fun f : 𝟙_ (WeightModuleB r) ⟶ 𝟙_ (WeightModuleB r) => f.hom.1 (1 : ℂ)) hab
    exact (ha a).symm.trans (h.trans (ha b))
  · intro f
    refine ⟨f.hom.1 (1 : ℂ), ?_⟩
    apply ObjectProperty.hom_ext
    apply Hopf.FDRep.hom_ext
    exact LinearMap.ext_ring (ha _)



/-- The linear equivalence `M ⊗ ℂ¹ ≃ M`, `v ⊗ w ↦ w₀ v`. -/
noncomputable def tensorOneDimEquiv (M : Type*) [AddCommGroup M] [Module ℂ M] :
    M ⊗[ℂ] (Fin 1 → ℂ) ≃ₗ[ℂ] M :=
  (TensorProduct.congr (LinearEquiv.refl ℂ M) (LinearEquiv.funUnique (Fin 1) ℂ ℂ)) ≪≫ₗ
    TensorProduct.rid ℂ M

/-- The equivalence `M ⊗ ℂ¹ ≃ M` on a pure tensor. -/
theorem tensorOneDimEquiv_tmul (M : Type*) [AddCommGroup M] [Module ℂ M] (v : M)
    (w : Fin 1 → ℂ) : tensorOneDimEquiv M (v ⊗ₜ[ℂ] w) = w 0 • v := by
  simp [tensorOneDimEquiv]

/-- The equivalence `v ⊗ w ↦ w₀ v` is a homomorphism from the tensor product of a highest
weight module of highest weight `lam` with the one-dimensional module of weight `m r` to the
highest weight module of highest weight `lam + m r`. -/
theorem isRepHom_tensorOneDimEquiv {n : ℕ} {lam : ℂ} (h : hwCoeff r lam n = 0) (m : ℤ)
    (h1 : hwCoeff r (m * r) 1 = 0) {lam' : ℂ} (hlam : lam' = lam + m * r)
    (h' : hwCoeff r lam' n = 0) :
    Hopf.IsRepHom
      (Hopf.tensorRep (highestWeightRep r n lam h).ρ (highestWeightRep r 1 (m * r) h1).ρ)
      (highestWeightRep r n lam' h').ρ (tensorOneDimEquiv (Fin n → ℂ)).toLinearMap := by
  subst hlam
  obtain ⟨e, he, hev⟩ := exists_linearEquiv_tensor_oneDim (NeZero.ne r) h m h1 h'
  have : e.toLinearMap = (tensorOneDimEquiv (Fin n → ℂ)).toLinearMap :=
    TensorProduct.ext' fun v w => by
      rw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, hev, tensorOneDimEquiv_tmul]
  rwa [← this]

omit [NeZero r] in
/-- The weight of the module `σ ^ k` is additive in `k`. -/
theorem sigmaWeight_add {s t st : ℤ} (h : st = s + t) :
    (((if Even r then st else 2 * st : ℤ) : ℂ) * r) =
      ((if Even r then s else 2 * s : ℤ) : ℂ) * r +
        ((if Even r then t else 2 * t : ℤ) : ℂ) * r := by
  subst h
  split_ifs <;> push_cast <;> ring

/-- The isomorphism `σ ^ s ⊗ σ ^ t ≅ σ ^ (s + t)`, `v ⊗ w ↦ w₀ v`. -/
noncomputable def sigmaTensorIso (s t st : ℤ) (h : st = s + t) :
    sigmaModule r s ⊗ sigmaModule r t ≅ sigmaModule r st :=
  (isWeightModule r).isoMk (Hopf.FDRep.isoOfLinearEquiv (tensorOneDimEquiv (Fin 1 → ℂ))
    (isRepHom_tensorOneDimEquiv _ _ _ (sigmaWeight_add h) _))

/-- The isomorphism `σ ^ s ⊗ σ ^ t ≅ σ ^ (s + t)` is `v ⊗ w ↦ w₀ v`. -/
theorem sigmaTensorIso_hom_apply (s t st : ℤ) (h : st = s + t) (v w : Fin 1 → ℂ) :
    (sigmaTensorIso (r := r) s t st h).hom.hom.1 (v ⊗ₜ[ℂ] w) = w 0 • v :=
  tensorOneDimEquiv_tmul _ v w

omit [NeZero r] in
/-- The linear equivalence `ℂ ≃ ℂ¹` is a homomorphism from the trivial module to the
one-dimensional module of weight `0`. -/
theorem isRepHom_funUnique_symm {mu : ℂ} (hmu : mu = 0) (h1 : hwCoeff r mu 1 = 0) :
    Hopf.IsRepHom (Hopf.trivialRep ℂ (UnrolledSl2 ℂ (rootQ r))) (highestWeightRep r 1 mu h1).ρ
      (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm.toLinearMap := by
  subst hmu
  refine isRepHom_of_generators_of_K ?_ ?_ ?_ ?_ <;>
    refine LinearMap.ext_ring (funext fun i => ?_) <;>
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
  · rw [highestWeightRep_E_apply, dif_neg (by omega)]
    simp [Hopf.trivialRep_apply]
  · rw [highestWeightRep_F_apply, if_neg (by omega)]
    simp [Hopf.trivialRep_apply]
  · rw [highestWeightRep_K_apply]
    simp [Hopf.trivialRep_apply, Subsingleton.elim i 0, CGP.qPow_zero_eq_one]
  · rw [highestWeightRep_H_apply]
    simp [Hopf.trivialRep_apply, Subsingleton.elim i 0]

/-- The isomorphism `𝟙 ≅ σ ^ 0`. -/
noncomputable def sigmaUnitIso (z : ℤ) (hz : z = 0) : 𝟙_ (WeightModuleB r) ≅ sigmaModule r z :=
  (isWeightModule r).isoMk (Hopf.FDRep.isoOfLinearEquiv
    (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm (isRepHom_funUnique_symm (by simp [hz]) _))

/-- The transport between the modules `σ ^ a` and `σ ^ b` for `a = b` is the identity map. -/
theorem eqToHom_sigmaModule_hom_apply {a b : ℤ} (hab : a = b)
    (h : sigmaModule r a = sigmaModule r b) (v : Fin 1 → ℂ) : (eqToHom h).hom.1 v = v := by
  subst hab
  rfl

omit [NeZero r] in
/-- The linear map under a composite of morphisms of weight modules. -/
theorem comp_hom_val {U V W : WeightModuleB r} (f : U ⟶ V) (g : V ⟶ W) :
    (f ≫ g).hom.1 = g.hom.1 ∘ₗ f.hom.1 :=
  rfl

/-- The linear map under the associator of weight modules. -/
theorem associator_hom_hom_val (U V W : WeightModuleB r) :
    (α_ U V W).hom.hom.1 = (TensorProduct.assoc ℂ U.obj.V V.obj.V W.obj.V).toLinearMap :=
  rfl

/-- The linear map under the left unitor of weight modules. -/
theorem leftUnitor_hom_hom_val (V : WeightModuleB r) :
    (λ_ V).hom.hom.1 = (TensorProduct.lid ℂ V.obj.V).toLinearMap :=
  rfl

/-- The linear map under the right unitor of weight modules. -/
theorem rightUnitor_hom_hom_val (V : WeightModuleB r) :
    (ρ_ V).hom.hom.1 = (TensorProduct.rid ℂ V.obj.V).toLinearMap :=
  rfl

/-- The isomorphism `𝟙 ≅ σ ^ 0` sends `c` to the vector with the single coordinate `c`. -/
theorem sigmaUnitIso_hom_apply (z : ℤ) (hz : z = 0) (c : ℂ) :
    (sigmaUnitIso (r := r) z hz).hom.hom.1 c = (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm c :=
  rfl

/-- Morphisms `σ ^ s ⊗ σ ^ t ⟶ σ ^ st` acting as `v ⊗ w ↦ w₀ v` are associative up to a
morphism acting as the identity map. -/
theorem sigmaModule_assoc_of_apply {s t u st tu stu stu' : ℤ}
    (m₁ : sigmaModule r s ⊗ sigmaModule r t ⟶ sigmaModule r st)
    (m₂ : sigmaModule r st ⊗ sigmaModule r u ⟶ sigmaModule r stu)
    (a : sigmaModule r stu ⟶ sigmaModule r stu')
    (m₃ : sigmaModule r t ⊗ sigmaModule r u ⟶ sigmaModule r tu)
    (m₄ : sigmaModule r s ⊗ sigmaModule r tu ⟶ sigmaModule r stu')
    (h₁ : ∀ v w : Fin 1 → ℂ, m₁.hom.1 (v ⊗ₜ[ℂ] w) = w 0 • v)
    (h₂ : ∀ v w : Fin 1 → ℂ, m₂.hom.1 (v ⊗ₜ[ℂ] w) = w 0 • v)
    (ha : ∀ v : Fin 1 → ℂ, a.hom.1 v = v)
    (h₃ : ∀ v w : Fin 1 → ℂ, m₃.hom.1 (v ⊗ₜ[ℂ] w) = w 0 • v)
    (h₄ : ∀ v w : Fin 1 → ℂ, m₄.hom.1 (v ⊗ₜ[ℂ] w) = w 0 • v) :
    m₁ ▷ sigmaModule r u ≫ m₂ ≫ a =
      (α_ (sigmaModule r s) (sigmaModule r t) (sigmaModule r u)).hom ≫
        sigmaModule r s ◁ m₃ ≫ m₄ := by
  apply ObjectProperty.hom_ext
  apply Hopf.FDRep.hom_ext
  refine TensorProduct.ext_threefold fun x y z => ?_
  rw [comp_hom_val, comp_hom_val, comp_hom_val,
    comp_hom_val, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, whiskerRight_hom_val,
    TensorProduct.map_tmul, ha, associator_hom_hom_val, LinearEquiv.coe_coe,
    TensorProduct.assoc_tmul, whiskerLeft_hom_val, TensorProduct.map_tmul,
    h₁, h₃, LinearMap.id_apply, LinearMap.id_apply, h₂, h₄, smul_smul]
  rfl

/-- A morphism `σ ^ s ⊗ σ ^ t ⟶ σ ^ st` acting as `v ⊗ w ↦ w₀ v` is unital on the left. -/
theorem sigmaModule_left_unit_of_apply {s z zs : ℤ} (e : 𝟙_ (WeightModuleB r) ⟶ sigmaModule r z)
    (m : sigmaModule r z ⊗ sigmaModule r s ⟶ sigmaModule r zs)
    (l : sigmaModule r zs ⟶ sigmaModule r s)
    (he : ∀ c : ℂ, e.hom.1 c = (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm c)
    (hm : ∀ v w : Fin 1 → ℂ, m.hom.1 (v ⊗ₜ[ℂ] w) = w 0 • v)
    (hl : ∀ v : Fin 1 → ℂ, l.hom.1 v = v) :
    (λ_ (sigmaModule r s)).hom = e ▷ sigmaModule r s ≫ m ≫ l := by
  apply ObjectProperty.hom_ext
  apply Hopf.FDRep.hom_ext
  refine TensorProduct.ext' fun c v => ?_
  rw [comp_hom_val, comp_hom_val, LinearMap.comp_apply,
    LinearMap.comp_apply, whiskerRight_hom_val, TensorProduct.map_tmul,
    hl, he, leftUnitor_hom_hom_val, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
    LinearMap.id_apply, hm]
  funext i
  rw [Subsingleton.elim i 0]
  simp [mul_comm]

/-- A morphism `σ ^ s ⊗ σ ^ t ⟶ σ ^ st` acting as `v ⊗ w ↦ w₀ v` is unital on the right. -/
theorem sigmaModule_right_unit_of_apply {s z sz : ℤ}
    (e : 𝟙_ (WeightModuleB r) ⟶ sigmaModule r z)
    (m : sigmaModule r s ⊗ sigmaModule r z ⟶ sigmaModule r sz)
    (l : sigmaModule r sz ⟶ sigmaModule r s)
    (he : ∀ c : ℂ, e.hom.1 c = (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm c)
    (hm : ∀ v w : Fin 1 → ℂ, m.hom.1 (v ⊗ₜ[ℂ] w) = w 0 • v)
    (hl : ∀ v : Fin 1 → ℂ, l.hom.1 v = v) :
    (ρ_ (sigmaModule r s)).hom = sigmaModule r s ◁ e ≫ m ≫ l := by
  apply ObjectProperty.hom_ext
  apply Hopf.FDRep.hom_ext
  refine TensorProduct.ext' fun v c => ?_
  rw [comp_hom_val, comp_hom_val, LinearMap.comp_apply,
    LinearMap.comp_apply, whiskerLeft_hom_val, TensorProduct.map_tmul,
    hl, he, rightUnitor_hom_hom_val, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
    LinearMap.id_apply, hm]
  simp

/-- The modules `σ ^ k` are the values of a monoidal functor on the discrete monoidal category
of the integers. -/
theorem nonempty_monoidal_sigmaModule :
    Nonempty (Discrete.functor (sigmaModule r)).Monoidal := by
  refine Discrete.nonempty_monoidal_functor (sigmaModule r) (sigmaUnitIso (r := r) _ rfl)
    (fun s t => sigmaTensorIso (r := r) s t _ rfl) ?_ ?_ ?_
  · intro s t u
    exact sigmaModule_assoc_of_apply _ _ _ _ _ (sigmaTensorIso_hom_apply _ _ _ _)
      (sigmaTensorIso_hom_apply _ _ _ _)
      (eqToHom_sigmaModule_hom_apply (by exact add_assoc _ _ _) _)
      (sigmaTensorIso_hom_apply _ _ _ _) (sigmaTensorIso_hom_apply _ _ _ _)
  · intro s
    exact sigmaModule_left_unit_of_apply _ _ _ (sigmaUnitIso_hom_apply _ _)
      (sigmaTensorIso_hom_apply _ _ _ _)
      (eqToHom_sigmaModule_hom_apply (by exact zero_add _) _)
  · intro s
    exact sigmaModule_right_unit_of_apply _ _ _ (sigmaUnitIso_hom_apply _ _)
      (sigmaTensorIso_hom_apply _ _ _ _)
      (eqToHom_sigmaModule_hom_apply (by exact add_zero _) _)

/-- A natural automorphism of the identity functor that inverts the ribbon operator is the
identity on the modules `σ ^ k`, when `4` does not divide `r`. -/
theorem hom_app_sigmaModule_of_ribbonSum (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w)
    (h4 : ¬ 4 ∣ r) (k : ℤ) : θ.hom.app (sigmaModule r k) = 𝟙 (sigmaModule r k) := by
  apply ObjectProperty.hom_ext
  apply Hopf.FDRep.hom_ext
  refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
  have h := apply_eq_smul_of_ribbonSum_apply
    (hom_app_ribbonSum_of_ribbonSum (sigmaModule r k) θ hθ)
    (ribbonSum_highestWeightRep_single (hwCoeff_intCast_mul_one (NeZero.ne r) _)
      NeZero.one_le j)
  have hr1 : ((r - 1 : ℕ) : ℂ) = (r : ℂ) - 1 := by
    rw [Nat.cast_sub NeZero.one_le, Nat.cast_one]
  suffices hm : ∃ m : ℤ, -(((r - 1 : ℕ) : ℂ) * (((if Even r then k else 2 * k : ℤ) : ℂ) * r) -
      (((if Even r then k else 2 * k : ℤ) : ℂ) * r) ^ 2 / 2) = 2 * r * m by
    rw [(qPow_eq_one_iff (NeZero.ne r) _).2 hm, one_smul] at h
    exact h
  rw [hr1]
  by_cases he : Even r
  · obtain ⟨s, hs⟩ := he
    have hs' : Odd s := by
      rw [← Nat.not_even_iff_odd]
      rintro ⟨t, ht⟩
      exact h4 ⟨t, by omega⟩
    obtain ⟨t, ht⟩ := hs'
    obtain ⟨c, hc⟩ := Int.even_mul_pred_self k
    refine ⟨-(2 * t * k - t * k ^ 2 - c), ?_⟩
    have hc' : (k : ℂ) * (k - 1) = c + c := by exact_mod_cast hc
    rw [if_pos ⟨s, hs⟩, hs, ht]
    push_cast
    linear_combination (2 * (2 * (t : ℂ) + 1)) * hc'
  · refine ⟨-((r - 1) * k - k ^ 2 * r), ?_⟩
    rw [if_neg he]
    push_cast
    ring

/-- The trace of `H` on the module `σ ^ k ⊗ V`. -/
theorem trace_sigmaModule_tensor_H (k : ℤ) (V : WeightModuleB r) :
    LinearMap.trace ℂ ((Fin 1 → ℂ) ⊗[ℂ] V.obj.V) ((sigmaModule r k ⊗ V).obj.ρ H) =
      ((if Even r then k else 2 * k : ℤ) : ℂ) * r * Module.finrank ℂ V.obj.V +
        LinearMap.trace ℂ V.obj.V (V.obj.ρ H) := by
  have hT : (sigmaModule r k ⊗ V).obj.ρ H =
      TensorProduct.map ((sigmaModule r k).obj.ρ H) LinearMap.id +
        TensorProduct.map LinearMap.id (V.obj.ρ H) := tensorRep_H _ _
  rw [hT, map_add]
  erw [LinearMap.trace_tensorProduct', LinearMap.trace_tensorProduct']
  rw [LinearMap.trace_id, LinearMap.trace_id]
  have h1 := trace_highestWeightRep_H (r := r) (n := 1)
    (hwCoeff_intCast_mul_one (NeZero.ne r) (if Even r then k else 2 * k))
  rw [h1]
  simp

/-- Tensoring a non-zero weight module with `σ ^ k`, `k ≠ 0`, gives a module that is not
isomorphic to it: the trace of `H` changes. -/
theorem isEmpty_sigmaModule_tensor_iso {k : ℤ} (hk : k ≠ 0) (V : WeightModuleB r)
    (hV : Module.finrank ℂ V.obj.V ≠ 0) : IsEmpty (sigmaModule r k ⊗ V ≅ V) := by
  refine ⟨fun φ => ?_⟩
  have h1 : V.obj.ρ H = φ.hom.hom.1 ∘ₗ ((sigmaModule r k ⊗ V).obj.ρ H ∘ₗ φ.inv.hom.1) := by
    rw [← LinearMap.comp_assoc, φ.hom.hom.2 H, LinearMap.comp_assoc]
    have h2 : φ.hom.hom.1 ∘ₗ φ.inv.hom.1 = LinearMap.id :=
      congrArg (fun f : V ⟶ V => f.hom.1) φ.inv_hom_id
    rw [h2, LinearMap.comp_id]
  have h3 : ((sigmaModule r k ⊗ V).obj.ρ H ∘ₗ φ.inv.hom.1) ∘ₗ φ.hom.hom.1 =
      (sigmaModule r k ⊗ V).obj.ρ H := by
    have h2 : φ.inv.hom.1 ∘ₗ φ.hom.hom.1 = LinearMap.id :=
      congrArg (fun f : sigmaModule r k ⊗ V ⟶ sigmaModule r k ⊗ V => f.hom.1) φ.hom_inv_id
    rw [LinearMap.comp_assoc, h2, LinearMap.comp_id]
  have h4 := congrArg (LinearMap.trace ℂ V.obj.V) h1
  rw [LinearMap.trace_comp_comm', h3] at h4
  have h4' := h4.trans (trace_sigmaModule_tensor_H k V)
  have h5 : ((if Even r then k else 2 * k : ℤ) : ℂ) * r * Module.finrank ℂ V.obj.V = 0 := by
    linear_combination -h4'
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  have hc : ((if Even r then k else 2 * k : ℤ) : ℂ) ≠ 0 := by
    split_ifs
    · exact_mod_cast hk
    · exact_mod_cast mul_ne_zero two_ne_zero hk
  exact mul_ne_zero (mul_ne_zero hc hr) (Nat.cast_ne_zero.2 hV) h5

omit [NeZero r] in
/-- A weight module whose endomorphisms are the scalars is not zero. -/
theorem finrank_ne_zero_of_isSimple {V : WeightModuleB r} (hV : ModifiedTrace.IsSimple ℂ V) :
    Module.finrank ℂ V.obj.V ≠ 0 := by
  intro h0
  have hs : Subsingleton V.obj.V := Module.finrank_zero_iff.1 h0
  have h01 : (1 : ℂ) • 𝟙 V = (0 : ℂ) • 𝟙 V := by
    apply ObjectProperty.hom_ext
    apply Hopf.FDRep.hom_ext
    exact LinearMap.ext fun v => Subsingleton.elim _ _
  exact one_ne_zero (hV.1 h01)

/-- The action of the modules `σ ^ k` is free: for `k ≠ 0` and a module `V` whose endomorphisms
are the scalars, the endomorphisms of `σ ^ k ⊗ V` are the scalars and `σ ^ k ⊗ V` is not
isomorphic to `V`. -/
theorem sigmaModule_free {k : ℤ} (hk : k ≠ 0) (V : WeightModuleB r)
    (hV : ModifiedTrace.IsSimple ℂ V) :
    ModifiedTrace.IsSimple ℂ (sigmaModule r k ⊗ V) ∧ IsEmpty (sigmaModule r k ⊗ V ≅ V) :=
  ⟨hV.tensor_of_iso ℂ
      (sigmaTensorIso (-k) k 0 (neg_add_cancel k).symm ≪≫ (sigmaUnitIso 0 rfl).symm)
      (sigmaTensorIso k (-k) 0 (add_neg_cancel k).symm ≪≫ (sigmaUnitIso 0 rfl).symm),
    isEmpty_sigmaModule_tensor_iso hk V (finrank_ne_zero_of_isSimple hV)⟩

end WeightModuleB

end UnrolledSl2

end QuantumGroup
