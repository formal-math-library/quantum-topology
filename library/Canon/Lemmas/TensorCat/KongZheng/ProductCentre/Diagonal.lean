/-
A Deligne product of multifusion categories is multifusion, and its diagonal components are
Deligne products of diagonal components.
-/
import Canon.Lemmas.DeligneProduct.Simples
import Canon.Lemmas.DeligneProduct.Solvable.Fusion
import Canon.Lemmas.TensorCat.ComponentFusion
import Canon.Lemmas.TensorCat.KongZheng.ProductCentre.Summand
import Canon.Lemmas.TensorCat.UnitComponentFamily
import Canon.TensorCat.DeligneIdempotent

/-!
# Deligne products of multifusion categories and their diagonal components

Let a monoidal functor `T : C × D ⥤ E` exhibit `E` as the Deligne product of two multifusion
categories over an algebraically closed field.

* `TensorCat.IsDeligneProduct.isMultifusion`: `E` is a multifusion category.
* `TensorCat.IsDeligneProduct.simple_obj_multifusion`: `T (X, Y)` is simple for simple `X`, `Y`.
* `TensorCat.IsDeligneProduct.isDeligneProduct_diagProd`: for summands `U`, `V` of the two unit
  objects the diagonal component of `T (U, V)` is the Deligne product of those of `U` and `V`.
* `TensorCat.IsKaroubiDeligneProduct.isDeligneProduct`: a product completed by direct summands
  is a product completed by direct sums only.
-/

universe w v u₁ u₂ u₃

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

noncomputable section

namespace TensorCat

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsMultifusion k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [IsMultifusion k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  {T : C × D ⥤ E}

namespace IsDeligneProduct

variable (hT : IsDeligneProduct k T)

omit [MonoidalCategory E] in
include hT in
/-- In a Deligne product of two multifusion categories every object is a direct sum of images of
pairs of simple objects. -/
theorem nonempty_decomposition_multifusion (Z : E) :
    Nonempty (Decomposition
      (fun p : SimpleClass C × SimpleClass D => T.obj (p.1.out, p.2.out)) Z) := by
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.hasKernels k D
  exact hT.nonempty_decomposition SimpleClass.homOrthogonal_out SimpleClass.homOrthogonal_out
    (fun a f => IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f)
    (fun a f => IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f)
    (TensorCat.nonempty_decomposition_out k) (TensorCat.nonempty_decomposition_out k) Z

omit [MonoidalCategory E] in
include hT in
/-- In a Deligne product of two multifusion categories the image of a pair of simple objects is
simple. -/
theorem simple_obj_multifusion {X : C} {Y : D} [Simple X] [Simple Y] :
    Simple (T.obj (X, Y)) := by
  obtain ⟨a, ⟨ea⟩⟩ := SimpleClass.exists_nonempty_iso_out X inferInstance
  obtain ⟨b, ⟨eb⟩⟩ := SimpleClass.exists_nonempty_iso_out Y inferInstance
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.hasKernels k D
  have o : HomOrthogonal (fun p : SimpleClass C × SimpleClass D => T.obj (p.1.out, p.2.out)) :=
    hT.homOrthogonal SimpleClass.homOrthogonal_out SimpleClass.homOrthogonal_out
  have hs : ∀ (p : SimpleClass C × SimpleClass D)
      (f : T.obj (p.1.out, p.2.out) ⟶ T.obj (p.1.out, p.2.out)),
      ∃ c : k, f = c • 𝟙 (T.obj (p.1.out, p.2.out)) := fun p =>
    hT.exists_eq_smul_id
      (fun f => IsLocallyFinite.exists_eq_smul_id_of_simple k p.1.out inferInstance f)
      (fun f => IsLocallyFinite.exists_eq_smul_id_of_simple k p.2.out inferInstance f)
  have h1 : Simple (T.obj (a.out, b.out)) :=
    simple_of_forall_decomposition o hs hT.nonempty_decomposition_multifusion (a, b)
      (hT.id_ne_zero (id_nonzero _) (id_nonzero _))
  exact Simple.of_iso (T.mapIso (ea.prod eb))

variable [T.Monoidal]

include hT in
/-- A Deligne product of two multifusion categories is a multifusion category. -/
theorem isMultifusion : IsMultifusion k E := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite (SimpleClass D) := SimpleClass.finite_of_isFiniteAbelian k D
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.hasKernels k D
  let S : SimpleClass C × SimpleClass D → E := fun p => T.obj (p.1.out, p.2.out)
  have o : HomOrthogonal S :=
    hT.homOrthogonal SimpleClass.homOrthogonal_out SimpleClass.homOrthogonal_out
  have := hT.hasFiniteBiproducts
  have : HasBinaryBiproducts E := hasBinaryBiproducts_of_finite_biproducts E
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  let _ : RigidCategory D := IsMultitensor.rigidCategory k D
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have := IsLocallyFinite.hasFiniteBiproducts k D
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have hadd : MonoidalPreadditive E := hT.monoidalPreadditiveB
  have hlin : MonoidalLinear k E := hT.monoidalLinear
  refine SemisimpleAbelian.isMultifusion_of_split_family k S
    (fun p => hT.exists_eq_smul_id
      (fun f => IsLocallyFinite.exists_eq_smul_id_of_simple k p.1.out inferInstance f)
      (fun f => IsLocallyFinite.exists_eq_smul_id_of_simple k p.2.out inferInstance f))
    (fun i j hij f => o.eq_zero hij f) (fun Z => ?_) hT.nonempty_rigidCategory hadd hlin
  obtain ⟨DZ⟩ := hT.nonempty_decomposition_multifusion Z
  obtain ⟨b, hb, hbil⟩ := DZ.exists_bicone
  exact ⟨DZ.n, DZ.idx, b, hbil, ⟨eqToIso hb.symm⟩⟩

omit [IsAlgClosed k] in
include hT in
/-- If the image of a pair of simple objects lies in a component cut out by images of pairs of
idempotents, both objects lie in the corresponding components. -/
theorem componentSubcategory_of_map {p q : 𝟙_ C ⟶ 𝟙_ C} {p' q' : 𝟙_ D ⟶ 𝟙_ D}
    (hp : p ≫ p = p) (hq : q ≫ q = q) (hp' : p' ≫ p' = p') (hq' : q' ≫ q' = q') {X : C} {Y : D}
    [Simple X] [Simple Y]
    (h : componentSubcategory (mapUnitEnd T (Prod.mkHom p p'))
      (mapUnitEnd T (Prod.mkHom q q')) (T.obj (X, Y))) :
    componentSubcategory p q X ∧ componentSubcategory p' q' Y := by
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.hasKernels k D
  have key : ∀ (a : X ⟶ X) (b : Y ⟶ Y), a ≫ a = a → b ≫ b = b →
      T.map (Prod.mkHom a b) = 𝟙 (T.obj (X, Y)) → a = 𝟙 X ∧ b = 𝟙 Y := by
    intro a b ha hb hab
    have hne := hT.id_ne_zero (id_nonzero X) (id_nonzero Y)
    obtain ⟨B, hB⟩ := hT.exists_bilinear X X Y Y
    refine ⟨(UnitComponent.eq_zero_or_eq_id_of_simple a ha).resolve_left fun h0 => hne ?_,
      (UnitComponent.eq_zero_or_eq_id_of_simple b hb).resolve_left fun h0 => hne ?_⟩ <;>
    rw [← hab, ← hB, h0] <;> simp
  rw [componentSubcategory_iff_unitor, leftUnitor_conj_map, rightUnitor_conj_map] at h
  obtain ⟨h1, h2⟩ := key ((λ_ X).inv ≫ p ▷ X ≫ (λ_ X).hom) ((λ_ Y).inv ≫ p' ▷ Y ≫ (λ_ Y).hom)
    (by simp only [Category.assoc, Iso.hom_inv_id_assoc]; rw [← comp_whiskerRight_assoc, hp])
    (by simp only [Category.assoc, Iso.hom_inv_id_assoc]; rw [← comp_whiskerRight_assoc, hp'])
    h.1
  obtain ⟨h3, h4⟩ := key ((ρ_ X).inv ≫ X ◁ q ≫ (ρ_ X).hom) ((ρ_ Y).inv ≫ Y ◁ q' ≫ (ρ_ Y).hom)
    (by simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, hq])
    (by simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, hq'])
    h.2
  exact ⟨(componentSubcategory_iff_unitor X).2 ⟨h1, h3⟩,
    (componentSubcategory_iff_unitor Y).2 ⟨h2, h4⟩⟩

include hT in
/-- **The diagonal component of an image of summands is the Deligne product of the diagonal
components.** -/
theorem isDeligneProduct_diagProd {U : C} (R : Retract U (𝟙_ C)) {V : D}
    (S : Retract V (𝟙_ D)) : IsDeligneProduct k (diagProd T R S) := by
  have := hT.isMultifusion
  have : IsMultifusion k (componentSubcategory ((prodRetract T R S).r ≫ (prodRetract T R S).i)
      ((prodRetract T R S).r ≫ (prodRetract T R S).i)).FullSubcategory :=
    isMultifusion_component k (prodRetract T R S)
  refine ⟨IsLocallyFinite.hasFiniteBiproducts k _, fun X X' Y Y' => ?_, fun Z => ?_⟩
  · obtain ⟨e, he⟩ := hT.exists_homEquiv X.obj X'.obj Y.obj Y'.obj
    let lC : (X ⟶ X') ≃ₗ[k] (X.obj ⟶ X'.obj) :=
      { toFun := fun f => f.hom
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := ObjectProperty.homMk
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let lD : (Y ⟶ Y') ≃ₗ[k] (Y.obj ⟶ Y'.obj) :=
      { toFun := fun f => f.hom
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := ObjectProperty.homMk
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let lE : ((diagProd T R S).obj (X, Y) ⟶ (diagProd T R S).obj (X', Y')) ≃ₗ[k]
        (T.obj (X.obj, Y.obj) ⟶ T.obj (X'.obj, Y'.obj)) :=
      { toFun := fun f => f.hom
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f => ObjectProperty.homMk f
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact ⟨(TensorProduct.congr lC lD ≪≫ₗ e) ≪≫ₗ lE.symm,
      fun f g => ObjectProperty.hom_ext _ (he f.hom g.hom)⟩
  · obtain ⟨DZ⟩ := hT.nonempty_decomposition_multifusion Z.obj
    have hmem : ∀ j, componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) (DZ.idx j).1.out ∧
        componentSubcategory (S.r ≫ S.i) (S.r ≫ S.i) (DZ.idx j).2.out := fun j => by
      have h := ObjectProperty.prop_of_retract _ (⟨DZ.ι j, DZ.π j, DZ.ι_π j⟩ :
        Retract (T.obj ((DZ.idx j).1.out, (DZ.idx j).2.out)) Z.obj) Z.property
      simp only [prodRetract_idem] at h
      exact hT.componentSubcategory_of_map (by simp) (by simp) (by simp) (by simp) h
    let b : Bicone fun j => (diagProd T R S).obj
        (⟨(DZ.idx j).1.out, (hmem j).1⟩, ⟨(DZ.idx j).2.out, (hmem j).2⟩) :=
      { pt := Z
        π := fun j => ObjectProperty.homMk (DZ.π j)
        ι := fun j => ObjectProperty.homMk (DZ.ι j)
        ι_π := fun j j' => by
          by_cases h : j = j'
          · subst h
            rw [dif_pos rfl]
            exact ObjectProperty.hom_ext _ (DZ.ι_π j)
          · rw [dif_neg h]
            exact ObjectProperty.hom_ext _ (DZ.ι_π_ne j j' h) }
    refine ⟨DZ.n, _, _, b, ⟨isBilimitOfTotal b (ObjectProperty.hom_ext _ ?_)⟩, ⟨Iso.refl _⟩⟩
    rw [SemisimpleAbelian.fullSubcategory_sum_hom]
    exact DZ.total

end IsDeligneProduct

omit [MonoidalCategory E] in
/-- A product completed by direct summands of two multifusion categories is completed by direct
sums alone, its simple objects being images of pairs of simple objects. -/
theorem IsKaroubiDeligneProduct.isDeligneProduct (hT : IsKaroubiDeligneProduct k T) :
    IsDeligneProduct k T := by
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.hasKernels k D
  refine ⟨hT.hasFiniteBiproducts, hT.exists_homEquiv, fun Z => ?_⟩
  obtain ⟨n, X, Y, into, back, hsum⟩ := hT.exists_retract Z
  let DX := fun i => (TensorCat.nonempty_decomposition_out k (X i)).some
  let DY := fun i => (TensorCat.nonempty_decomposition_out k (Y i)).some
  let S : SimpleClass C × SimpleClass D → E := fun p => T.obj (p.1.out, p.2.out)
  have hzero : ∀ {X X' : C} {Y Y' : D}, (∀ f : X ⟶ X', ∀ g : Y ⟶ Y', f = 0 ∨ g = 0) →
      ∀ φ : T.obj (X, Y) ⟶ T.obj (X', Y'), φ = 0 := by
    intro X X' Y Y' h φ
    obtain ⟨e, -⟩ := hT.exists_homEquiv X X' Y Y'
    obtain ⟨t, rfl⟩ := e.surjective φ
    induction t using TensorProduct.induction_on with
    | zero => exact map_zero e
    | tmul f g => rcases h f g with h0 | h0 <;> simp [h0]
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
  have o : HomOrthogonal S := fun p q hpq => ⟨fun φ ψ => by
    have h : ∀ φ : S p ⟶ S q, φ = 0 := hzero fun f g => by
      by_cases h1 : p.1 = q.1
      · exact Or.inr (SimpleClass.homOrthogonal_out.eq_zero
          (fun h2 => hpq (Prod.ext h1 h2)) g)
      · exact Or.inl (SimpleClass.homOrthogonal_out.eq_zero h1 f)
    rw [h φ, h ψ]⟩
  have hs : ∀ p (φ : S p ⟶ S p), ∃ c : k, φ = c • 𝟙 (S p) := fun p φ => by
    obtain ⟨e, he⟩ := hT.exists_homEquiv p.1.out p.1.out p.2.out p.2.out
    obtain ⟨t, rfl⟩ := e.surjective φ
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul f g =>
      obtain ⟨a, rfl⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k p.1.out inferInstance f
      obtain ⟨b, rfl⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k p.2.out inferInstance g
      refine ⟨a * b, ?_⟩
      rw [TensorProduct.smul_tmul_smul, map_smul, he]
      exact congrArg _ (T.map_id (p.1.out, p.2.out))
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb, add_smul]⟩
  have key : ∀ i, ∑ t : Fin (DX i).n × Fin (DY i).n,
      T.map (Prod.mkHom ((DX i).π t.1) ((DY i).π t.2)) ≫
        T.map (Prod.mkHom ((DX i).ι t.1) ((DY i).ι t.2)) = 𝟙 (T.obj (X i, Y i)) := by
    intro i
    obtain ⟨e, he⟩ := hT.exists_homEquiv (X i) (X i) (Y i) (Y i)
    have h1 : ∀ t : Fin (DX i).n × Fin (DY i).n,
        T.map (Prod.mkHom ((DX i).π t.1) ((DY i).π t.2)) ≫
          T.map (Prod.mkHom ((DX i).ι t.1) ((DY i).ι t.2)) =
        e (((DX i).π t.1 ≫ (DX i).ι t.1) ⊗ₜ ((DY i).π t.2 ≫ (DY i).ι t.2)) := fun t => by
      rw [he, ← T.map_comp]
      rfl
    rw [Finset.sum_congr rfl fun t _ => h1 t, ← map_sum, Fintype.sum_prod_type]
    simp_rw [← TensorProduct.tmul_sum, (DY i).total]
    rw [← TensorProduct.sum_tmul, (DX i).total, he]
    exact T.map_id (X i, Y i)
  obtain ⟨DZ⟩ := Decomposition.nonempty_of_sum_comp_eq_id o hs
    (T := Σ i : Fin n, Fin (DX i).n × Fin (DY i).n)
    (fun t => ((DX t.1).idx t.2.1, (DY t.1).idx t.2.2))
    (fun t => into t.1 ≫ T.map (Prod.mkHom ((DX t.1).π t.2.1) ((DY t.1).π t.2.2)))
    (fun t => T.map (Prod.mkHom ((DX t.1).ι t.2.1) ((DY t.1).ι t.2.2)) ≫ back t.1) (by
      rw [Fintype.sum_sigma, ← hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_rhs => rw [← Category.id_comp (back i), ← key i, Preadditive.sum_comp,
        Preadditive.comp_sum]
      simp only [Category.assoc])
  obtain ⟨b, hb, hbil⟩ := DZ.exists_bicone
  exact ⟨DZ.n, fun j => (DZ.idx j).1.out, fun j => (DZ.idx j).2.out, b, hbil, ⟨eqToIso hb⟩⟩

end TensorCat
