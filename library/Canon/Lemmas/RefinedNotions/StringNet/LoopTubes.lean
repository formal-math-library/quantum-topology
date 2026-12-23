import Canon.Lemmas.DrinfeldCenter.MultifusionRegular
import Canon.Lemmas.TensorCat.SphericalDimNeZero
import Canon.Lemmas.TensorCat.TubeCenterEquivalence

/-!
# Loops round the annulus that cross an object of the centre

Let `Y` be an object of the Drinfeld centre of a spherical fusion category. On the annulus with one
strand coloured by `Y`, a loop coloured by `A` crosses this strand by the half-braiding. The object
`Y` is the quotient of the annulus with this strand in which every loop is its dimension.

## Main definitions

* `TensorCat.Tube.crossLoop`: the strand with a loop.

## Main results

* `TensorCat.Tube.centerHomEquiv_toCenter_comp`: the morphisms that string nets on the annulus give,
  followed by a morphism of the centre.
* `TensorCat.DrinfeldCenter.comm_of_loops`: a morphism for which the loops are their dimensions is a
  morphism of the centre.
* `TensorCat.Tube.toCenter_crossLoop_comp`: on `Y` the loops are their dimensions.
* `TensorCat.Tube.mem_span_of_comp_eq_zero`: nothing else dies on `Y`.
-/

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction

namespace TensorCat

attribute [local instance] PivotalCategoryB.leftDualPairing TensorCat.centerPreadditive
  TensorCat.centerLinear

open Ocneanu SquaredNorm

/-- In a category whose morphisms are regular, the morphisms that die on a quotient by endomorphisms
are combinations of these. -/
theorem exists_eq_sum_comp_of_regular {D : Type*} [Category* D] [Preadditive D]
    [HasFiniteBiproducts D]
    (hreg : ∀ {A B : D} (φ : A ⟶ B), ∃ ψ : B ⟶ A, φ ≫ ψ ≫ φ = φ) {I : Type} [Fintype I]
    {V B Y : D} (t : I → (B ⟶ B)) (r : B ⟶ Y)
    (hr : ∀ q : B ⟶ B, (∀ a, t a ≫ q = 0) → ∃ g : Y ⟶ B, q = r ≫ g) (f : V ⟶ B)
    (hf : f ≫ r = 0) : ∃ g : I → (V ⟶ B), f = ∑ a, g a ≫ t a := by
  obtain ⟨ψ, hψ⟩ := hreg (biproduct.desc t)
  obtain ⟨g, hg⟩ := hr (𝟙 B - ψ ≫ biproduct.desc t) fun a => by
    rw [← biproduct.ι_desc t a, Category.assoc, Preadditive.comp_sub, hψ, Category.comp_id,
      sub_self, comp_zero]
  have h1 : f = (f ≫ ψ) ≫ biproduct.desc t := by
    have h2 := congrArg (f ≫ ·) hg
    simp only [← Category.assoc, hf, zero_comp, Preadditive.comp_sub, Category.comp_id,
      sub_eq_zero] at h2
    exact h2
  refine ⟨fun a => (f ≫ ψ) ≫ biproduct.π _ a, h1.trans ?_⟩
  rw [biproduct.desc_eq, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun a _ => (Category.assoc ..).symm

section Closing

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [HasFiniteBiproducts C] {ι : Type*} [Fintype ι] {X : ι → C}
  (h : IsSplitSemisimple k X)

/-- A string net on the annulus, followed by a morphism of the centre: its strand is closed round
the morphism, which it crosses by the half-braiding. -/
theorem Tube.centerHomEquiv_toCenter_comp {V W Z : C} (f : Z ⊗ V ⟶ W ⊗ Z) {Y : DrinfeldCenter C}
    (φ : DrinfeldCenter.induction h W ⟶ Y) :
    centerHomEquiv k h V Y (toCenter k h V W (mk k Z f) ≫ φ) =
      Pivotal.leftPartialTrace Z Zᘁ
        (f ≫ centerHomEquiv k h W Y φ ▷ Z ≫ (DrinfeldCenter.halfBraiding Y Z).hom) := by
  have h1 := (centerHomEquiv_toCenter k h V W (mk k Z f)).trans (toUnit_mk k h V W Z f)
  obtain ⟨Φ, rfl⟩ := (centerHomEquiv k h W Y).symm.surjective φ
  rw [LinearEquiv.apply_symm_apply]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ adjHom (X := X) (fun i => ((X i)ᘁ : C)) W
    (Sigma.snd (show Center C from Y)) Φ) h1).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (tubeBend Z Zᘁ f ≫ ·) (iota_adjHom (fun i => ((X i)ᘁ : C)) h
    (Sigma.snd (show Center C from Y)) Φ Z Zᘁ)).trans ?_
  simp only [tubeBend, adjComp, Pivotal.leftPartialTrace, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rfl

end Closing

section Dimension

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

theorem rightTrace_id_eq_scalarDim (A : C) :
    Pivotal.rightTrace A Aᘁ (𝟙 A) = PivotalCategoryB.scalarDim k A • 𝟙 (𝟙_ C) := by
  rw [← PivotalCategoryB.rightTrace_eq, ← IsSpherical.leftTrace_eq_rightTrace]
  exact (endScalar_smul_id_eq (IsFusion.unit_end (k := k) (C := C)) _).symm

variable [IsAlgClosed k] [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **A morphism for which the loops are their dimensions** is a morphism of the centre. -/
theorem DrinfeldCenter.comm_of_loops {Y T : DrinfeldCenter C}
    (q : (forget C).obj Y ⟶ (forget C).obj T)
    (hq : ∀ a : SimpleClass C, Pivotal.leftPartialTrace a.out (a.outᘁ : C) (leftConj Y T q a.out) =
      PivotalCategoryB.scalarDim k a.out • q) (U : C) :
    q ▷ U ≫ (halfBraiding T U).hom = (halfBraiding Y U).hom ≫ U ◁ q := by
  classical
  let _ := IsLocallyFinite.toAbelian k C
  have hsimple : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hsplit : ∀ X : C, Simple X → IsSplit k X := fun X _ =>
    isSplit_of_bijective_algebraMap (IsLocallyFinite.bijective_algebraMap_end k X)
  have hD : ∀ V : C, Nonempty (Decomp (fun a : SimpleClass C => a.out) V) := fun V =>
    (nonempty_decomposition_out k V).elim fun D => Decomp.nonempty_of_decomposition D
  let d : AveragingData k C :=
    { I := SimpleClass C
      S := fun a => a.out
      S' := fun a => (a.outᘁ : C)
      pairing := fun a => inferInstance
      pairing' := fun a => PivotalCategoryB.leftDualPairing a.out
      frame := ⟨fun a => hsplit a.out inferInstance, fun a b hab f =>
        SimpleClass.homOrthogonal_out.eq_zero hab f⟩
      frame' := ⟨fun a => hsplit _ (IsMultitensor.simple_of_exactPairing k a.out (a.outᘁ : C)),
        fun a b hab f => (Pivotal.homOrthogonal_dual (X := fun a : SimpleClass C => a.out)
          (X' := fun a => (a.outᘁ : C)) SimpleClass.homOrthogonal_out).eq_zero hab f⟩
      decomp := hD
      decomp' := fun V => (hD V).elim fun D => ⟨decompCongr D
        (SimpleClass.dual_involutive k).toPerm fun a =>
          (SimpleClass.nonempty_dual_out_iso k a (a.outᘁ : C)).some.symm⟩
      w := fun a => PivotalCategoryB.scalarDim k a.out
      link := fun i j X f _ s t hst => by
        rw [rightTrace_id_eq_scalarDim k, rightTrace_id_eq_scalarDim k, smul_smul, smul_smul] at hst
        rw [mul_comm, mul_comm _ t]
        exact smul_left_injective k (id_nonzero _) hst }
  have key := centerAverage_comm d Y T q U
  have hc : centerAverage d Y T q =
      PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) • q := by
    rw [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sq, mul_smul, ← hq a]
  rw [hc, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul] at key
  exact smul_right_injective _ (PivotalCategoryB.categoryDim_out_ne_zero k (C := C)) key

end Dimension

section Loop

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The annulus with one strand coloured by the object `Y` of the centre and a loop coloured by `A`,
which crosses the strand by the half-braiding. -/
def Tube.crossLoop (Y : DrinfeldCenter C) (A : C) :
    Tube.Hom k ((DrinfeldCenter.forget C).obj Y ⊗ 𝟙_ C)
      ((DrinfeldCenter.forget C).obj Y ⊗ 𝟙_ C) :=
  Tube.mk k A (A ◁ (ρ_ ((DrinfeldCenter.forget C).obj Y)).hom ≫
    (DrinfeldCenter.halfBraiding Y A).inv ≫ (ρ_ ((DrinfeldCenter.forget C).obj Y)).inv ▷ A)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Loops with isomorphic colours are equal. -/
theorem Tube.crossLoop_congr (Y : DrinfeldCenter C) {A B : C} (e : A ≅ B) :
    crossLoop k Y A = crossLoop k Y B := by
  have h : (ρ_ ((DrinfeldCenter.forget C).obj Y)).inv ▷ A ≫
      ((DrinfeldCenter.forget C).obj Y ⊗ 𝟙_ C) ◁ e.hom =
        (DrinfeldCenter.forget C).obj Y ◁ e.hom ≫ (ρ_ ((DrinfeldCenter.forget C).obj Y)).inv ▷ B :=
    (whisker_exchange _ _).symm
  refine (mk_conj k e _).symm.trans (congrArg _ ?_)
  rw [Category.assoc, Category.assoc, h, ← whisker_exchange_assoc, ← Category.assoc (Iso.inv _),
    CenterAveraging.halfBraiding_inv_naturality, Category.assoc, ← comp_whiskerRight_assoc,
    e.inv_hom_id, id_whiskerRight, Category.id_comp]

variable [RigidCategory C] [PivotalCategoryB C] [HasFiniteBiproducts C] {ι : Type*} [Fintype ι]
  {X : ι → C} (h : IsSplitSemisimple k X)

/-- A loop that crosses the strand, followed by a morphism of the centre. -/
theorem Tube.centerHomEquiv_crossLoop_comp (Y : DrinfeldCenter C) (A : C) {T : DrinfeldCenter C}
    (φ : DrinfeldCenter.induction h ((DrinfeldCenter.forget C).obj Y ⊗ 𝟙_ C) ⟶ T) :
    centerHomEquiv k h _ T (toCenter k h _ _ (crossLoop k Y A) ≫ φ) =
      (ρ_ ((DrinfeldCenter.forget C).obj Y)).hom ≫ Pivotal.leftPartialTrace A Aᘁ
        (DrinfeldCenter.leftConj Y T
          ((ρ_ ((DrinfeldCenter.forget C).obj Y)).inv ≫ centerHomEquiv k h _ T φ) A) := by
  rw [crossLoop, centerHomEquiv_toCenter_comp, ← Pivotal.leftPartialTrace_comp_left]
  simp only [DrinfeldCenter.leftConj, comp_whiskerRight, Category.assoc]

variable {k} in
/-- The object `Y` as a quotient of the strand. -/
def Tube.strandCounit (Y : DrinfeldCenter C) :
    DrinfeldCenter.induction h ((DrinfeldCenter.forget C).obj Y ⊗ 𝟙_ C) ⟶ Y :=
  (centerHomEquiv k h _ Y).symm (ρ_ ((DrinfeldCenter.forget C).obj Y)).hom

end Loop

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  [HasFiniteBiproducts C] {ι : Type*} [Fintype ι] {X : ι → C} (h : IsSplitSemisimple k X)

omit [IsAlgClosed k] [CharZero k] [IsSpherical C] in
/-- **On `Y` the loops are their dimensions.** -/
theorem Tube.toCenter_crossLoop_comp (Y : DrinfeldCenter C) (A : C) :
    toCenter k h _ _ (crossLoop k Y A) ≫ strandCounit h Y =
      PivotalCategoryB.scalarDim k A • strandCounit h Y := by
  apply (centerHomEquiv k h _ Y).injective
  rw [centerHomEquiv_crossLoop_comp, map_smul, strandCounit, LinearEquiv.apply_symm_apply,
    Iso.inv_hom_id]
  have h1 := DrinfeldCenter.leftConj_map Y Y (𝟙 Y) A
  rw [CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id] at h1
  have h2 : Pivotal.leftTrace A Aᘁ (𝟙 A) = PivotalCategoryB.scalarDim k A • 𝟙 (𝟙_ C) := by
    rw [← PivotalCategoryB.leftTrace_eq]
    exact (endScalar_smul_id_eq (IsFusion.unit_end (k := k) (C := C)) _).symm
  rw [h1, Pivotal.leftPartialTrace_id, h2, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.inv_hom_id, Linear.comp_smul,
    Category.comp_id]

/-- A morphism of the centre for which the loops are their dimensions passes to `Y`. -/
theorem Tube.exists_eq_strandCounit_comp (Y : DrinfeldCenter C) {T : DrinfeldCenter C}
    (q : DrinfeldCenter.induction h ((DrinfeldCenter.forget C).obj Y ⊗ 𝟙_ C) ⟶ T)
    (hq : ∀ a : SimpleClass C, toCenter k h _ _ (crossLoop k Y a.out) ≫ q =
      PivotalCategoryB.scalarDim k a.out • q) : ∃ g : Y ⟶ T, q = strandCounit h Y ≫ g := by
  refine ⟨DrinfeldCenter.homMk ((ρ_ _).inv ≫ centerHomEquiv k h _ T q)
    (DrinfeldCenter.comm_of_loops k _ fun a => ?_), ?_⟩
  · have h1 := congrArg (centerHomEquiv k h _ T) (hq a)
    rw [centerHomEquiv_crossLoop_comp, map_smul] at h1
    rw [← cancel_epi (ρ_ ((DrinfeldCenter.forget C).obj Y)).hom, h1, Linear.comp_smul,
      Iso.hom_inv_id_assoc]
  · apply (centerHomEquiv k h _ T).injective
    have h1 : centerUnit k h _ ≫ (DrinfeldCenter.forget C).map (strandCounit h Y) = (ρ_ _).hom :=
      (centerHomEquiv k h _ Y).apply_symm_apply _
    refine Eq.trans ?_ (congrArg (centerUnit k h _ ≫ ·)
      ((DrinfeldCenter.forget C).map_comp (strandCounit h Y) _)).symm
    rw [← Category.assoc, h1, DrinfeldCenter.forget_map_homMk, Iso.hom_inv_id_assoc]

omit [PivotalCategoryB C] [IsSpherical C] in
/-- The quotient `Y` of the strand is a direct summand. -/
theorem Tube.exists_comp_strandCounit (Y : DrinfeldCenter C) :
    ∃ s, s ≫ strandCounit h Y = 𝟙 Y := by
  have h1 : centerUnit k h _ ≫ (DrinfeldCenter.forget C).map (strandCounit h Y) = (ρ_ _).hom :=
    (centerHomEquiv k h _ Y).apply_symm_apply _
  obtain ⟨s, hs⟩ := DrinfeldCenter.exists_comp_comp_eq_of_isFusion_of_charZero k (strandCounit h Y)
  refine ⟨s, DrinfeldCenter.hom_ext ?_⟩
  have h2 := congrArg (fun f => centerUnit k h _ ≫ (DrinfeldCenter.forget C).map f) hs
  simp only [Functor.map_comp] at h2
  rw [← Category.assoc, h1] at h2
  rw [Functor.map_comp, CategoryTheory.Functor.map_id]
  exact (cancel_epi (ρ_ _).hom).1 (h2.trans (Category.comp_id _).symm)

/-- **Nothing but the loops dies on `Y`.** -/
theorem Tube.mem_span_of_comp_eq_zero (Y : DrinfeldCenter C) {V : C}
    (f : Tube.Hom k V ((DrinfeldCenter.forget C).obj Y ⊗ 𝟙_ C))
    (hf : toCenter k h _ _ f ≫ strandCounit h Y = 0) :
    f ∈ Submodule.span k {x | ∃ (A : C) (g : Tube.Hom k V ((DrinfeldCenter.forget C).obj Y ⊗ 𝟙_ C)),
      x = Tube.comp k _ _ _ g (crossLoop k Y A) - PivotalCategoryB.scalarDim k A • g} := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (SimpleClass C)
  have := CenterBiproduct.hasFiniteBiproducts (C := C)
  obtain ⟨g, hg⟩ := exists_eq_sum_comp_of_regular (D := DrinfeldCenter C)
    (fun φ => DrinfeldCenter.exists_comp_comp_eq_of_isFusion_of_charZero k φ)
    (fun j : Fin n => toCenter k h _ _ (crossLoop k Y (e.symm j).out) -
      PivotalCategoryB.scalarDim k (e.symm j).out • 𝟙 _) (strandCounit h Y) (fun q hq =>
        exists_eq_strandCounit_comp k h Y q fun a => by
          have h1 := hq (e a)
          rwa [e.symm_apply_apply, Preadditive.sub_comp, Linear.smul_comp, Category.id_comp,
            sub_eq_zero] at h1) _ hf
  choose g' hg' using fun j => (toCenter_bijective k h _ _).2 (g j)
  have h1 : f = ∑ j, (Tube.comp k _ _ _ (g' j) (crossLoop k Y (e.symm j).out) -
      PivotalCategoryB.scalarDim k (e.symm j).out • g' j) := by
    apply (toCenter_bijective k h _ _).1
    rw [hg, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sub, toCenter_comp, map_smul, hg', Preadditive.comp_sub, Linear.comp_smul,
      Category.comp_id]
  rw [h1]
  exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨_, g' j, rfl⟩

end Fusion

end TensorCat
