/-
Strands around a morphism into an object of the Drinfeld centre, and their average.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeLoops
import Canon.Lemmas.Center.Averaging
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.SimpleClassDual
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.Lemmas.TensorCat.GlobalDimSpherical
import Canon.Lemmas.DrinfeldCenter.Regular

/-!
# The average of the strands around a morphism

A strand coloured by the unit object around a morphism does nothing, and so does, up to its
dimension, any strand around a morphism of the Drinfeld centre.  The average over the simple
objects, weighted by their dimensions, is the projection onto the morphisms of the centre.

## Main results

* `encircle_of_iso_unit`, `encircle_of_hom`: these two cases.
* `encircleAverage_comm`: the average is a morphism of the centre.
* `encircleAverage_of_hom`: the average of a morphism of the centre is the morphism.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory CategoryTheory.Semisimple MonoidalCategory TensorCat StringNet

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C]

omit [IsSpherical C] [Preadditive C] [MonoidalPreadditive C] [RigidCategory C]
  [PivotalCategoryB C] in
/-- A morphism of the centre passes a strand by the inverse half-braiding. -/
theorem whiskerLeft_halfBraiding_inv_of_hom {b : Center C} (g : 𝟙_ (Center C) ⟶ b) (P : C) :
    (ρ_ P).inv ≫ P ◁ g.f ≫ (b.2.β P).inv = (λ_ P).inv ≫ g.f ▷ P := by
  have aux : ∀ {Q : C} (x : 𝟙_ C ⟶ Q) (β : Q ⊗ P ≅ P ⊗ Q),
      x ▷ P ≫ β.hom = ((λ_ P).hom ≫ (ρ_ P).inv) ≫ P ◁ x →
      (ρ_ P).inv ≫ P ◁ x ≫ β.inv = (λ_ P).inv ≫ x ▷ P := fun x β h => by
    rw [← cancel_epi (λ_ P).hom, ← cancel_mono β.hom]
    simp [h]
  exact aux g.f (b.2.β P) (g.comm P)

omit [IsSpherical C] [Preadditive C] [MonoidalPreadditive C] [RigidCategory C]
  [PivotalCategoryB C] in
/-- Every morphism passes a strand isomorphic to the unit object by the inverse half-braiding. -/
theorem whiskerLeft_halfBraiding_inv_of_iso {b : Center C} (f : 𝟙_ C ⟶ b.1) {P : C}
    (u : P ≅ 𝟙_ C) :
    (ρ_ P).inv ≫ P ◁ f ≫ (b.2.β P).inv = (λ_ P).inv ≫ f ▷ P := by
  have h1 : (b.2.β (𝟙_ C)).inv = (λ_ b.1).hom ≫ (ρ_ b.1).inv := by
    apply Iso.inv_ext
    rw [b.2.β_tensorUnit_hom_eq]
    simp
  rw [← cancel_mono (b.1 ◁ u.hom), Category.assoc, Category.assoc, Category.assoc,
    ← whiskerRight_halfBraiding_inv, whisker_exchange_assoc, h1, ← whisker_exchange]
  calc _ = u.hom ≫ (f ≫ (ρ_ b.1).inv) := by monoidal
    _ = _ := by monoidal

variable (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))

include hunit in
omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] in
/-- The coevaluation of the dual followed by the evaluation is the dimension. -/
theorem pivotalCoevaluation_comp_evaluation (A : C) :
    pivotalCoevaluation A ≫ ε_ A (Aᘁ : C) = PivotalCategoryB.scalarDim k A • 𝟙 (𝟙_ C) := by
  refine Eq.trans ?_ (endScalar_smul_id_eq hunit (PivotalCategoryB.dim A)).symm
  dsimp only [pivotalCoevaluation, PivotalCategoryB.dim, PivotalCategoryB.leftTrace]
  simp

omit [IsSpherical C] in
include hunit in
/-- A strand around a morphism that it passes closes to its dimension. -/
theorem encircle_of_comm (b : Center C) (A : C) (f : 𝟙_ C ⟶ b.1)
    (hf : (ρ_ (Aᘁ : C)).inv ≫ (Aᘁ : C) ◁ f ≫ (b.2.β (Aᘁ : C)).inv =
      (λ_ (Aᘁ : C)).inv ≫ f ▷ (Aᘁ : C)) :
    encircle b A f = PivotalCategoryB.scalarDim k A • f := by
  unfold encircle close
  rw [hf]
  calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ pivotalCoevaluation A ≫ f ▷ ((Aᘁ : C) ⊗ A)) ⊗≫
        b.1 ◁ ε_ A (Aᘁ : C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ f ⊗≫ b.1 ◁ (pivotalCoevaluation A ≫ ε_ A (Aᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [pivotalCoevaluation_comp_evaluation hunit]
      simp only [monoidalComp, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
        MonoidalCategory.whiskerLeft_id]
      congr 1
      monoidal

omit [IsSpherical C] in
include hunit in
/-- A strand around a morphism of the centre closes to its dimension. -/
theorem encircle_of_hom {b : Center C} (g : 𝟙_ (Center C) ⟶ b) (A : C) :
    encircle b A g.f = PivotalCategoryB.scalarDim k A • g.f :=
  encircle_of_comm hunit b A g.f (whiskerLeft_halfBraiding_inv_of_hom g _)

omit [IsSpherical C] in
include hunit in
/-- A strand coloured by the unit object does nothing. -/
theorem encircle_of_iso_unit (b : Center C) {A : C} (u : A ≅ 𝟙_ C) (f : 𝟙_ C ⟶ b.1) :
    encircle b A f = f := by
  rw [encircle_of_comm hunit b A f (whiskerLeft_halfBraiding_inv_of_iso f
      (rightDualIso (Y₂ := 𝟙_ C) (HasRightDual.exact (X := A))
        (exactPairingCongrLeft u))),
    PivotalCategoryB.scalarDim_eq_of_iso k u, PivotalCategoryB.scalarDim_unit k hunit, one_smul]

section Average

variable (k) [IsFusion k C]

/-- The average of the strands coloured by the simple objects around a morphism. -/
def encircleAverage (b : Center C) (f : 𝟙_ C ⟶ b.1) : 𝟙_ C ⟶ b.1 :=
  (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ •
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out • encircle b i.out f

variable [IsAlgClosed k]

omit [IsSpherical C] [IsAlgClosed k] in
/-- The average of a morphism of the centre is the morphism. -/
theorem encircleAverage_of_hom
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    {b : Center C} (g : 𝟙_ (Center C) ⟶ b) :
    encircleAverage k b g.f = g.f := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have h0 : (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2) ≠ 0 := hdim
  unfold encircleAverage
  rw [finsum_eq_sum_of_fintype] at h0 ⊢
  rw [finsum_eq_sum_of_fintype]
  refine (congrArg (_ • ·) ((Finset.sum_congr rfl fun i _ =>
    (congrArg (_ • ·) (encircle_of_hom IsFusion.unit_end g i.out)).trans
      ((smul_smul _ _ _).trans (congrArg (· • g.f) (sq _).symm))).trans
        (Finset.sum_smul (f := fun i : SimpleClass C =>
          PivotalCategoryB.scalarDim k i.out ^ 2) (x := g.f)).symm)).trans ?_
  exact (smul_smul _ _ _).trans ((congrArg (· • g.f) (inv_mul_cancel₀ h0)).trans (one_smul k g.f))

/-- **The average is a morphism of the centre.** -/
theorem encircleAverage_comm (b : Center C) (f : 𝟙_ C ⟶ b.1) (U : C) :
    encircleAverage k b f ▷ U ≫ (b.2.β U).hom =
      ((𝟙_ (Center C)).2.β U).hom ≫ U ◁ encircleAverage k b f := by
  classical
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsFusion.unit_end
  let s : SimpleClass C → C := fun a => ((a.out)ᘁ : C)
  let s' : SimpleClass C → C := fun a => a.out
  let _ : ∀ i, ExactPairing (s i) (s' i) := fun i => PivotalCategoryB.leftDualPairing i.out
  let _ : ∀ i, ExactPairing (s' i) (s i) := fun i => HasRightDual.exact (X := i.out)
  have e : ∀ a : SimpleClass C, Nonempty ((SimpleClass.dual k a).out ≅ s a) := fun a =>
    SimpleClass.nonempty_dual_out_iso k a _
  have hd : ∀ i, Pivotal.leftTrace (s i) (s' i) (𝟙 _) =
      PivotalCategoryB.scalarDim k i.out • 𝟙 _ := by
    intro i
    refine Eq.trans ?_ (coevaluation_comp_pivotalEvaluation_eq_smul k hunit i.out)
    dsimp only [Pivotal.leftTrace]
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
    exact congrArg (η_ i.out (i.outᘁ : C) ≫ ·)
      (PivotalCategoryB.leftDualPairing_evaluation i.out)
  have hsplit := TensorCat.isSplitSemisimple_out k (C := C) inferInstance
  have o : HomOrthogonal s := fun a a' haa' => by
    have := hsplit.orth
      (fun h => haa' ((SimpleClass.dual_involutive k).injective h) :
        SimpleClass.dual k a ≠ SimpleClass.dual k a')
    exact ⟨fun x y => (cancel_epi (e a).some.hom).1 ((cancel_mono (e a').some.inv).1
      (Subsingleton.elim _ _))⟩
  have hend : ∀ i (g : s i ⟶ s i), ∃ c : k, g = c • 𝟙 _ := fun i g => by
    obtain ⟨c, hc⟩ := hsplit.scalar _ ((e i).some.hom ≫ g ≫ (e i).some.inv)
    refine ⟨c, ?_⟩
    rw [← cancel_epi (e i).some.hom, ← cancel_mono (e i).some.inv, Category.assoc, hc]
    simp
  have h0 : ∀ i, 𝟙 (s i) ≠ 0 := fun i h => SimpleClass.id_out_ne_zero (SimpleClass.dual k i) (by
    rw [← (e i).some.hom_inv_id, ← Category.id_comp (e i).some.inv, h, Limits.zero_comp,
      Limits.comp_zero])
  have hu : ∃ u, Nonempty (s u ≅ 𝟙_ C) :=
    ⟨SimpleClass.unit k C, ⟨(e _).some.symm ≪≫ eqToIso (by rw [SimpleClass.dual_unit k]) ≪≫
      (SimpleClass.nonempty_unit_out_iso k).some⟩⟩
  have hdec : ∀ Z : C, Nonempty (Decomposition s Z) := fun Z =>
    ⟨(hsplit.decomp Z).some.mapIso (SimpleClass.dual k) fun i =>
      eqToIso (by rw [SimpleClass.dual_dual k i]) ≪≫ (e (SimpleClass.dual k i)).some⟩
  have key := CenterAveraging.average_comm s s' (fun i => PivotalCategoryB.scalarDim k i.out)
    hd o hend h0 hu hdec (𝟙_ (DrinfeldCenter C)) b f U
  have hsum : encircleAverage k b f = (∑ᶠ i : SimpleClass C,
      PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ • CenterAveraging.average s s'
        (fun i => PivotalCategoryB.scalarDim k i.out) (𝟙_ (DrinfeldCenter C)) b f := by
    unfold encircleAverage
    rw [finsum_eq_sum_of_fintype (α := SimpleClass C)
      (f := fun i => PivotalCategoryB.scalarDim k i.out • encircle b i.out f)]
    refine congrArg (_ • ·) (Finset.sum_congr rfl fun i _ => congrArg (_ • ·) ?_)
    dsimp only [encircle, close, Pivotal.rightPartialTrace, CenterAveraging.conj]
    have h1 : ((𝟙_ (Center C)).2.β (i.outᘁ : C)).hom =
      (λ_ (i.outᘁ : C)).hom ≫ (ρ_ (i.outᘁ : C)).inv := rfl
    change _ = (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ pivotalCoevaluation i.out ≫ (α_ _ _ _).inv ≫
      (((𝟙_ (Center C)).2.β (i.outᘁ : C)).hom ≫ (i.outᘁ : C) ◁ f ≫
        (b.2.β (i.outᘁ : C)).inv) ▷ i.out ≫
      (α_ _ _ _).hom ≫ b.1 ◁ ε_ i.out (i.outᘁ : C) ≫ (ρ_ b.1).hom
    rw [h1]
    monoidal
  have hsmul : ∀ {Q : C} (x : 𝟙_ C ⟶ Q) (c : k) (β : Q ⊗ U ⟶ U ⊗ Q)
      (β' : 𝟙_ C ⊗ U ⟶ U ⊗ 𝟙_ C), x ▷ U ≫ β = β' ≫ U ◁ x →
      (c • x) ▷ U ≫ β = β' ≫ U ◁ (c • x) := fun x c β β' h => by
    rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, MonoidalLinear.whiskerLeft_smul,
      Linear.comp_smul, h]
  rw [hsum]
  exact hsmul _ _ _ _ key

end Average

end ShortProofs.TuraevViroExtended
