/-
The cells of `RigidTens` form a sub-3-category of `Tens`.
-/
import Canon.Lemmas.PrTensor.EquivalenceEnoughProjectives
import Canon.Lemmas.PrTensor.RigidBrTensClosure
import Canon.PrTensor.RigidTens

/-!
# Closure of the cells of `RigidTens`

Definition-Proposition 4.6 of Brochier, Jordan and Snyder: cp-rigid tensor categories are
closed under the Deligne–Kelly product, and bimodule categories with enough compact
projectives between them under composition and product.

* `PrTensorLemmas.rigidTens k`: the sub-3-category with these cells.
* `PrTensorLemmas.isRigidTens_rigidTens`: it is `RigidTens`.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory PrTensor

variable {k : Type u} [Field k]

/-- A 1-cell of `RigidTens`: a bimodule category with enough compact projectives between
cp-rigid tensor categories. -/
def IsRigidTensOneCell {C D : TensCat k} (M : BimodCatB C D) : Prop :=
  IsCpRigid k C.carrier ∧ IsCpRigid k D.carrier ∧ HasEnoughCompactProjectives k M.carrier

/-- The 1-cells of `RigidTens` are closed under composition. -/
theorem isRigidTensOneCell_composite {B C D : TensCat k} {M : BimodCatB B C}
    {N : BimodCatB C D} {Q : BimodCatB B D} (c : BimodCatB.Composite M N Q)
    (hM : IsRigidTensOneCell M) (hN : IsRigidTensOneCell N) : IsRigidTensOneCell Q :=
  have := hM.2.1
  ⟨hM.1, hN.2.1, hasEnoughCompactProjectives_balanced k N.isLocallyPresentable
    N.leftAction_bilinear M.rightAction_bilinear c.isRelativeDeligneKellyProduct hM.2.2 hN.2.2⟩

/-- The 1-cells of `RigidTens` are closed under the Deligne–Kelly product. -/
theorem isRigidTensOneCell_product {C₁ C₂ C D₁ D₂ D : TensCat k} {M : BimodCatB C₁ D₁}
    {N : BimodCatB C₂ D₂} {TC : TensCat.Product C₁ C₂ C} {TD : TensCat.Product D₁ D₂ D}
    {Q : BimodCatB C D} (P : BimodCatB.ExternalProduct M N TC TD Q)
    (hM : IsRigidTensOneCell M) (hN : IsRigidTensOneCell N) : IsRigidTensOneCell Q :=
  have := C.isPrTensor
  have := D.isPrTensor
  ⟨isCpRigid_of_deligneKelly TC.functor TC.isDeligneKellyProduct hM.1 hN.1,
    isCpRigid_of_deligneKelly TD.functor TD.isDeligneKellyProduct hM.2.1 hN.2.1,
    hasEnoughCompactProjectives_deligneKelly k P.isDeligneKellyProduct hM.2.2 hN.2.2⟩

/-- The 1-cells of `RigidTens` are closed under equivalence. -/
theorem isRigidTensOneCell_equivalence {C D : TensCat k} {M N : BimodCatB C D}
    (e : Bicategory.Equivalence M N) (hM : IsRigidTensOneCell M) : IsRigidTensOneCell N :=
  ⟨hM.1, hM.2.1, hasEnoughCompactProjectives_of_equivalence e hM.2.2⟩

variable (k) in
/-- The sub-3-category of `Tens` whose objects are the cp-rigid tensor categories, whose
1-morphisms are the bimodule categories with enough compact projectives between them and
whose 2- and 3-morphisms are all those of `Tens` between those. -/
def rigidTens : SubTens k where
  obj C := IsCpRigid k C.carrier
  one := IsRigidTensOneCell
  two {_ _ M N} _ := IsRigidTensOneCell M ∧ IsRigidTensOneCell N
  obj_source h := h.1
  obj_target h := h.2.1
  one_source h := h.1
  one_target h := h.2
  obj_vect := isCpRigid_moduleCat k
  obj_product {_ _ E} T hC hD :=
    have := E.isPrTensor
    isCpRigid_of_deligneKelly T.functor T.isDeligneKellyProduct hC hD
  one_regular hC := ⟨hC, hC, hC.hasEnoughCompactProjectives⟩
  one_composite := isRigidTensOneCell_composite
  one_product := isRigidTensOneCell_product
  two_id h := ⟨h, h⟩
  two_comp hf hg := ⟨hf.1, hg.2⟩
  two_induced := by
    intro B C D M M' N N' Q Q' c c' f g h _ hf hg
    exact ⟨isRigidTensOneCell_composite c hf.1 hg.1, isRigidTensOneCell_composite c' hf.2 hg.2⟩
  two_product := by
    intro C₁ C₂ C D₁ D₂ D M M' N N' TC TD Q Q' E E' f g h _ hf hg
    exact ⟨isRigidTensOneCell_product E hf.1 hg.1, isRigidTensOneCell_product E' hf.2 hg.2⟩
  two_equivalence e hM :=
    ⟨⟨hM, isRigidTensOneCell_equivalence e hM⟩, ⟨isRigidTensOneCell_equivalence e hM, hM⟩⟩

variable (k) in
/-- Brochier, Jordan and Snyder, Definition-Proposition 4.6: the cells of `RigidTens` form a
sub-3-category of `Tens`. -/
theorem isRigidTens_rigidTens : (rigidTens k).IsRigidTens :=
  ⟨fun _ => Iff.rfl, fun _ hC hD => ⟨fun h => h.2.2, fun h => ⟨hC, hD, h⟩⟩,
    fun _ hM hN => ⟨hM, hN⟩⟩

end PrTensorLemmas
