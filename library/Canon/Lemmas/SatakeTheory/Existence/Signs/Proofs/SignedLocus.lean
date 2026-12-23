import Canon.Lemmas.LanglandsTheory.SignDescent.Proofs.SectionBijective
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.SeveralSigns

/-!
# Negated crystals supported on a locus with double covers

Let a cut-out locus consist of points on which several involutions have double covers.  Maps from a
crystal supported there to any crystal are then maps of their pullbacks to the elements of all the
covers, when the involutions negate both.

## Main results

* `SatakeTheory.IsSignCover.bijective_map_cutOut`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat SSet Simplicial
open LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {C Q W : ClassicalPrestack k} {I : Type} [Finite I]
  {β : I → Q.baseCenter} {F : I → Q.obj ⥤ Type u} {κ : C.toBasedCategory ⥤ᵇ Q.toBasedCategory}
  {s : ∀ i c, (F i).obj (κ.obj c)} (hF : IsSignCover β F κ s) {S O : Set W.obj}
  (h : Kashiwara.CutOut W S O) (J : Q.toBasedCategory ⥤ᵇ W.toBasedCategory)
  (hS : ∀ z, J.obj z ∈ S) (hff : ∀ z z' : Q.obj, Function.Bijective (J.map : (z ⟶ z') → _))
  (hcov : ∀ b ∈ S, ∃ z, Nonempty (J.obj z ⟶ b)) {δ : I → W.baseCenter}
  (hδ : ∀ i z, J.map ((β i).1.app z) = (δ i).1.app (J.obj z))

include hF h hS hff hcov hδ

/-- **Maps from a supported crystal**, when the involutions negate it and the target. -/
theorem IsSignCover.bijective_map_cutOut {M N : HoCrystals W}
    (hM₀ : M.as.as ∈ Kashiwara.zeroCrystals W O) (hM : ∀ i, negatedCrystals (W.hoCentre (δ i)) M)
    (hN : ∀ i, negatedCrystals (W.hoCentre (δ i)) N) :
    Function.Bijective ((hoPullback (κ.comp J)).map : (M ⟶ N) → _) := by
  have := (Prestack.isStableCategory_qcoh Q.deRham).quasicategory
  have := (Prestack.isStableCategory_qcoh W.deRham).quasicategory
  refine bijective_map_of_eq (hoPullback_comp κ J).symm ?_
  exact (hF.bijective_map (fun i => negatedCrystals_hoPullback J (hδ i) (hM i))
    fun i => negatedCrystals_hoPullback J (hδ i) (hN i)).comp
      (h.bijective_map_sheafPullback J (fun z _ => hS z) (fun z z' _ => hff z z')
        (fun b hb _ => hcov b hb) hM₀ N)

end SatakeTheory

end
