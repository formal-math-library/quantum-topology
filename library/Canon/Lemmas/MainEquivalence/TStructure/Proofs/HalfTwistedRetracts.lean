import Canon.Lemmas.InfinityCat.Stable.IdempotentCompleteStable
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.HalfTwisted
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.WindowValues
import Canon.Lemmas.SatakeTheory.Existence.Values.NegatedPart

/-!
# Maps from half-twisted crystals to other crystals

Half-twisted crystals are the crystals on a gerbe of square roots on which the involution of the
gerbe is minus one.  Maps from them to any crystal on the gerbe factor through the half-twisted part
of this crystal, which is a retract.

## Main results

* `SatakeTheory.OneLabel.ZeroOver.of_retract`: retracts of crystals that vanish over some points.
* `SatakeTheory.MainEquivalence.exists_retract_ofHalfTwisted`: half-twisted retracts.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsStatement
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

/-- Retracts of crystals that vanish over a set of points vanish there. -/
theorem OneLabel.ZeroOver.of_retract {O : Set X.obj}
    {M N : StableHomotopy (isStableCategory_qcoh X.deRham)} (h : ZeroOver O N) (r : Retract M N) :
    ZeroOver O M := fun y hy n =>
  Prestack.forall_valueTuple_of_retract (F := M.as.as) (F' := N.as.as) ⟨r.i, r.r, r.retract⟩ y
    (fun M => M.HomologyVanishes n) (fun g g' hg hN => hN.of_maps g g' hg) (h y hy n)

namespace MainEquivalence

/-- A half-twisted crystal with a nonzero map to a crystal has one to a half-twisted retract. -/
theorem exists_retract_ofHalfTwisted {L : StackLine X}
    {Q : StableHomotopy (isStableCategory_halfTwisted L)}
    {Z : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)}
    {f : (ofHalfTwisted L).obj Q ⟶ Z} (hf : f ≠ 0) :
    ∃ G, Nonempty (Retract ((ofHalfTwisted L).obj G) Z) ∧ ∃ g : Q ⟶ G, g ≠ 0 := by
  have hst := isStableCategory_qcoh (squareRootGerbe L).deRham
  let : Preadditive (SSet.hoFunctor.obj (Prestack.QCoh (squareRootGerbe L).deRham :
    SSet.{u + 1})) := inferInstanceAs (Preadditive (StableHomotopy hst))
  have : IsIdempotentComplete (StableHomotopy hst) :=
    InfinityCat.isIdempotentComplete_of_stable.{u, u + 1} hst (Prestack.isCocomplete_qcoh _)
  obtain ⟨G, i, r, hir, hG, h⟩ := exists_negatedPart (C := StableHomotopy hst)
    (t := fun F => show F ⟶ F from involutionClass L F.as.as)
    (fun f => involutionClass_naturality L f)
    (fun F => involutionClass_comp_self L F.as.as) (Prestack.isIso_id_add_id _) Z
  let G' : StableHomotopy (isStableCategory_halfTwisted L) :=
    SSet.hoObj ⟨G.as.as, (mem_halfTwisted_iff_eq_neg L G).2 hG⟩
  have hf' : f ≫ involutionClass L Z.as.as = -f := (involutionClass_naturality L f).trans
    ((congrArg (· ≫ f) ((mem_halfTwisted_iff_eq_neg L ((ofHalfTwisted L).obj Q)).1 Q.as.as.2)).trans
      ((Preadditive.neg_comp _ f).trans (congrArg _ (Category.id_comp f))))
  obtain ⟨g, hg⟩ := (ofHalfTwisted L).map_surjective (Y := G') (f ≫ r)
  refine ⟨G', ⟨⟨i, r, hir⟩⟩, g, fun h₀ => hf ((h f hf').symm.trans ?_)⟩
  rw [h₀, Functor.map_zero] at hg
  exact (Category.assoc ..).symm.trans ((congrArg (· ≫ i) hg.symm).trans Limits.zero_comp)

end MainEquivalence

end SatakeTheory

end
