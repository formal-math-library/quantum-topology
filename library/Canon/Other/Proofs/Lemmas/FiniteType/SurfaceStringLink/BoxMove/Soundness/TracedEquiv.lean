import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Soundness.TracedConjugation
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Soundness.TracedStabilisation
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Soundness.TracedWords

/-!
# Equivalent labelled traced braids have tangles carried into each other

## Main definitions

* `Canon.SlabTangle.IsSlotLabelled`: the labels of a traced braid are consistent and are slots.

## Main results

* `Canon.SlabTangle.tracedCarries_of_labelEquiv`
* `Canon.SlabTangle.isSlotLabelled_iff_of_labelEquiv`
-/

noncomputable section

open Set Function

namespace Canon.SlabTangle

open BraidGroup (ofWord)
open TracedBraid (Labelled LabelEquiv LabelStep IsConsistent)

variable {p M : ℕ} {κ : Type*}

/-- Words for labelled traced braids that are equivalent have tangles carried into each other. -/
theorem tracedCarries_of_labelEquiv {x y : Labelled κ} (hxy : LabelEquiv p x y) (hp : p ≤ x.1.1)
    (hx : IsConsistent p x) {v : BraidWord x.1.1} {w : BraidWord y.1.1} (hv : ofWord v = x.1.2)
    (hw : ofWord w = y.1.2) : TracedCarries p v x.2 w y.2 := by
  induction hxy with
  | refl z => exact tracedCarries_of_ofWord_eq (hv.trans hw.symm) _
  | symm z z' hzz ih =>
    exact (ih ((TracedBraid.LabelEquiv.equiv hzz).le_iff.2 hp)
      ((TracedBraid.LabelEquiv.isConsistent_iff hzz).2 hx) hw hv).symm
  | trans z z' z'' hzz _ ih ih' =>
    obtain ⟨u, hu⟩ := BraidGroup.ofWord_surjective z'.1.2
    exact (ih hp hx hv hu).trans (ih' ((TracedBraid.LabelEquiv.equiv hzz).le_iff.1 hp)
      ((TracedBraid.LabelEquiv.isConsistent_iff hzz).1 hx) hu hw)
  | rel z z' hzz =>
    cases hzz with
    | @conj m l hl β f => exact tracedCarries_conj hl v w f (by rw [hw, hv])
    | @stab m hpm hm α β o f => exact tracedCarries_stab hpm hm α β o v w f hv hw
    | @relabel m β f g hfg =>
      exact (tracedCarries_of_ofWord_eq (hv.trans hw.symm) f).trans (tracedCarries_congr w hfg)

/-- Elementary changes keep the bounds of the labels. -/
theorem labels_lt_iff {x y : Labelled ℕ} (hxy : LabelStep p x y) :
    (∀ q < x.1.1, x.2 q < M) ↔ ∀ q < y.1.1, y.2 q < M := by
  cases hxy with
  | @conj m l hl β f =>
    refine ⟨fun hf q hq => hf _ (TracedBraid.strandPerm_lt _ hq), fun hf q hq => ?_⟩
    simpa [TracedBraid.strandPerm_gen_apply_self] using
      hf _ (TracedBraid.strandPerm_lt (TracedBraid.gen m l) hq)
  | @stab m hpm hm α β o f =>
    refine ⟨fun hf q hq => ?_, fun hf q hq => ?_⟩ <;> dsimp only at hf hq ⊢
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
      · rw [Function.update_of_ne hq.ne]
        exact hf q hq
      · rw [Function.update_self]
        exact hf _ (TracedBraid.strandPerm_lt α (show q - 1 < q by omega))
    · have := hf q (Nat.lt_succ_of_lt hq)
      rwa [Function.update_of_ne (ne_of_lt hq)] at this
  | @relabel m β f g hfg => exact forall₂_congr fun q hq => by show f q < M ↔ g q < M; rw [hfg q hq]

/-- A traced braid with `p` open strands whose labels are consistent and are numbers of slots. -/
def IsSlotLabelled (p : ℕ) (z : Labelled ℕ) : Prop :=
  p ≤ z.1.1 ∧ IsConsistent p z ∧ ∀ q < z.1.1, z.2 q < p

/-- Equivalences keep the labels among the slots. -/
theorem isSlotLabelled_iff_of_labelEquiv {x y : Labelled ℕ} (hxy : LabelEquiv p x y) :
    IsSlotLabelled p x ↔ IsSlotLabelled p y := by
  refine Iff.and hxy.equiv.le_iff (Iff.and hxy.isConsistent_iff ?_)
  induction hxy with
  | rel a a' h => exact labels_lt_iff h
  | refl a => rfl
  | symm a a' _ ih => exact ih.symm
  | trans a a' a'' _ _ ih ih' => exact ih.trans ih'

end Canon.SlabTangle
