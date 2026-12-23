import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice

/-!
# A continuous function between two finite families

A value between two finite families of continuous functions at one point extends to a continuous
function between them on an interval on which every function of the first family is below every
one of the second.

## Main results

* `Canon.exists_continuousOn_between`.
-/

open Set

namespace Canon

/-- A value between two separated finite families of continuous functions at a point extends to a
continuous function between them. -/
theorem exists_continuousOn_between {ι : Type*} (A B : Finset ι) (f : ι → ℝ → ℝ) {a m x : ℝ}
    (hc : ∀ i, i ∈ A ∨ i ∈ B → ContinuousOn (f i) (Icc a m)) (hA : ∀ i ∈ A, f i m < x)
    (hB : ∀ j ∈ B, x < f j m) (hAB : ∀ i ∈ A, ∀ j ∈ B, ∀ y ∈ Icc a m, f i y < f j y) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc a m) ∧ g m = x ∧
      ∀ y ∈ Icc a m, (∀ i ∈ A, f i y < g y) ∧ ∀ j ∈ B, g y < f j y := by
  rcases A.eq_empty_or_nonempty with rfl | hAne <;> rcases B.eq_empty_or_nonempty with rfl | hBne
  · exact ⟨fun _ => x, continuousOn_const, rfl, fun y _ => ⟨by simp, by simp⟩⟩
  · set u : ℝ → ℝ := fun y => B.inf' hBne (f · y) with hu
    have hum : x < u m := (Finset.lt_inf'_iff _).2 hB
    refine ⟨fun y => u y + (x - u m), (ContinuousOn.finset_inf'_apply hBne fun j hj =>
      hc j (.inr hj)).add continuousOn_const, by ring, fun y _ => ⟨by simp, fun j hj => ?_⟩⟩
    have : u y ≤ f j y := Finset.inf'_le _ hj
    linarith
  · set l : ℝ → ℝ := fun y => A.sup' hAne (f · y) with hl
    have hlm : l m < x := (Finset.sup'_lt_iff _).2 hA
    refine ⟨fun y => l y + (x - l m), (ContinuousOn.finset_sup'_apply hAne fun j hj =>
      hc j (.inl hj)).add continuousOn_const, by ring, fun y _ => ⟨fun j hj => ?_, by simp⟩⟩
    have : f j y ≤ l y := Finset.le_sup' (f · y) hj
    linarith
  · set l : ℝ → ℝ := fun y => A.sup' hAne (f · y) with hl
    set u : ℝ → ℝ := fun y => B.inf' hBne (f · y) with hu
    have hlm : l m < x := (Finset.sup'_lt_iff _).2 hA
    have hum : x < u m := (Finset.lt_inf'_iff _).2 hB
    set c := (x - l m) / (u m - l m)
    have hd : 0 < u m - l m := by linarith
    have hc0 : 0 < c := div_pos (sub_pos.2 hlm) hd
    have hc1 : c < 1 := (div_lt_one hd).2 (by linarith)
    have hlc : ContinuousOn l (Icc a m) :=
      ContinuousOn.finset_sup'_apply hAne fun j hj => hc j (.inl hj)
    have huc : ContinuousOn u (Icc a m) :=
      ContinuousOn.finset_inf'_apply hBne fun j hj => hc j (.inr hj)
    refine ⟨fun y => l y + c * (u y - l y), hlc.add (continuousOn_const.mul (huc.sub hlc)), ?_,
      fun y hy => ?_⟩
    · show l m + c * (u m - l m) = x
      rw [div_mul_cancel₀ _ hd.ne']
      ring
    have hlu : l y < u y := (Finset.sup'_lt_iff _).2 fun i hi =>
      (Finset.lt_inf'_iff _).2 fun j hj => hAB i hi j hj y hy
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · have : f i y ≤ l y := Finset.le_sup' (f · y) hi
      nlinarith
    · have : u y ≤ f j y := Finset.inf'_le _ hj
      nlinarith

end Canon
