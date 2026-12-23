/-
The rates of the critical classes of low degree near small hills.
-/
import Canon.Lemmas.MonopoleFloer.Degrees.Exists
import Canon.Lemmas.MonopoleFloer.Push.LiftFamilies
import Canon.Lemmas.MonopoleFloer.Push.LiftRates

/-!
# Classes of low degree

The rates of the stable classes of a datum tend to infinity with the degree, and those of the
unstable classes are negative.  So the rates of all classes of low degree on and beyond the inner
slopes of small hills have a common upper bound.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_rate_le_of_degree_le`: **the bound**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- **Classes of low degree** on and beyond the inner slope have rates below a bound which does not
depend on the hill. -/
theorem exists_rate_le_of_degree_le (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) (N : ℤ) :
    ∃ R, ∀ {p σ k} (P : D.Push p σ k), D.IsHillFor 0 k → ∀ᶠ n in atTop,
      ∀ x : (P.datum n).BlownUpClass, (P.datum n).degree x ≤ N → ∀ c, x.IsRepresentedBy _ _ _ c →
        P.radius n / 2 ≤ c.radius → rate D.isLocalFrameOn D.field D.perturbation c ≤ R := by
  obtain ⟨deg, hdeg, hlift⟩ := exists_isDegree_lifts hf ha
  have hr {a : D.BlownUpClass} {c c' : BlownUp D.Slice} (h : a.IsRepresentedBy _ _ _ c)
      (h' : a.IsRepresentedBy _ _ _ c') := h.rate_eq D.contMDiff_field D.field_ne_zero D.isTame h'
  choose r hr' using fun a : D.BlownUpClass => show ∃ r, ∀ c, a.IsRepresentedBy _ _ _ c →
      rate D.isLocalFrameOn D.field D.perturbation c = r by
    obtain ⟨⟨c, hc⟩, rfl⟩ := Quot.exists_rep a
    exact ⟨_, fun c' hc' => (hr ⟨hc, rfl⟩ hc').2⟩
  obtain ⟨R, hR⟩ := ((hdeg.finite (N + 1)).image r).bddAbove
  refine ⟨max R 0 + 1, fun {p σ k} P hk => ?_⟩
  obtain ⟨Q, i, j, h, -, hQ⟩ := P.exists_isLiftFamily ha hk
  have h1 {I : Set ℝ} {x : ∀ n, (P.datum n).BlownUpClass} {a : D.BlownUpClass}
      (h : P.IsLiftIn I x a) : ∀ᶠ n in atTop, ∀ d, (x n).IsRepresentedBy _ _ _ d →
        rate D.isLocalFrameOn D.field D.perturbation d < r a + 1 := by
    obtain ⟨c, c₀, h₀, hc, hx⟩ := h
    refine (hc.eventually_abs_rate_sub_lt D.contMDiff_field D.field_ne_zero D.isTame h₀.1.1
      (hx.mono fun n hn => hn.1) one_pos).mono fun n hn d hd => ?_
    have h2 := (abs_lt.1 (hn d hd)).2
    rw [hr' a c₀ h₀] at h2
    linarith
  have h2 {a : D.BlownUpClass} (h : deg a ≤ N + 1) : r a ≤ max R 0 := by
    by_cases hU : a ∈ unstableClasses _ _ _
    · obtain ⟨c, hc, -, h0⟩ := hU
      exact (hr' a c hc ▸ h0.le).trans (le_max_right _ _)
    · exact (hR ⟨a, ⟨hU, h⟩, rfl⟩).trans (le_max_left _ _)
  filter_upwards [hQ, h.finite.eventually_all.2 fun a ha => ((hlift P _ a hk).1
    (h.isFirstLift ha)).and (h1 (h.isFirstLift ha)),
    (h.finite.inter_of_left _).eventually_all.2 fun a ha => ((hlift P _ a hk).2
      (h.isSecondLift ha)).and (h1 (h.isSecondLift ha).2)] with n hn hi hj x hx c hc hcr
  obtain ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ := hn x ⟨c, hc, hcr⟩
  · obtain ⟨h3, h4⟩ := hi a ha
    linarith [h4 c hc, h2 (a := a) (by omega)]
  · obtain ⟨h3, h4⟩ := hj a ha
    linarith [h4 c hc, h2 (a := a) (by omega)]

end FurtherProofs.MonopoleKnot.SliceDatum
