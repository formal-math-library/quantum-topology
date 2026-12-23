/-
Lifts of one critical class on one slope of small hills are equal.
-/
import Canon.Lemmas.MonopoleFloer.Push.LiftFamilies

/-!
# Lifts on one slope

When the hills are small, a critical class of the datum without hills has at most one lift on the
inner slope, and at most one beyond the top.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.Push.IsLiftIn.eventually_eq`
-/

open Set Filter MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum.Push

variable {D : SliceDatum} {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ} {P : D.Push p σ k}

/-- **Lifts of one class on one slope** are equal for small hills. -/
theorem IsLiftIn.eventually_eq
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    (hk : D.IsHillFor 0 k) {I : Set ℝ} (hI : I = Icc (1 / 4) (1 / 2) ∨ I = Ici (1 / 2))
    {x y : ∀ n, (P.datum n).BlownUpClass} {a : D.BlownUpClass} (hx : P.IsLiftIn I x a)
    (hy : P.IsLiftIn I y a) : ∀ᶠ n in atTop, x n = y n := by
  obtain ⟨Q, i, j, hQ, -, hall⟩ := P.exists_isLiftFamily ha hk
  set U := unstableClasses D.isLocalFrameOn D.field D.perturbation
  -- the lifts are among those of the family
  have h1 {x : ∀ n, (P.datum n).BlownUpClass} (hx : P.IsLiftIn I x a) :
      ∀ᶠ n in atTop, x n = i n a ∨ a ∈ Q ∩ U ∧ x n = j n a := by
    have h2 : ∀ᶠ n in atTop, ∀ b ∈ Q, x n = i n b → b = a :=
      hQ.finite.eventually_all.2 fun b hb => by
        by_cases hab : a = b
        · exact .of_forall fun _ _ => hab.symm
        · exact (hx.eventually_ne (hQ.isFirstLift hb) (absurd · hab)).mono fun n h h' => absurd h' h
    have h3 : ∀ᶠ n in atTop, ∀ b ∈ Q ∩ U, x n = j n b → b = a :=
      (hQ.finite.inter_of_left _).eventually_all.2 fun b hb => by
        by_cases hab : a = b
        · exact .of_forall fun _ _ => hab.symm
        · exact (hx.eventually_ne (hQ.isSecondLift hb).2 (absurd · hab)).mono
            fun n h h' => absurd h' h
    obtain ⟨c, -, -, -, hc⟩ := hx
    filter_upwards [h2, h3, hall, hc] with n h2 h3 hall hc
    have h4 : 1 / 4 ≤ (c n).radius ^ 2 / P.radius n ^ 2 := by
      rcases hI with rfl | rfl
      · exact hc.2.1
      · exact le_trans (by norm_num) hc.2
    have h5 := P.isPush.pos n
    rw [le_div_iff₀ (by positivity)] at h4
    obtain ⟨b, hb, h6⟩ | ⟨b, hb, h6⟩ := hall (x n) ⟨c n, hc.1,
      le_of_sq_le_sq (by linarith) hc.1.1.1.2.1⟩
    · exact .inl (h2 b hb h6.symm ▸ h6.symm)
    · obtain rfl := h3 b hb h6.symm
      exact .inr ⟨hb, h6.symm⟩
  by_cases haU : a ∈ Q ∩ U
  · obtain ⟨c, hc, -, hΛ⟩ := haU.2
    have h2 : a ∉ stableClasses _ _ _ := fun ⟨c', hc', _, hΛ'⟩ =>
      hΛ.not_gt (((hc'.rate_eq D.contMDiff_field D.field_ne_zero D.isTame hc).2).symm ▸ hΛ')
    have h3 := hQ.isFirstLift haU.1
    rw [IsFirstLift, if_neg h2] at h3
    have h4 := (hQ.isSecondLift haU).2
    rcases hI with rfl | rfl
    · have h5 : Disjoint (Icc (1 / 4 : ℝ) (1 / 2)) (Ioi (1 / 2)) :=
        disjoint_left.2 fun s hs hs' => hs.2.not_gt hs'
      filter_upwards [h1 hx, h1 hy, hx.eventually_ne h3 fun _ => h5,
        hy.eventually_ne h3 fun _ => h5] with n h6 h7 h8 h9
      rw [(h6.resolve_left h8).2, (h7.resolve_left h9).2]
    · have h5 : Disjoint (Ici (1 / 2 : ℝ)) (Ioo (1 / 4) (1 / 2)) :=
        disjoint_left.2 fun s hs hs' => hs'.2.not_ge hs
      filter_upwards [h1 hx, h1 hy, hx.eventually_ne h4 fun _ => h5,
        hy.eventually_ne h4 fun _ => h5] with n h6 h7 h8 h9
      rw [h6.resolve_right fun h => h8 h.2, h7.resolve_right fun h => h9 h.2]
  · filter_upwards [h1 hx, h1 hy] with n h2 h3
    rw [h2.resolve_right (haU ·.1), h3.resolve_right (haU ·.1)]

end FurtherProofs.MonopoleKnot.SliceDatum.Push
