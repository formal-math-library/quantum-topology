/-
Squares with given sides.
-/
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Homotopy.Path

/-!
# Squares with given sides

A homotopy between the two ways round a square fills the square, each side read through the
parametrisation of its path.

## Main results

* `Path.Homotopic.exists_square`
-/

open Set unitInterval Topology

namespace Path.Homotopic

variable {X : Type*} [TopologicalSpace X]

/-- A homotopy between the two ways round a square fills the square. -/
theorem exists_square {a b c d : X} {bot : Path a b} {right : Path b c} {left : Path a d}
    {top : Path d c} (h : (bot.trans right).Homotopic (left.trans top)) :
    ∃ g : C(I × I, X), (∀ u, g (u, 0) = bot u) ∧ (∀ u, g (u, 1) = top u) ∧
      (∀ v, g (0, v) = left v) ∧ ∀ v, g (1, v) = right v := by
  obtain ⟨F⟩ := h
  -- the two coordinates of the point at time `t` of the way round, and their difference
  let m : ℝ → ℝ := fun t => min (2 * t) 1
  let M : ℝ → ℝ := fun t => max (2 * t - 1) 0
  have hsum : ∀ t, m t + M t = 2 * t := fun t => by
    rcases le_total (2 * t) 1 with h | h <;>
      simp [m, M, h]
  let qu : I × I → ℝ := fun p => (1 - (p.1 : ℝ)) * m p.2 + p.1 * M p.2
  let qv : I × I → ℝ := fun p => (1 - (p.1 : ℝ)) * M p.2 + p.1 * m p.2
  have hmI : ∀ t : I, m t ∈ Icc (0 : ℝ) 1 ∧ M t ∈ Icc (0 : ℝ) 1 := fun t => by
    obtain ⟨t, h0, h1⟩ := t
    refine ⟨⟨le_min (by linarith) zero_le_one, min_le_right _ _⟩, ⟨le_max_right _ _, ?_⟩⟩
    exact max_le (by linarith) zero_le_one
  have hq : ∀ p : I × I, qu p ∈ Icc (0 : ℝ) 1 ∧ qv p ∈ Icc (0 : ℝ) 1 := fun p =>
    ⟨(convex_Icc (0 : ℝ) 1) (hmI p.2).1 (hmI p.2).2 (one_minus_nonneg p.1) p.1.2.1 (by ring),
      (convex_Icc (0 : ℝ) 1) (hmI p.2).2 (hmI p.2).1 (one_minus_nonneg p.1) p.1.2.1 (by ring)⟩
  let q : C(I × I, I × I) := ⟨fun p => (⟨qu p, (hq p).1⟩, ⟨qv p, (hq p).2⟩), by fun_prop⟩
  have hsurj : Function.Surjective q := by
    rintro ⟨⟨u, hu0, hu1⟩, ⟨v, hv0, hv1⟩⟩
    let t : ℝ := (u + v) / 2
    let d : ℝ := m t - M t
    have hab : |u - v| ≤ d := by
      simp only [d, m, M, t, abs_le]
      constructor <;>
        rcases le_total (2 * ((u + v) / 2)) 1 with h | h <;> simp [h] <;> linarith
    have hs : ∃ s ∈ Icc (0 : ℝ) 1, (1 - 2 * s) * d = u - v := by
      rcases eq_or_lt_of_le (le_trans (abs_nonneg _) hab) with hd | hd
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by
          rw [← hd] at hab ⊢
          rw [abs_nonpos_iff] at hab
          simp [hab]⟩
      · have := abs_le.1 hab
        refine ⟨(1 - (u - v) / d) / 2, ⟨?_, ?_⟩, by field_simp; ring⟩
        · have : (u - v) / d ≤ 1 := (div_le_one hd).2 this.2
          linarith
        · have : -1 ≤ (u - v) / d := (le_div_iff₀ hd).2 (by linarith)
          linarith
    obtain ⟨s, hsI, hsd⟩ := hs
    have := hsum t
    refine ⟨(⟨s, hsI⟩, ⟨t, by simp only [t]; linarith, by simp only [t]; linarith⟩),
      Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change (1 - s) * m t + s * M t = u
      simp only [t, d] at *
      linarith
    · change (1 - s) * M t + s * m t = v
      simp only [t, d] at *
      linarith
  have hQ : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous hsurj
  have hF : Function.FactorsThrough F.toContinuousMap q := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ hp
    have h1 : qu (s, t) = qu (s', t') := congrArg (fun x : I × I => (x.1 : ℝ)) hp
    have h2 : qv (s, t) = qv (s', t') := congrArg (fun x : I × I => (x.2 : ℝ)) hp
    simp only [qu, qv] at h1 h2
    have ht : t = t' := Subtype.ext (by nlinarith [hsum (t : ℝ), hsum (t' : ℝ)])
    subst ht
    change F (s, t) = F (s', t)
    rcases mul_eq_zero.1 (show ((s : ℝ) - s') * (m t - M t) = 0 by linarith) with h | h
    · rw [Subtype.ext (sub_eq_zero.1 h)]
    · have : (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
        simp only [m, M] at h
        rcases le_total (2 * (t : ℝ)) 1 with h' | h' <;> simp [h'] at h
        · left; simp [h]
        · right
          linarith
      rcases this with h0 | h0
      · rw [show t = 0 from Subtype.ext h0]
        simp
      · rw [show t = 1 from Subtype.ext h0]
        simp
  have hg : ∀ p, hQ.lift F.toContinuousMap hF (q p) = F p := fun p =>
    DFunLike.congr_fun (hQ.lift_comp F.toContinuousMap hF) p
  refine ⟨hQ.lift F.toContinuousMap hF, fun u => ?_, fun u => ?_, fun v => ?_, fun v => ?_⟩
  · have e : (u, (0 : I)) = q (0, ⟨(u : ℝ) / 2, by linarith [u.2.1], by linarith [u.2.2]⟩) := by
      have := u.2.2
      ext <;> simp [q, qu, qv, m, M, mul_div_cancel₀, this]
    rw [e, hg]
    refine (F.apply_zero _).trans ?_
    change (bot.trans right) _ = _
    rw [Path.trans_apply, dif_pos (by simp only; linarith [u.2.2])]
    congr 1
    ext
    simp only
    ring
  · have e : (u, (1 : I)) =
        q (1, ⟨(1 + (u : ℝ)) / 2, by linarith [u.2.1], by linarith [u.2.2]⟩) := by
      have := u.2.1
      ext <;> simp [q, qu, qv, m, M, mul_div_cancel₀, this]
    rw [e, hg]
    refine (F.apply_one _).trans ?_
    change (left.trans top) _ = _
    rw [Path.trans_apply]
    split_ifs with h
    · have hu : u = 0 := Subtype.ext (by rw [Set.Icc.coe_zero]; linarith [u.2.1, h])
      subst hu
      simp
    · congr 1
      ext
      simp only
      ring
  · have e : ((0 : I), v) = q (1, ⟨(v : ℝ) / 2, by linarith [v.2.1], by linarith [v.2.2]⟩) := by
      have := v.2.2
      ext <;> simp [q, qu, qv, m, M, mul_div_cancel₀, this]
    rw [e, hg]
    refine (F.apply_one _).trans ?_
    change (left.trans top) _ = _
    rw [Path.trans_apply, dif_pos (by simp only; linarith [v.2.2])]
    congr 1
    ext
    simp only
    ring
  · have e : ((1 : I), v) =
        q (0, ⟨(1 + (v : ℝ)) / 2, by linarith [v.2.1], by linarith [v.2.2]⟩) := by
      have := v.2.1
      ext <;> simp [q, qu, qv, m, M, mul_div_cancel₀, this]
    rw [e, hg]
    refine (F.apply_zero _).trans ?_
    change (bot.trans right) _ = _
    rw [Path.trans_apply]
    split_ifs with h
    · have hv : v = 0 := Subtype.ext (by rw [Set.Icc.coe_zero]; linarith [v.2.1, h])
      subst hv
      simp
    · congr 1
      ext
      simp only
      ring

end Path.Homotopic
