/-
The closed curve of a bracelet: it passes once through each point that is no crossing, and it
is deformed to the loop run `k` times.
-/
import Canon.MarkedSurface.LoopBracelet
import Canon.Lemmas.MarkedSurface.Bracelet.Diagram

/-!
# The closed curve of a bracelet

A `k`-th bracelet of a loop `L` is the image of the closed curve `t ↦ c (exp (2 π i t), h t)` of
period `k` in an annular neighbourhood `c` of `L`.  This file shows that this curve passes only
once in each period through every point of the bracelet that is not a crossing, and that
shrinking the profile `h` to `0` deforms it, through closed curves of period `k` in the annulus,
to the curve `t ↦ c (exp (2 π i t), 0)`, which runs around `L` once in each unit of time.

* `MarkedSurface.IsBracelet.exists_homotopy_once`: the curve of a bracelet and its deformation.
-/

open Set Topology
open scoped Real ContDiff

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- A `k`-th bracelet `B` of a loop `L` is the image of a closed curve `t ↦ F (1, t)` of period
`k` which passes through every point of `B` that is not a crossing only once in each period,
and which is deformed, through the closed curves `t ↦ F (s, t)` of period `k` that avoid the
marked points, to a curve `t ↦ F (0, t)` that runs around `L` once in each unit of time. -/
theorem IsBracelet.exists_homotopy_once {M L B : Set S} {k : ℕ} (h : IsBracelet M L k B) :
    ∃ F : unitInterval × ℝ → S, Continuous F ∧ (∀ s t, F (s, t + k) = F (s, t)) ∧
      (∀ x, F x ∉ M) ∧ (range fun t => F (1, t)) = B ∧
      (∀ t t' : ℝ, F (1, t) = F (1, t') → ¬ IsCrossing M B (F (1, t)) →
        ∃ n : ℤ, t = t' + n * k) ∧
      (range fun t => F (0, t)) = L ∧ ∀ t t' : ℝ, F (0, t) = F (0, t') ↔ ∃ n : ℤ, t = t' + n := by
  obtain ⟨hk, c, f, ⟨hc, ho, hM, rfl⟩, ⟨hs, hper, hI, hpos, hneg⟩, rfl⟩ := h
  have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
  have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
  have hmem : ∀ x : unitInterval × ℝ,
      (Circle.exp (2 * π * x.2), (x.1 : ℝ) * f x.2) ∈ (univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1 := by
    intro x
    refine ⟨mem_univ _, ?_⟩
    have h1 := x.1.2.1
    have h2 := x.1.2.2
    have h3 := (hI x.2).1
    have h4 := (hI x.2).2
    constructor <;> nlinarith
  refine ⟨fun x => c (Circle.exp (2 * π * x.2), (x.1 : ℝ) * f x.2), ?_, fun s t => ?_, fun x => ?_,
    ?_, fun t t' heq hcross => ?_, ?_, fun t t' => ?_⟩
  · have hf := hs.continuous
    exact (continuousOn_annulus hc).comp_continuous (by fun_prop) hmem
  · have h1 := exp_two_pi_add_int t (k : ℤ)
    rw [Int.cast_natCast] at h1
    change c (Circle.exp (2 * π * (t + k)), (s : ℝ) * f (t + k)) = _
    rw [hper t, h1]
  · exact fun hx => disjoint_left.1 hM ⟨_, hmem x, rfl⟩ hx
  · simp
  · simp only [h1, one_mul] at heq hcross
    have h2 := injOn_annulus hc (show (Circle.exp (2 * π * t), f t) ∈
      (univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1 from ⟨mem_univ _, Ioo_subset_Icc_self (hI t)⟩)
      (show (Circle.exp (2 * π * t'), f t') ∈ (univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1 from
        ⟨mem_univ _, Ioo_subset_Icc_self (hI t')⟩) heq
    obtain ⟨n, hn⟩ := exp_two_pi_eq_iff.1 (congrArg Prod.fst h2)
    have hf : f t = f t' := congrArg Prod.snd h2
    by_contra hcon
    apply hcross
    refine (isCrossing_range_annulus_iff hc ho hM hk (hs.of_le (by simp)) hper hI hpos hneg
      _).2 ⟨t', n, 0, fun hdvd => hcon ?_, ?_, ?_⟩
    · obtain ⟨m, hm⟩ : (k : ℤ) ∣ n := by simpa using hdvd
      refine ⟨m, ?_⟩
      rw [hn, hm]
      push_cast
      ring
    · rw [← hn, Int.cast_zero, add_zero, hf]
    · rw [← hn, heq, hf]
  · ext p
    simp only [mem_range, h0, zero_mul]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨(Circle.exp (2 * π * t), 0), ⟨mem_univ _, rfl⟩, rfl⟩
    · rintro ⟨⟨u, y⟩, ⟨-, hy⟩, rfl⟩
      obtain rfl : y = 0 := hy
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      exact ⟨θ / (2 * π), by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩
  · simp only [h0, zero_mul]
    constructor
    · intro heq
      have h1 := injOn_annulus hc (show (Circle.exp (2 * π * t), (0 : ℝ)) ∈
        (univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1 from ⟨mem_univ _, by simp⟩)
        (show (Circle.exp (2 * π * t'), (0 : ℝ)) ∈ (univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1 from
          ⟨mem_univ _, by simp⟩) heq
      exact exp_two_pi_eq_iff.1 (congrArg Prod.fst h1)
    · rintro ⟨n, rfl⟩
      rw [exp_two_pi_add_int]

end MarkedSurface
