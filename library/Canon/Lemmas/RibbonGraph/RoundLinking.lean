/-
A flat disc crossed once by the round circle of the cube links it once.
-/
import Canon.Lemmas.RibbonGraph.RoundAnnulus
import Canon.Lemmas.Analysis.GaussLinking.FlatMeridian

/-!
# Flat discs crossed once by the round circle

* `RibbonGraphB.gaussLinking_roundStrand_of_disc`: for a flat disc which meets the round circle
  of the cube in its centre only, and is crossed there transversally, the Gauss linking integral
  of the round circle with the boundary of the disc is `4π` when the radii of the disc and the
  velocity of the circle form a right-handed basis, and `-4π` when they form a left-handed one;
  the statement is made after any similarity `p ↦ k (p - c)` of space.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB

/-- **A flat disc crossed once by the round circle links it once.**  Let the flat disc
`{p + x a + y b : x² + y² ≤ 1}` meet the round circle in its centre `p` only, and let `e = ± 1`
be the sign of the determinant of `a`, `b` and the velocity of the circle at `p`.  Then the Gauss
linking integral of the round circle with the boundary of the disc is `4π e`; both curves are
seen after the similarity `p ↦ k (p - c)` of space, `k > 0`. -/
theorem gaussLinking_roundStrand_of_disc {p a b : ℝ × ℝ × ℝ} {s : ℝ} (hp : p = roundStrand s)
    (hdisc : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → p + x • a + y • b ∈ range roundStrand →
      x = 0 ∧ y = 0)
    {e : ℝ} (he : e = 1 ∨ e = -1) (hdet : 0 < e * det3 a b (deriv roundStrand s))
    {k : ℝ} (hk : 0 < k) (c : ℝ × ℝ × ℝ) :
    GaussLinking.gaussLinking (2 * Real.pi)
        (fun θ => k • (roundStrand (θ / (2 * Real.pi)) - c))
        (fun θ => k • (p + Real.cos θ • a + Real.sin θ • b - c)) =
      4 * Real.pi * e := by
  have hpi := Real.pi_pos
  -- the round circle of period `2π`, after the similarity
  set K : ℝ → ℝ × ℝ × ℝ := fun θ => k • (roundStrand (θ / (2 * Real.pi)) - c) with hK
  have hKc : ContDiff ℝ 2 K :=
    (((contDiff_roundStrand.comp (contDiff_id.div_const _)).sub contDiff_const).const_smul
      k).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hKp : Function.Periodic K (2 * Real.pi) := by
    intro θ
    have h : (θ + 2 * Real.pi) / (2 * Real.pi) = θ / (2 * Real.pi) + 1 := by field_simp
    show k • (roundStrand ((θ + 2 * Real.pi) / (2 * Real.pi)) - c) =
      k • (roundStrand (θ / (2 * Real.pi)) - c)
    rw [h, periodic_roundStrand _]
  have hK0 : K (2 * Real.pi * s) = k • (p - c) := by
    simp only [hK, hp]
    congr 3
    field_simp
  have hKd : deriv K (2 * Real.pi * s) = (k / (2 * Real.pi)) • deriv roundStrand s := by
    have h1 : HasDerivAt (fun θ : ℝ => θ / (2 * Real.pi)) (1 / (2 * Real.pi)) (2 * Real.pi * s) :=
      (hasDerivAt_id _).div_const _
    have h2 : HasDerivAt roundStrand (deriv roundStrand s) (2 * Real.pi * s / (2 * Real.pi)) := by
      have : 2 * Real.pi * s / (2 * Real.pi) = s := by field_simp
      rw [this]
      exact (hasDerivAt_roundStrand s).differentiableAt.hasDerivAt
    have h3 := ((h2.scomp (2 * Real.pi * s) h1).sub_const c).const_smul k
    rw [show deriv K (2 * Real.pi * s) = _ from h3.deriv, smul_smul]
    congr 1
    field_simp
  have hsmul : ∀ x y : ℝ, k • (p - c) + x • k • a + y • k • b = k • (p + x • a + y • b - c) := by
    intro x y
    rw [smul_comm x k a, smul_comm y k b, ← smul_add, ← smul_add]
    congr 1
    abel
  have hflat := GaussLinking.gaussLinking_flat_meridian (K := K) (T := 2 * Real.pi)
    (s₀ := 2 * Real.pi * s) (u := k • a) (v := k • b) (by positivity) hKc hKp
    (by
      intro θ x y hxy hθ
      rw [hK0, hsmul] at hθ
      have hθ' : roundStrand (θ / (2 * Real.pi)) = p + x • a + y • b := by
        have h1 := smul_right_injective (ℝ × ℝ × ℝ) hk.ne' hθ
        exact sub_left_injective h1
      obtain ⟨hx, hy⟩ := hdisc x y hxy (hθ' ▸ ⟨θ / (2 * Real.pi), rfl⟩)
      refine ⟨hx, hy, ?_⟩
      rw [hx, hy, zero_smul, zero_smul, add_zero, add_zero, hp] at hθ'
      obtain ⟨m, hm⟩ := roundStrand_eq_iff.1 hθ'
      refine ⟨m, ?_⟩
      field_simp at hm
      linarith)
    (by
      rw [hKd]
      show det3 (k • a) (k • b) ((k / (2 * Real.pi)) • deriv roundStrand s) ≠ 0
      have e : (k / (2 * Real.pi)) • deriv roundStrand s =
          k • (1 / (2 * Real.pi)) • deriv roundStrand s := by
        rw [smul_smul]
        congr 1
        ring
      rw [e, det3_smul_smul_smul, det3_smul_right]
      intro h0
      have hk3 : k ^ 3 ≠ 0 := pow_ne_zero 3 hk.ne'
      have h2pi : (1 / (2 * Real.pi)) ≠ 0 := by positivity
      rcases mul_eq_zero.1 h0 with h1 | h1
      · exact hk3 h1
      · rcases mul_eq_zero.1 h1 with h2 | h2
        · exact h2pi h2
        · rw [h2, mul_zero] at hdet
          exact lt_irrefl _ hdet)
  have hsign : Real.sign (GaussLinking.det3 (k • a) (k • b) (deriv K (2 * Real.pi * s))) =
      e := by
    rw [hKd]
    have e : GaussLinking.det3 (k • a) (k • b) ((k / (2 * Real.pi)) • deriv roundStrand s) =
        k ^ 3 * (1 / (2 * Real.pi) * det3 a b (deriv roundStrand s)) := by
      have e' : (k / (2 * Real.pi)) • deriv roundStrand s =
          k • (1 / (2 * Real.pi)) • deriv roundStrand s := by
        rw [smul_smul]
        congr 1
        ring
      rw [e']
      show det3 (k • a) (k • b) (k • (1 / (2 * Real.pi)) • deriv roundStrand s) = _
      rw [det3_smul_smul_smul, det3_smul_right]
    rw [e]
    have hc : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
    have hk3 : (0 : ℝ) < k ^ 3 := by positivity
    rcases he with rfl | rfl
    · have hpos : 0 < det3 a b (deriv roundStrand s) := by simpa using hdet
      rw [Real.sign_of_pos (mul_pos hk3 (mul_pos hc hpos))]
    · have hneg : det3 a b (deriv roundStrand s) < 0 := by linarith
      rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hk3 (mul_neg_of_pos_of_neg hc hneg))]
  rw [hsign, hK0] at hflat
  have e2 : (fun θ : ℝ => k • (p + Real.cos θ • a + Real.sin θ • b - c)) =
      fun t => k • (p - c) + Real.cos (2 * Real.pi * t / (2 * Real.pi)) • k • a +
        Real.sin (2 * Real.pi * t / (2 * Real.pi)) • k • b := by
    funext θ
    have h : 2 * Real.pi * θ / (2 * Real.pi) = θ := by field_simp
    rw [h, hsmul]
  rw [e2]
  exact hflat

end RibbonGraphB
