/-
The torus over the round loop of a pair, in the thick torus of a tube.
-/
import Canon.Models.StatementNotions.Torus.Chart
import Canon.Models.StatementNotions.Torus.Family

/-!
# The round torus in a tube

At the end of its motion the loop of a pair sweeps the round torus of the thick torus in the tube.

## Main results

* `StatementNotions.carrier_round`, `StatementNotions.frames_round`, `StatementNotions.normal_round`: the
  points, the positive bases and the framing of this torus.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Lasagna Lasagna.Shape Lasagna.TubeNeck Metric Set Function Filter

noncomputable section

namespace StatementNotions

open FoldModel (fieldLength fieldLength_pos)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : Space) 1) m} {T : Knot.Tube L} {i : Fin m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {ε : ℝ}

/-- The positive bases of the round tube in coordinates. -/
theorem isTubeBasis_iff {x u v : Space} (hx : x ∈ roundTube) :
    IsTubeBasis x u v ↔ ∃ α β γ δ : ℝ, 0 < α * δ - β * γ ∧
      u = !₂[β, -(α * x 2), α * x 1, 0] ∧ v = !₂[δ, -(γ * x 2), γ * x 1, 0] := by
  obtain ⟨a0, a1, a2, a3⟩ := axis_apply
  obtain ⟨-, hr⟩ := hx
  have e : outward 0 (x - x 0 • axis) = !₂[0, 2 * x 1, 2 * x 2, 0] := by
    rw [outward, deriv_profile_eq_zero le_rfl (by simp [a0])]
    simp [a1, a2]
  rw [IsTubeBasis, IsBarrelBasis, e]
  simp only [PiLp.inner_apply, Fin.sum_univ_four, triple]
  constructor
  · rintro ⟨hu3, hv3, hu, hv, h⟩
    simp at hu hv h
    refine ⟨25 / 9 * (x 1 * u 2 - x 2 * u 1), u 0, 25 / 9 * (x 1 * v 2 - x 2 * v 1), v 0,
      ?_, ?_, ?_⟩
    · linarith
    · ext j
      fin_cases j <;> simp [hu3]
      · linear_combination (-25 / 9 * u 1) * hr + 25 / 18 * x 1 * hu
      · linear_combination (-25 / 9 * u 2) * hr + 25 / 18 * x 2 * hu
    · ext j
      fin_cases j <;> simp [hv3]
      · linear_combination (-25 / 9 * v 1) * hr + 25 / 18 * x 1 * hv
      · linear_combination (-25 / 9 * v 2) * hr + 25 / 18 * x 2 * hv
  · rintro ⟨α, β, γ, δ, h, rfl, rfl⟩
    refine ⟨by simp, by simp, by simp; ring, by simp; ring, ?_⟩
    simp
    nlinarith

/-- The points of the round tube. -/
def roundPoint (t u : ℝ) : Space :=
  !₂[t, 3 / 5 * Real.cos (2 * Real.pi * u), 3 / 5 * Real.sin (2 * Real.pi * u), 0]

theorem roundPoint_mem (t u : ℝ) : roundPoint t u ∈ roundTube := by
  refine ⟨by simp [roundPoint], ?_⟩
  have := Real.cos_sq_add_sin_sq (2 * Real.pi * u)
  simp [roundPoint]
  linear_combination 9 / 25 * this

theorem exists_roundPoint {x : Space} (hx : x ∈ roundTube) : ∃ t u, x = roundPoint t u := by
  have hn : ‖(⟨x 1, x 2⟩ : ℂ)‖ = 3 / 5 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_mk]
    linear_combination hx.2
  have h1 := Complex.norm_mul_cos_arg (⟨x 1, x 2⟩ : ℂ)
  have h2 := Complex.norm_mul_sin_arg (⟨x 1, x 2⟩ : ℂ)
  refine ⟨x 0, Complex.arg ⟨x 1, x 2⟩ / (2 * Real.pi), ?_⟩
  have e : 2 * Real.pi * (Complex.arg ⟨x 1, x 2⟩ / (2 * Real.pi)) = Complex.arg ⟨x 1, x 2⟩ := by
    have := Real.pi_pos
    field_simp
  rw [hn] at h1 h2
  ext j
  fin_cases j <;> simp [roundPoint, e, h1, h2, hx.1]

/-- The loop at the end of its motion, with its velocity. -/
theorem pairLoop_one (u : ℝ) :
    pairLoop k i 1 u = (8 / 11 + 3 / 100 * Real.sin (2 * Real.pi * u),
      ⟨3 / 100 * Real.cos (2 * Real.pi * u), 20⟩) ∧
    deriv (pairLoop k i 1) u = (3 / 100 * (2 * Real.pi * Real.cos (2 * Real.pi * u)),
      ((-(3 / 100 * (2 * Real.pi * Real.sin (2 * Real.pi * u))) : ℝ) : ℂ)) := by
  have e : ∀ u, pairLoop k i 1 u = (8 / 11 + 3 / 100 * Real.sin (2 * Real.pi * u),
      ((3 / 100 * Real.cos (2 * Real.pi * u) : ℝ) : ℂ) + 20 * Complex.I) := fun u => by
    simp [pairLoop]
  have h1 : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) u := by
    simpa using (hasDerivAt_id u).const_mul (2 * Real.pi)
  have h2 := ((h1.sin.const_mul (3 / 100 : ℝ)).const_add (8 / 11)).prodMk
    ((h1.cos.const_mul (3 / 100 : ℝ)).ofReal_comp.add_const (20 * Complex.I))
  refine ⟨(e u).trans (Prod.ext rfl (Complex.ext ?_ ?_)), ?_⟩
  · rw [Complex.add_re, Complex.ofReal_re]
    simp
  · rw [Complex.add_im, Complex.ofReal_im]
    simp
  · rw [show pairLoop k i 1 = _ from funext e, h2.deriv]
    refine Prod.ext ?_ (Complex.ofReal_inj.2 ?_)
    · dsimp only
      ring
    · ring

/-- The coordinates of the round points are the points of the loop. -/
theorem tubeCoords_roundPoint (t u : ℝ) :
    tubeCoords ε (roundPoint t u) = ((pairLoop k i 1 u).1, t, (pairLoop k i 1 u).2) := by
  rw [(pairLoop_one u).1, tubeCoords, tubeLinear_apply]
  refine Prod.ext ?_ (Prod.ext ?_ (Complex.ext ?_ ?_)) <;> simp [roundPoint] <;> ring

theorem carrier_round : carrier T (arc i (pairLoop k i 1) univ) =
    {y | ∃ x, ∃ _ : Unit, x ∈ roundTube ∧ tubeMap T i ε x = y} := by
  ext y
  constructor
  · rintro ⟨_, _, _, ⟨u, -, a, -, e⟩, t, rfl⟩
    cases e
    exact ⟨roundPoint t u, (), roundPoint_mem t u, congrArg _ (tubeCoords_roundPoint t u)⟩
  · rintro ⟨x, -, hx, rfl⟩
    obtain ⟨t, u, rfl⟩ := exists_roundPoint hx
    exact ⟨i, _, _, ⟨u, mem_univ u, 1, one_pos, rfl⟩, t, congrArg _ (tubeCoords_roundPoint t u)⟩

/-- The vectors of the shell that are the images of vectors of the round tube. -/
theorem push_roundPoint (t u : ℝ) (w : Space) (z : ℝ × ℝ × ℂ) (h : tubeLinear ε w = z) :
    (⟨tubeMap T i ε (roundPoint t u), fderiv ℝ (tubeMap T i ε) (roundPoint t u) w⟩ :
      TangentBundle (𝓡 4) Space) = shellVector T i (pairLoop k i 1 u) t z := by
  rw [fderiv_tubeMap, h, tubeMap, tubeCoords_roundPoint (k := k) (i := i)]
  rfl

theorem frames_round : frames T (arc i (pairLoop k i 1) univ) =
    {y | ∃ x p, (x ∈ roundTube ∧ IsTubeBasis x p.1 p.2) ∧ pushBasis (tubeMap T i ε) x p = y} := by
  have hπ := Real.two_pi_pos
  have key : ∀ t u α β : ℝ, tubeLinear ε
      !₂[β, -(α * roundPoint t u 2), α * roundPoint t u 1, 0] =
        (α / (2 * Real.pi) * (deriv (pairLoop k i 1) u).1, β,
          (α / (2 * Real.pi)) • (deriv (pairLoop k i 1) u).2) := fun t u α β => by
    rw [(pairLoop_one u).2, tubeLinear_apply]
    refine Prod.ext ?_ (Prod.ext ?_ (Complex.ext ?_ ?_))
    · simp [roundPoint]
      field_simp
      ring
    · simp
    · rw [Complex.smul_re, Complex.ofReal_re]
      simp [roundPoint]
      field_simp
      ring
    · rw [Complex.smul_im, Complex.ofReal_im]
      simp
  ext y
  constructor
  · rintro ⟨_, _, _, ⟨u, -, a, ha, e⟩, t, α, β, γ, δ, hd, rfl⟩
    cases e
    refine ⟨roundPoint t u, (!₂[β, -(α * a * (2 * Real.pi) * roundPoint t u 2),
      α * a * (2 * Real.pi) * roundPoint t u 1, 0], !₂[δ, -(γ * a * (2 * Real.pi) *
        roundPoint t u 2), γ * a * (2 * Real.pi) * roundPoint t u 1, 0]), ⟨roundPoint_mem t u,
      (isTubeBasis_iff (roundPoint_mem t u)).2 ⟨_, _, _, _, ?_, rfl, rfl⟩⟩, ?_⟩
    · nlinarith [mul_pos (mul_pos ha hπ) hd]
    · refine Prod.ext (push_roundPoint t u _ _ ((key t u _ _).trans ?_))
        (push_roundPoint t u _ _ ((key t u _ _).trans ?_)) <;>
      · rw [mul_div_cancel_right₀ _ hπ.ne']
        simp [mul_assoc]
  · rintro ⟨x, p, ⟨hx, hp⟩, rfl⟩
    obtain ⟨t, u, rfl⟩ := exists_roundPoint hx
    obtain ⟨α, β, γ, δ, hd, h1, h2⟩ := (isTubeBasis_iff hx).1 hp
    refine ⟨i, _, _, ⟨u, mem_univ u, 1, one_pos, rfl⟩, t, α / (2 * Real.pi), β,
      γ / (2 * Real.pi), δ, ?_, Prod.ext (push_roundPoint t u _ _ ?_) (push_roundPoint t u _ _ ?_)⟩
    · rw [div_mul_eq_mul_div, mul_div_assoc', ← sub_div]
      exact div_pos hd hπ
    · rw [h1, key]
      simp
    · rw [h2, key]
      simp

theorem normal_round : normal T (arc i (pairLoop k i 1) univ) =
    {y | ∃ x, ∃ _ : Unit, x ∈ roundTube ∧ pushNormal (tubeMap T i 1) x = y} := by
  have key : tubeLinear 1 (fieldLength • EuclideanSpace.single 3 1) = (0, 0, Complex.I) := by
    have := fieldLength_pos.ne'
    rw [tubeLinear_apply]
    refine Prod.ext ?_ (Prod.ext ?_ (Complex.ext ?_ ?_)) <;> simp [this]
  ext y
  constructor
  · rintro ⟨_, _, _, ⟨u, -, a, -, e⟩, t, rfl⟩
    cases e
    exact ⟨roundPoint t u, (), roundPoint_mem t u, push_roundPoint t u _ _ key⟩
  · rintro ⟨x, -, hx, rfl⟩
    obtain ⟨t, u, rfl⟩ := exists_roundPoint hx
    exact ⟨i, _, _, ⟨u, mem_univ u, 1, one_pos, rfl⟩, t, push_roundPoint t u _ _ key⟩

/-- The other sign turns the framing round. -/
theorem pushNormal_opposite {x : Space} (hx : x ∈ roundTube) :
    pushNormal (tubeMap T i (-1)) x = (⟨tubeMap T i 1 x, -fderiv ℝ (tubeMap T i 1) x
      (fieldLength • EuclideanSpace.single 3 1)⟩ : TangentBundle (𝓡 4) Space) := by
  have e : tubeCoords (-1) x = tubeCoords 1 x := by
    rw [tubeCoords, tubeCoords, tubeLinear_apply, tubeLinear_apply, hx.1, mul_zero, mul_zero]
  have e' : tubeLinear (-1) (fieldLength • EuclideanSpace.single 3 1) =
      -tubeLinear 1 (fieldLength • EuclideanSpace.single 3 1) := by
    rw [tubeLinear_apply, tubeLinear_apply]
    refine Prod.ext ?_ (Prod.ext ?_ (Complex.ext ?_ ?_)) <;> simp
    ring
  rw [pushNormal, fderiv_tubeMap, fderiv_tubeMap, e', map_neg, tubeMap, e]
  rfl

end StatementNotions

end
