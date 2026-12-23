/-
The charts of the two crossings of the pictures of two strands.
-/
import Canon.Lemmas.Skein.TwoStrand.PairStrips
import Canon.Lemmas.Skein.Pictures
import Canon.Lemmas.Manifold3.FlatCrossing

/-!
# The charts of the two crossings of the pictures of two strands

The pictures `Skein.TwoStrand.pairSet e₁ e₂` of two strands have a crossing over `u = -1` and a
crossing over `u = 1`.  This file shows that the affine charts `Skein.TwoStrand.crossChart` put
the standard crossing there: they are oriented coordinate balls of `ℝ³`, the two balls are
disjoint and lie in the standard ball, the two bands of the standard crossing are carried to
lengthwise pieces of the strands in the parametrisation `Skein.TwoStrand.orbitStrip`, and inside
each ball the picture is the image of the standard crossing.

## Main results

* `Skein.TwoStrand.isOrientedBall_crossChart`: the chart of a crossing is an oriented coordinate
  ball.
* `Skein.TwoStrand.crossChart_mem_standardBall`, `Skein.TwoStrand.disjoint_image_crossChart`: the
  two balls lie in the standard ball and are disjoint.
* `Skein.TwoStrand.crossChart_neg_one_overStrip`, `Skein.TwoStrand.crossChart_neg_one_underStrip`,
  `Skein.TwoStrand.crossChart_one_overStrip`, `Skein.TwoStrand.crossChart_one_underStrip`: the
  bands of the standard crossing are pieces of the strands.
* `Skein.TwoStrand.pairSet_inter_image_crossChart_neg_one`,
  `Skein.TwoStrand.pairSet_inter_image_crossChart_one`: in the two balls the picture is the
  standard crossing.
-/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace TwoStrand

/-! ### The chart in coordinates -/

/-- The coordinates of the chart of a crossing. -/
theorem crossChart_apply (u₀ σ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    crossChart u₀ σ p k = ![u₀ + (p 0 + σ * p 1) / 8, (p 1 - σ * p 0) / 8, p 2] k := by
  fin_cases k <;> simp [crossChart]

/-- The chart of a crossing is smooth. -/
theorem contDiff_crossChart (u₀ σ : ℝ) : ContDiff ℝ ∞ (crossChart u₀ σ) := by
  rw [contDiff_euclidean]
  intro k
  have h : ∀ j : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p j := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [crossChart_apply]
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    fun_prop
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    fun_prop
  · simpa using h2

/-- The chart of a crossing is injective. -/
theorem crossChart_injective (u₀ : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Function.Injective (crossChart u₀ σ) := by
  intro p q hpq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hpq
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hpq
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hpq
  simp only [crossChart_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
  ext k
  fin_cases k
  · rcases hσ with rfl | rfl <;> simp only [Fin.zero_eta, Fin.isValue] <;> linarith
  · rcases hσ with rfl | rfl <;> simp only [Fin.mk_one, Fin.isValue] <;> linarith
  · exact h2

/-- The derivative of the chart of a crossing. -/
theorem fderiv_crossChart_apply (u₀ σ : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    fderiv ℝ (crossChart u₀ σ) x v k = ![(v 0 + σ * v 1) / 8, (v 1 - σ * v 0) / 8, v 2] k := by
  have hd : DifferentiableAt ℝ (crossChart u₀ σ) x :=
    (contDiff_crossChart u₀ σ).differentiable (by simp) x
  have h1 := ((hasFDerivWithinAt_euclidean (t := univ)).1
    hd.hasFDerivAt.hasFDerivWithinAt k).hasFDerivAt Filter.univ_mem
  have hp : ∀ j : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have e0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => u₀ + (y 0 + σ * y 1) / 8)
      ((8 : ℝ)⁻¹ • ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
        σ • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))) x := by
    have h := (((hp 0).add ((hp 1).const_mul σ)).const_mul (8 : ℝ)⁻¹).const_add u₀
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp only [Pi.add_apply]
    ring
  have e1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => (y 1 - σ * y 0) / 8)
      ((8 : ℝ)⁻¹ • ((EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) -
        σ • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))) x := by
    have h := ((hp 1).sub ((hp 0).const_mul σ)).const_mul (8 : ℝ)⁻¹
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply]
    ring
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => crossChart u₀ σ y k)
      (![(8 : ℝ)⁻¹ • ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
          σ • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)),
        (8 : ℝ)⁻¹ • ((EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) -
          σ • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)),
        (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)] k) x := by
    simp only [crossChart_apply]
    fin_cases k
    · exact e0
    · exact e1
    · exact hp 2
  have h3 := h1.unique h2
  have h4 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h3
  fin_cases k <;> simp at h4 ⊢ <;> rw [h4] <;> ring

/-- The chart of a crossing preserves the standard orientation of `ℝ³`. -/
theorem preserves_crossChart (u₀ : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      (crossChart u₀ σ) := by
  intro x
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have hM : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix
      fun j => fderiv ℝ (crossChart u₀ σ) x (EuclideanSpace.single j (1 : ℝ))) =
      !![1 / 8, σ / 8, 0; -σ / 8, 1 / 8, 0; 0, 0, 1] := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rw [fderiv_crossChart_apply]
    fin_cases i <;> fin_cases j <;> simp
  rw [Module.Basis.det_apply, hM, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.tail_cons, Matrix.head_cons]
  rcases hσ with rfl | rfl <;> norm_num

/-- The chart of a crossing is an oriented coordinate ball of `ℝ³`. -/
theorem isOrientedBall_crossChart (u₀ : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IsOrientedBall (Manifold.Orientation.euclidean 3) (crossChart u₀ σ) :=
  ⟨(contDiff_crossChart u₀ σ).contMDiff, preserves_crossChart u₀ hσ,
    (crossChart_injective u₀ hσ).injOn⟩

/-! ### The two balls -/

/-- The charts of the two crossings map the standard ball into itself. -/
theorem crossChart_mem_standardBall {u₀ σ : ℝ} (hu : |u₀| ≤ 1) (hσ : σ = 1 ∨ σ = -1)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) : crossChart u₀ σ p ∈ standardBall := by
  rw [mem_standardBall_iff] at hp ⊢
  obtain ⟨h0, h1, h2⟩ := hp
  rw [abs_le] at h0 h1 hu
  simp only [crossChart_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  refine ⟨?_, ?_, h2⟩
  · rw [abs_le]
    rcases hσ with rfl | rfl <;> constructor <;> linarith
  · rw [abs_le]
    rcases hσ with rfl | rfl <;> constructor <;> linarith

/-- The first coordinate of a point of the ball of a crossing is within `3/4` of the
crossing. -/
theorem abs_crossChart_zero_sub_le (u₀ : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    |crossChart u₀ σ p 0 - u₀| ≤ 3 / 4 := by
  rw [mem_standardBall_iff] at hp
  obtain ⟨h0, h1, -⟩ := hp
  rw [abs_le] at h0 h1
  simp only [crossChart_apply, Fin.isValue, Matrix.cons_val_zero]
  rw [abs_le]
  rcases hσ with rfl | rfl <;> constructor <;> linarith

/-- The balls of the two crossings are disjoint. -/
theorem disjoint_image_crossChart {σ₁ σ₂ : ℝ} (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1) :
    Disjoint (crossChart (-1) σ₁ '' standardBall) (crossChart 1 σ₂ '' standardBall) := by
  rw [Set.disjoint_left]
  rintro x ⟨p, hp, rfl⟩ ⟨q, hq, hpq⟩
  have h1 := abs_le.1 (abs_crossChart_zero_sub_le (-1) h₁ hp)
  have h2 := abs_le.1 (abs_crossChart_zero_sub_le 1 h₂ hq)
  rw [hpq] at h2
  linarith [h1.2, h2.1]

/-! ### The strands near the crossings -/

/-- Two points of `ℝ³` with equal coordinates are equal. -/
theorem vec3_congr {a b c a' b' c' : ℝ} (h0 : a = a') (h1 : b = b') (h2 : c = c') :
    (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) = !₂[a', b', c'] := by
  rw [h0, h1, h2]

/-- The strand `ς` of a picture in coordinates. -/
theorem pairStrip_zero (e₁ e₂ ς u s : ℝ) :
    pairStrip e₁ e₂ 0 ς (u, s) = !₂[u, ς * profile u + s / 16,
      ς * (e₁ * hill (8 * (u + 1) - ς * s / 4) + e₂ * hill (8 * (u - 1) + ς * s / 4))] := by
  simp [pairStrip, height]

/-- The strand `ς` in the parametrisation with sheared cross-sections. -/
theorem orbitStrip_eq (e₁ e₂ ς u s : ℝ) :
    orbitStrip e₁ e₂ ς (u, s) = pairStrip e₁ e₂ 0 ς (u - ς * slope u * s / 32, s) :=
  rfl

/-- Near `u = -1` the profile is `-u - 1`. -/
theorem profile_near_neg_one {u : ℝ} (h1 : -(29 / 16) ≤ u) (h2 : u ≤ -(3 / 16)) :
    profile u = -u - 1 := by
  have hu : |u| = -u := abs_of_nonpos (by linarith)
  rw [profile_eq_abs (by rw [hu]; linarith) (by rw [hu]; linarith), hu]

/-- Near `u = 1` the profile is `u - 1`. -/
theorem profile_near_one {u : ℝ} (h1 : 3 / 16 ≤ u) (h2 : u ≤ 29 / 16) : profile u = u - 1 := by
  have hu : |u| = u := abs_of_nonneg (by linarith)
  rw [profile_eq_abs (by rw [hu]; linarith) (by rw [hu]; linarith), hu]

/-- Near the crossing over `u = -1` the strand `ς` runs along the line `v = -ς (u + 1)`, over
the hill of sign `ς e₁`. -/
theorem pairStrip_zero_near_neg_one (e₁ e₂ : ℝ) {ς u s : ℝ} (hς : ς = 1 ∨ ς = -1)
    (h1 : -(29 / 16) ≤ u) (h2 : u ≤ -(3 / 16)) (hs : |s| ≤ 1) :
    pairStrip e₁ e₂ 0 ς (u, s) =
      !₂[u, -ς * (u + 1) + s / 16, ς * e₁ * hill (8 * (u + 1) - ς * s / 4)] := by
  have hs' := abs_le.1 hs
  have hh : hill (8 * (u - 1) + ς * s / 4) = 0 := by
    refine hill_of_one_le ?_
    rw [le_abs]
    right
    rcases hς with rfl | rfl <;> linarith
  rw [pairStrip_zero, profile_near_neg_one h1 h2, hh]
  exact vec3_congr rfl (by ring) (by ring)

/-- Near the crossing over `u = 1` the strand `ς` runs along the line `v = ς (u - 1)`, over the
hill of sign `ς e₂`. -/
theorem pairStrip_zero_near_one (e₁ e₂ : ℝ) {ς u s : ℝ} (hς : ς = 1 ∨ ς = -1)
    (h1 : 3 / 16 ≤ u) (h2 : u ≤ 29 / 16) (hs : |s| ≤ 1) :
    pairStrip e₁ e₂ 0 ς (u, s) =
      !₂[u, ς * (u - 1) + s / 16, ς * e₂ * hill (8 * (u - 1) + ς * s / 4)] := by
  have hs' := abs_le.1 hs
  have hh : hill (8 * (u + 1) - ς * s / 4) = 0 := by
    refine hill_of_one_le ?_
    rw [le_abs]
    left
    rcases hς with rfl | rfl <;> linarith
  rw [pairStrip_zero, profile_near_one h1 h2, hh]
  exact vec3_congr rfl (by ring) (by ring)

/-! ### The bands of the standard crossing are pieces of the strands -/

/-- The hill function depends only on the square of its argument. -/
theorem hill_congr_sq {x y : ℝ} (h : x * x = y * y) : hill x = hill y := by
  unfold hill
  rw [h]

/-- The image of the upper band of the standard crossing in coordinates. -/
theorem crossChart_overStrip (u₀ σ t s : ℝ) :
    crossChart u₀ σ (overStrip (t, s)) =
      !₂[u₀ + (t + σ * (s / 4)) / 8, (s / 4 - σ * t) / 8, hill t] := by
  simp only [crossChart, overStrip_apply_zero, overStrip_apply_one, overStrip_apply_two]

/-- The image of the lower band of the standard crossing in coordinates. -/
theorem crossChart_underStrip (u₀ σ t s : ℝ) :
    crossChart u₀ σ (underStrip (t, s)) =
      !₂[u₀ + (s / 4 + σ * t) / 8, (t - σ * (s / 4)) / 8, -hill t] := by
  simp only [crossChart, underStrip_apply_zero, underStrip_apply_one, underStrip_apply_two]

/-- The upper band of the crossing over `u = -1` is a piece of the strand `e₁`. -/
theorem crossChart_neg_one_overStrip {e₁ : ℝ} (h₁ : e₁ = 1 ∨ e₁ = -1) (e₂ : ℝ) {t s : ℝ}
    (ht : t ∈ Icc (-3 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    crossChart (-1) e₁ (overStrip (t, s)) = orbitStrip e₁ e₂ e₁ (-1 + t / 8, s) := by
  have hsl : slope (-1 + t / 8) = -1 :=
    slope_near_neg_one (by linarith [ht.1]) (by linarith [ht.2])
  rw [crossChart_overStrip, orbitStrip_eq, hsl,
    pairStrip_zero_near_neg_one e₁ e₂ h₁ ?_ ?_ (abs_le.2 ⟨hs.1, hs.2⟩)]
  · refine vec3_congr (by ring) ?_ ?_
    · rcases h₁ with rfl | rfl <;> ring
    · rcases h₁ with rfl | rfl <;> norm_num <;> exact hill_congr_sq (by ring)
  · rcases h₁ with rfl | rfl <;> linarith [ht.1, ht.2, hs.1, hs.2]
  · rcases h₁ with rfl | rfl <;> linarith [ht.1, ht.2, hs.1, hs.2]

/-- The lower band of the crossing over `u = -1` is a piece of the strand `-e₁`. -/
theorem crossChart_neg_one_underStrip {e₁ : ℝ} (h₁ : e₁ = 1 ∨ e₁ = -1) (e₂ : ℝ) {t s : ℝ}
    (ht : t ∈ Icc (-3 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    crossChart (-1) e₁ (underStrip (t, s)) =
      orbitStrip e₁ e₂ (-e₁) (-1 + e₁ * t / 8, -e₁ * s) := by
  have hsl : slope (-1 + e₁ * t / 8) = -1 := by
    rcases h₁ with rfl | rfl <;>
      exact slope_near_neg_one (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2])
  have h₁' : -e₁ = 1 ∨ -e₁ = -1 := by
    rcases h₁ with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg 1)
  have hs' : |-e₁ * s| ≤ 1 := by
    rw [abs_le]
    rcases h₁ with rfl | rfl <;> constructor <;> linarith [hs.1, hs.2]
  rw [crossChart_underStrip, orbitStrip_eq, hsl, pairStrip_zero_near_neg_one e₁ e₂ h₁' ?_ ?_ hs']
  · refine vec3_congr ?_ ?_ ?_
    · rcases h₁ with rfl | rfl <;> ring
    · rcases h₁ with rfl | rfl <;> ring
    · rcases h₁ with rfl | rfl <;> norm_num <;> exact hill_congr_sq (by ring)
  · rcases h₁ with rfl | rfl <;> linarith [ht.1, ht.2, hs.1, hs.2]
  · rcases h₁ with rfl | rfl <;> linarith [ht.1, ht.2, hs.1, hs.2]

/-- The upper band of the crossing over `u = 1` is a piece of the strand `e₂`. -/
theorem crossChart_one_overStrip (e₁ : ℝ) {e₂ : ℝ} (h₂ : e₂ = 1 ∨ e₂ = -1) {t s : ℝ}
    (ht : t ∈ Icc (-3 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    crossChart 1 (-e₂) (overStrip (t, s)) = orbitStrip e₁ e₂ e₂ (1 + t / 8, s) := by
  have hsl : slope (1 + t / 8) = 1 := slope_near_one (by linarith [ht.1]) (by linarith [ht.2])
  rw [crossChart_overStrip, orbitStrip_eq, hsl,
    pairStrip_zero_near_one e₁ e₂ h₂ ?_ ?_ (abs_le.2 ⟨hs.1, hs.2⟩)]
  · refine vec3_congr (by ring) ?_ ?_
    · rcases h₂ with rfl | rfl <;> ring
    · rcases h₂ with rfl | rfl <;> norm_num <;> exact hill_congr_sq (by ring)
  · rcases h₂ with rfl | rfl <;> linarith [ht.1, ht.2, hs.1, hs.2]
  · rcases h₂ with rfl | rfl <;> linarith [ht.1, ht.2, hs.1, hs.2]

/-- The lower band of the crossing over `u = 1` is a piece of the strand `-e₂`. -/
theorem crossChart_one_underStrip (e₁ : ℝ) {e₂ : ℝ} (h₂ : e₂ = 1 ∨ e₂ = -1) {t s : ℝ}
    (ht : t ∈ Icc (-3 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    crossChart 1 (-e₂) (underStrip (t, s)) =
      orbitStrip e₁ e₂ (-e₂) (1 - e₂ * t / 8, e₂ * s) := by
  have hsl : slope (1 - e₂ * t / 8) = 1 := by
    rcases h₂ with rfl | rfl <;>
      exact slope_near_one (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2])
  have h₂' : -e₂ = 1 ∨ -e₂ = -1 := by
    rcases h₂ with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg 1)
  have hs' : |e₂ * s| ≤ 1 := by
    rw [abs_le]
    rcases h₂ with rfl | rfl <;> constructor <;> linarith [hs.1, hs.2]
  rw [crossChart_underStrip, orbitStrip_eq, hsl, pairStrip_zero_near_one e₁ e₂ h₂' ?_ ?_ hs']
  · refine vec3_congr ?_ ?_ ?_
    · rcases h₂ with rfl | rfl <;> ring
    · rcases h₂ with rfl | rfl <;> ring
    · rcases h₂ with rfl | rfl <;> norm_num <;> exact hill_congr_sq (by ring)
  · rcases h₂ with rfl | rfl <;> linarith [ht.1, ht.2, hs.1, hs.2]
  · rcases h₂ with rfl | rfl <;> linarith [ht.1, ht.2, hs.1, hs.2]

/-! ### The picture in the two balls -/

/-- A point of a strand in the sheared parametrisation lies in the picture. -/
theorem orbitStrip_mem_pairSet (e₁ e₂ : ℝ) {ς u s : ℝ} (hς : ς = 1 ∨ ς = -1)
    (hu : u - ς * slope u * s / 32 ∈ Icc (-3 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    orbitStrip e₁ e₂ ς (u, s) ∈ pairSet e₁ e₂ := by
  rw [orbitStrip_eq]
  rcases hς with rfl | rfl
  · exact Or.inl ⟨_, ⟨hu, hs⟩, rfl⟩
  · exact Or.inr ⟨_, ⟨hu, hs⟩, rfl⟩

/-- A point of the picture is a point of one of its two strands. -/
theorem exists_of_mem_pairSet {e₁ e₂ : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ pairSet e₁ e₂) :
    ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ ∃ u s : ℝ, u ∈ Icc (-3 : ℝ) 3 ∧ s ∈ Icc (-1 : ℝ) 1 ∧
      pairStrip e₁ e₂ 0 ς (u, s) = x := by
  rcases hx with ⟨⟨u, s⟩, ⟨hu, hs⟩, h⟩ | ⟨⟨u, s⟩, ⟨hu, hs⟩, h⟩
  · exact ⟨1, Or.inl rfl, u, s, hu, hs, h⟩
  · exact ⟨-1, Or.inr rfl, u, s, hu, hs, h⟩

/-- In the ball of the crossing over `u = -1` the picture is the standard crossing. -/
theorem pairSet_inter_image_crossChart_neg_one {e₁ : ℝ} (h₁ : e₁ = 1 ∨ e₁ = -1) (e₂ : ℝ) :
    pairSet e₁ e₂ ∩ crossChart (-1) e₁ '' standardBall =
      crossChart (-1) e₁ '' (crossingTangle ∩ standardBall) := by
  ext x
  constructor
  · rintro ⟨hx, p, hp, rfl⟩
    refine ⟨p, ⟨?_, hp⟩, rfl⟩
    have hb := abs_le.1 (abs_crossChart_zero_sub_le (-1) h₁ hp)
    obtain ⟨ς, hς, u, s, -, hs, hq⟩ := exists_of_mem_pairSet hx
    have c0 : u = crossChart (-1) e₁ p 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hq
    rw [pairStrip_zero_near_neg_one e₁ e₂ hς (by linarith [hb.1]) (by linarith [hb.2])
      (abs_le.2 ⟨hs.1, hs.2⟩)] at hq
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 8 * (u + 1) - ς * s / 4 := ⟨_, rfl⟩
    rw [← hw] at hq
    have c0 : u = -1 + (p 0 + e₁ * p 1) / 8 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hq
    have c1 : -ς * (u + 1) + s / 16 = (p 1 - e₁ * p 0) / 8 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hq
    have c2 : ς * e₁ * hill w = p 2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hq
    rcases h₁ with rfl | rfl <;> rcases hς with rfl | rfl
    · have hw' : w = p 0 := by linarith
      refine Or.inl ⟨abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      rw [← c2, hw']
      ring
    · have hw' : w = p 1 := by linarith
      refine Or.inr ⟨abs_le.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
      rw [← c2, hw']
      ring
    · have hw' : w = -p 1 := by linarith
      refine Or.inr ⟨abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      rw [← c2, hw', hill_neg]
      ring
    · have hw' : w = p 0 := by linarith
      refine Or.inl ⟨abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      rw [← c2, hw']
      ring
  · rintro ⟨p, hp, rfl⟩
    refine ⟨?_, p, hp.2, rfl⟩
    rw [crossingTangle_inter_standardBall] at hp
    have h₁' : -e₁ = 1 ∨ -e₁ = -1 := by
      rcases h₁ with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg 1)
    rcases hp with ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩ | ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    · rw [crossChart_neg_one_overStrip h₁ e₂ ht hs]
      refine orbitStrip_mem_pairSet e₁ e₂ h₁ ?_ hs
      rw [slope_near_neg_one (by linarith [ht.1]) (by linarith [ht.2])]
      rcases h₁ with rfl | rfl <;> constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
    · rw [crossChart_neg_one_underStrip h₁ e₂ ht hs]
      have hsl : slope (-1 + e₁ * t / 8) = -1 := by
        rcases h₁ with rfl | rfl <;>
          exact slope_near_neg_one (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2])
      refine orbitStrip_mem_pairSet e₁ e₂ h₁' ?_ ?_
      · rw [hsl]
        rcases h₁ with rfl | rfl <;> constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
      · rcases h₁ with rfl | rfl <;> constructor <;> linarith [hs.1, hs.2]

/-- In the ball of the crossing over `u = 1` the picture is the standard crossing. -/
theorem pairSet_inter_image_crossChart_one (e₁ : ℝ) {e₂ : ℝ} (h₂ : e₂ = 1 ∨ e₂ = -1) :
    pairSet e₁ e₂ ∩ crossChart 1 (-e₂) '' standardBall =
      crossChart 1 (-e₂) '' (crossingTangle ∩ standardBall) := by
  have h₂' : -e₂ = 1 ∨ -e₂ = -1 := by
    rcases h₂ with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg 1)
  ext x
  constructor
  · rintro ⟨hx, p, hp, rfl⟩
    refine ⟨p, ⟨?_, hp⟩, rfl⟩
    have hb := abs_le.1 (abs_crossChart_zero_sub_le 1 h₂' hp)
    obtain ⟨ς, hς, u, s, -, hs, hq⟩ := exists_of_mem_pairSet hx
    have c0 : u = crossChart 1 (-e₂) p 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hq
    rw [pairStrip_zero_near_one e₁ e₂ hς (by linarith [hb.1]) (by linarith [hb.2])
      (abs_le.2 ⟨hs.1, hs.2⟩)] at hq
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 8 * (u - 1) + ς * s / 4 := ⟨_, rfl⟩
    rw [← hw] at hq
    have c0 : u = 1 + (p 0 + -e₂ * p 1) / 8 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hq
    have c1 : ς * (u - 1) + s / 16 = (p 1 - -e₂ * p 0) / 8 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hq
    have c2 : ς * e₂ * hill w = p 2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hq
    rcases h₂ with rfl | rfl <;> rcases hς with rfl | rfl
    · have hw' : w = p 0 := by linarith
      refine Or.inl ⟨abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      rw [← c2, hw']
      ring
    · have hw' : w = -p 1 := by linarith
      refine Or.inr ⟨abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      rw [← c2, hw', hill_neg]
      ring
    · have hw' : w = p 1 := by linarith
      refine Or.inr ⟨abs_le.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
      rw [← c2, hw']
      ring
    · have hw' : w = p 0 := by linarith
      refine Or.inl ⟨abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      rw [← c2, hw']
      ring
  · rintro ⟨p, hp, rfl⟩
    refine ⟨?_, p, hp.2, rfl⟩
    rw [crossingTangle_inter_standardBall] at hp
    rcases hp with ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩ | ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    · rw [crossChart_one_overStrip e₁ h₂ ht hs]
      refine orbitStrip_mem_pairSet e₁ e₂ h₂ ?_ hs
      rw [slope_near_one (by linarith [ht.1]) (by linarith [ht.2])]
      rcases h₂ with rfl | rfl <;> constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
    · rw [crossChart_one_underStrip e₁ h₂ ht hs]
      have hsl : slope (1 - e₂ * t / 8) = 1 := by
        rcases h₂ with rfl | rfl <;>
          exact slope_near_one (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2])
      refine orbitStrip_mem_pairSet e₁ e₂ h₂' ?_ ?_
      · rw [hsl]
        rcases h₂ with rfl | rfl <;> constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
      · rcases h₂ with rfl | rfl <;> constructor <;> linarith [hs.1, hs.2]

end TwoStrand

end Skein
