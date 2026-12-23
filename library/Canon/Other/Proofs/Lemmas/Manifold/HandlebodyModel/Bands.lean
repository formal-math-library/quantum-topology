import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Blend
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyModel.Solid
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.ConeGerms
import Canon.Other.Proofs.Lemmas.Topology.RayHomeomorph

/-!
# The bands of the walls as cone germs

The band of a wall, spread along the rays, parametrises space by a local diffeomorphism about
every point. No ray meets the bands twice, and the two walls of a slot have opposite orientations
when both are run upwards.

## Main definitions

* `HandlebodyModel.bandSign`, `HandlebodyModel.bandGerm`: the walls and their germs.

## Main results

* `HandlebodyModel.isConeGerm_bandGerm`, `HandlebodyModel.preservesOrientationAt_bandGerm`;
* `HandlebodyModel.sidePoint_ray`: distinct points of the bands lie on distinct rays.
-/

noncomputable section

open Set Metric Real
open scoped Manifold ContDiff Topology

namespace Canon

/-- A map of space with negative determinant carries the opposite of the standard orientation to
the standard one. -/
theorem preservesOrientationAt_neg_standard_of_det_neg
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {y : EuclideanSpace ℝ (Fin 3)}
    (h : LinearMap.det (fderiv ℝ f y).toLinearMap < 0) :
    PreservesOrientationAt (ManifoldOrientation.ofVectorSpace (-euclideanOrientation 3))
      (standardOrientation 3) f y := by
  have hb : Function.Bijective (differential (𝓡 3) (𝓡 3) f y) := by
    rw [Skein.Closure.differential_eq_fderiv]
    exact (LinearMap.equivOfDetNeZero _ h.ne).bijective
  have e : ManifoldOrientation.ofVectorSpace (-euclideanOrientation 3) =
      -standardOrientation 3 := by ext x; rfl
  rw [e, preservesOrientationAt_neg_left_iff]
  exact (preservesOrientationAt_or_neg hb).resolve_left fun hp =>
    (GraphSplitting.preservesOrientationAt_iff_det_pos.1 hp).not_gt h

namespace HandlebodyModel

variable {g : ℕ}

/-- The sign of a wall: one for the right wall. -/
def bandSign (b : Bool) : ℝ := if b then 1 else -1

theorem abs_bandSign (b : Bool) : |bandSign b| = 1 := by cases b <;> simp [bandSign]

/-- The first coordinate of the point of the band of a wall at the place `a`. -/
def bandX (j : Fin g) (b : Bool) (a : ℝ) : ℝ :=
  centre j + bandSign b * (1 + lean g * (highEnd j (bandSign b) / 2 * (1 + a)))

/-- How fast the band of a wall runs. -/
def bandSlope (j : Fin g) (b : Bool) : ℝ :=
  bandSign b * (lean g * (highEnd j (bandSign b) / 2))

theorem bandX_eq (j : Fin g) (b : Bool) (a : ℝ) :
    bandX j b a = bandX j b 0 + bandSlope j b * a := by
  simp only [bandX, bandSlope]; ring

theorem highEnd_bandSign_pos (j : Fin g) (b : Bool) : 0 < highEnd j (bandSign b) := by
  linarith [three_halves_le_highEnd j (abs_bandSign b).le]

theorem bandSlope_ne_zero (j : Fin g) (b : Bool) : bandSlope j b ≠ 0 := by
  have := highEnd_bandSign_pos j b
  have := lean_pos (g := g)
  exact mul_ne_zero (fun e => by simpa [e] using abs_bandSign b) (by positivity)

/-- The bands out to the parameter seven quarters lie beside their holes, inside the circle. -/
theorem bandX_bounds (j : Fin g) (b : Bool) {a : ℝ} (ha : |a| < 7 / 4) :
    (0 < bandSign b * (bandX j b a - centre j) ∧ bandSign b * (bandX j b a - centre j) < 3 / 2) ∧
      |bandX j b a| < radius g := by
  obtain ⟨a1, a2⟩ := abs_lt.1 ha
  have hs : bandSign b * bandSign b = 1 := by
    rw [← abs_mul_abs_self, abs_bandSign, one_mul]
  have hw := lean_mul_le (highEnd_le_radius j (abs_bandSign b).le)
  have hw0 := mul_pos (lean_pos (g := g)) (highEnd_bandSign_pos j b)
  have e : bandSign b * (bandX j b a - centre j) =
      1 + lean g * highEnd j (bandSign b) / 2 * (1 + a) := by
    rw [bandX, add_sub_cancel_left, ← mul_assoc, hs]; ring
  have h1 : 0 < 1 + lean g * highEnd j (bandSign b) / 2 * (1 + a) := by nlinarith
  have h2 : 1 + lean g * highEnd j (bandSign b) / 2 * (1 + a) < 3 / 2 := by nlinarith
  refine ⟨⟨e ▸ h1, e ▸ h2⟩, ?_⟩
  have habs : |bandX j b a - centre j| < 3 / 2 := by
    rw [← one_mul |bandX j b a - centre j|, ← abs_bandSign b, ← abs_mul, e, abs_of_pos h1]
    exact h2
  obtain ⟨h3, h4⟩ := centre_bounds j
  obtain ⟨u1, u2⟩ := abs_lt.1 habs
  exact abs_lt.2 ⟨by linarith, by linarith⟩

theorem bandX_injective {i j : Fin g} {b b' : Bool} {a a' : ℝ} (ha : |a| < 7 / 4)
    (ha' : |a'| < 7 / 4) (h : bandX i b a = bandX j b' a') : i = j ∧ b = b' ∧ a = a' := by
  obtain ⟨⟨p1, p2⟩, -⟩ := bandX_bounds i b ha
  obtain ⟨⟨q1, q2⟩, -⟩ := bandX_bounds j b' ha'
  rw [← h] at q1 q2
  obtain rfl : i = j := by
    by_contra hne
    have := three_le_abs_centre_sub hne
    cases b <;> cases b' <;> simp [bandSign] at p1 p2 q1 q2 <;>
      rcases le_abs.1 this with h | h <;> linarith
  obtain rfl : b = b' := by
    cases b <;> cases b' <;> first
      | rfl
      | (simp [bandSign] at p1 q1; linarith)
  refine ⟨rfl, rfl, mul_left_cancel₀ (bandSlope_ne_zero i b) ?_⟩
  rw [bandX_eq i b a, bandX_eq i b a'] at h
  linarith

theorem sidePoint_bandSign (j : Fin g) (b : Bool) (u : EuclideanSpace ℝ (Fin 2)) :
    sidePoint j (bandSign b) u = !₂[bandX j b (u 0), topEdge g (bandX j b (u 0)), u 1] := rfl

theorem topEdge_bandX_pos (j : Fin g) (b : Bool) {a : ℝ} (ha : |a| < 7 / 4) :
    0 < topEdge g (bandX j b a) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (bandX_bounds j b ha).2
  exact sqrt_pos.2 (by nlinarith)

theorem abs_coord_zero_lt {u : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ} (hu : ‖u‖ < ρ) : |u 0| < ρ :=
  lt_of_le_of_lt (PiLp.norm_apply_le u 0) hu

/-- No ray meets the bands twice. -/
theorem sidePoint_ray {i j : Fin g} {b b' : Bool} {u u' : EuclideanSpace ℝ (Fin 2)} {a : ℝ}
    (ha : 0 < a) (hu : ‖u‖ < 7 / 4) (hu' : ‖u'‖ < 7 / 4)
    (h : sidePoint i (bandSign b) u = a • sidePoint j (bandSign b') u') :
    i = j ∧ b = b' ∧ u = u' := by
  rw [sidePoint_bandSign, sidePoint_bandSign] at h
  have h0 : bandX i b (u 0) = a * bandX j b' (u' 0) := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 : topEdge g (bandX i b (u 0)) = a * topEdge g (bandX j b' (u' 0)) := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 : u 1 = a * u' 1 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  have hx := (abs_lt.1 (bandX_bounds i b (abs_coord_zero_lt hu)).2)
  have hx' := (abs_lt.1 (bandX_bounds j b' (abs_coord_zero_lt hu')).2)
  have e1 : topEdge g (bandX i b (u 0)) ^ 2 = radius g ^ 2 - bandX i b (u 0) ^ 2 :=
    sq_sqrt (by nlinarith)
  have e2 : topEdge g (bandX j b' (u' 0)) ^ 2 = radius g ^ 2 - bandX j b' (u' 0) ^ 2 :=
    sq_sqrt (by nlinarith)
  rw [h1, h0] at e1
  have hsq : a ^ 2 * radius g ^ 2 = radius g ^ 2 := by linear_combination e1 - a ^ 2 * e2
  have ha1 : a = 1 := by
    have := mul_right_cancel₀ (pow_ne_zero 2 radius_pos.ne') (hsq.trans (one_mul _).symm)
    nlinarith
  rw [ha1, one_mul] at h0 h2
  obtain ⟨rfl, rfl, e⟩ := bandX_injective (abs_coord_zero_lt hu) (abs_coord_zero_lt hu') h0
  refine ⟨rfl, rfl, ?_⟩
  ext l
  fin_cases l
  exacts [e, h2]

theorem sidePoint_ne_zero (j : Fin g) (b : Bool) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ < 7 / 4) : sidePoint j (bandSign b) u ≠ 0 := fun h => by
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  rw [sidePoint_bandSign] at h1
  simp at h1
  exact (topEdge_bandX_pos j b (abs_coord_zero_lt hu)).ne' h1

theorem continuous_sidePoint (j : Fin g) (s : ℝ) : Continuous (sidePoint j s) := by
  have h := continuous_topEdge (g := g)
  unfold sidePoint
  fun_prop

/-- The band of a wall spread along the rays. -/
def bandGerm (j : Fin g) (b : Bool) (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  exp (z 0) • sidePoint j (bandSign b) (Cone.planeProj z)

theorem bandGerm_eq (j : Fin g) (b : Bool) (z : EuclideanSpace ℝ (Fin 3)) :
    bandGerm j b z = !₂[exp (z 0) * bandX j b (z 1), exp (z 0) * topEdge g (bandX j b (z 1)),
      exp (z 0) * z 2] := by
  rw [bandGerm, sidePoint_bandSign]
  ext l
  fin_cases l <;> simp

theorem isConeGerm_bandGerm (j : Fin g) (b : Bool) : Cone.IsConeGerm (bandGerm j b) := by
  have hp : ∀ l, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 3) => z l := fun l =>
    (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff
  have hR := radius_pos (g := g)
  refine ⟨?_, ?_, Filter.Eventually.of_forall fun z => ?_⟩
  · let lam : EuclideanSpace ℝ (Fin 3) → ℝ := fun v => √(v 0 ^ 2 + v 1 ^ 2) / radius g
    have hlampos : ∀ v : EuclideanSpace ℝ (Fin 3), 0 < v 1 → 0 < lam v := fun v hv =>
      div_pos (sqrt_pos.2 (by positivity)) hR
    have hX : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 3) => bandX j b (z 1) := by
      simp only [bandX]
      exact contDiff_const.add (contDiff_const.mul (contDiff_const.add
        (contDiff_const.mul (contDiff_const.mul (contDiff_const.add (hp 1))))))
    let Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) ∞ :=
      { toFun := bandGerm j b
        invFun := fun v => !₂[log (lam v), (v 0 / lam v - bandX j b 0) / bandSlope j b, v 2 / lam v]
        source := {z | |bandX j b (z 1)| < radius g}
        target := {v | 0 < v 1}
        map_source' := fun z hz => by
          rw [mem_ofPred_eq, bandGerm_eq]
          obtain ⟨h1, h2⟩ := abs_lt.1 (show |bandX j b (z 1)| < radius g from hz)
          simpa [topEdge] using mul_pos (exp_pos (z 0)) (sqrt_pos.2
            (show 0 < radius g ^ 2 - bandX j b (z 1) ^ 2 by nlinarith))
        map_target' := fun v hv => by
          have hl := hlampos v hv
          rw [mem_ofPred_eq]
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [bandX_eq, mul_div_cancel₀ _ (bandSlope_ne_zero j b), add_sub_cancel, abs_div,
            abs_of_pos hl, div_lt_iff₀ hl]
          have : radius g * lam v = √(v 0 ^ 2 + v 1 ^ 2) := mul_div_cancel₀ _ hR.ne'
          rw [this, lt_sqrt (abs_nonneg _), sq_abs]
          nlinarith [show 0 < v 1 from hv]
        left_inv' := fun z hz => by
          obtain ⟨h1, h2⟩ := abs_lt.1 (show |bandX j b (z 1)| < radius g from hz)
          have e : lam (bandGerm j b z) = exp (z 0) := by
            simp only [lam, bandGerm_eq]
            simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
            rw [show (exp (z 0) * bandX j b (z 1)) ^ 2 + (exp (z 0) *
                topEdge g (bandX j b (z 1))) ^ 2 = (exp (z 0) * radius g) ^ 2 by
              simp only [topEdge, mul_pow, sq_sqrt (show 0 ≤ radius g ^ 2 - bandX j b (z 1) ^ 2 by
                nlinarith)]
              ring, sqrt_sq (by positivity), mul_div_cancel_right₀ _ hR.ne']
          have h0 : bandX j b (z 1) - bandX j b 0 = bandSlope j b * z 1 := by
            rw [bandX_eq j b (z 1)]; ring
          rw [bandGerm_eq] at e
          ext l
          fin_cases l <;> simp [e, bandGerm_eq, exp_ne_zero, h0, bandSlope_ne_zero]
        right_inv' := fun v hv => by
          have hl := hlampos v hv
          have hX' : bandX j b ((v 0 / lam v - bandX j b 0) / bandSlope j b) = v 0 / lam v := by
            rw [bandX_eq, mul_div_cancel₀ _ (bandSlope_ne_zero j b), add_sub_cancel]
          have htop : lam v * topEdge g (v 0 / lam v) = v 1 := by
            have e : lam v ^ 2 * radius g ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
              rw [← mul_pow, div_mul_cancel₀ _ hR.ne', sq_sqrt (by positivity)]
            rw [topEdge, ← sqrt_sq hl.le, ← sqrt_mul (sq_nonneg _), sqrt_sq hl.le,
              show lam v ^ 2 * (radius g ^ 2 - (v 0 / lam v) ^ 2) = v 1 ^ 2 by
                field_simp
                linarith, sqrt_sq (le_of_lt hv)]
          ext l
          fin_cases l <;>
            simp [bandGerm_eq, exp_log hl, hX', htop, mul_div_cancel₀ _ hl.ne']
        open_source := isOpen_lt hX.continuous.abs continuous_const
        open_target := isOpen_lt continuous_const (hp 1).continuous
        contMDiffOn_toFun := fun z hz => by
          obtain ⟨h1, h2⟩ := abs_lt.1 (show |bandX j b (z 1)| < radius g from hz)
          refine ContMDiffAt.contMDiffWithinAt (contMDiffAt_iff_contDiffAt.2 ?_)
          rw [funext (bandGerm_eq j b)]
          refine (contDiffAt_piLp 2).2 fun l => ?_
          fin_cases l
          exacts [((hp 0).exp.mul hX).contDiffAt,
            (hp 0).exp.contDiffAt.mul ((contDiffAt_const.sub (hX.contDiffAt.pow 2)).sqrt
              (ne_of_gt (by nlinarith))),
            ((hp 0).exp.mul (hp 2)).contDiffAt]
        contMDiffOn_invFun := fun v hv => by
          have hl := hlampos v hv
          have hlam : ContDiffAt ℝ ∞ lam v :=
            (((hp 0).pow 2).add ((hp 1).pow 2)).contDiffAt.sqrt
              (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hv 2))) |>.div_const _
          refine ContMDiffAt.contMDiffWithinAt (contMDiffAt_iff_contDiffAt.2 ?_)
          refine (contDiffAt_piLp 2).2 fun l => ?_
          fin_cases l
          exacts [hlam.log hl.ne',
            (((hp 0).contDiffAt.div hlam hl.ne').sub contDiffAt_const).div_const _,
            (hp 2).contDiffAt.div hlam hl.ne'] }
    refine ⟨Φ, ?_, fun _ _ => rfl⟩
    change |bandX j b ((0 : EuclideanSpace ℝ (Fin 3)) 1)| < radius g
    exact (bandX_bounds j b (by simp)).2
  · change bandGerm j b 0 2 < ‖bandGerm j b 0‖
    have hne : bandGerm j b 0 ≠ 0 := by
      rw [bandGerm, map_zero, show exp ((0 : EuclideanSpace ℝ (Fin 3)) 0) = 1 by simp, one_smul]
      exact sidePoint_ne_zero j b (by simp)
    have h2 : bandGerm j b 0 2 = 0 := by simp [bandGerm_eq]
    rw [h2]
    exact norm_pos_iff.2 hne
  · simp [bandGerm]

/-- A wall run upwards is positive exactly for the left one. -/
theorem preservesOrientationAt_bandGerm (j : Fin g) (b : Bool) :
    PreservesOrientationAt (ManifoldOrientation.ofVectorSpace
      (if b then -euclideanOrientation 3 else euclideanOrientation 3))
      (standardOrientation 3) (bandGerm j b) 0 := by
  set x := bandX j b 0
  have hx := (bandX_bounds j b (a := 0) (by simp)).2
  have htop := topEdge_bandX_pos j b (a := 0) (by simp)
  let pr : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun l => EuclideanSpace.proj (𝕜 := ℝ) l
  have hd : HasFDerivAt (bandGerm j b)
      (PiLp.continuousLinearEquiv 2 ℝ _ |>.symm.toContinuousLinearMap
      |>.comp (ContinuousLinearMap.pi ![x • pr 0 + bandSlope j b • pr 1,
        topEdge g x • pr 0 + (-(x * bandSlope j b) / topEdge g x) • pr 1, pr 2])) 0 := by
    rw [funext (bandGerm_eq j b)]
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp 0
      (f := fun z : EuclideanSpace ℝ (Fin 3) => ![exp (z 0) * bandX j b (z 1),
        exp (z 0) * topEdge g (bandX j b (z 1)), exp (z 0) * z 2]) (hasFDerivAt_pi.2 fun l => ?_)
    have he : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => exp (z 0)) (pr 0) 0 := by
      simpa [pr] using ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := 0)).exp
    have hX : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => bandX j b (z 1))
        (bandSlope j b • pr 1) 0 := by
      rw [show (fun z : EuclideanSpace ℝ (Fin 3) => bandX j b (z 1)) =
        fun z => bandX j b 0 + bandSlope j b * z 1 from funext fun z => bandX_eq j b (z 1)]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.const_mul _).const_add _
    have hT : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => topEdge g (bandX j b (z 1)))
        ((-(x * bandSlope j b) / topEdge g x) • pr 1) 0 := by
      have h := ((hX.pow 2).const_sub (radius g ^ 2)).sqrt (by
        simp; nlinarith [abs_lt.1 hx])
      refine h.congr_fderiv ?_
      ext v
      simp [x, topEdge, pr]
      ring
    fin_cases l
    · exact (he.mul hX).congr_fderiv (by ext v; simp [x, pr]; ring)
    · exact (he.mul hT).congr_fderiv (by ext v; simp [x, pr]; ring)
    · exact (he.mul (pr 2).hasFDerivAt).congr_fderiv (by ext v; simp [pr])
  have hdet : LinearMap.det (fderiv ℝ (bandGerm j b) 0).toLinearMap =
      -(bandSlope j b * radius g ^ 2 / topEdge g x) := by
    rw [hd.fderiv, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, pr]
    have h2 : topEdge g x ^ 2 = radius g ^ 2 - x ^ 2 := sq_sqrt (by nlinarith [abs_lt.1 hx])
    field_simp
    rw [h2]
    ring
  have hk : 0 < lean g * (highEnd j (bandSign b) / 2) := by
    have := highEnd_bandSign_pos j b
    have := lean_pos (g := g)
    positivity
  cases b
  · refine GraphSplitting.preservesOrientationAt_iff_det_pos.2 ?_
    rw [hdet, neg_pos, bandSlope]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by simp [bandSign]) hk) (pow_pos radius_pos 2)) htop
  · refine preservesOrientationAt_neg_standard_of_det_neg ?_
    rw [hdet, neg_neg_iff_pos, bandSlope]
    exact div_pos (mul_pos (mul_pos (by simp [bandSign]) hk) (pow_pos radius_pos 2)) htop

/-- The larger of the absolute coordinates. -/
def squareGauge (u : EuclideanSpace ℝ (Fin 2)) : ℝ := max |u 0| |u 1|

theorem continuous_squareGauge : Continuous squareGauge := by unfold squareGauge; fun_prop

theorem squareGauge_smul {a : ℝ} (ha : 0 ≤ a) (u : EuclideanSpace ℝ (Fin 2)) :
    squareGauge (a • u) = a * squareGauge u := by
  simp [squareGauge, abs_mul, abs_of_nonneg ha, mul_max_of_nonneg _ _ ha]

theorem squareGauge_pos {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) : 0 < squareGauge u := by
  by_contra h
  obtain ⟨h0, h1⟩ := max_le_iff.1 (not_lt.1 h)
  refine hu ?_
  ext l
  fin_cases l <;> simp [abs_nonpos_iff.1 h0, abs_nonpos_iff.1 h1]

theorem norm_lt_of_squareGauge_le {u : EuclideanSpace ℝ (Fin 2)} (hu : squareGauge u ≤ 1) :
    ‖u‖ < 3 / 2 := by
  obtain ⟨h0, h1⟩ := max_le_iff.1 hu
  rw [← sq_lt_sq₀ (norm_nonneg u) (by norm_num), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  nlinarith [(sq_le_one_iff_abs_le_one _).2 h0, (sq_le_one_iff_abs_le_one _).2 h1]

/-- A homeomorphism of the plane carrying the square radially onto the disc of radius `ε`, fixing
everything from the length three halves on. -/
theorem exists_square_squeeze {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 3 / 2) :
    ∃ k : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      (∀ u, squareGauge u ≤ 1 → k u = (ε * (squareGauge u / ‖u‖)) • u) ∧
      ∀ u, 3 / 2 ≤ ‖u‖ → k u = u := by
  obtain ⟨k, h1, h2⟩ := exists_homeomorph_rays (p := squareGauge)
    (τ := fun u => ε * squareGauge u) (L := 3 / 2) continuous_squareGauge
    (fun a u ha => squareGauge_smul ha u) (fun u => squareGauge_pos)
    (fun u => norm_lt_of_squareGauge_le)
    (continuous_const.mul continuous_squareGauge).continuousOn (by simp [squareGauge])
    (fun u hu => (mul_le_of_le_one_right hε.le hu).trans_lt hε1)
    fun u a ha ha1 _ hu => by
      simp only [squareGauge_smul ha]
      exact mul_lt_mul_of_pos_left (mul_lt_of_lt_one_left (squareGauge_pos hu) ha1) hε
  exact ⟨k, fun u hu => by rw [h1 u hu, mul_div_assoc], h2⟩

end HandlebodyModel

end Canon
