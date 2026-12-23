/-
A frame of the three-sphere for the Reeb flow of an ellipsoid.
-/
import Canon.Lemmas.Manifold3.CliffordChart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CutInverse
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SphereVector

/-!
# The frame of an ellipsoid

The planes of the contact form of an ellipsoid on the three-sphere are trivial. We choose a frame
that is invariant under the flow up to rotations of the plane, and standard near both closed orbits.

## Main definition

* `SeibergWitten.HeegaardPlug.toricFrame`: the Reeb field and a frame of the planes.

## Main results

* `SeibergWitten.HeegaardPlug.isPositiveFrame_toricFrame`: this is a positive frame.
* `SeibergWitten.HeegaardPlug.extDeriv_toricForm_toricFrame`: the area of the planes.
-/

open Complex Manifold Metric Module Set Topology
open scoped ComplexConjugate ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The space `ℝ⁴`. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {T : ℝ} {z w : ℂ} {x : sphere (0 : E4) 1}

/-- The first coordinate of the vector `v` of the plane at the point `(z, w)`, before it is scaled.
The second one is that at `(w, z)` with the other sign. -/
def turn (z w v : ℂ) : ℂ :=
  conj w * v + w * (cutInv (‖w‖ ^ 2) * conj w ^ 2 * v + cutInv (‖z‖ ^ 2) * z ^ 2 * conj v)

/-- The complex coordinates of a vector at the point `p`: `c` times the Reeb field, and the vector
`v` of the plane. -/
def framePair (T : ℝ) (p : ℂ × ℂ) (c : ℝ) (v : ℂ) : ℂ × ℂ :=
  let r : ℝ := √(π / frameArea T (‖p.1‖ ^ 2) (‖p.2‖ ^ 2)) / 2
  (2 * π * c * I * p.1 + r * turn p.1 p.2 v, 2 * π * c / T * I * p.2 - r * turn p.2 p.1 v)

private theorem re_conj_mul_turn (z w v : ℂ) :
    (conj z * turn z w v).re = (conj w * turn w z v).re := by
  simp only [turn]
  generalize cutInv (‖z‖ ^ 2) = f
  generalize cutInv (‖w‖ ^ 2) = g
  simp [pow_two]
  ring

private theorem im_conj_turn_mul (z w v v' : ℂ) : (conj (turn z w v) * turn z w v').im =
    (1 + cutInv (‖z‖ ^ 2) * ‖z‖ ^ 2 + cutInv (‖w‖ ^ 2) * ‖w‖ ^ 2) *
      (1 + cutInv (‖w‖ ^ 2) * ‖w‖ ^ 2 - cutInv (‖z‖ ^ 2) * ‖z‖ ^ 2) * ‖w‖ ^ 2 *
        (conj v * v').im := by
  simp only [turn]
  generalize cutInv (‖z‖ ^ 2) = f
  generalize cutInv (‖w‖ ^ 2) = g
  simp only [Complex.sq_norm, normSq_apply]
  simp [pow_two]
  ring

private theorem re_framePair (T : ℝ) (z w : ℂ) (c : ℝ) (v : ℂ) :
    (conj z * (framePair T (z, w) c v).1).re + (conj w * (framePair T (z, w) c v).2).re = 0 := by
  have h := re_conj_mul_turn z w v
  simp only [framePair]
  generalize √(π / frameArea T (‖z‖ ^ 2) (‖w‖ ^ 2)) / 2 = r
  generalize turn z w v = u at *
  generalize turn w z v = u' at *
  simp at h ⊢
  linear_combination r * h

private theorem area_framePair (hT : 0 < T) (h : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1) (a b : ℝ) (v v' : ℂ) :
    ((conj (framePair T (z, w) a v).1 * (framePair T (z, w) b v').1).im +
      T * (conj (framePair T (z, w) a v).2 * (framePair T (z, w) b v').2).im) / π =
        (conj v * v').im := by
  have h1 := frameArea_pos hT (sq_nonneg ‖z‖) (sq_nonneg ‖w‖) h
  have h2 : (√(π / frameArea T (‖z‖ ^ 2) (‖w‖ ^ 2)) / 2) ^ 2 *
      (4 * frameArea T (‖z‖ ^ 2) (‖w‖ ^ 2)) = π := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
    norm_num
  have h3 := im_conj_turn_mul z w v v'
  have h4 := im_conj_turn_mul w z v v'
  have h5 := re_conj_mul_turn z w v
  have h6 := re_conj_mul_turn z w v'
  have h7 := cutInv_mul_add h
  simp only [framePair]
  generalize (conj v * v').im = A at *
  generalize turn z w v = u at *
  generalize turn w z v = y at *
  generalize turn z w v' = u' at *
  generalize turn w z v' = y' at *
  generalize √(π / frameArea T (‖z‖ ^ 2) (‖w‖ ^ 2)) / 2 = r at *
  have h8 : (conj (2 * π * a * I * z + r * u) * (2 * π * b * I * z + r * u')).im +
      T * (conj (2 * π * a / T * I * w - r * y) * (2 * π * b / T * I * w - r * y')).im =
        r ^ 2 * ((conj u * u').im + T * (conj y * y').im) := by
    simp only [mul_re, conj_re, conj_im] at h5 h6
    simp
    field_simp
    linear_combination 2 * π * r * T * (b * h5 - a * h6)
  rw [div_eq_iff Real.pi_ne_zero, h8, h3, h4, ← h2, frameArea]
  linear_combination -(r ^ 2 * A * ((1 - cutInv (‖w‖ ^ 2) * ‖w‖ ^ 2 + cutInv (‖z‖ ^ 2) * ‖z‖ ^ 2) *
    ‖w‖ ^ 2 + T * ((1 - cutInv (‖z‖ ^ 2) * ‖z‖ ^ 2 + cutInv (‖w‖ ^ 2) * ‖w‖ ^ 2) * ‖z‖ ^ 2))) * h7

private theorem det_framePair_pos (hT : 0 < T) (h : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1) :
    0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      ![pairPoint (z, w), pairPoint (framePair T (z, w) 1 0), pairPoint (framePair T (z, w) 0 1),
        pairPoint (framePair T (z, w) 0 I)] := by
  have h1 := frameArea_pos hT (sq_nonneg ‖z‖) (sq_nonneg ‖w‖) h
  have h2 := cutInv_mul_add h
  have h3 : 0 < √(π / frameArea T (‖z‖ ^ 2) (‖w‖ ^ 2)) / 2 := by positivity
  rw [Manifold3.det_basisFun_fin_four]
  simp only [pairPoint_apply, framePair]
  generalize √(π / frameArea T (‖z‖ ^ 2) (‖w‖ ^ 2)) / 2 = r at *
  have h4 : 0 < 4 * r ^ 2 * (2 * π / T) * frameArea T (‖z‖ ^ 2) (‖w‖ ^ 2) := by positivity
  refine h4.trans_eq ?_
  simp only [frameArea, turn]
  have h5 : (2 * π / T) * T = 2 * π := by field_simp
  generalize cutInv (‖z‖ ^ 2) = f at *
  generalize cutInv (‖w‖ ^ 2) = g at *
  simp only [Complex.sq_norm, normSq_apply] at h h2 ⊢
  simp [pow_two]
  generalize 2 * π / T = t at *
  rw [← h5]
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  simp only at *
  linear_combination r ^ 2 * t * (
    (T * (a * a + b * b) * (1 - f * (a * a + b * b) + g * (c * c + d * d)) +
      (c * c + d * d) * (1 - g * (c * c + d * d) + f * (a * a + b * b))) * h2 -
    (1 + f * (a * a + b * b) + g * (c * c + d * d)) *
      (T * (a * a + b * b) * (1 + f * (a * a + b * b) - g * (c * c + d * d)) +
      (c * c + d * d) * (1 + g * (c * c + d * d) - f * (a * a + b * b))) * h)

private theorem turn_mul {e₁ e₂ : ℂ} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (z w v : ℂ) :
    turn (e₁ * z) (e₂ * w) (e₁ * e₂ * v) = e₁ * turn z w v := by
  have h3 : conj e₁ * e₁ = 1 := by rw [conj_mul', h1, ofReal_one, one_pow]
  have h4 : conj e₂ * e₂ = 1 := by rw [conj_mul', h2, ofReal_one, one_pow]
  simp only [turn, map_mul, norm_mul, h1, h2, one_mul]
  linear_combination e₁ * (conj w * v + w * cutInv (‖w‖ ^ 2) * conj w ^ 2 * v *
    (conj e₂ * e₂ + 1)) * h4 + e₁ * w * cutInv (‖z‖ ^ 2) * z ^ 2 * conj v * (conj e₂ * e₂ * h3 + h4)

/-- The frame turns with the flow. -/
theorem framePair_mul (T : ℝ) {e₁ e₂ : ℂ} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (z w : ℂ) (c : ℝ)
    (v : ℂ) : framePair T (e₁ * z, e₂ * w) c (e₁ * e₂ * v) =
      (e₁ * (framePair T (z, w) c v).1, e₂ * (framePair T (z, w) c v).2) := by
  have h3 := turn_mul h2 h1 w z v
  rw [mul_comm e₂ e₁] at h3
  simp only [framePair, turn_mul h1 h2, h3, norm_mul, h1, h2, one_mul]
  exact Prod.ext (by ring) (by ring)

theorem framePair_add (T : ℝ) (p : ℂ × ℂ) (c c' : ℝ) (v : ℂ) : framePair T p (c + c') v =
    (2 * π * c * I * p.1 + (framePair T p c' v).1,
      2 * π * c / T * I * p.2 + (framePair T p c' v).2) := by
  simp only [framePair, ofReal_add]
  exact Prod.ext (by ring) (by ring)

private theorem contDiff_turn (v : ℂ) : ContDiff ℝ ∞ fun p : ℂ × ℂ => turn p.1 p.2 v := by
  have h (E : ℂ × ℂ → ℂ) (hE : ContDiff ℝ ∞ E) : ContDiff ℝ ∞ fun p => (cutInv (‖E p‖ ^ 2) : ℂ) :=
    ofRealCLM.contDiff.comp (contDiff_cutInv.comp (hE.norm_sq ℝ))
  have h1 := h _ contDiff_fst
  have h2 := h _ contDiff_snd
  have h3 : ContDiff ℝ ∞ fun p : ℂ × ℂ => conj p.2 := conjCLE.contDiff.comp contDiff_snd
  unfold turn
  fun_prop

private theorem contDiffAt_framePair (hT : 0 < T) (h : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1) (c : ℝ) (v : ℂ) :
    ContDiffAt ℝ ∞ (fun p => framePair T p c v) (z, w) := by
  have h0 := frameArea_pos hT (sq_nonneg ‖z‖) (sq_nonneg ‖w‖) h
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => ‖p.1‖ ^ 2 := contDiff_fst.norm_sq ℝ
  have h2 : ContDiff ℝ ∞ fun p : ℂ × ℂ => ‖p.2‖ ^ 2 := contDiff_snd.norm_sq ℝ
  have h3 : ContDiff ℝ ∞ fun p : ℂ × ℂ => frameArea T (‖p.1‖ ^ 2) (‖p.2‖ ^ 2) :=
    ((contDiff_cutInv.comp h2).mul (h2.pow 2)).add
      (contDiff_const.mul ((contDiff_cutInv.comp h1).mul (h1.pow 2)))
  have h4 := (contDiffAt_const (c := π)).div (h3.contDiffAt (x := (z, w))) h0.ne'
  have h5 := (h4.sqrt (div_pos Real.pi_pos h0).ne').div_const 2
  have h6 := ofRealCLM.contDiff.contDiffAt.comp _ h5
  have h7 := contDiff_turn v
  have h8 := h7.comp (contDiff_snd.prodMk contDiff_fst)
  exact ((contDiffAt_const.mul contDiffAt_fst).add (h6.mul h7.contDiffAt)).prodMk
    ((contDiffAt_const.mul contDiffAt_snd).sub (h6.mul h8.contDiffAt))

/-- The complex coordinates of a point of `ℝ⁴`. -/
def pairCoord : E4 →L[ℝ] ℂ × ℂ :=
  (LinearEquiv.ofBijective pairPoint.toLinearMap
    ⟨pairPoint_injective, pairPoint_surjective⟩).symm.toLinearMap.toContinuousLinearMap

theorem pairCoord_pairPoint (p : ℂ × ℂ) : pairCoord (pairPoint p) = p :=
  (LinearEquiv.ofBijective pairPoint.toLinearMap
    ⟨pairPoint_injective, pairPoint_surjective⟩).symm_apply_apply p

/-- **The frame** of the ellipsoid of `T`: the Reeb field and a frame of the planes. -/
def toricFrame (T : ℝ) (k : Fin 3) (x : sphere (0 : E4) 1) : TangentSpace (𝓡 3) x :=
  sphereVector (framePair T (pairCoord x.1) (![1, 0, 0] k) (![0, 1, I] k)) x

theorem sum_smul_toricFrame (hx : x.1 = pairPoint (z, w)) (a : Fin 3 → ℝ) :
    ∑ k, a k • toricFrame T k x = sphereVector (framePair T (z, w) (a 0) ⟨a 1, a 2⟩) x := by
  simp only [toricFrame]
  rw [sum_smul_sphereVector, hx, pairCoord_pairPoint, Fin.sum_univ_three]
  congr 1
  refine Prod.ext ?_ ?_ <;>
  · simp [framePair, turn, mk_eq_add_mul_I]
    ring

theorem mvfderiv_toricFrame (hx : x.1 = pairPoint (z, w)) (a : Fin 3 → ℝ) :
    mvfderiv (𝓡 3) ((↑) : sphere (0 : E4) 1 → E4) x (∑ k, a k • toricFrame T k x) =
      pairPoint (framePair T (z, w) (a 0) ⟨a 1, a 2⟩) := by
  rw [sum_smul_toricFrame hx, mvfderiv_sphereVector hx (re_framePair T z w _ _)]

theorem isPositiveFrame_toricFrame (hT : 0 < T) :
    IsPositiveFrame (sphereOrientation 3) (toricFrame T) := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine isPositiveFrame_sphereVector (fun k x => ?_) (fun k x => ?_) fun x => ?_
  all_goals obtain ⟨z, w, hx, h⟩ := exists_eq_pairPoint x
  · have h1 := (contDiffAt_framePair hT h (![1, 0, 0] k) (![0, 1, I] k)).contMDiffAt
    rw [← pairCoord_pairPoint (z, w), ← hx] at h1
    exact h1.comp x ((pairCoord.contDiff.contMDiff.comp (contMDiff_coe_sphere (n := 3))) x)
  · rw [hx, pairCoord_pairPoint, mvfderiv_sphereVector hx (re_framePair T z w _ _)]
  · rw [hx, pairCoord_pairPoint]
    exact det_framePair_pos hT h

/-- **The area** of the planes. -/
theorem extDeriv_toricForm_toricFrame (hT : 0 < T) (x : sphere (0 : E4) 1) (a b : Fin 3 → ℝ) :
    extDeriv (𝓡 3) (toricForm T) x ![∑ k, a k • toricFrame T k x, ∑ k, b k • toricFrame T k x] =
      ![1, 0, 0] ⬝ᵥ (a ⨯₃ b) := by
  obtain ⟨z, w, hx, h⟩ := exists_eq_pairPoint x
  refine (extDeriv_toricForm_apply T (a := (framePair T (z, w) _ _).1)
    (b := (framePair T (z, w) _ _).2) (c := (framePair T (z, w) _ _).1)
      (d := (framePair T (z, w) _ _).2) (mvfderiv_toricFrame hx a)
        (mvfderiv_toricFrame hx b)).trans ?_
  rw [area_framePair hT h]
  simp [cross_apply]
  ring

end SeibergWitten.HeegaardPlug
