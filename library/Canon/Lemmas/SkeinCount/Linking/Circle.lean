/-
Unit circles and a half-plane in ℝ³.
-/
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.SkeinCount.Adapted.Sign
import Canon.Lemmas.SkeinCount.Linking.HalfPlane

/-!
# Unit circles and the half-plane

The unit circle about `(p, 0, 0)`, for `0 ≤ p`, is transverse to the half-plane `{x₁ ≤ 0, x₂ = 0}`.
It meets it once, with sign `-1`, if `p ≤ 1`, and not at all if `1 < p`.

## Main results

* `SkeinsOnBranes.Flat.transverse_circle`: transversality.
* `SkeinsOnBranes.Flat.finsum_circle`: the number of meeting points.
-/

open Module Set
open scoped Manifold ContDiff Real

noncomputable section

namespace SkeinsOnBranes.Flat

/-- The unit circle about `(p, 0, 0)`. -/
def circle (p θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos (2 * π * θ) + p, Real.sin (2 * π * θ), 0]

theorem contDiff_circle (p : ℝ) : ContDiff ℝ ∞ (circle p) := by
  refine (contDiff_piLp 2).2 fun k => ?_
  have h : ContDiff ℝ ∞ fun θ : ℝ => 2 * π * θ := contDiff_const.mul contDiff_id
  fin_cases k
  exacts [(Real.contDiff_cos.comp h).add contDiff_const, Real.contDiff_sin.comp h, contDiff_const]

theorem mfderiv_circle (p θ v : ℝ) :
    (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (circle p) θ v) =
      v • WithLp.toLp 2 ![-(2 * π * Real.sin (2 * π * θ)), 2 * π * Real.cos (2 * π * θ), 0] := by
  have h := ((contDiff_circle p).differentiable (by simp) θ).hasDerivAt
  have hd : HasDerivAt (fun θ : ℝ => 2 * π * θ) (2 * π) θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 * π)
  have hk (k : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt θ h
  have h1 : deriv (circle p) θ =
      WithLp.toLp 2 ![-(2 * π * Real.sin (2 * π * θ)), 2 * π * Real.cos (2 * π * θ), 0] := by
    refine PiLp.ext fun k => ?_
    fin_cases k
    · exact ((hk 0).unique (hd.cos.add_const p)).trans (by simp; ring)
    · exact ((hk 1).unique hd.sin).trans (by simp; ring)
    · exact (hk 2).unique (hasDerivAt_const θ 0)
  rw [← h1, mfderiv_eq_fderiv]
  exact fderiv_eq_smul_deriv v

variable {p θ : ℝ} {q : EuclideanHalfSpace 2}

/-- The points where the circle meets the half-plane. -/
theorem circle_eq_filmMap (hp : 0 ≤ p) (h : circle p θ = filmMap q) :
    Real.sin (2 * π * θ) = 0 ∧ Real.cos (2 * π * θ) = -1 ∧ q.val 0 = 1 - p ∧ q.val 1 = 0 := by
  have h' := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v : Fin 3 → ℝ)) h
  simp only [filmMap, filmLinear_apply, circle] at h'
  have h0 : Real.cos (2 * π * θ) + p = -q.val 0 := congrFun h' 0
  have h1 : Real.sin (2 * π * θ) = 0 := congrFun h' 1
  have h2 : (0 : ℝ) = -q.val 1 := congrFun h' 2
  have hq := q.2
  have h3 := Real.sin_sq_add_cos_sq (2 * π * θ)
  have h4 : Real.cos (2 * π * θ) = -1 := by
    have : (Real.cos (2 * π * θ) - 1) * (Real.cos (2 * π * θ) + 1) = 0 := by
      rw [h1] at h3
      linear_combination h3
    rcases mul_eq_zero.1 this with h5 | h5
    · linarith
    · linarith
  exact ⟨h1, h4, by linarith, by linarith⟩

/-- The circles are transverse to the half-plane. -/
theorem transverse_circle (hp : 0 ≤ p) :
    Manifold.Transverse 𝓘(ℝ, ℝ) (𝓡∂ 2) (𝓡 3) (circle p) (filmMap) := by
  intro θ q h y
  obtain ⟨hs, hc, -⟩ := circle_eq_filmMap hp h
  refine ⟨(-(y 1) / (2 * π), -WithLp.toLp 2 ![y 0, y 2]), ?_⟩
  refine (congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 3) => a + b) (mfderiv_circle p θ _)
    (mfderiv_filmMap q _)).trans ?_
  refine PiLp.ext fun k => ?_
  rw [PiLp.add_apply, filmLinear_apply, hs, hc]
  fin_cases k <;> simp

/-- The circle meets the half-plane with sign `-1`. -/
theorem sign_circle (h : circle p θ = filmMap q) (hs : Real.sin (2 * π * θ) = 0)
    (hc : Real.cos (2 * π * θ) = -1) :
    Manifold.intersectionSign Manifold.lineOrientation filmOrientation crossed.orientation
      (circle p) (filmMap) θ q = -1 := by
  let bA : Basis (Fin 1) ℝ ℝ := Basis.singleton (Fin 1) ℝ
  let bB : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (Equiv.swap 0 1)
  let c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)
  refine (Manifold.intersectionSign_eq_sign_det (oA := Manifold.lineOrientation)
    (oB := filmOrientation) (oN := crossed.orientation) (f := circle p) (g := filmMap)
    (finrank_self ℝ) finrank_euclideanSpace_fin (by rw [finrank_euclideanSpace_fin]) bA bB rfl ?_ c
    (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) ?_ h).trans ?_
  · exact congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => by
      simp [bB, halfPlaneFrame, Basis.reindex_apply])
  · refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
    rw [Orientation.map_refl, Basis.orientation_reindex]
    rfl
  · rw [Basis.det_apply, ← Matrix.det_submatrix_equiv_self (finSumFinEquiv (m := 1) (n := 2)).symm]
    rw [show Matrix.submatrix _ _ _ = (!![0, 0, -1; -(2 * π), 0, 0; 0, -1, 0] :
      Matrix (Fin 3) (Fin 3) ℝ) from ?_]
    · rw [Matrix.det_fin_three]
      simp [sign_neg, Real.pi_pos]
    · have hC : ∀ j : Fin 3, Sum.elim (fun i => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (circle p) θ (bA i)))
            (fun j => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) (mfderiv (𝓡∂ 2) (𝓡 3)
              (filmMap) q (bB j))) ((finSumFinEquiv (m := 1) (n := 2)).symm j) =
          WithLp.toLp 2 (![![0, -(2 * π), 0], ![0, 0, -1], ![-1, 0, 0]] j) := by
        intro j
        fin_cases j
        · refine (mfderiv_circle p θ (bA 0)).trans ?_
          rw [hs, hc]
          exact PiLp.ext fun k => by fin_cases k <;> simp [bA]
        · refine (mfderiv_filmMap q (bB 0)).trans (PiLp.ext fun k => ?_)
          rw [filmLinear_apply]
          fin_cases k <;> simp [bB]
        · refine (mfderiv_filmMap q (bB 1)).trans (PiLp.ext fun k => ?_)
          rw [filmLinear_apply]
          fin_cases k <;> simp [bB]
      refine Matrix.ext fun i j => ?_
      rw [Matrix.submatrix_apply, Basis.toMatrix_apply, hC, Basis.repr_reindex_apply]
      fin_cases i <;> fin_cases j <;> simp [c]

/-- Half of the circle. -/
theorem eq_half (hθ : θ ∈ Ico (0 : ℝ) 1) (hs : Real.sin (2 * π * θ) = 0)
    (hc : Real.cos (2 * π * θ) = -1) : θ = 2⁻¹ := by
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs
  have hn2 : (n : ℝ) = 2 * θ := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
  have hn0 : (-1 : ℝ) < n ∧ (n : ℝ) < 2 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hn1 : n = 0 ∨ n = 1 := by
    have : -1 < n ∧ n < 2 := ⟨by exact_mod_cast hn0.1, by exact_mod_cast hn0.2⟩
    omega
  rcases hn1 with rfl | rfl
  · have h6 : θ = 0 := by simpa using hn2.symm
    rw [h6, mul_zero, Real.cos_zero] at hc
    norm_num at hc
  · push_cast at hn2
    linarith

/-- The number of points of the circle on the half-plane with the weight `n`. -/
theorem finsum_circle {T : Type*} (κ : T) (n : ℤ) (hp : 0 ≤ p) :
    (∑ᶠ q ∈ Ico (0 : ℝ) 1 ×ˢ (univ : Set (EuclideanHalfSpace 2)), Finsupp.single κ
      (n * Manifold.intersectionSign Manifold.lineOrientation filmOrientation crossed.orientation
        (circle p) filmMap q.1 q.2)) = if p ≤ 1 then Finsupp.single κ (-n) else 0 := by
  have hoff (q : ℝ × EuclideanHalfSpace 2) (h : circle p q.1 ≠ filmMap q.2) :
      Finsupp.single κ (n * Manifold.intersectionSign Manifold.lineOrientation filmOrientation
        crossed.orientation (circle p) filmMap q.1 q.2) = 0 := by
    rw [Manifold.intersectionSign_of_ne h, mul_zero, Finsupp.single_zero]
  split_ifs with h1
  · let q₀ : EuclideanHalfSpace 2 := ⟨EuclideanSpace.single 0 (1 - p), by simpa using h1⟩
    have hs : Real.sin (2 * π * 2⁻¹) = 0 := by
      rw [mul_right_comm, mul_inv_cancel₀ two_ne_zero, one_mul, Real.sin_pi]
    have hc : Real.cos (2 * π * 2⁻¹) = -1 := by
      rw [mul_right_comm, mul_inv_cancel₀ two_ne_zero, one_mul, Real.cos_pi]
    have h0 : circle p 2⁻¹ = filmMap q₀ := PiLp.ext fun k => by
      rw [filmMap, filmLinear_apply, circle, hs, hc]
      fin_cases k <;> simp [q₀]
      ring
    rw [finsum_mem_def]
    refine (finsum_eq_single _ ((2⁻¹ : ℝ), q₀) fun q hq => ?_).trans ?_
    · refine indicator_apply_eq_zero.2 fun hmem => hoff q fun h => hq ?_
      obtain ⟨h2, h3, h4, h5⟩ := circle_eq_filmMap hp h
      refine Prod.ext (eq_half hmem.1 h2 h3) (Subtype.ext (PiLp.ext fun k => ?_))
      fin_cases k
      · simpa [q₀] using h4
      · simpa [q₀] using h5
    · refine (indicator_of_mem (s := Ico (0 : ℝ) 1 ×ˢ (univ : Set (EuclideanHalfSpace 2)))
        ⟨⟨by norm_num, by norm_num⟩, trivial⟩ _).trans ?_
      rw [sign_circle h0 hs hc, mul_neg_one]
  · refine finsum_mem_eq_zero_of_forall_eq_zero fun q _ => hoff q fun h => h1 ?_
    have := (circle_eq_filmMap hp h).2.2.1
    linarith [q.2.2]

end SkeinsOnBranes.Flat
