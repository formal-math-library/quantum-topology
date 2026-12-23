/-
The curvature of the connection on a complex line of spinors in coordinates.
-/
import Canon.Lemmas.SeibergWitten.LargeField.AntiSelfDual
import Canon.Lemmas.SeibergWitten.LargeField.LineCovariant
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebFrame

/-!
# The curvature on a complex line of spinors

The frame of a three-manifold `Y` identifies the tangent vectors of `ℝ × Y` with quaternions. The
curvature of a path of connections has a self-dual and an anti-self-dual part. Both are imaginary
quaternions. This file gives the curvature in coordinates in terms of them.

## Main definition

* `SeibergWitten.LargeField.boxQuaternion he Φ p`: the differential of the coordinates `Φ`, with
  values in the quaternions.

## Main result

* `SeibergWitten.LargeField.exists_abs_connectionCurvature_sub_le`: the curvature in coordinates.
-/

open scoped Manifold ContDiff Topology Matrix Quaternion RealInnerProductSpace
open Set Manifold FurtherProofs.MonopoleKnot EmbeddedContact

noncomputable section

namespace SeibergWitten.LargeField

open VortexSurface (leftMul leftMul_apply)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- The differential of a map to `ℝ × Y` as a quaternion. -/
def boxQuaternion (Φ : ℂ × ℂ → ℝ × Y) (p : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℍ[ℝ] :=
  ∑ i, (boxComponent he Φ p i).smulRight (pathUnit i)

variable {he} {Φ : ℂ × ℂ → ℝ × Y} {p : ℂ × ℂ} {v : Y → Fin 3 → ℝ} {a : ℝ → Y → Fin 3 → ℝ}
  {q : ℂ × ℂ → ℍ[ℝ]}

theorem inner_boxQuaternion (i : Option (Fin 3)) (x : ℂ × ℂ) :
    ⟪boxQuaternion he Φ p x, pathUnit i⟫ = boxComponent he Φ p i x := by
  rcases i with _ | i
  · simp [boxQuaternion, Fintype.sum_option, pathUnit, Quaternion.inner_def, Fin.sum_univ_three,
      imQ_re]
  · fin_cases i <;> simp [boxQuaternion, Fintype.sum_option, pathUnit, Quaternion.inner_def,
      Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

theorem boxQuaternion_injective (hp : Function.Injective (boxDeriv Φ p)) :
    Function.Injective (boxQuaternion he Φ p) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => (injective_iff_map_eq_zero _).1 hp x ?_
  have h (i : Option (Fin 3)) : boxComponent he Φ p i x = 0 := by
    rw [← inner_boxQuaternion, hx, inner_zero_left]
  refine Prod.ext (h none) ?_
  have h1 : (he.toBasisAt (mem_univ (Φ p).2)).equivFun (boxDeriv Φ p x).2 = 0 :=
    funext fun k => h (some k)
  exact (LinearEquiv.map_eq_zero_iff _).1 h1

/-- The differential is a continuous function of the point. -/
theorem continuousOn_boxQuaternion {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ V) :
    ContinuousOn (boxQuaternion he Φ) V :=
  continuousOn_finsetSum _ fun i _ => ((ContinuousLinearMap.smulRightL ℝ (ℂ × ℂ) ℍ[ℝ]).flip
    (pathUnit i)).continuous.comp_continuousOn (contDiffOn_boxComponent he hV hΦ i).continuousOn

/-- The almost complex structure is left multiplication by `v`. -/
theorem boxQuaternion_apply {V : Set (ℂ × ℂ)} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hΦ : IsBox (leftMul he v) V Φ J) (hp : p ∈ V) (x : ℂ × ℂ) :
    boxQuaternion he Φ p (J p x) = imQ (v (Φ p).2) * boxQuaternion he Φ p x := by
  set c : Fin 3 → ℝ := fun k => boxComponent he Φ p (some k) x
  have h1 : boxComponent he Φ p none (J p x) = -(v (Φ p).2 ⬝ᵥ c) :=
    congrArg Prod.fst (hΦ.boxDeriv_apply p hp x)
  have h2 (k : Fin 3) : boxComponent he Φ p (some k) (J p x) =
      boxComponent he Φ p none x * v (Φ p).2 k + (v (Φ p).2 ⨯₃ c) k :=
    (congrArg (fun w => (he.toBasisAt (mem_univ (Φ p).2)).equivFun w.2 k)
      (hΦ.boxDeriv_apply p hp x)).trans
      (congrFun ((he.toBasisAt (mem_univ (Φ p).2)).equivFun.apply_symm_apply _) k)
  have h3 (x : ℂ × ℂ) : (boxQuaternion he Φ p x).re = boxComponent he Φ p none x ∧
      (boxQuaternion he Φ p x).imI = boxComponent he Φ p (some 0) x ∧
      (boxQuaternion he Φ p x).imJ = boxComponent he Φ p (some 1) x ∧
      (boxQuaternion he Φ p x).imK = boxComponent he Φ p (some 2) x := by
    simp [boxQuaternion, Fintype.sum_option, pathUnit, Fin.sum_univ_three, imQ_re, imQ_imI,
      imQ_imJ, imQ_imK]
  obtain ⟨a0, a1, a2, a3⟩ := h3 x
  obtain ⟨b0, b1, b2, b3⟩ := h3 (J p x)
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      a0, a1, a2, a3, b0, b1, b2, b3, h1, h2, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;>
    simp [c, dotProduct, cross_apply, Fin.sum_univ_three] <;> ring

/-- The curvature of a path of connections in terms of quaternions: the self-dual and the
anti-self-dual part. -/
theorem sum_mul_pathCurvature (t : ℝ) (y : Y) (ξ η : ℍ[ℝ]) :
    ∑ i, ∑ j, ⟪ξ, pathUnit i⟫ * ⟪η, pathUnit j⟫ * pathCurvature he u a i j t y =
      (⟪imQ fun k => deriv (fun s => a s y k) t + MonopoleFloer.starCurvature he u (a t) y k,
          η * star ξ⟫ + ⟪imQ (antiSelfDual he u a t y), star ξ * η⟫) / 2 := by
  have h1 (i j : Option (Fin 3)) := pathCurvature_swap (he := he) (u := u) (a := a) i j t y
  have h2 (i : Option (Fin 3)) := pathCurvature_self (he := he) (u := u) (a := a) i t y
  have h3 (k : Fin 3) : pathCurvature he u a none (some k) t y = deriv (fun s => a s y k) t := rfl
  have h4 :
      pathCurvature he u a (some 0) (some 1) t y = MonopoleFloer.starCurvature he u (a t) y 2 ∧
      pathCurvature he u a (some 1) (some 2) t y = MonopoleFloer.starCurvature he u (a t) y 0 ∧
      pathCurvature he u a (some 2) (some 0) t y = MonopoleFloer.starCurvature he u (a t) y 1 :=
    ⟨rfl, rfl, rfl⟩
  have h5 (ξ : ℍ[ℝ]) : ⟪ξ, pathUnit none⟫ = ξ.re ∧ ⟪ξ, pathUnit (some 0)⟫ = ξ.imI ∧
      ⟪ξ, pathUnit (some 1)⟫ = ξ.imJ ∧ ⟪ξ, pathUnit (some 2)⟫ = ξ.imK := by
    simp [pathUnit, Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  simp only [Fintype.sum_option, Fin.sum_univ_three, h2, h1 (some _) none, h1 (some 2) (some 1),
    h1 (some 1) (some 0), h1 (some 0) (some 2), h3, h4, h5]
  simp only [antiSelfDual, Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {M V : Set (ℂ × ℂ)} (hM : IsCompact M)
  (hMV : M ⊆ V) (hV : IsOpen V) (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ V)

include hM hMV hV hΦ in
/-- The components of the differential are bounded on compact sets. -/
theorem exists_norm_boxComponent_le : ∃ C, 0 ≤ C ∧ ∀ p ∈ M, ∀ i, ‖boxComponent he Φ p i‖ ≤ C := by
  obtain ⟨C, hC⟩ := hM.exists_bound_of_continuousOn (f := boxComponent he Φ)
    (continuousOn_pi.2 fun i => (contDiffOn_boxComponent he hV hΦ i).continuousOn.mono hMV)
  exact ⟨max C 0, le_max_right _ _, fun p hp i =>
    (norm_le_pi_norm (boxComponent he Φ p) i).trans ((hC p hp).trans (le_max_left _ _))⟩

include hdir hn hM hMV hV hΦ in
/-- **The curvature of the connection in coordinates** in terms of the self-dual and the
anti-self-dual part, up to a bounded term that does not depend on the path. -/
theorem exists_abs_connectionCurvature_sub_le [CompactSpace Y] [T2Space Y]
    (hq : ContDiffOn ℝ ∞ q V) (hq1 : ∀ p ∈ V, ‖q p‖ = 1) :
    ∃ C, 0 ≤ C ∧ ∀ a, IsSmoothFunctionFamily a → ∀ p ∈ M, ∀ x y : ℂ × ℂ,
      |connectionCurvature (lineConnection he u a Φ q) p x y -
        (⟪imQ fun k => deriv (fun s => a s (Φ p).2 k) (Φ p).1 +
              MonopoleFloer.starCurvature he u (a (Φ p).1) (Φ p).2 k,
            boxQuaternion he Φ p y * star (boxQuaternion he Φ p x)⟫ +
          ⟪imQ (antiSelfDual he u a (Φ p).1 (Φ p).2),
            star (boxQuaternion he Φ p x) * boxQuaternion he Φ p y⟫) / 4| ≤
        C * ‖x‖ * ‖y‖ := by
  obtain ⟨c, hc, hXc⟩ := exists_norm_boxComponent_le (he := he) hM hMV hV hΦ
  obtain ⟨A, hA⟩ := hM.exists_bound_of_continuousOn (f := fderiv ℝ (lineConnection he u 0 Φ q))
    (((contDiffOn_lineConnection (a := 0) hdir hV hΦ hq contMDiff_const).fderiv_of_isOpen
      (m := ∞) hV (by simp)).continuousOn.mono hMV)
  obtain ⟨B, hB⟩ := hM.exists_bound_of_continuousOn
    (f := fun p (ij : Option (Fin 3) × Option (Fin 3)) =>
      pathCurvature he u 0 ij.1 ij.2 (Φ p).1 (Φ p).2)
    (continuousOn_pi.2 fun ij => (contDiffOn_comp_box (isSmoothFunctionFamily_pathCurvature hdir
      (a := 0) contMDiff_const ij.1 ij.2) hΦ).continuousOn.mono hMV)
  refine ⟨2 * |A| + 16 * (c * c * |B|) / 2, by positivity, fun a ha p hp x y => ?_⟩
  have h1 := connectionCurvature_lineConnection hdir hn ha hV hΦ hq hq1 (hMV hp) x y
  have h2 := sum_mul_pathCurvature (he := he) (u := u) (a := a) (Φ p).1 (Φ p).2
    (boxQuaternion he Φ p x) (boxQuaternion he Φ p y)
  simp only [inner_boxQuaternion] at h2
  simp only [mul_sub, Finset.sum_sub_distrib, h2] at h1
  have h3 (x y : ℂ × ℂ) : |fderiv ℝ (lineConnection he u 0 Φ q) p x y| ≤ |A| * ‖x‖ * ‖y‖ := by
    refine ((fderiv ℝ (lineConnection he u 0 Φ q) p).le_opNorm₂ x y).trans ?_
    gcongr
    exact (hA p hp).trans (le_abs_self A)
  have h4 : |∑ i, ∑ j, boxComponent he Φ p i x * boxComponent he Φ p j y *
      pathCurvature he u 0 i j (Φ p).1 (Φ p).2| ≤ 16 * (c * c * |B|) * ‖x‖ * ‖y‖ := by
    have h5 (i : Option (Fin 3)) (x : ℂ × ℂ) : |boxComponent he Φ p i x| ≤ c * ‖x‖ :=
      (boxComponent he Φ p i).le_of_opNorm_le (hXc p hp i) x
    have h6 (i j : Option (Fin 3)) : |pathCurvature he u 0 i j (Φ p).1 (Φ p).2| ≤ |B| :=
      (norm_le_pi_norm (fun ij : Option (Fin 3) × Option (Fin 3) =>
        pathCurvature he u 0 ij.1 ij.2 (Φ p).1 (Φ p).2) (i, j)).trans
          ((hB p hp).trans (le_abs_self B))
    have h7 (i j : Option (Fin 3)) : |boxComponent he Φ p i x * boxComponent he Φ p j y *
        pathCurvature he u 0 i j (Φ p).1 (Φ p).2| ≤ c * ‖x‖ * (c * ‖y‖) * |B| := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (h5 i x) (h5 j y) (abs_nonneg _) (by positivity)) (h6 i j)
        (abs_nonneg _) (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h7 i j)).trans_eq ?_)
    simp
    ring
  have h5 := abs_le.1 (h3 x y)
  have h6 := abs_le.1 (h3 y x)
  have h7 := abs_le.1 h4
  rw [h1, connectionCurvature, abs_le]
  constructor <;> linarith

end SeibergWitten.LargeField
