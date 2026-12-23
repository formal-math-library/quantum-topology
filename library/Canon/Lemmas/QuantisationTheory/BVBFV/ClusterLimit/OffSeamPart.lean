/-
Velocities of pairs of points off the seam.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.PairBound
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.DirectEdge

/-!
# Velocities of pairs off the seam

Two points which stay off the seam may meet each other.  Away from the boundary a velocity which
scales their separation keeps a bounded lift to the coordinates of nearby pairs under a change of
coordinates.  At the boundary the change is affine and keeps the largest coordinate, and a
velocity respecting the scales respects those of the pair.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.exists_lift_of_patch`
* `QuantisationTheory.BVBFV.ClusterLimit.exists_isPairTame_of_isSeamTame`
-/

open Set Filter Function Metric
open scoped Topology
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

/-- **A twice differentiable map deviates from its differential to second order**, on a compact
part of its domain. -/
theorem exists_secondOrder_bound {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ψ : X → Y} {U : Set X}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ 2 ψ U) {C : Set X} (hC : IsCompact C) (hCU : C ⊆ U) :
    ∃ L, 0 ≤ L ∧ ∀ x ∈ C, ∀ y ∈ C, ‖fderiv ℝ ψ y‖ ≤ L ∧
      ‖fderiv ℝ ψ y - fderiv ℝ ψ x‖ ≤ L * ‖y - x‖ ∧
      ‖ψ y - ψ x - fderiv ℝ ψ y (y - x)‖ ≤ L * ‖y - x‖ ^ 2 := by
  obtain ⟨δ, hδ, hδU⟩ := hC.exists_cthickening_subset_open hU hCU
  have hd : ContDiffOn ℝ 1 (fderiv ℝ ψ) U := hψ.fderiv_of_isOpen hU le_rfl
  obtain ⟨M, hM⟩ := (hC.cthickening (r := δ)).exists_bound_of_continuousOn
    ((hd.continuousOn_fderiv_of_isOpen hU le_rfl).mono hδU)
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn (hd.continuousOn.mono hCU)
  obtain ⟨B₀, hB₀⟩ := hC.exists_bound_of_continuousOn (hψ.continuousOn.mono hCU)
  refine ⟨|M| + |B| + 2 * |B| / δ + 2 * |B₀| / δ ^ 2 + |B| / δ, by positivity,
    fun x hx y hy => ?_⟩
  have hBy : ‖fderiv ℝ ψ y‖ ≤ |B| := (hB y hy).trans (le_abs_self B)
  have hBx : ‖fderiv ℝ ψ x‖ ≤ |B| := (hB x hx).trans (le_abs_self B)
  have h1 : 0 ≤ 2 * |B| / δ := by positivity
  have h2 : 0 ≤ 2 * |B₀| / δ ^ 2 := by positivity
  have h3 : 0 ≤ |B| / δ := by positivity
  refine ⟨hBy.trans (by linarith [abs_nonneg M]), ?_⟩
  set r := ‖y - x‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  rcases le_or_gt r δ with hle | hgt
  · have hball : closedBall y r ⊆ cthickening δ C :=
      (closedBall_subset_closedBall hle).trans (closedBall_subset_cthickening hy δ)
    have hxy : x ∈ closedBall y r := by rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    have hyy : y ∈ closedBall y r := mem_closedBall_self hr0
    have hlip : ∀ z ∈ closedBall y r, ‖fderiv ℝ ψ z - fderiv ℝ ψ y‖ ≤ |M| * r := fun z hz => by
      refine ((convex_closedBall y r).norm_image_sub_le_of_norm_fderiv_le (fun w hw =>
        (hd.contDiffAt (hU.mem_nhds (hδU (hball hw)))).differentiableAt one_ne_zero)
        (fun w hw => (hM w (hball hw)).trans (le_abs_self M)) hyy hz).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg M)
      rwa [← dist_eq_norm, ← mem_closedBall]
    refine ⟨?_, ?_⟩
    · rw [norm_sub_rev]
      exact (hlip x hxy).trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg B]) hr0)
    · refine ((convex_closedBall y r).norm_image_sub_le_of_norm_fderiv_le' (fun w hw =>
        (hψ.contDiffAt (hU.mem_nhds (hδU (hball hw)))).differentiableAt two_ne_zero) hlip
        hxy hyy).trans ?_
      rw [← hr, mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg B]) (sq_nonneg _)
  · have hq : 1 ≤ r / δ := (one_le_div hδ).2 hgt.le
    refine ⟨?_, ?_⟩
    · refine ((norm_sub_le _ _).trans (add_le_add hBy hBx)).trans ?_
      calc |B| + |B| ≤ (|B| + |B|) * (r / δ) := le_mul_of_one_le_right (by positivity) hq
        _ = 2 * |B| / δ * r := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg M, abs_nonneg B]) hr0
    · refine ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
        ((hB₀ y hy).trans (le_abs_self B₀)) ((hB₀ x hx).trans (le_abs_self B₀))))
        (((fderiv ℝ ψ y).le_opNorm _).trans (mul_le_mul_of_nonneg_right hBy hr0)))).trans ?_
      calc |B₀| + |B₀| + |B| * r ≤ (|B₀| + |B₀|) * (r / δ) ^ 2 + |B| * r * (r / δ) :=
          add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq))
            (le_mul_of_one_le_right (by positivity) hq)
        _ = (2 * |B₀| / δ ^ 2 + |B| / δ) * r ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg M, abs_nonneg B])
          (sq_nonneg r)

variable {n : ℕ}

/-- **Away from the boundary**, velocities which scale the separation up to a multiple of itself
have bounded lifts to the coordinates of nearby pairs. -/
theorem exists_lift_of_interior (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C' : ℝ, ∀ a b : EuclideanSpace ℝ (Fin (n + 1)), a ≠ b → δ ≤ a 0 →
      ∀ (μ : ℝ) (v : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))),
        ‖v.1‖ ≤ C → |μ| * ‖b - a‖ ≤ C → ‖v.2 - v.1 - μ • (b - a)‖ ≤ C * ‖b - a‖ →
          ∃ u : NearbyPair n, ‖u‖ ≤ C' ∧ fderiv ℝ nearbyPairMap (pairCoordinates a b) u = v := by
  obtain ⟨K, hK, hKle⟩ := exists_norm_le_coordinateNorm (n := n)
  refine ⟨(‖horizontalProj n‖ + 1 / δ + K) * |C|, fun a b hab ha μ v hv hμ he => ?_⟩
  have hC : 0 ≤ C := (norm_nonneg _).trans hv
  rw [abs_of_nonneg hC]
  set D := coordinateNorm (b - a) with hDdef
  set T := max (a 0) D with hTdef
  have hD : 0 < D := coordinateNorm_pos (sub_ne_zero.2 hab.symm)
  have hδT : δ ≤ T := ha.trans (le_max_left _ _)
  have hT : 0 < T := hδ.trans_le hδT
  have hDb : D ≤ ‖b - a‖ :=
    coordinateNorm_le fun i => (Real.norm_eq_abs _).ge.trans (PiLp.norm_apply_le _ i)
  set E := v.2 - v.1 - μ • (b - a) with hE
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hbound : ∀ {x : ℝ}, x ≤ ‖horizontalProj n‖ + 1 / δ + K →
      x * C ≤ (‖horizontalProj n‖ + 1 / δ + K) * C := fun hx => mul_le_mul_of_nonneg_right hx hC
  have h0 : 0 ≤ 1 / δ := by positivity
  have hdiv : ∀ x : ℝ, |x| ≤ C → |x / T| ≤ 1 / δ * C := fun x hx => by
    rw [abs_div, abs_of_pos hT, div_mul_eq_mul_div, one_mul]
    exact div_le_div₀ hC hx hδ hδT
  refine ⟨(horizontalProj n v.1, 0, (v.1 0 / T) • EuclideanSpace.single 0 1, μ * D / T,
    D⁻¹ • E), ?_, ?_⟩
  · simp only [Prod.norm_def, norm_zero, max_le_iff]
    refine ⟨((horizontalProj n).le_opNorm _).trans ((mul_le_mul_of_nonneg_left hv
      (norm_nonneg _)).trans (hbound (by linarith))), by positivity, ?_, ?_, ?_⟩
    · rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
      exact (hdiv _ (((Real.norm_eq_abs _).ge.trans (PiLp.norm_apply_le _ 0)).trans hv)).trans
        (hbound (by linarith [norm_nonneg (horizontalProj n)]))
    · rw [Real.norm_eq_abs]
      refine (hdiv _ ?_).trans (hbound (by linarith [norm_nonneg (horizontalProj n)]))
      rw [abs_mul, abs_of_pos hD]
      exact (mul_le_mul_of_nonneg_left hDb (abs_nonneg μ)).trans hμ
    · refine le_trans ?_ (hbound (x := K) (by linarith [norm_nonneg (horizontalProj n)]))
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hD), inv_mul_le_iff₀ hD]
      refine he.trans ((mul_le_mul_of_nonneg_left (hKle (b - a)) hC).trans (le_of_eq ?_))
      rw [← hDdef]
      ring
  · have e1 : horizontalLift n (horizontalProj n v.1) +
        T • ((v.1 0 / T) • EuclideanSpace.single 0 (1 : ℝ)) = v.1 := by
      rw [smul_smul, mul_div_cancel₀ _ hT.ne', horizontalLift_add_vertical]
    rw [fderiv_nearbyPairMap]
    simp only [pairCoordinates, ← hDdef, ← hTdef]
    refine Prod.ext ?_ ?_
    · simpa using e1
    · simp only [zero_smul, zero_add, smul_add]
      have h1 : T * (μ * D / T) * D⁻¹ = μ := by field_simp
      have h2 : T * (D / T) * D⁻¹ = 1 := by field_simp
      rw [← add_assoc, e1, smul_smul, smul_smul, smul_smul, smul_smul, h1, h2, one_smul, hE]
      abel

/-- **Velocities which scale a separation keep bounded lifts** under a change of coordinates with
values away from the boundary. -/
theorem exists_lift_of_patch
    {τ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1)))}
    (hτ : ContDiffOn ℝ 2 τ τ.source) (hψ : ContDiffOn ℝ 2 τ.symm τ.target)
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hS : IsCompact S) (hSτ : S ⊆ τ.target)
    (hpos : ∀ x ∈ S, 0 < τ.symm x 0) (C : ℝ) :
    ∃ C' : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∀ v : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ×
          EuclideanSpace ℝ (Fin (n + 1)), IsDirectTame C y x v →
        ∃ u : NearbyPair n, ‖u‖ ≤ C' ∧
          fderiv ℝ nearbyPairMap (pairCoordinates (τ.symm x) (τ.symm y)) u =
            (fderiv ℝ τ.symm x v.2.2, fderiv ℝ τ.symm y v.2.1) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun x hx => hx.elim⟩
  obtain ⟨x₁, hx₁, hmin⟩ := hS.exists_isMinOn (f := fun x => τ.symm x 0) hne
    ((PiLp.continuous_apply 2 _ 0).comp_continuousOn (τ.continuousOn_symm.mono hSτ))
  obtain ⟨L, hL, hsec⟩ := exists_secondOrder_bound τ.open_target hψ hS hSτ
  obtain ⟨L', hL', hsec'⟩ := exists_secondOrder_bound τ.open_source hτ
    (hS.image_of_continuousOn (τ.continuousOn_symm.mono hSτ))
    (image_subset_iff.2 fun x hx => τ.map_target (hSτ hx))
  obtain ⟨R, hR⟩ := (hS.image_of_continuousOn
    (τ.continuousOn_symm.mono hSτ)).exists_bound_of_continuousOn continuousOn_id
  obtain ⟨R₀, hR₀⟩ := hS.exists_bound_of_continuousOn continuousOn_id
  set Λ := L' + L' * (2 * |R|)
  set Γ := L + L * (2 * |R₀|)
  obtain ⟨C', hC'⟩ := exists_lift_of_interior (n := n)
    (|C| * (L + Γ + (L + L + L) * Λ)) (hpos x₁ hx₁)
  refine ⟨C', fun x hx y hy hxy v hv => ?_⟩
  obtain ⟨-, hv1, lam, hlam, hlamD, hd⟩ := hv
  have hC : 0 ≤ C := (norm_nonneg _).trans hv1
  rw [abs_of_nonneg hC] at hC'
  set a := τ.symm x
  set b := τ.symm y
  have hab : a ≠ b := fun h => hxy (τ.symm.injOn (hSτ hx) (hSτ hy) h)
  obtain ⟨hby, -, htayb⟩ := hsec' a (mem_image_of_mem _ hx) b (mem_image_of_mem _ hy)
  have hxyΛ : ‖y - x‖ ≤ Λ * ‖b - a‖ := by
    have hRb : ‖b - a‖ ≤ 2 * |R| := (norm_sub_le _ _).trans (by
      linarith [show ‖a‖ ≤ |R| from (hR a (mem_image_of_mem _ hx)).trans (le_abs_self R),
        show ‖b‖ ≤ |R| from (hR b (mem_image_of_mem _ hy)).trans (le_abs_self R)])
    have he : τ b - τ a = y - x := by rw [τ.right_inv (hSτ hy), τ.right_inv (hSτ hx)]
    rw [← he]
    refine (norm_le_norm_sub_add _ (fderiv ℝ τ b (b - a))).trans ?_
    refine (add_le_add htayb (((fderiv ℝ τ b).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hby (norm_nonneg _)))).trans ?_
    rw [sq, ← mul_assoc, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    linarith [mul_le_mul_of_nonneg_left hRb hL']
  obtain ⟨hLy, hLd, hLt⟩ := hsec x hx y hy
  have hD0 := norm_nonneg (y - x)
  have hΓ : ‖b - a‖ ≤ Γ * ‖y - x‖ := by
    refine (norm_le_norm_sub_add _ (fderiv ℝ τ.symm y (y - x))).trans ?_
    refine (add_le_add hLt (((fderiv ℝ τ.symm y).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hLy hD0))).trans ?_
    rw [sq, ← mul_assoc, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hD0
    have hR2 : ‖y - x‖ ≤ 2 * |R₀| := (norm_sub_le _ _).trans (by
      linarith [show ‖x‖ ≤ |R₀| from (hR₀ x hx).trans (le_abs_self R₀),
        show ‖y‖ ≤ |R₀| from (hR₀ y hy).trans (le_abs_self R₀)])
    linarith [mul_le_mul_of_nonneg_left hR2 hL]
  have hΛ0 : 0 ≤ Λ := by positivity
  have hΓ0 : 0 ≤ Γ := by positivity
  have hLx : ‖fderiv ℝ τ.symm x‖ ≤ L := (hsec y hy x hx).1
  have hfac : ∀ {t : ℝ}, t ≤ L + Γ + (L + L + L) * Λ →
      C * t ≤ C * (L + Γ + (L + L + L) * Λ) := fun ht => mul_le_mul_of_nonneg_left ht hC
  have hprod : 0 ≤ (L + L + L) * Λ := by positivity
  refine hC' a b hab (hmin hx) lam _ ?_ ?_ ?_
  · exact (((fderiv ℝ τ.symm x).le_opNorm _).trans (mul_le_mul hLx hv1 (norm_nonneg _) hL)).trans
      ((mul_comm L C).le.trans (hfac (by linarith)))
  · rw [abs_of_nonneg hlam]
    refine (mul_le_mul_of_nonneg_left hΓ hlam).trans ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hlamD hΓ0).trans ((mul_comm Γ C).le.trans
      (hfac (by linarith)))
  · have hsplit : fderiv ℝ τ.symm y v.2.1 - fderiv ℝ τ.symm x v.2.2 - lam • (b - a) =
        fderiv ℝ τ.symm y (v.2.1 - v.2.2 - lam • (y - x)) +
          (fderiv ℝ τ.symm y - fderiv ℝ τ.symm x) v.2.2 -
            lam • (b - a - fderiv ℝ τ.symm y (y - x)) := by
      simp only [map_sub, map_smul, sub_apply, smul_sub]
      abel
    rw [hsplit]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam]
    refine (add_le_add (add_le_add (((fderiv ℝ τ.symm y).le_opNorm _).trans
        (mul_le_mul hLy hd (norm_nonneg _) hL))
      (((fderiv ℝ τ.symm y - fderiv ℝ τ.symm x).le_opNorm _).trans
        (mul_le_mul hLd hv1 (norm_nonneg _) (by positivity))))
      (mul_le_mul_of_nonneg_left hLt hlam)).trans ?_
    have h3 : lam * (L * ‖y - x‖ ^ 2) ≤ L * C * ‖y - x‖ := by
      rw [sq, show lam * (L * (‖y - x‖ * ‖y - x‖)) = L * (lam * ‖y - x‖) * ‖y - x‖ by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlamD hL) hD0
    calc _ ≤ C * (L + L + L) * ‖y - x‖ := by linarith
      _ ≤ C * (L + L + L) * (Λ * ‖b - a‖) := mul_le_mul_of_nonneg_left hxyΛ (by positivity)
      _ = C * ((L + L + L) * Λ) * ‖b - a‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hfac (by linarith)) (norm_nonneg _)

variable {J K : Type*} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {H : J → Z →L[ℝ] ℝ} {D : K → Z →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
  {A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
  {b : EuclideanSpace ℝ (Fin (n + 1))} {pu pv : Z →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}

/-- **A velocity respecting the scales moves a pair at the scales of its height and separation**,
after an affine change which keeps the largest coordinate and fixes the hyperplane, the height
being among the scales or zero. -/
theorem exists_isPairTame_of_isSeamTame (hA : ∀ x, coordinateNorm (A x) = coordinateNorm x)
    {a : K} (hD : D a = pv - pu) (hb : b 0 = 0)
    (hH : (∀ w, A (pu w) 0 = 0) ∨ ∃ j, ∀ w, H j w = A (pu w) 0) (C : ℝ) :
    ∃ C' : ℝ, ∀ w, 0 ≤ (b + A (pu w)) 0 → ∀ σ (u : Z × ℝ), IsSeamTame H D C w σ u →
      IsPairTame C' (b + A (pu w)) (b + A (pv w)) (A (pu u.1), A (pv u.1)) := by
  set N := (1 + ‖A.comp pu‖) * |C| with hN
  have hsub : ∀ x y, b + A x - (b + A y) = A (x - y) := fun x y => by rw [map_sub]; abel
  have hDx : ∀ x, D a x = pv x - pu x := fun x => by rw [hD, sub_apply]
  refine ⟨N, fun w h0 σ u hu => ?_⟩
  obtain ⟨h1, -, t, lam, hlam, ht, -, -, -, hHu, hDu⟩ := hu
  have hC : C ≤ N := (le_abs_self C).trans
    (le_mul_of_one_le_left (abs_nonneg C) (le_add_of_nonneg_right (norm_nonneg _)))
  have hv : ‖A (pu u.1)‖ ≤ N := ((A.comp pu).le_opNorm u.1).trans
    (mul_le_mul (le_add_of_nonneg_left zero_le_one) (h1.trans (le_abs_self C)) (norm_nonneg _)
      (by positivity))
  have ha : (b + A (pu w)) 0 = A (pu w) 0 := by simp [hb]
  refine ⟨hv, t, lam, hlam, ht.trans hC, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [ha] at h ⊢
    rcases hH with hz | ⟨j, hj⟩
    · simp [hz]
    · rw [← hj] at h ⊢
      rw [← hj]
      refine (hHu j).1 ?_
      rwa [abs_of_nonneg (by rwa [ha, ← hj] at h0)]
  · rw [ha] at h ⊢
    rcases hH with hz | ⟨j, hj⟩
    · rw [hz] at h ⊢
      simp only [hz, abs_zero, mul_zero, le_refl, true_and]
      exact mul_nonpos_of_nonneg_of_nonpos hlam h.le
    · rw [← hj] at h ⊢
      rw [← hj]
      have habs : |H j w| = H j w := abs_of_nonneg (by rwa [ha, ← hj] at h0)
      have h' := (hHu j).2 (by rwa [habs])
      rw [habs] at h'
      have hle := mul_le_mul_of_nonneg_right hC (abs_nonneg (H j w))
      rw [habs] at hle
      exact ⟨h'.1.trans hle, h'.2.trans hle⟩
  · rw [hsub, hA, ← hDx] at h
    rw [hsub, ← map_sub, ← hDx, ← hDx, (hDu a).1 h, map_smul]
  · rw [hsub, hA, ← hDx] at h
    rw [← map_sub, hsub, hA, hA, ← hDx, ← hDx]
    have hle := mul_le_mul_of_nonneg_right hC (norm_nonneg (EuclideanSpace.equiv (Fin (n + 1)) ℝ
      (D a w)))
    exact ⟨((hDu a).2 h).1.trans hle, ((hDu a).2 h).2.trans hle⟩

end QuantisationTheory.BVBFV.ClusterLimit

end
