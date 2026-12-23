/-
Bounds for the curvature of a solution with a large perturbation and for its divergence.
-/
import Canon.Lemmas.SeibergWitten.Generic.Coefficients
import Canon.Lemmas.SeibergWitten.LargeField.Divergence
import Canon.Lemmas.SeibergWitten.LargeField.Parts

/-!
# Bounds for the curvature of a solution

Let `(a, φ)` be a solution with the perturbation `r v - b`.  The curvature of the path `a` is
bounded by that along the frame and by `r (1 + |φ|²)`.  Its divergence is bounded by the curvature
and by `r (1 + |φ|² + |φ| |∇ φ|)`.  The constants are the same for all structures of a smooth family
with parameters in a compact set.

## Main results

* `SeibergWitten.LargeField.exists_curvature_bounds`: the bounds.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Quaternion Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

/-- The components of a unit vector are at most one. -/
theorem abs_apply_le_one {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (k : Fin 3) : |v k| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one, ← hv, dotProduct, sq]
  exact Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg _)
    (Finset.mem_univ k)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- The vector of a spinor is bounded by the square of its length. -/
theorem abs_spinorVector_le {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (φ : ℍ[ℝ]) (k : Fin 3) :
    |spinorVector n φ k| ≤ ‖φ‖ ^ 2 := by
  have h : (Pi.single k 1 : Fin 3 → ℝ) ⬝ᵥ Pi.single k 1 = 1 := by simp
  refine (abs_real_inner_le_norm _ _).trans_eq ?_
  rw [norm_mul, norm_mul, norm_imQ h, norm_imQ hn]
  ring

/-- The vector of a smooth path of spinors is smooth. -/
theorem isSmoothFunctionFamily_spinorVector
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {f : ℝ → Y → ℍ[ℝ]}
    (hf : IsSmoothFunctionFamily f) (k : Fin 3) :
    IsSmoothFunctionFamily fun t y => spinorVector (direction he u y) (f t y) k :=
  isSmoothFunctionFamily_bilin (innerSL ℝ)
    (isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (isSmoothFunctionFamily_const contMDiff_const) hf)
    (isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hf
      (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir)))

section Family

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : Set W}
  {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ}
  {u : W → (x : Y) → TangentSpace (𝓡 3) x} {v b : W → Y → Fin 3 → ℝ} [CompactSpace Y]
  (hE : IsFrameFamily e)
  (hdir : ∀ w, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he w) (u w)))
  (hn : ∀ w y, direction (he w) (u w) y ⬝ᵥ direction (he w) (u w) y = 1) (hM : IsCompact M)

include hE hdir hn hM in
/-- The derivatives of the vector of a path of spinors. -/
theorem exists_abs_pathDeriv_spinorVector_le : ∃ K, 0 ≤ K ∧ ∀ w ∈ M, ∀ a f,
    IsSmoothFunctionFamily a → IsSmoothFunctionFamily f → ∀ i k t y,
      |pathDeriv (e w) i (fun t y => spinorVector (direction (he w) (u w) y) (f t y) k) t y| ≤
        K * (‖f t y‖ ^ 2 + ‖f t y‖ * gradientNorm (he w) (u w) a f t y) := by
  obtain ⟨K, hK, h⟩ := exists_norm_le_of_isCompact hM fun p : Option (Fin 3) × Fin 3 =>
    hE.unitDeriv he (q := fun _ _ => imQ (Pi.single p.2 1)) contMDiff_const p.1
  refine ⟨K + 2, by positivity, fun w hw a f ha hf i k t y => ?_⟩
  have hk : ‖imQ (Pi.single k 1 : Fin 3 → ℝ)‖ = 1 := norm_imQ (by simp)
  have hN := norm_imQ (hn w y)
  have h1 : IsSmoothFunctionFamily fun t y => imQ (Pi.single k 1) * f t y :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (isSmoothFunctionFamily_const contMDiff_const) hf
  have h2 : IsSmoothFunctionFamily fun t y => f t y * imQ (direction (he w) (u w) y) :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hf
      (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp (hdir w)))
  have h3 := congrFun (congrFun (pathDeriv_inner (a := a) (hdir w) (hn w) i h1 h2) t) y
  rw [covariantPath_mul_left i contMDiff_const hf,
    covariantPath_mul_direction (hdir w) (hn w) i hf] at h3
  have h4 := norm_covariantPath_le (he := he w) (u := u w) (a := a) (f := f) i t y
  have h5 : ‖unitDeriv (he w) i (fun _ => imQ (Pi.single k 1)) y * f t y +
      imQ (Pi.single k 1) * covariantPath (he w) (u w) a i f t y‖ ≤
        K * ‖f t y‖ + gradientNorm (he w) (u w) a f t y := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h (i, k) w hw y) (norm_nonneg _)
    · rwa [norm_mul, hk, one_mul]
  refine (congrArg abs h3).trans_le ((abs_add_le _ _).trans ?_)
  have h6 := (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h5
    (norm_nonneg (f t y * imQ (direction (he w) (u w) y))))
  have h7 := abs_real_inner_le_norm (imQ (Pi.single k 1) * f t y)
    (covariantPath (he w) (u w) a i f t y * imQ (direction (he w) (u w) y))
  rw [norm_mul (f t y), hN, mul_one] at h6
  rw [norm_mul, norm_mul, hN, hk, one_mul, mul_one] at h7
  have h8 := mul_le_mul_of_nonneg_left h4 (norm_nonneg (f t y))
  refine (add_le_add h6 (h7.trans h8)).trans ?_
  have h9 : 0 ≤ K * (‖f t y‖ * gradientNorm (he w) (u w) a f t y) :=
    mul_nonneg hK (mul_nonneg (norm_nonneg _) (gradientNorm_nonneg _ _))
  nlinarith [sq_nonneg ‖f t y‖]

variable (hv : IsSmoothFunctionFamily v) (hb : IsSmoothFunctionFamily b)

include hE hdir hn hM hv hb in
/-- The right-hand side of the equation for the form, and its derivatives. -/
theorem exists_abs_pathDeriv_le : ∃ K, 0 ≤ K ∧ ∀ w ∈ M, ∀ a f, IsSmoothFunctionFamily a →
    IsSmoothFunctionFamily f → ∀ r, 1 ≤ r → ∀ k t y,
      |r * (spinorVector (direction (he w) (u w) y) (f t y) k - v w y k) + b w y k| ≤
        K * r * (1 + ‖f t y‖ ^ 2) ∧
      ∀ i, |pathDeriv (e w) i (fun t y =>
          r * (spinorVector (direction (he w) (u w) y) (f t y) k - v w y k) + b w y k) t y| ≤
        K * r * (1 + ‖f t y‖ ^ 2 + ‖f t y‖ * gradientNorm (he w) (u w) a f t y) := by
  obtain ⟨K, hK, h⟩ := exists_abs_pathDeriv_spinorVector_le hE hdir hn hM
  have hq {q : W → Y → Fin 3 → ℝ} (hq : IsSmoothFunctionFamily q) : ∃ K, 0 ≤ K ∧ ∀ w ∈ M,
      ∀ k t y, |q w y k| ≤ K ∧ ∀ i, |pathDeriv (e w) i (fun _ y => q w y k) t y| ≤ K := by
    have h1 (k : Fin 3) : IsSmoothFunctionFamily fun w y => q w y k := contMDiff_pi_space.1 hq k
    obtain ⟨K, hK, h2⟩ := exists_norm_le_of_isCompact hM h1
    obtain ⟨L, hL, h3⟩ := exists_norm_le_of_isCompact hM fun p : Fin 3 × Fin 3 =>
      hE.frameDeriv (h1 p.2) p.1
    refine ⟨K + L, add_nonneg hK hL, fun w hw k t y => ⟨?_, fun i => ?_⟩⟩
    · exact (h2 k w hw y).trans (le_add_of_nonneg_right hL)
    · cases i with
      | none => simpa [pathDeriv] using add_nonneg hK hL
      | some i => exact (h3 (i, k) w hw y).trans (le_add_of_nonneg_left hK)
  obtain ⟨A, hA, hvA⟩ := hq hv
  obtain ⟨B, hB, hbB⟩ := hq hb
  refine ⟨K + A + B + 1, by positivity, fun w hw a f ha hf r hr k t y => ⟨?_, fun i => ?_⟩⟩
  · have h1 := abs_le.1 (abs_spinorVector_le (hn w y) (f t y) k)
    have h2 := abs_le.1 (hvA w hw k t y).1
    have h3 := abs_le.1 (hbB w hw k t y).1
    have h4 : r * (‖f t y‖ ^ 2 + A) + B ≤ (K + A + B + 1) * r * (1 + ‖f t y‖ ^ 2) := by
      have h5 : 0 ≤ (K + A + B) * (r * ‖f t y‖ ^ 2) := by positivity
      have h6 : 0 ≤ K * r := by positivity
      have h7 : B ≤ B * r := le_mul_of_one_le_right hB hr
      linarith
    refine (abs_le.2 ⟨?_, ?_⟩).trans h4 <;> nlinarith
  · have hs := isSmoothFunctionFamily_spinorVector (hdir w) hf k
    have hvs : IsSmoothFunctionFamily fun (_ : ℝ) y => v w y k :=
      isSmoothFunctionFamily_const (contMDiff_pi_space.1 (hv.contMDiff w) k)
    have hbs : IsSmoothFunctionFamily fun (_ : ℝ) y => b w y k :=
      isSmoothFunctionFamily_const (contMDiff_pi_space.1 (hb.contMDiff w) k)
    have h0 : IsSmoothFunctionFamily
        fun t y => r * (spinorVector (direction (he w) (u w) y) (f t y) k - v w y k) :=
      (hs.sub hvs).const_smul r
    rw [pathDeriv_add h0 hbs, pathDeriv_const_mul r (hs.sub hvs), pathDeriv_sub hs hvs]
    have h1 := abs_le.1 (h w hw a f ha hf i k t y)
    have h2 := abs_le.1 ((hvA w hw k t y).2 i)
    have h3 := abs_le.1 ((hbB w hw k t y).2 i)
    set N := ‖f t y‖ ^ 2 + ‖f t y‖ * gradientNorm (he w) (u w) a f t y
    have hN : 0 ≤ N := add_nonneg (sq_nonneg _) (mul_nonneg (norm_nonneg _)
      (gradientNorm_nonneg _ _))
    have h4 : r * (K * N + A) + B ≤ (K + A + B + 1) * r * (1 + N) := by
      have h5 : 0 ≤ (A + B + 1) * (r * N) := by positivity
      have h6 : 0 ≤ (K + 1) * r := by positivity
      have h7 : B ≤ B * r := le_mul_of_one_le_right hB hr
      linarith
    rw [add_assoc 1]
    refine (abs_le.2 ⟨?_, ?_⟩).trans h4 <;> nlinarith

include hE hdir hn hM hv hb in
/-- **The bounds of the curvature of a solution and of its divergence.**  Here `L` bounds the
curvature along the frame. -/
theorem exists_curvature_bounds [T2Space Y] : ∃ K, 0 ≤ K ∧ ∀ w ∈ M, ∀ r, 1 ≤ r → ∀ z t y,
    IsPathAt (he w) (u w) (v w) (b w) r z t y → ∀ L,
      (∀ k, |MonopoleFloer.starCurvature (he w) (u w) (z t).1 y k| ≤ L) →
      (∀ i j, |pathCurvature (he w) (u w) (fun t => (z t).1) i j t y| ≤
        K * r * (1 + ‖(z t).2 y‖ ^ 2) + L) ∧
      ∀ j, |∑ i, pathDeriv (e w) i (pathCurvature (he w) (u w) (fun t => (z t).1) i j) t y| ≤
        K * (r * (1 + ‖(z t).2 y‖ ^ 2 + ‖(z t).2 y‖ *
          gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y) + L) := by
  obtain ⟨K, hK, h⟩ := exists_abs_pathDeriv_le hE hdir hn hM hv hb
  obtain ⟨C, hC, hc⟩ := exists_norm_le_of_isCompact hM fun p : Fin 3 × Fin 3 × Fin 3 =>
    hE.structureFunction he p.1 p.2.1 p.2.2
  obtain ⟨D, hD, hd⟩ := exists_norm_le_of_isCompact hM fun i : Fin 3 =>
    IsSmoothFunctionFamily.sum fun j => hE.structureFunction he j i j
  refine ⟨3 * K + 3 * C * K + 3 * C + 3 * D, by positivity, fun w hw r hr z t y hz L hL => ?_⟩
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  set f : ℝ → Y → Fin 3 → ℝ := fun t y k => deriv (fun s => (z s).1 y k) t +
    MonopoleFloer.starCurvature (he w) (u w) (z t).1 y k
  have hf : IsSmoothFunctionFamily f := contMDiff_pi_space.2 fun k =>
    (ha.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)).deriv.add
      (isSmoothFunctionFamily_starCurvature (hdir w) ha k)
  have heq (t : ℝ) (y : Y) (k : Fin 3) : deriv (fun s => (z s).1 y k) t =
      f t y k - MonopoleFloer.starCurvature (he w) (u w) (z t).1 y k :=
    (add_sub_cancel_right _ _).symm
  set g : ℝ → Y → Fin 3 → ℝ := fun t y k =>
    r * (spinorVector (direction (he w) (u w) y) ((z t).2 y) k - v w y k) + b w y k
  have hfg (k : Fin 3) : ∀ᶠ p in 𝓝 (t, y), f p.1 p.2 k = g p.1 p.2 k :=
    hz.deriv_form.mono fun p hp => by
      simp only [f, g, hp k]
      ring
  have h1 (k : Fin 3) : |f t y k| ≤ K * r * (1 + ‖(z t).2 y‖ ^ 2) ∧
      ∀ i, |pathDeriv (e w) i (fun t y => f t y k) t y| ≤ K * r * (1 + ‖(z t).2 y‖ ^ 2 +
        ‖(z t).2 y‖ * gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y) := by
    have h2 := h w hw _ _ ha hφ r hr k t y
    refine ⟨(congrArg abs (hfg k).self_of_nhds).trans_le h2.1, fun i => ?_⟩
    rw [pathDeriv_congr (f := fun t y => f t y k) (g := fun t y => g t y k) (hfg k)]
    exact h2.2 i
  have hN := norm_nonneg ((z t).2 y)
  have hG := gradientNorm_nonneg (he := he w) (u := u w) (a := fun t => (z t).1)
    (f := fun t => (z t).2) t y
  set N := ‖(z t).2 y‖
  set G := gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  set P := 3 * K + 3 * C * K + 3 * C + 3 * D
  have hKP : K ≤ P := by
    have : 0 ≤ 2 * K + 3 * C * K + 3 * C + 3 * D := by positivity
    simp only [P]
    linarith
  have hX : 0 ≤ r * (1 + N ^ 2 + N * G) := by positivity
  refine ⟨fun i j => ?_, fun j => ?_⟩
  · have h2 : 0 ≤ P * r * (1 + N ^ 2) := by positivity
    have h3 (k : Fin 3) : |pathCurvature (he w) (u w) (fun t => (z t).1) none (some k) t y| ≤
        P * r * (1 + N ^ 2) + L := by
      refine (congrArg abs (heq t y k)).trans_le ((abs_sub _ _).trans (add_le_add ?_ (hL k)))
      exact (h1 k).1.trans (by gcongr)
    rcases i with _ | i <;> rcases j with _ | j
    · rw [pathCurvature_self, abs_zero]
      positivity
    · exact h3 j
    · rw [pathCurvature_swap, abs_neg]
      exact h3 i
    · rcases eq_or_exists_eq_add i j with rfl | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
      · rw [pathCurvature_self, abs_zero]
        positivity
      · exact (hL k).trans (le_add_of_nonneg_left h2)
      · rw [pathCurvature_swap, abs_neg]
        exact (hL k).trans (le_add_of_nonneg_left h2)
  · cases j with
    | none =>
      rw [sum_pathDeriv_pathCurvature_none (hdir w) ha hf heq (hn w), abs_neg]
      have h2 (i : Fin 3) : |frameDeriv (e w) i (fun y => f t y i) y +
          frameDivergence (he w) i y * MonopoleFloer.starCurvature (he w) (u w) (z t).1 y i| ≤
            K * r * (1 + N ^ 2 + N * G) + D * L := by
        refine (abs_add_le _ _).trans (add_le_add ((h1 i).2 (some i)) ?_)
        rw [abs_mul]
        exact mul_le_mul (hd i w hw y) (hL i) (abs_nonneg _) hD
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h2 i).trans ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h3 : 0 ≤ (3 * C * K + 3 * C + 3 * D) * (r * (1 + N ^ 2 + N * G)) +
        (3 * K + 3 * C * K + 3 * C) * L := by positivity
      simp only [P]
      push_cast
      linarith
    | some k =>
      rw [sum_pathDeriv_pathCurvature_some (hdir w) ha hf heq]
      have h2 (g : Fin 3 → ℝ) {B : ℝ} (hg : ∀ l, |g l| ≤ B) :
          |∑ l, structureFunction (he w) (k + 1) (k + 2) l y * g l| ≤ 3 * (C * B) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => ?_).trans_eq
          ((Finset.sum_const (C * B)).trans (by simp)))
        rw [abs_mul]
        exact mul_le_mul (hc (k + 1, k + 2, l) w hw y) (hg l) (abs_nonneg _) hC
      have h3 : |frameCurl (he w) (fun i y => f t y i) k y| ≤
          2 * (K * r * (1 + N ^ 2 + N * G)) + 3 * (C * (K * r * (1 + N ^ 2))) := by
        rw [two_mul]
        exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
          ((h1 (k + 2)).2 (some (k + 1))) ((h1 (k + 1)).2 (some (k + 2)))))
            (h2 _ fun l => (h1 l).1))
      refine ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
        (add_le_add ((h1 k).2 none) h3)) (h2 _ hL))).trans ?_
      have h4 : 0 ≤ 3 * C * K * (r * (N * G)) + (3 * C + 3 * D) * (r * (1 + N ^ 2 + N * G)) +
        (3 * K + 3 * C * K + 3 * D) * L := by positivity
      simp only [P]
      linarith

end Family

end SeibergWitten.LargeField
