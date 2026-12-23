/-
The Laplacians of the lengths of the two parts of the spinor of a solution.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Laplacian

/-!
# The two parts of the spinor of a solution

Let `φ = α + β` be the spinor of a solution with the perturbation `r v - b`.  Up to terms which do
not depend on `r` the Laplacians of `|α|²` and `|β|²` are `2 |∇ α|² + r (|φ|² - 1) |α|²` and
`2 |∇ β|² + r (|φ|² + 1) |β|²`.

## Main definitions

* `SeibergWitten.LargeField.alphaPath`, `SeibergWitten.LargeField.betaPath`: the two parts.
* `SeibergWitten.LargeField.gradientNorm he u a f`: the length of the covariant derivative.

## Main results

* `SeibergWitten.LargeField.exists_abs_pathLaplacian_sub_le`: the two Laplacians.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Quaternion Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The length of the covariant derivative of a path of spinors, in the time and along the frame. -/
def gradientNorm (a : ℝ → Y → Fin 3 → ℝ) (f : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : ℝ :=
  √(∑ i, ‖covariantPath he u a i f t y‖ ^ 2)

variable (v : Y → Fin 3 → ℝ)

/-- The part `α` of the spinors of a path. -/
def alphaPath (z : ℝ → MonopoleFloer.Field Y) (t : ℝ) (y : Y) : ℍ[ℝ] :=
  alphaPart (v y) (direction he u y) ((z t).2 y)

/-- The part `β` of the spinors of a path. -/
def betaPath (z : ℝ → MonopoleFloer.Field Y) (t : ℝ) (y : Y) : ℍ[ℝ] :=
  betaPart (v y) (direction he u y) ((z t).2 y)

variable {he u v} {a : ℝ → Y → Fin 3 → ℝ} {f g : ℝ → Y → ℍ[ℝ]} {b : Y → Fin 3 → ℝ} {r : ℝ}
  {z : ℝ → MonopoleFloer.Field Y}

theorem gradientNorm_nonneg (t : ℝ) (y : Y) : 0 ≤ gradientNorm he u a f t y := Real.sqrt_nonneg _

theorem gradientNorm_sq (t : ℝ) (y : Y) :
    gradientNorm he u a f t y ^ 2 = ∑ i, ‖covariantPath he u a i f t y‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem norm_covariantPath_le (i : Option (Fin 3)) (t : ℝ) (y : Y) :
    ‖covariantPath he u a i f t y‖ ≤ gradientNorm he u a f t y :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖covariantPath he u a i f t y‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- The sum of the lengths of the four derivatives. -/
theorem jetSize_one_le (t : ℝ) (y : Y) :
    jetSize he u a 1 f t y ≤ ‖f t y‖ + 4 * gradientNorm he u a f t y := by
  refine add_le_add le_rfl ((Finset.sum_le_sum fun i _ => norm_covariantPath_le i t y).trans_eq ?_)
  simp

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)

theorem gradientNorm_add_le (hf : IsSmoothFunctionFamily f) (hg : IsSmoothFunctionFamily g) (t : ℝ)
    (y : Y) : gradientNorm he u a (fun t y => f t y + g t y) t y ≤
      gradientNorm he u a f t y + gradientNorm he u a g t y := by
  have h (f : ℝ → Y → ℍ[ℝ]) : gradientNorm he u a f t y =
      ‖WithLp.toLp 2 fun i => covariantPath he u a i f t y‖ := by
    rw [gradientNorm, PiLp.norm_eq_of_L2]
  rw [h, h, h]
  refine (congrArg norm ?_).trans_le (norm_add_le _ _)
  ext i : 1
  simp [covariantPath_add i hf hg]

theorem gradientNorm_sub_le (hf : IsSmoothFunctionFamily f) (hg : IsSmoothFunctionFamily g) (t : ℝ)
    (y : Y) : gradientNorm he u a (fun t y => f t y - g t y) t y ≤
      gradientNorm he u a f t y + gradientNorm he u a g t y := by
  have h1 : gradientNorm he u a (fun t y => (-1 : ℝ) • g t y) t y = gradientNorm he u a g t y := by
    simp only [gradientNorm, covariantPath_const_smul _ _ hg]
    simp
  have h2 := gradientNorm_add_le (he := he) (u := u) (a := a) hf (hg.const_smul (-1)) t y
  rw [h1] at h2
  simpa only [neg_one_smul, ← sub_eq_add_neg] using h2

omit [IsManifold (𝓡 3) ∞ Y] in
theorem isSmoothFunctionFamily_norm_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : ℝ → Y → V} (hf : IsSmoothFunctionFamily f) :
    IsSmoothFunctionFamily fun t y => ‖f t y‖ ^ 2 := by
  have h := isSmoothFunctionFamily_bilin (innerSL ℝ) hf hf
  exact h.congr fun p => (real_inner_self_eq_norm_sq _).symm

include hdir in
theorem isSmoothFunctionFamily_gradientNorm_sq (ha : IsSmoothFunctionFamily a)
    (hf : IsSmoothFunctionFamily f) :
    IsSmoothFunctionFamily fun t y => gradientNorm he u a f t y ^ 2 := by
  simp only [gradientNorm_sq]
  exact .sum fun i => isSmoothFunctionFamily_norm_sq
    (isSmoothFunctionFamily_covariantPath hdir ha i hf)

include hn hv1 in
theorem norm_sq_spinor_eq (t : ℝ) (y : Y) : ‖(z t).2 y‖ ^ 2 =
    ‖alphaPath he u v z t y‖ ^ 2 + ‖betaPath he u v z t y‖ ^ 2 := norm_sq_eq (hv1 y) (hn y)

theorem alphaPath_add_betaPath (t : ℝ) (y : Y) :
    alphaPath he u v z t y + betaPath he u v z t y = (z t).2 y := alphaPart_add_betaPart _ _ _

include hdir hv in
theorem isSmoothFunctionFamily_alphaPath (hz : MonopoleFloer.IsSmoothFamily z) :
    IsSmoothFunctionFamily (alphaPath he u v z) := by
  have h1 : IsSmoothFunctionFamily fun t => (z t).2 := hz.2
  exact (h1.sub (isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
    (isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hv)) h1)
    (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir)))).const_smul (1 / 2)

include hdir hv in
theorem isSmoothFunctionFamily_betaPath (hz : MonopoleFloer.IsSmoothFamily z) :
    IsSmoothFunctionFamily (betaPath he u v z) := by
  have h1 : IsSmoothFunctionFamily fun t => (z t).2 := hz.2
  exact (h1.add (isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
    (isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hv)) h1)
    (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir)))).const_smul (1 / 2)

include hdir hv in
/-- The first derivatives of the spinor are bounded by those of its parts. -/
theorem jetSize_one_spinor_le (hz : MonopoleFloer.IsSmoothFamily z) (t : ℝ) (y : Y) :
    jetSize he u (fun t => (z t).1) 1 (fun t => (z t).2) t y ≤
      4 * (‖(z t).2 y‖ + gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y +
        gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y) := by
  have h := gradientNorm_add_le (he := he) (u := u) (a := fun t => (z t).1)
    (isSmoothFunctionFamily_alphaPath hdir hv hz)
    (isSmoothFunctionFamily_betaPath hdir hv hz) t y
  simp only [alphaPath_add_betaPath] at h
  linarith [jetSize_one_le (he := he) (u := u) (a := fun t => (z t).1) (f := fun t => (z t).2) t y,
    norm_nonneg ((z t).2 y)]

section Family

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : Set W}
  {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ}
  {u : W → (x : Y) → TangentSpace (𝓡 3) x} {v b : W → Y → Fin 3 → ℝ}

/-- **The Laplacians of the squares of the lengths of the parts of a solution**, with the same
constant for all structures of a smooth family with parameters in a compact set. -/
theorem exists_abs_pathLaplacian_sub_le_family [CompactSpace Y] (hE : IsFrameFamily e)
    (hdir : ∀ w, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he w) (u w)))
    (hn : ∀ w y, direction (he w) (u w) y ⬝ᵥ direction (he w) (u w) y = 1) (hM : IsCompact M)
    (hv : IsSmoothFunctionFamily v) (hv1 : ∀ w y, v w y ⬝ᵥ v w y = 1)
    (hb : IsSmoothFunctionFamily b) : ∃ K, 0 ≤ K ∧ ∀ w ∈ M, ∀ r z t y,
      IsPathAt (he w) (u w) (v w) (b w) r z t y →
      |pathLaplacian (e w) (fun t y => ‖alphaPath (he w) (u w) (v w) z t y‖ ^ 2) t y -
        (2 * gradientNorm (he w) (u w) (fun t => (z t).1)
            (alphaPath (he w) (u w) (v w) z) t y ^ 2 +
          r * (‖(z t).2 y‖ ^ 2 - 1) * ‖alphaPath (he w) (u w) (v w) z t y‖ ^ 2)| ≤
        K * ‖alphaPath (he w) (u w) (v w) z t y‖ * (‖(z t).2 y‖ +
          gradientNorm (he w) (u w) (fun t => (z t).1) (alphaPath (he w) (u w) (v w) z) t y +
          gradientNorm (he w) (u w) (fun t => (z t).1) (betaPath (he w) (u w) (v w) z) t y) ∧
      |pathLaplacian (e w) (fun t y => ‖betaPath (he w) (u w) (v w) z t y‖ ^ 2) t y -
        (2 * gradientNorm (he w) (u w) (fun t => (z t).1)
            (betaPath (he w) (u w) (v w) z) t y ^ 2 +
          r * (‖(z t).2 y‖ ^ 2 + 1) * ‖betaPath (he w) (u w) (v w) z t y‖ ^ 2)| ≤
        K * ‖betaPath (he w) (u w) (v w) z t y‖ * (‖(z t).2 y‖ +
          gradientNorm (he w) (u w) (fun t => (z t).1) (alphaPath (he w) (u w) (v w) z) t y +
          gradientNorm (he w) (u w) (fun t => (z t).1) (betaPath (he w) (u w) (v w) z) t y) := by
  have hT (s : ℝ) := isLowerOrderOn_partRemainder hE hdir hn hM hv hb s
  choose K hK hT' using fun s => (hT s).bound 0
  refine ⟨8 * (K (-1) + K 1), by linarith [hK (-1), hK 1], fun w hw r z t y hz => ?_⟩
  have hvw := hv.contMDiff w
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.smooth.2
  have h0 {s : ℝ} (hs : s ^ 2 = 1) (hKs : K s ≤ K (-1) + K 1) {p : ℝ → Y → ℍ[ℝ]}
      (hp : p = fun t y => (1 / 2 : ℝ) • (z t).2 y +
        (s / 2) • (imQ (v w y) * (z t).2 y * imQ (direction (he w) (u w) y)))
      (hps : IsSmoothFunctionFamily p) :
      |pathLaplacian (e w) (fun t y => ‖p t y‖ ^ 2) t y -
        (2 * gradientNorm (he w) (u w) (fun t => (z t).1) p t y ^ 2 +
          r * (‖(z t).2 y‖ ^ 2 + s) * ‖p t y‖ ^ 2)| ≤
        8 * (K (-1) + K 1) * ‖p t y‖ * (‖(z t).2 y‖ +
          gradientNorm (he w) (u w) (fun t => (z t).1) (alphaPath (he w) (u w) (v w) z) t y +
          gradientNorm (he w) (u w) (fun t => (z t).1) (betaPath (he w) (u w) (v w) z) t y) := by
    have h1 := covariantLaplacian_part_eq (hdir w) (hn w) hvw (hv1 w) hs hz
    rw [← hp, show (1 / 2 : ℝ) • (z t).2 y + (s / 2) • (imQ (v w y) * (z t).2 y *
      imQ (direction (he w) (u w) y)) = p t y by rw [hp]] at h1
    have h3 := hT' s w hw _ _ ha hφ t y
    rw [zero_add] at h3
    have h4 := jetSize_one_spinor_le (hdir w) hvw hz.smooth t y
    rw [pathLaplacian_norm_sq (a := fun t => (z t).1) (hdir w) (hn w) ha hps, h1,
      gradientNorm_sq, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    set R := partRemainder (he w) (u w) (v w) (b w) s (fun t => (z t).1) (fun t => (z t).2) t y
    have h5 := abs_real_inner_le_norm (p t y) R
    have h6 : ‖R‖ ≤ (K (-1) + K 1) * (4 * (‖(z t).2 y‖ +
        gradientNorm (he w) (u w) (fun t => (z t).1) (alphaPath (he w) (u w) (v w) z) t y +
        gradientNorm (he w) (u w) (fun t => (z t).1) (betaPath (he w) (u w) (v w) z) t y)) :=
      h3.trans (mul_le_mul hKs h4 (jetSize_nonneg _ _ _ _) (by linarith [hK (-1), hK 1]))
    calc _ = 2 * |⟪p t y, R⟫| := by
          rw [← abs_two (α := ℝ), ← abs_mul, abs_two]
          congr 1
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (h5.trans (mul_le_mul_of_nonneg_left h6 (norm_nonneg _))) zero_le_two
      _ = _ := by ring
  refine ⟨h0 (s := -1) (by norm_num) (by linarith [hK 1]) ?_
    (isSmoothFunctionFamily_alphaPath (hdir w) hvw hz.smooth), h0 (s := 1) (by norm_num)
      (by linarith [hK (-1)]) ?_ (isSmoothFunctionFamily_betaPath (hdir w) hvw hz.smooth)⟩
  · funext t y
    rw [alphaPath, alphaPart]
    module
  · funext t y
    rw [betaPath, betaPart]
    module

end Family

include hdir hn hv hv1 in
/-- **The Laplacians of the squares of the lengths of the parts of a solution.** -/
theorem exists_abs_pathLaplacian_sub_le [CompactSpace Y]
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) :
    ∃ K, 0 ≤ K ∧ ∀ r z t y, IsPathAt he u v b r z t y →
      |pathLaplacian e (fun t y => ‖alphaPath he u v z t y‖ ^ 2) t y -
        (2 * gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y ^ 2 +
          r * (‖(z t).2 y‖ ^ 2 - 1) * ‖alphaPath he u v z t y‖ ^ 2)| ≤
        K * ‖alphaPath he u v z t y‖ * (‖(z t).2 y‖ +
          gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y +
          gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y) ∧
      |pathLaplacian e (fun t y => ‖betaPath he u v z t y‖ ^ 2) t y -
        (2 * gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y ^ 2 +
          r * (‖(z t).2 y‖ ^ 2 + 1) * ‖betaPath he u v z t y‖ ^ 2)| ≤
        K * ‖betaPath he u v z t y‖ * (‖(z t).2 y‖ +
          gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y +
          gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y) := by
  obtain ⟨K, hK, h⟩ := exists_abs_pathLaplacian_sub_le_family (W := ℝ) (he := fun _ => he)
    (u := fun _ => u) (isFrameFamily_const he) (fun _ => hdir) (fun _ => hn) isCompact_singleton
    (isSmoothFunctionFamily_const hv) (fun _ => hv1) (isSmoothFunctionFamily_const hb)
  exact ⟨K, hK, h 0 rfl⟩

end SeibergWitten.LargeField
