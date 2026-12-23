/-
Bounds of the spinor of a solution over an open set of the cylinder.
-/
import Canon.Lemmas.SeibergWitten.LargeField.GradientBounds
import Canon.Lemmas.SeibergWitten.LargeField.InteriorMaximum
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The spinor inside an open set

Let `φ = α + β` be the spinor of a solution with the perturbation `r v - b` over an open set of the
cylinder, for large `r`.  On compact subsets `|φ|² ≤ 1 + κ / r`.  If the curvature is at most a
multiple of `r`, then `|∇ φ|² ≤ κ r`, and if `r |β|²` is bounded as well, then `|∇ β|² ≤ κ`.  The
constants are the same for a compact family of structures and do not depend on the solution over the
rest of the cylinder.

## Main results

* `SeibergWitten.LargeField.exists_norm_sq_spinor_le_inside`: the bound of `φ`.
* `SeibergWitten.LargeField.exists_gradientNorm_sq_le_inside`: the bound of `∇ φ`.
* `SeibergWitten.LargeField.exists_gradientNorm_sq_betaPath_le_inside`: the bound of `∇ β`.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

/-- The inequality behind the bounds of the spinor: `N`, `m`, `s` are the lengths of the spinor and
of its parts, `A`, `B` those of the derivatives, `x`, `y` the Laplacians. -/
theorem add_le_of_spinor_bounds {K r N m s A B x y : ℝ} (hK : 0 ≤ K) (hN : 0 ≤ N) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (h : N ^ 2 = m ^ 2 + s ^ 2)
    (hx : |x - (2 * A ^ 2 + r * (N ^ 2 - 1) * m ^ 2)| ≤ K * m * (N + A + B))
    (hy : |y - (2 * B ^ 2 + r * (N ^ 2 + 1) * s ^ 2)| ≤ K * s * (N + A + B)) :
    A ^ 2 + B ^ 2 + r * (N ^ 2 * (N ^ 2 - 1) + 2 * s ^ 2) - 2 * K * (1 + K) * N ^ 2 ≤ x + y := by
  have hmN : m ≤ N := abs_le_of_sq_le_sq' (by nlinarith) hN |>.2
  have hsN : s ≤ N := abs_le_of_sq_le_sq' (by nlinarith) hN |>.2
  have h3 : K * m * (N + A + B) + K * s * (N + A + B) ≤
      2 * K * N ^ 2 + 2 * K ^ 2 * N ^ 2 + A ^ 2 + B ^ 2 := by
    have h4 : K * (m + s) * (N + A + B) ≤ K * (2 * N) * (N + A + B) := by gcongr; linarith
    nlinarith [sq_nonneg (A - K * N), sq_nonneg (B - K * N)]
  have h5 : r * (N ^ 2 - 1) * m ^ 2 + r * (N ^ 2 + 1) * s ^ 2 =
      r * (N ^ 2 * (N ^ 2 - 1) + 2 * s ^ 2) := by
    rw [h]
    ring
  linarith [(abs_le.1 hx).1, (abs_le.1 hy).1]

section Single

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The derivative of a finite sum. -/
theorem pathDeriv_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → Y → ℝ}
    (hf : ∀ i, IsSmoothFunctionFamily (f i)) (i : Option (Fin 3)) (t : ℝ) (y : Y) :
    pathDeriv e i (fun t y => ∑ j ∈ s, f j t y) t y = ∑ j ∈ s, pathDeriv e i (f j) t y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using congrFun (congrFun (pathDeriv_const e (0 : ℝ) i) t) y
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    refine (congrFun (congrFun (pathDeriv_add (hf j) (.sum hf) i) t) y).trans ?_
    rw [ih]

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- The derivative of the length of the derivative of a path of spinors. -/
theorem abs_pathDeriv_gradientNorm_sq_le
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {a : ℝ → Y → Fin 3 → ℝ} {f : ℝ → Y → ℍ[ℝ]}
    (ha : IsSmoothFunctionFamily a) (hf : IsSmoothFunctionFamily f) (i : Option (Fin 3)) (t : ℝ)
    (y : Y) : |pathDeriv e i (fun t y => gradientNorm he u a f t y ^ 2) t y| ≤
      8 * (gradientNorm he u a f t y * hessianNorm he u a f t y) := by
  have hd (j : Option (Fin 3)) := isSmoothFunctionFamily_covariantPath (he := he) hdir ha j hf
  have h1 (j : Option (Fin 3)) :
      |pathDeriv e i (fun t y => ‖covariantPath he u a j f t y‖ ^ 2) t y| ≤
        2 * (gradientNorm he u a f t y * hessianNorm he u a f t y) :=
    (abs_pathDeriv_norm_sq_le (a := a) hdir hn (hd j) i t y).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (norm_covariantPath_le j t y) (gradientNorm_covariantPath_le j t y)
        (gradientNorm_nonneg _ _) (gradientNorm_nonneg _ _)) zero_le_two)
  simp only [gradientNorm_sq]
  rw [pathDeriv_sum _ fun j => isSmoothFunctionFamily_norm_sq (hd j)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun j _ => h1 j).trans_eq ?_)
  simp
  ring

end Single

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : Set W}
  {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ}
  {u : W → (x : Y) → TangentSpace (𝓡 3) x} {v b : W → Y → Fin 3 → ℝ} (hE : IsFrameFamily e)
  (hdir : ∀ w, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he w) (u w)))
  (hn : ∀ w y, direction (he w) (u w) y ⬝ᵥ direction (he w) (u w) y = 1) (hM : IsCompact M)
  (hv : IsSmoothFunctionFamily v) (hv1 : ∀ w y, v w y ⬝ᵥ v w y = 1) (hb : IsSmoothFunctionFamily b)
  {O A : Set (ℝ × Y)} (hO : IsOpen O) (hA : IsCompact A) (hAO : A ⊆ O)

include hE hdir hn hM hv hv1 hb in
omit [T2Space Y] in
/-- **The Laplacian of the length of the spinor.** -/
theorem exists_gradientNorm_sq_add_le_pathLaplacian : ∃ K, 0 ≤ K ∧ ∀ w ∈ M, ∀ r z t y,
    IsPathAt (he w) (u w) (v w) (b w) r z t y →
      gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 / 2 +
        r * (‖(z t).2 y‖ ^ 2 * (‖(z t).2 y‖ ^ 2 - 1) +
          2 * ‖betaPath (he w) (u w) (v w) z t y‖ ^ 2) - K * ‖(z t).2 y‖ ^ 2 ≤
      pathLaplacian (e w) (fun t y => ‖(z t).2 y‖ ^ 2) t y := by
  obtain ⟨K, hK, h⟩ := exists_abs_pathLaplacian_sub_le_family hE hdir hn hM hv hv1 hb
  refine ⟨2 * K * (1 + K), by positivity, fun w hw r z t y hz => ?_⟩
  have hvw := hv.contMDiff w
  obtain ⟨h1, h2⟩ := h w hw r z t y hz
  have hα := isSmoothFunctionFamily_alphaPath (he := he w) (u := u w) (hdir w) hvw hz.smooth
  have hβ := isSmoothFunctionFamily_betaPath (he := he w) (u := u w) (hdir w) hvw hz.smooth
  have hs : (fun t y => ‖(z t).2 y‖ ^ 2) = fun t y =>
      ‖alphaPath (he w) (u w) (v w) z t y‖ ^ 2 + ‖betaPath (he w) (u w) (v w) z t y‖ ^ 2 :=
    funext fun t => funext fun y => norm_sq_spinor_eq (hn w) (hv1 w) t y
  have h3 := gradientNorm_add_le (he := he w) (u := u w) (a := fun t => (z t).1) hα hβ t y
  simp only [alphaPath_add_betaPath] at h3
  have h4 := add_le_of_spinor_bounds hK (norm_nonneg _) (gradientNorm_nonneg _ _)
    (gradientNorm_nonneg _ _) (norm_sq_spinor_eq (hn w) (hv1 w) t y) h1 h2
  rw [hs, pathLaplacian_add (he w) (isSmoothFunctionFamily_norm_sq hα)
    (isSmoothFunctionFamily_norm_sq hβ)]
  have h5 := pow_le_pow_left₀ (gradientNorm_nonneg _ _) h3 2
  linarith [sq_nonneg
    (gradientNorm (he w) (u w) (fun t => (z t).1) (alphaPath (he w) (u w) (v w) z) t y -
      gradientNorm (he w) (u w) (fun t => (z t).1) (betaPath (he w) (u w) (v w) z) t y)]

include hE hdir hn hM hv hv1 hb hO hA hAO in
/-- **The bound of the spinor inside an open set.** -/
theorem exists_norm_sq_spinor_le_inside : ∃ κ, 1 ≤ κ ∧ ∀ w ∈ M, ∀ r, 1 ≤ r → ∀ z,
    (∀ p ∈ O, IsPathAt (he w) (u w) (v w) (b w) r z p.1 p.2) →
    (∀ p ∈ O, ‖(z p.1).2 p.2‖ ≤ 2) → ∀ p ∈ A, ‖(z p.1).2 p.2‖ ^ 2 ≤ 1 + κ / r := by
  obtain ⟨K, hK, h⟩ := exists_gradientNorm_sq_add_le_pathLaplacian hE hdir hn hM hv hv1 hb
  obtain ⟨C, hC, H⟩ := exists_le_of_le_pathLaplacian (he := he) hE hM hO hA hAO
  refine ⟨3 * C + (3 * (4 * K) + 3), by linarith, fun w hw r hr z hz hφ p hp => ?_⟩
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hφs := isSmoothFunctionFamily_norm_sq (f := fun t => (z t).2) (hz p (hAO hp)).smooth.2
  have hc : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => (1 : ℝ) := contMDiff_const
  have hφ4 (q : ℝ × Y) (hq : q ∈ O) : ‖(z q.1).2 q.2‖ ^ 2 ≤ 4 :=
    (pow_le_pow_left₀ (norm_nonneg _) (hφ q hq) 2).trans (by norm_num)
  have key := H w hw r hr (fun t y => ‖(z t).2 y‖ ^ 2 - 1) (hφs.sub hc) 3 (4 * K) (by norm_num)
    (by positivity) (fun q hq => sub_le_iff_le_add.2 ((hφ4 q hq).trans (by norm_num)))
        (fun q hq h0 => ?_) p hp
  · have h1 : C * 3 / r ^ 2 ≤ 3 * C / r := by
      rw [mul_comm]
      gcongr
      nlinarith
    rw [add_div]
    linarith
  · have h1 := h w hw r z q.1 q.2 (hz q hq)
    have h2 := hφ4 q hq
    rw [pathLaplacian_sub (he w) hφs hc, pathLaplacian_time (fun _ => (1 : ℝ)), deriv_const',
      deriv_const, sub_zero]
    have h3 : r * (‖(z q.1).2 q.2‖ ^ 2 - 1) ≤
        r * (‖(z q.1).2 q.2‖ ^ 2 * (‖(z q.1).2 q.2‖ ^ 2 - 1)) := by
      gcongr
      exact le_mul_of_one_le_left h0.le (sub_nonneg.1 h0.le)
    have h4 := mul_le_mul_of_nonneg_left h2 hK
    have h5 : 0 ≤ r * (2 * ‖betaPath (he w) (u w) (v w) z q.1 q.2‖ ^ 2) := by positivity
    have h6 := mul_pos hr0 h0
    have h7 := sq_nonneg
      (gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) q.1 q.2)
    linarith

include hE hdir hn hM hv hv1 hb hO hA hAO in
/-- **The bound of the derivative of the spinor inside an open set.**  Here `L r` bounds the
curvature. -/
theorem exists_gradientNorm_sq_le_inside {L : ℝ} (hL : 0 ≤ L) : ∃ κ, 0 < κ ∧ ∀ w ∈ M, ∀ r, 1 ≤ r →
    ∀ z, (∀ p ∈ O, IsPathAt (he w) (u w) (v w) (b w) r z p.1 p.2) →
    (∀ p ∈ O, ‖(z p.1).2 p.2‖ ^ 2 ≤ 2) →
    (∀ p ∈ O, ∀ k, |MonopoleFloer.starCurvature (he w) (u w) (z p.1).1 p.2 k| ≤ L * r) → ∀ p ∈ A,
      gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) p.1 p.2 ^ 2 ≤ κ * r := by
  obtain ⟨K, hK, h⟩ := exists_gradientNorm_sq_add_le_pathLaplacian hE hdir hn hM hv hv1 hb
  obtain ⟨C, hC, hG⟩ := exists_le_pathLaplacian_gradient_spinor hE hdir hn hM hv hb hL
  obtain ⟨ψ, hψ, hψ01, hψA, L', hL', hLO, hψL⟩ := exists_cutoff hO hA hAO
  have hψ2 : IsSmoothFunctionFamily fun t y => ψ t y * ψ t y := ContMDiff.mul hψ hψ
  obtain ⟨S, hS⟩ := hL'.exists_bound_of_continuousOn (f := Prod.fst) continuousOn_fst
  obtain ⟨D, hD, hψD⟩ := exists_abs_pathLaplacian_le (he := he) hE hM hψ S
  obtain ⟨D', hD', hqD⟩ := exists_abs_pathLaplacian_le (he := he) hE hM hψ2 S
  set C₃ := C + D' + 4096 * D ^ 2
  set l := 2 * C₃ + 2
  set C₄ := C₃ + l * (1 / 4 + 2 * K)
  refine ⟨C₄ + 2 * l, by positivity, fun w hw r hr z hz hφ hF p hp => ?_⟩
  have hr0 : 0 < r := by linarith
  have hz0 := (hz p (hAO hp)).smooth
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz0.1
  have hφs : IsSmoothFunctionFamily fun t => (z t).2 := hz0.2
  have hφ2 := isSmoothFunctionFamily_norm_sq hφs
  have hg := isSmoothFunctionFamily_gradientNorm_sq (he := he w) (hdir w) ha hφs
  have f1 : IsSmoothFunctionFamily fun t y => ψ t y * ψ t y *
    gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 := ContMDiff.mul hψ2 hg
  have f2 : IsSmoothFunctionFamily fun t y => l * r * ‖(z t).2 y‖ ^ 2 := hφ2.const_smul (l * r)
  have f3 : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => (C₄ + 2 * l) * r := contMDiff_const
  have hpos {q : ℝ × Y} (hq : 0 < ψ q.1 q.2) : q ∈ L' := by_contra fun h => hq.ne' (hψL q h)
  have hl : 0 < l := by positivity
  have hC₄ : 0 ≤ C₄ := by positivity
  have key := nonpos_of_pathLaplacian_pos (he w) ((f1.add f2).sub f3) hL'
    (W := {q | 0 < ψ q.1 q.2}) (isOpen_lt continuous_const hψ.continuous) (fun q hq => hpos hq)
    (fun q hq hq' => ?_) (fun q hq hq' => ?_) (hpos (by rw [hψA p hp]; exact one_pos))
  · rw [hψA p hp, mul_one, one_mul] at key
    have : 0 ≤ l * r * ‖(z p.1).2 p.2‖ ^ 2 := by positivity
    linarith
  · have h0 : ψ q.1 q.2 = 0 := le_antisymm (not_lt.1 hq') (hψ01 _ _).1
    have h1 := mul_le_mul_of_nonneg_left (hφ q (hLO hq)) (by positivity : 0 ≤ l * r)
    have h2 : 0 ≤ C₄ * r := by positivity
    rw [h0]
    linarith
  · have hqO := hLO (hpos hq)
    have hqS := hS q (hpos hq)
    have h1 := h w hw r z q.1 q.2 (hz q hqO)
    have h2 := hG w hw r hr z q.1 q.2 (hz q hqO) (hφ q hqO) (hF q hqO)
    have h3 (i : Option (Fin 3)) := abs_pathDeriv_gradientNorm_sq_le (he := he w) (hdir w) (hn w)
      ha hφs i q.1 q.2
    have h4 (i : Option (Fin 3)) : pathDeriv (e w) i (fun t y => ψ t y * ψ t y) q.1 q.2 =
        2 * (ψ q.1 q.2 * pathDeriv (e w) i ψ q.1 q.2) := by
      have := congrFun (congrFun (pathDeriv_smul (e := e w) hψ hψ i) q.1) q.2
      refine Eq.trans this ?_
      simp only [smul_eq_mul]
      ring
    obtain ⟨h5, -, -⟩ := hψD w hw q.1 hqS q.2
    obtain ⟨-, h6, -⟩ := hqD w hw q.1 hqS q.2
    rw [pathLaplacian_sub (he w) (f1.add f2) f3, pathLaplacian_add (he w) f1 f2,
      pathLaplacian_mul (he w) hψ2 hg, pathLaplacian_const_mul (he w) hφ2,
      pathLaplacian_time (fun _ => (C₄ + 2 * l) * r), deriv_const', deriv_const, sub_zero]
    have hG0 := gradientNorm_nonneg (he := he w) (u := u w) (a := fun t => (z t).1)
      (f := fun t => (z t).2) q.1 q.2
    have hH0 := hessianNorm_nonneg (he := he w) (u := u w) (a := fun t => (z t).1)
      (f := fun t => (z t).2) q.1 q.2
    have hN := sq_nonneg (‖(z q.1).2 q.2‖ ^ 2 - 1 / 2)
    have hN2 := hφ q hqO
    obtain ⟨hx0, hx1⟩ := hψ01 q.1 q.2
    set G := gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) q.1 q.2
    set H := hessianNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) q.1 q.2
    set x := ψ q.1 q.2
    set N := ‖(z q.1).2 q.2‖
    have k1 : |∑ i, pathDeriv (e w) i (fun t y => ψ t y * ψ t y) q.1 q.2 *
        pathDeriv (e w) i (fun t y =>
          gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y ^ 2) q.1 q.2| ≤
        4 * (2 * (x * D) * (8 * (G * H))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_).trans_eq (by simp; rfl))
      rw [abs_mul, h4, abs_mul, abs_mul, abs_two, abs_of_nonneg hx0]
      gcongr
      · exact h5 i
      · exact h3 i
    have k2 := (abs_le.1 k1).1
    have hG2 := sq_nonneg G
    have hxx : x * x ≤ 1 := mul_le_one₀ hx1 hx0 hx1
    have k3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hx0 hx0)
    have k4 : x * x * (C * r * (G ^ 2 + 1)) ≤ C * r * (G ^ 2 + 1) :=
      mul_le_of_le_one_left (by positivity) hxx
    have k5 := mul_le_mul_of_nonneg_right (abs_le.1 h6).1 hG2
    have k6 : l * r * (G ^ 2 / 2 - (1 / 4 + 2 * K) * r) ≤
        l * r * pathLaplacian (e w) (fun t y => ‖(z t).2 y‖ ^ 2) q.1 q.2 := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ h1) (by positivity)
      have a1 : 0 ≤ r * (N ^ 2 * (N ^ 2 - 1) + 1 / 4 +
          2 * ‖betaPath (he w) (u w) (v w) z q.1 q.2‖ ^ 2) := by
        have : 0 ≤ N ^ 2 * (N ^ 2 - 1) + 1 / 4 := by linarith
        positivity
      have a2 : K * N ^ 2 ≤ K * (2 * r) := by gcongr; linarith
      linarith
    have k7 : C₄ * r < G ^ 2 := by
      have a1 : 0 ≤ l * r * (2 - N ^ 2) := mul_nonneg (by positivity) (by linarith)
      have a2 : x * x * G ^ 2 ≤ G ^ 2 := mul_le_of_le_one_left hG2 hxx
      linarith
    have k8 := mul_lt_mul_of_pos_left k7 hr0
    have k9 : (D' + 4096 * D ^ 2) * G ^ 2 ≤ (D' + 4096 * D ^ 2) * G ^ 2 * r :=
      le_mul_of_one_le_right (by positivity) hr
    have k10 : C₃ * r ≤ C₃ * r * r := le_mul_of_one_le_right (by positivity) hr
    have k11 : 0 ≤ (D' + 4096 * D ^ 2) * r := by positivity
    have k12 := sq_nonneg (x * H - 64 * D * G)
    simp only [C₄, C₃, l] at k6 k8 k10 ⊢
    linarith

include hE hdir hn hM hv hv1 hb hO hA hAO in
/-- **The bound of the derivative of `β` inside an open set.** -/
theorem exists_gradientNorm_sq_betaPath_le_inside {L p q : ℝ} (hL : 0 ≤ L) (hp : 0 ≤ p)
    (hq : 0 ≤ q) : ∃ κ, 0 < κ ∧ ∀ w ∈ M, ∀ r, 1 ≤ r → ∀ z,
    (∀ x ∈ O, IsPathAt (he w) (u w) (v w) (b w) r z x.1 x.2) →
    (∀ x ∈ O, ‖(z x.1).2 x.2‖ ^ 2 ≤ 2) →
    (∀ x ∈ O, r * ‖betaPath (he w) (u w) (v w) z x.1 x.2‖ ^ 2 ≤ p) →
    (∀ x ∈ O, gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) x.1 x.2 ^ 2 ≤ q * r) →
    (∀ x ∈ O, ∀ k, |MonopoleFloer.starCurvature (he w) (u w) (z x.1).1 x.2 k| ≤ L * r) → ∀ x ∈ A,
      gradientNorm (he w) (u w) (fun t => (z t).1) (betaPath (he w) (u w) (v w) z) x.1 x.2 ^ 2 ≤
        κ := by
  obtain ⟨P, hP, hparts⟩ := exists_gradientNorm_parts_le hE hdir hn hM hv hv1
  obtain ⟨D, Q, hD, hQ, H⟩ := exists_le_pathLaplacian_gradient_add hE hdir hn hM hv hv1 hb hL hp hq
  obtain ⟨C, hC, H'⟩ := exists_le_of_le_pathLaplacian (he := he) hE hM hO hA hAO
  set T := 2 * q + 4 * P ^ 2 + q + D * p
  refine ⟨C * T + 3 + (Q + q + D * p), by positivity,
    fun w hw r hr z hz hφ hs hG hF x hx => ?_⟩
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hz0 := (hz x (hAO hx)).smooth
  have hvw := hv.contMDiff w
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz0.1
  have hφs : IsSmoothFunctionFamily fun t => (z t).2 := hz0.2
  have hβs := isSmoothFunctionFamily_betaPath (he := he w) (u := u w) (hdir w) hvw hz0
  have f1 : IsSmoothFunctionFamily fun t y =>
      gradientNorm (he w) (u w) (fun t => (z t).1) (betaPath (he w) (u w) (v w) z) t y ^ 2 +
      1 / r * gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 +
      D * r * ‖betaPath (he w) (u w) (v w) z t y‖ ^ 2 :=
    ((isSmoothFunctionFamily_gradientNorm_sq (he := he w) (hdir w) ha hβs).add
      ((isSmoothFunctionFamily_gradientNorm_sq (he := he w) (hdir w) ha hφs).const_smul
        (1 / r))).add ((isSmoothFunctionFamily_norm_sq hβs).const_smul (D * r))
  have f2 : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => Q + q + D * p := contMDiff_const
  have hG' (y : ℝ × Y) (hy : y ∈ O) : 1 / r *
      gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) y.1 y.2 ^ 2 ≤ q := by
    rw [one_div_mul_eq_div, div_le_iff₀ hr0]
    exact hG y hy
  have hs' (y : ℝ × Y) (hy : y ∈ O) :
      D * r * ‖betaPath (he w) (u w) (v w) z y.1 y.2‖ ^ 2 ≤ D * p := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hs y hy) hD
  have key := H' w hw r hr _ (f1.sub f2) (T * r) 0 (by positivity) le_rfl (fun y hy => ?_)
    (fun y hy h0 => ?_) x hx
  · have h1 : C * (T * r) / r ^ 2 ≤ C * T := by
      rw [div_le_iff₀ (by positivity)]
      have : C * T * r ≤ C * T * r * r := le_mul_of_one_le_right (by positivity) hr
      linarith
    have h2 : (3 * 0 + 3) / r ≤ 3 := by
      rw [mul_zero, zero_add]
      exact div_le_self (by norm_num) hr
    have h3 : 0 ≤
        1 / r * gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) x.1 x.2 ^ 2 := by
      positivity
    have h4 : 0 ≤ D * r * ‖betaPath (he w) (u w) (v w) z x.1 x.2‖ ^ 2 := by positivity
    linarith
  · have h1 := (hparts w hw z hz0 y.1 y.2).2
    have h2 := hG y hy
    have h3 := hφ y hy
    have h4 := gradientNorm_nonneg (he := he w) (u := u w) (a := fun t => (z t).1)
      (f := betaPath (he w) (u w) (v w) z) y.1 y.2
    set B := gradientNorm (he w) (u w) (fun t => (z t).1) (betaPath (he w) (u w) (v w) z) y.1 y.2
    set G := gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) y.1 y.2
    set N := ‖(z y.1).2 y.2‖
    have h5 : B ^ 2 ≤ 2 * G ^ 2 + 2 * P ^ 2 * N ^ 2 :=
      (pow_le_pow_left₀ h4 h1 2).trans (by linarith [sq_nonneg (G - P * N)])
    have h6 : 2 * P ^ 2 * N ^ 2 ≤ 2 * P ^ 2 * 2 := by gcongr
    have h7 : (4 * P ^ 2 + q + D * p) ≤ (4 * P ^ 2 + q + D * p) * r :=
      le_mul_of_one_le_right (by positivity) hr
    simp only [T]
    linarith [hG' y hy, hs' y hy, mul_nonneg hD hp]
  · rw [pathLaplacian_sub (he w) f1 f2, pathLaplacian_time (fun _ => Q + q + D * p), deriv_const',
      deriv_const, sub_zero, sub_zero]
    refine le_trans ?_ (H w hw r hr z y.1 y.2 (hz y hy) (hφ y hy) (hs y hy) (hG' y hy) (hF y hy))
    have h1 := mul_pos hr0 h0
    have h2 := mul_le_mul_of_nonneg_left (hG' y hy) hr0.le
    have h3 := mul_le_mul_of_nonneg_left (hs' y hy) hr0.le
    linarith

end SeibergWitten.LargeField
