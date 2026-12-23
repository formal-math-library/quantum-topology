/-
The derivative of the spinor of a solution where the spinor is nearly as long as that of the vacuum.
-/
import Canon.Lemmas.SeibergWitten.LargeField.InteriorSpinor
import Canon.Lemmas.SeibergWitten.LargeField.ZerosGradient
import Canon.Lemmas.SeibergWitten.LargeField.ZerosLength

/-!
# The derivative of the spinor near the vacuum

Let `φ` be the spinor of a solution on a closed three-manifold with the perturbation `r v - b` for
large `r`, where the field `v` may have zeros.  Off the zeros `|φ|²` is nearly at most `|v|`.  If it
is at least `|v| - δ` on a neighbourhood of a compact set, the maximum principle shows that there
`|∇ φ|²` is at most a multiple of `r δ + 1`.

## Main result

* `SeibergWitten.LargeField.exists_gradientNorm_sq_le_of_vacuum_family`: **the bound**, with one
  constant for a smooth family.
-/

open scoped Manifold ContDiff Matrix
open Manifold Set Quaternion FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

/-- The inequality behind the bound of `∇ φ` near the vacuum: `N`, `G`, `H` are the lengths of the
spinor and of its derivatives, `v` is the length of the field and `w` the same, made smooth, `x` is
a cut-off function, and `a`, `b`, `h`, `k` are the Laplacians of `G ^ 2`, `x ^ 2`, `N ^ 2`, `w`. -/
theorem pos_of_vacuum_bounds {C K D D' C' c κ l M r δ x v w N G H a b P h k : ℝ} (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hD' : 0 ≤ D') (hC' : 0 ≤ C') (hc : 0 ≤ c) (hκ : 0 ≤ κ)
    (hl : l = C + D' + 4096 * D ^ 2 + 1) (hM : M = l + l * (c + K * c + C' + κ)) (hr : 1 ≤ r)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hN : N ^ 2 ≤ c) (hv : v ≤ N ^ 2 + δ) (hw : r * (N ^ 2 - w) ≤ κ)
    (ha : H ^ 2 - C * (r * (G ^ 2 + 1)) ≤ a) (hb : |b| ≤ D')
    (hP : |P| ≤ 4 * (2 * (x * D) * (8 * (G * H))))
    (hh : G ^ 2 + (r * (N ^ 2 - v) - K) * N ^ 2 ≤ h) (hk : |k| ≤ C')
    (h0 : 0 < x * x * G ^ 2 + l * r * (N ^ 2 - w) - M * (|δ| * r + 1)) :
    0 < x * x * a + b * G ^ 2 + 2 * P + l * r * (h - k) := by
  have hr0 : 0 < r := by linarith
  have hG2 := sq_nonneg G
  have hN2 := sq_nonneg N
  have hxx : x * x ≤ 1 := mul_le_one₀ hx1 hx0 hx1
  have hl0 : 0 ≤ l := by rw [hl]; positivity
  have e1 : x * x * H ^ 2 - C * (r * (G ^ 2 + 1)) ≤ x * x * a := by
    have h1 := mul_le_mul_of_nonneg_left ha (mul_nonneg hx0 hx0)
    have h2 : x * x * (C * (r * (G ^ 2 + 1))) ≤ C * (r * (G ^ 2 + 1)) :=
      mul_le_of_le_one_left (by positivity) hxx
    linarith
  have e2 : -(D' * G ^ 2) ≤ b * G ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right (abs_le.1 hb).1 hG2]
  have e3 : -(x * x * H ^ 2 + 4096 * D ^ 2 * G ^ 2) ≤ 2 * P := by
    linarith [(abs_le.1 hP).1, sq_nonneg (x * H - 64 * D * G)]
  have e4 : -((l - 1) * (r * (G ^ 2 + 1))) ≤ x * x * a + b * G ^ 2 + 2 * P := by
    have h1 : (D' + 4096 * D ^ 2) * G ^ 2 ≤ (D' + 4096 * D ^ 2) * (r * (G ^ 2 + 1)) := by
      gcongr
      nlinarith
    rw [hl]
    linarith
  have e5 : G ^ 2 - (|δ| * r + K) * c - C' ≤ h - k := by
    have h1 : -(|δ| * r + K) ≤ r * (N ^ 2 - v) - K := by
      have h2 : r * -|δ| ≤ r * (N ^ 2 - v) := by
        gcongr
        linarith [le_abs_self δ]
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hN2
    have h3 := mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ |δ| * r + K)
    linarith [(abs_le.1 hk).2]
  have e6 := mul_le_mul_of_nonneg_left e5 (mul_nonneg hl0 hr0.le)
  have e7 : l + l * ((|δ| * r + K) * c + C') < G ^ 2 := by
    have h1 : x * x * G ^ 2 ≤ G ^ 2 := mul_le_of_le_one_left hG2 hxx
    have h2 := mul_le_mul_of_nonneg_left hw hl0
    have h3 : 0 ≤ |δ| * r * (l + l * (K * c + C' + κ)) := by positivity
    have h4 := mul_nonneg hl0 hc
    rw [hM] at h0
    linarith
  have e8 := mul_lt_mul_of_pos_left e7 hr0
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {Ω : Set Λ}
  {e : Λ → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ p, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e p) univ}
  {u : Λ → (x : Y) → TangentSpace (𝓡 3) x} {v b : Λ → Y → Fin 3 → ℝ} (hE : IsFrameFamily e)
  (hdir : ∀ p, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he p) (u p)))
  (hn : ∀ p y, direction (he p) (u p) y ⬝ᵥ direction (he p) (u p) y = 1) (hΩ : IsCompact Ω)
  (hv : IsSmoothFunctionFamily v) (hb : IsSmoothFunctionFamily b)
include hE hdir hn hΩ hv hb

/-- **The derivative of the spinor near the vacuum**: where the spinor of a solution is nearly as
long as that of the vacuum its derivative is small, with one constant for a smooth family. -/
theorem exists_gradientNorm_sq_le_of_vacuum_family {A B : Set Y} (hA : IsCompact A)
    (hB : IsCompact B) (hAB : A ⊆ interior B) (h0 : ∀ p ∈ Ω, ∀ y ∈ B, v p y ≠ 0) :
    ∃ κ, ∀ p ∈ Ω, ∀ r, 1 ≤ r → ∀ x, IsPath (he p) (u p) (v p) (b p) r (fun _ => x) → ∀ δ,
      (∀ y ∈ B, √(v p y ⬝ᵥ v p y) ≤ ‖x.2 y‖ ^ 2 + δ) → ∀ y ∈ A,
        gradientNorm (he p) (u p) (fun _ => x.1) (fun _ => x.2) 0 y ^ 2 ≤ κ * (|δ| * r + 1) := by
  -- the cut-off function
  obtain ⟨ψ, hψ, hψ01, hψA, L, hL, hLO, hψL⟩ := exists_cutoff
    ((isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).prod (isOpen_interior (s := B)))
    ((isCompact_singleton (x := (0 : ℝ))).prod hA)
    (prod_mono (singleton_subset_iff.2 (by norm_num)) hAB)
  have hψ2 : IsSmoothFunctionFamily fun t y => ψ t y * ψ t y := ContMDiff.mul hψ hψ
  obtain ⟨D, hD, hψD⟩ := exists_abs_pathLaplacian_le (he := he) hE hΩ hψ 1
  obtain ⟨D', hD', hqD⟩ := exists_abs_pathLaplacian_le (he := he) hE hΩ hψ2 1
  -- the length of the field
  have hvv (p : Λ) (y : Y) : 0 ≤ v p y ⬝ᵥ v p y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  obtain ⟨s, hs, hsv⟩ : ∃ s > 0, ∀ q ∈ Ω ×ˢ B, s ≤ √(v q.1 q.2 ⬝ᵥ v q.1 q.2) :=
    (hΩ.prod hB).exists_forall_le'
      (isSmoothFunctionFamily_dotProduct_self hv).continuous.sqrt.continuousOn fun q hq =>
        Real.sqrt_pos.2 ((hvv _ _).lt_of_ne' (dotProduct_self_eq_zero.not.2 (h0 q.1 hq.1 q.2 hq.2)))
  obtain ⟨V, hV, hvV⟩ := exists_norm_le_of_isCompact (ι := Unit) hΩ fun _ =>
    (show IsSmoothFunctionFamily fun p y => imQ (v p y) from imQCLM.contMDiff.comp hv)
  -- the bounds
  obtain ⟨κ₁, hκ₁, h₁⟩ := exists_norm_sq_spinor_le_sqrt_family hE hdir hn hΩ hv hb
  obtain ⟨κ₂, hκ₂, h₂⟩ := exists_norm_sq_spinor_le_of_ne_zero_family hE hdir hn hΩ hv hb
  obtain ⟨K, hK, h₃⟩ := exists_gradientNorm_sq_add_le (v := v) hE hdir hn hΩ hb
  obtain ⟨C', hC', hW⟩ := exists_pathLaplacian_sqrt_le hE hΩ hv he
  obtain ⟨C₁, hC₁, h₄⟩ := exists_le_pathLaplacian_gradientNorm_sq_of_le hE hdir hn hΩ hv hb
    (by positivity : 0 ≤ V + κ₁)
  set c := V + κ₁
  set C := C₁ * (V + 1)
  set l := C + D' + 4096 * D ^ 2 + 1 with hl
  set M := l + l * (c + K * c + C' / s + κ₂ / s ^ 2) with hM
  refine ⟨M + l, fun p hp r hr x hx δ hδ y hy => ?_⟩
  have hr0 : 0 < r := by linarith
  set w : Y → ℝ := fun y => √(v p y ⬝ᵥ v p y + (1 / r) ^ 2)
  have hφ : IsSmoothFunctionFamily fun _ : ℝ => x.2 := hx.smooth.2
  have ha : IsSmoothFunctionFamily fun _ : ℝ => x.1 := hx.smooth.1
  obtain ⟨B', -, hB'⟩ := exists_norm_le_of_continuous (ι := Unit) fun _ =>
    (hφ.contMDiff 0).continuous
  have hN (y : Y) : ‖x.2 y‖ ^ 2 ≤ c := by
    have h5 := h₁ p hp r hr _ B' hx (fun _ => hB' ()) 0 y
    have h6 : √(v p y ⬝ᵥ v p y) ≤ V := norm_imQ_eq (v p y) ▸ hvV () p hp y
    have h7 := mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num : (-(1 / 3) : ℝ) ≤ 0)) hκ₁.le
    linarith
  have hNw {y : Y} (hy : y ∈ B) : r * (‖x.2 y‖ ^ 2 - w y) ≤ κ₂ / s ^ 2 := by
    have h5 := hsv (p, y) ⟨hp, hy⟩
    have h6 := h₂ p hp r hr0 _ B' hx (fun _ => hB' ()) 0 y _ rfl (hs.trans_le h5)
    have h7 : √(v p y ⬝ᵥ v p y) ≤ w y := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    calc r * (‖x.2 y‖ ^ 2 - w y) ≤ r * (κ₂ / (r * √(v p y ⬝ᵥ v p y) ^ 2)) := by
          gcongr
          linarith
      _ = κ₂ / √(v p y ⬝ᵥ v p y) ^ 2 := by field_simp
      _ ≤ κ₂ / s ^ 2 := by gcongr
  have f1 := isSmoothFunctionFamily_gradientNorm_sq (he := he p) (hdir p) ha hφ
  have f2 := isSmoothFunctionFamily_norm_sq hφ
  have f3 : IsSmoothFunctionFamily fun _ : ℝ => w :=
    isSmoothFunctionFamily_const (contMDiff_sqrt (hv.contMDiff p) (by positivity))
  have f4 : IsSmoothFunctionFamily fun t y => ψ t y * ψ t y *
    gradientNorm (he p) (u p) (fun _ => x.1) (fun _ => x.2) t y ^ 2 := ContMDiff.mul hψ2 f1
  have f5 : IsSmoothFunctionFamily fun (_ : ℝ) y => l * r * (‖x.2 y‖ ^ 2 - w y) :=
    (f2.sub f3).const_smul (l * r)
  have f6 : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => M * (|δ| * r + 1) := contMDiff_const
  have hpos {q : ℝ × Y} (hq : 0 < ψ q.1 q.2) : q ∈ L := by_contra fun h => hq.ne' (hψL q h)
  have hl0 : 0 < l := by positivity
  have hM0 : 0 < M := by positivity
  have h1 : ψ 0 y = 1 := hψA (0, y) ⟨rfl, hy⟩
  have key := nonpos_of_pathLaplacian_pos (he p) ((f4.add f5).sub f6) hL (W := {q | 0 < ψ q.1 q.2})
    (isOpen_lt continuous_const hψ.continuous) (fun q hq => hpos hq) (fun q hq hq' => ?_)
    (fun q hq hq' => ?_) (p := (0, y)) (hpos (h1 ▸ one_pos))
  · have h5 : w y ≤ √(v p y ⬝ᵥ v p y) + 1 / r := Real.sqrt_le_iff.2 ⟨by positivity, by
      have h6 : 0 ≤ √(v p y ⬝ᵥ v p y) * (1 / r) := by positivity
      linarith [Real.sq_sqrt (hvv p y)]⟩
    have h6 : r * (w y - ‖x.2 y‖ ^ 2) ≤ |δ| * r + 1 := by
      calc r * (w y - ‖x.2 y‖ ^ 2) ≤ r * (|δ| + 1 / r) := by
            gcongr
            linarith [hδ y (interior_subset (hAB hy)), le_abs_self δ]
        _ = |δ| * r + 1 := by field_simp
    have h7 := mul_le_mul_of_nonneg_left h6 hl0.le
    simp only [h1] at key
    linarith
  · have h5 := mul_le_mul_of_nonneg_left (hNw (interior_subset (hLO hq).2)) hl0.le
    have h6 : ψ q.1 q.2 = 0 := le_antisymm (not_lt.1 hq') (hψ01 _ _).1
    have h7 : 0 ≤ l + l * (c + K * c + C' / s) := by positivity
    have h8 : 0 ≤ M * (|δ| * r) := by positivity
    simp only [h6]
    linarith
  · obtain ⟨hqt, hqB⟩ := hLO (hpos hq)
    have hqB' := interior_subset hqB
    have hqt' : |q.1| ≤ 1 := (abs_lt.2 hqt).le
    obtain ⟨h5, -, -⟩ := hψD p hp q.1 hqt' q.2
    obtain ⟨-, h6, -⟩ := hqD p hp q.1 hqt' q.2
    have h7 (i : Option (Fin 3)) : pathDeriv (e p) i (fun t y => ψ t y * ψ t y) q.1 q.2 =
        2 * (ψ q.1 q.2 * pathDeriv (e p) i ψ q.1 q.2) := by
      refine (congrFun (congrFun (pathDeriv_smul (e := e p) hψ hψ i) q.1) q.2).trans ?_
      simp only [smul_eq_mul]
      ring
    have h8 (i : Option (Fin 3)) := abs_pathDeriv_gradientNorm_sq_le (he := he p) (hdir p) (hn p)
      ha hφ i q.1 q.2
    have h9 : |pathLaplacian (e p) (fun _ => w) q.1 q.2| ≤ C' / s := by
      rw [le_div_iff₀ hs]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
        (hW p hp (1 / r) (by positivity) w rfl q.1 q.2).2.1
      exact (hsv (p, q.2) ⟨hp, hqB'⟩).trans
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
    have h10 := hN q.2
    have h11 : √(v p q.2 ⬝ᵥ v p q.2) ≤ V := norm_imQ_eq (v p q.2) ▸ hvV () p hp q.2
    have h12 := h₄ p hp r hr x hx q.2 (V + 1) (by linarith) (by nlinarith)
      (h10.trans (le_mul_of_one_le_right (by positivity) (by linarith))) h10 q.1
    rw [pathLaplacian_sub (he p) (f4.add f5) f6, pathLaplacian_add (he p) f4 f5,
      pathLaplacian_mul (he p) hψ2 f1, pathLaplacian_const_mul (he p) (f2.sub f3),
      pathLaplacian_sub (he p) f2 f3, pathLaplacian_time (fun _ => M * (|δ| * r + 1)), deriv_const',
      deriv_const, sub_zero]
    refine pos_of_vacuum_bounds (D := D) (by positivity) hK hD' (by positivity) (by positivity)
      (by positivity) hl hM hr (hψ01 _ _).1 (hψ01 _ _).2 h10 (hδ q.2 hqB') (hNw hqB')
      (h12.trans' (sub_le_sub_left ?_ _)) h6 ?_ (h₃ p hp r _ hr0.le hx q.1 q.2) h9 hq'
    · rw [mul_assoc]
      have h13 : 0 ≤ C₁ * (r * V) := by positivity
      linarith
    · refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_).trans_eq (by simp; rfl))
      have h13 := (hψ01 q.1 q.2).1
      rw [abs_mul, h7, abs_mul, abs_mul, abs_two, abs_of_nonneg h13]
      gcongr
      exacts [h5 i, h8 i]

end SeibergWitten.LargeField
