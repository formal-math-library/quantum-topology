/-
Solutions of nearly homogeneous bordered equations are near the kernels of the pieces.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndPieces

/-!
# Concentration of bordered solutions

Where an equation bordered by some functions is bounded below and some combinations of paths nearly
solve it and nearly take every value of these functions, every solution with a right hand side
small against it is near the combination of its values.  For two pieces with one line of solutions
each, glued far apart, the combinations are those of the kernel of the first and the moved kernel
of the second, when these tend to zero towards the neck.

* `FarTopology.InstantonClosed.exists_radius_near_combination`: one bordered equation in a family.
* `FarTopology.InstantonClosed.exists_radius_near_pairKernel`: two pieces far apart.
-/

open Set Filter Topology
open scoped RealInnerProductSpace BoundedContinuousFunction
open FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {S H Y : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {i : S →ₗ[ℝ] H}

/-- A function of paths that looks at a bounded interval is at most its norm times the size of
the path there. -/
theorem norm_apply_le_of_local {Q : (ℝ →ᵇ H) →L[ℝ] Y} {r : ℝ}
    (hQ : ∀ v w : ℝ →ᵇ H, (∀ s, |s| ≤ r → v s = w s) → Q v = Q w) {v : ℝ →ᵇ H} {η : ℝ}
    (hη : 0 ≤ η) (hv : ∀ s, |s| ≤ |r| → ‖v s‖ ≤ η) : ‖Q v‖ ≤ ‖Q‖ * η := by
  let c : C(ℝ, ℝ) := ⟨fun s => max (-|r|) (min |r| s), by fun_prop⟩
  rw [hQ v (v.compContinuous c) fun s hs => by
    obtain ⟨h1, h2⟩ := abs_le.1 (hs.trans (le_abs_self r))
    simp [c, min_eq_right h2, max_eq_right h1]]
  exact Q.le_opNorm_of_le ((BoundedContinuousFunction.norm_le hη).2 fun s => hv _
    (abs_le.2 ⟨le_max_left _ _, max_le (by linarith [abs_nonneg r]) (min_le_left _ _)⟩))

variable {τ : Type*} {l : Filter τ} {A : ℝ → S →ₗ[ℝ] H} {B : τ → ℝ → H →L[ℝ] H}
  {Q : τ → (ℝ →ᵇ H) →L[ℝ] Y} {K : τ → Y → (ℝ →ᵇ H)} {c : ℝ}

/-- **Nearly homogeneous solutions are near combinations.**  Let the bordered equation be bounded
below and let the combinations `K y` nearly solve it with values near `y`.  Then solutions with
right hand sides small against them are near the combinations of their values. -/
theorem exists_radius_near_combination (hc : 0 ≤ c)
    (hbound : ∀ᶠ T in l, ∀ f u : ℝ →ᵇ H, IsWeakPath i A (B T) f u →
      ‖u‖ ≤ c * (‖f‖ + ‖Q T u‖))
    (hK : ∀ ε > 0, ∀ᶠ T in l, ∀ y, ∃ f : ℝ →ᵇ H, IsWeakPath i A (B T) f (K T y) ∧
      ‖f‖ ≤ ε * ‖y‖ ∧ ‖Q T (K T y) - y‖ ≤ ε * ‖y‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ᶠ T in l, ∀ f u : ℝ →ᵇ H, IsWeakPath i A (B T) f u → ‖f‖ ≤ η * ‖u‖ →
      ‖u - K T (Q T u)‖ ≤ ε * ‖Q T u‖ ∧ (Q T u = 0 → u = 0) := by
  set η := min (1 / (2 * (c + 1))) (ε / (8 * (c + 1) ^ 2))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  refine ⟨η, hη, ?_⟩
  filter_upwards [hbound, hK (ε / (4 * (c + 1))) (by positivity)] with T hb hk f u hu hf
  have h1 : c * η ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity)).1 (min_le_left (1 / (2 * (c + 1))) _ : η ≤ _)
    nlinarith [hη.le]
  have h2 : 4 * (c + 1) ^ 2 * η ≤ ε / 2 := by
    have h := (le_div_iff₀ (by positivity)).1 (min_le_right _ (ε / (8 * (c + 1) ^ 2)) : η ≤ _)
    nlinarith
  have hu' : ‖u‖ ≤ 2 * c * ‖Q T u‖ := by
    have h := (hb f u hu).trans (mul_le_mul_of_nonneg_left (add_le_add hf le_rfl) hc)
    nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg u)]
  refine ⟨?_, fun h0 => norm_le_zero_iff.1 (by simpa [h0] using hu')⟩
  obtain ⟨g, hg, hgn, hgQ⟩ := hk (Q T u)
  have hd := hb (f - g) (u - K T (Q T u)) (hu.sub hg)
  rw [map_sub, norm_sub_rev (Q T u)] at hd
  refine hd.trans ?_
  have h3 : ‖f - g‖ ≤ η * (2 * c * ‖Q T u‖) + ε / (4 * (c + 1)) * ‖Q T u‖ :=
    (norm_sub_le _ _).trans (add_le_add (hf.trans (mul_le_mul_of_nonneg_left hu' hη.le)) hgn)
  refine (mul_le_mul_of_nonneg_left (add_le_add h3 hgQ) hc).trans ?_
  have h4 : c * (ε / (4 * (c + 1))) ≤ ε / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  nlinarith [norm_nonneg (Q T u), mul_le_mul_of_nonneg_right h4 (norm_nonneg (Q T u)),
    mul_le_mul_of_nonneg_right h2 (norm_nonneg (Q T u)),
    mul_nonneg (mul_nonneg hη.le hc) (norm_nonneg (Q T u)),
    mul_nonneg hη.le (norm_nonneg (Q T u))]

variable [CompleteSpace H] {A₁ : S →ₗ[ℝ] H} {B₀ B₁ : ℝ →ᵇ (H →L[ℝ] H)} {k₀ k₁ : ℝ →ᵇ H}

/-- **Two pieces far apart.**  Let the equations of two pieces be onto with the lines of solutions
`k₀` and `k₁`, which tend to zero towards the neck, and let operators `B x` be near the pieces at
the distance `2 T x` on their sides.  Then, as `T x` grows, solutions with right hand sides small
against them are near the combinations of `k₀` and the moved `k₁`. -/
theorem exists_radius_near_pairKernel
    (honto₀ : ∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsWeak i A₁ B₀ f v) (hk₀ : IsWeak i A₁ B₀ 0 k₀)
    (hne₀ : k₀ ≠ 0) (hker₀ : ∀ v : ℝ →ᵇ H, IsWeak i A₁ B₀ 0 v → ∃ c : ℝ, v = c • k₀)
    (honto₁ : ∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsWeak i A₁ B₁ f v) (hk₁ : IsWeak i A₁ B₁ 0 k₁)
    (hne₁ : k₁ ≠ 0) (hker₁ : ∀ v : ℝ →ᵇ H, IsWeak i A₁ B₁ 0 v → ∃ c : ℝ, v = c • k₁)
    (hlim₀ : Tendsto k₀ atTop (𝓝 0)) (hlim₁ : Tendsto k₁ atBot (𝓝 0))
    {T : τ → ℝ} (hT : Tendsto T l atTop) {B : τ → ℝ →ᵇ (H →L[ℝ] H)}
    (hB : ∀ L, ∀ ε > 0, ∀ᶠ x in l, (∀ s, s ≤ T x + L → ‖B x s - B₀ s‖ ≤ ε) ∧
      ∀ s, T x - L ≤ s → ‖B x s - B₁ (s - 2 * T x)‖ ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ᶠ x in l, ∀ f u : ℝ →ᵇ H, IsWeakPath i (fun _ => A₁) (B x) f u →
      ‖f‖ ≤ η * ‖u‖ → ∃ l₁ l₂ : ℝ,
        ‖u - (l₁ • k₀ + l₂ • shiftPath (-(2 * T x)) k₁)‖ ≤ ε * (|l₁| + |l₂|) ∧
        (u ≠ 0 → 0 < |l₁| + |l₂|) := by
  obtain ⟨Q₀, r₀, -, R₀, -, hQk₀, hQr₀, -, hR₀⟩ := exists_borderedPiece honto₀ hk₀ hne₀ hker₀
  obtain ⟨Q₁, r₁, -, R₁, -, hQk₁, hQr₁, -, hR₁⟩ := exists_borderedPiece honto₁ hk₁ hne₁ hker₁
  obtain ⟨c, L, ε₀, hc, -, hε₀, hborder⟩ :=
    exists_shiftedBorder (A := fun _ => A₁) (fun _ _ => rfl) hR₀ hQr₀ hR₁ hQr₁
  have hsmall : ∀ δ > 0, ∀ᶠ T in atTop, (∀ s, T ≤ s → ‖k₀ s‖ ≤ δ) ∧
      ∀ s, s ≤ T → ‖k₁ (s - 2 * T)‖ ≤ δ := fun δ hδ => by
    obtain ⟨a, ha⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hlim₀ δ hδ)
    obtain ⟨b, hb⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 hlim₁ δ hδ)
    filter_upwards [eventually_ge_atTop (max a (-b))] with T hT
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · simpa using (ha s (((le_max_left _ _).trans hT).trans hs)).le
    · simpa using (hb (s - 2 * T) (by linarith [(le_max_right a (-b)).trans hT])).le
  -- the combinations nearly solve
  have hK : ∀ δ > 0, ∀ᶠ x in l, ∀ y : ℝ × ℝ, ∃ f : ℝ →ᵇ H,
      IsWeakPath i (fun _ => A₁) (B x) f (y.1 • k₀ + y.2 • shiftPath (-(2 * T x)) k₁) ∧
      ‖f‖ ≤ δ * ‖y‖ ∧ ‖(Q₀.prod (Q₁.comp (shiftPath (2 * T x))))
        (y.1 • k₀ + y.2 • shiftPath (-(2 * T x)) k₁) - y‖ ≤ δ * ‖y‖ := by
    intro δ hδ
    set N := ‖k₀‖ + ‖k₁‖ + ‖B₀‖ + ‖B₁‖ + ‖Q₀‖ + ‖Q₁‖ + 1 with hN
    have hN0 : 0 < N := by positivity
    set η := min 1 (δ / (4 * N))
    have hη : 0 < η := lt_min one_pos (by positivity)
    have hηN : η * N ≤ δ / 4 := by
      have h := (le_div_iff₀ (by positivity)).1 (min_le_right 1 (δ / (4 * N)) : η ≤ _)
      linarith
    filter_upwards [hB 0 η hη, hT.eventually (hsmall η hη),
      hT.eventually (eventually_ge_atTop (max (|r₀|) (|r₁|)))]
      with x ⟨hn₀, hn₁⟩ ⟨hs₀, hs₁⟩ hT y
    obtain ⟨T, hTx⟩ : ∃ T₀, T x = T₀ := ⟨_, rfl⟩
    obtain ⟨B, hBx⟩ : ∃ B' : ℝ →ᵇ (H →L[ℝ] H), B x = B' := ⟨_, rfl⟩
    simp only [hTx, hBx, add_zero, sub_zero] at hn₀ hn₁ hs₀ hs₁ hT ⊢
    set D₀ : ℝ →ᵇ (H →L[ℝ] H) := B - B₀
    set D₁ : ℝ →ᵇ (H →L[ℝ] H) := B - shiftPath (-(2 * T)) B₁
    set k' := shiftPath (-(2 * T)) k₁ with hk'
    have hf₀ : IsWeakPath i (fun _ => A₁) B (mulOp D₀ k₀) k₀ := by
      convert IsWeakPath.change hk₀ B using 1
      funext t
      simp [D₀]
    have hf₁ : IsWeakPath i (fun _ => A₁) B (mulOp D₁ k') k' := by
      convert (IsWeakPath.comp_add_time hk₁ (-(2 * T))).change B using 1
      · funext t
        simp [D₁, hk']
      · funext t
        simp [hk']
    have hres : ‖mulOp D₀ k₀‖ ≤ 2 * (η * N) ∧ ‖mulOp D₁ k'‖ ≤ 2 * (η * N) := by
      have hη1 : η ≤ 1 := min_le_left _ _
      refine ⟨(BoundedContinuousFunction.norm_le (by positivity)).2 fun s => ?_,
        (BoundedContinuousFunction.norm_le (by positivity)).2 fun s => ?_⟩
      · rw [mulOp_apply]
        refine ((D₀ s).le_opNorm _).trans ?_
        rcases le_total s T with hs | hs
        · refine (mul_le_mul (hn₀ s hs) (k₀.norm_coe_le_norm s) (norm_nonneg _) hη.le).trans ?_
          nlinarith [norm_nonneg k₁, norm_nonneg B₀, norm_nonneg B₁, norm_nonneg Q₀,
            norm_nonneg Q₁]
        · have hD : ‖D₀ s‖ ≤ 2 * N := by
            have h := norm_le_norm_add_norm_sub' (B s) (B₁ (s - 2 * T))
            have h' := norm_sub_le (B s) (B₀ s)
            simp only [D₀, BoundedContinuousFunction.sub_apply]
            linarith [hn₁ s hs, B₁.norm_coe_le_norm (s - 2 * T), B₀.norm_coe_le_norm s,
              norm_nonneg k₀, norm_nonneg k₁, norm_nonneg Q₀, norm_nonneg Q₁, norm_nonneg B₀]
          exact (mul_le_mul hD (hs₀ s hs) (norm_nonneg _) (by positivity)).trans_eq (by ring)
      · rw [mulOp_apply, hk', shiftPath_apply, ← sub_eq_add_neg]
        refine ((D₁ s).le_opNorm _).trans ?_
        rcases le_total T s with hs | hs
        · refine (mul_le_mul ?_ (k₁.norm_coe_le_norm _) (norm_nonneg _) hη.le).trans ?_
          · simpa [D₁, ← sub_eq_add_neg] using hn₁ s hs
          nlinarith [norm_nonneg k₀, norm_nonneg B₀, norm_nonneg B₁, norm_nonneg Q₀,
            norm_nonneg Q₁]
        · have hD : ‖D₁ s‖ ≤ 2 * N := by
            have h := norm_le_norm_add_norm_sub' (B s) (B₀ s)
            have h' := norm_sub_le (B s) (B₁ (s - 2 * T))
            simp only [D₁, BoundedContinuousFunction.sub_apply, shiftPath_apply, ← sub_eq_add_neg]
            linarith [hn₀ s hs, B₀.norm_coe_le_norm s, B₁.norm_coe_le_norm (s - 2 * T),
              norm_nonneg k₀, norm_nonneg k₁, norm_nonneg Q₀, norm_nonneg Q₁, norm_nonneg B₁]
          exact (mul_le_mul hD (hs₁ s hs) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hy₁ : |y.1| ≤ ‖y‖ := norm_fst_le y
    have hy₂ : |y.2| ≤ ‖y‖ := norm_snd_le y
    refine ⟨y.1 • mulOp D₀ k₀ + y.2 • mulOp D₁ k', (hf₀.smul _).add (hf₁.smul _), ?_, ?_⟩
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine (add_le_add (mul_le_mul hy₁ hres.1 (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul hy₂ hres.2 (norm_nonneg _) (norm_nonneg _))).trans ?_
      nlinarith [norm_nonneg y]
    · have hb : shiftPath (2 * T) k' = k₁ :=
        shiftPath_shiftPath_of_add_eq_zero (add_neg_cancel _) k₁
      have ha₀ : |Q₀ k'| ≤ η * N := by
        refine (norm_apply_le_of_local hQr₀ hη.le fun s hs => ?_).trans (by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left
            (by linarith [norm_nonneg k₀, norm_nonneg k₁, norm_nonneg B₀, norm_nonneg B₁,
              norm_nonneg Q₁]) hη.le)
        rw [hk', shiftPath_apply, ← sub_eq_add_neg]
        exact hs₁ s (((le_abs_self s).trans hs).trans ((le_max_left _ _).trans hT))
      have ha₁ : |Q₁ (shiftPath (2 * T) k₀)| ≤ η * N := by
        refine (norm_apply_le_of_local hQr₁ hη.le fun s hs => ?_).trans (by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left
            (by linarith [norm_nonneg k₀, norm_nonneg k₁, norm_nonneg B₀, norm_nonneg B₁,
              norm_nonneg Q₀]) hη.le)
        rw [shiftPath_apply]
        exact hs₀ _ (by linarith [(abs_le.1 hs).1, (le_max_right (|r₀|) (|r₁|)).trans hT])
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, map_add, map_smul,
        hb, hQk₀, hQk₁]
      refine max_le ?_ ?_
      · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one,
          add_sub_cancel_left, norm_mul, Real.norm_eq_abs]
        refine (mul_le_mul hy₂ ha₀ (abs_nonneg _) (norm_nonneg _)).trans ?_
        nlinarith [norm_nonneg y]
      · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one,
          add_sub_cancel_right, norm_mul, Real.norm_eq_abs]
        refine (mul_le_mul hy₁ ha₁ (abs_nonneg _) (norm_nonneg _)).trans ?_
        nlinarith [norm_nonneg y]
  obtain ⟨η, hη, hnear⟩ := exists_radius_near_combination (i := i) (A := fun _ => A₁)
    (B := fun x => B x) (Q := fun x => Q₀.prod (Q₁.comp (shiftPath (2 * T x))))
    (K := fun x y => y.1 • k₀ + y.2 • shiftPath (-(2 * T x)) k₁) hc
    (by
      filter_upwards [hB L ε₀ hε₀, hT.eventually (eventually_ge_atTop L)] with x h hx f u hu
      exact (hborder (T x) hx (B x) h.1 h.2).1 f u hu)
    hK hε
  refine ⟨η, hη, hnear.mono fun x hx f u hu hf => ?_⟩
  obtain ⟨h1, h2⟩ := hx f u hu hf
  refine ⟨Q₀ u, Q₁ (shiftPath (2 * T x) u), h1.trans (mul_le_mul_of_nonneg_left
    (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))
    hε.le), fun hne => ?_⟩
  refine lt_of_le_of_ne (add_nonneg (abs_nonneg _) (abs_nonneg _)) fun h0 => hne (h2 ?_)
  obtain ⟨ha, hb⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _)).1 h0.symm
  exact Prod.ext (abs_eq_zero.1 ha) (abs_eq_zero.1 hb)

end FarTopology.InstantonClosed

end
