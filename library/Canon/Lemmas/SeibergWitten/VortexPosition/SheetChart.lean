/-
Subsets near graphs over holomorphic curves, in coordinates along the curves.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.SmallerChart

/-!
# Sheets near holomorphic curves

Subsets of the product of the line with a three-manifold that are near a holomorphic curve are
nearly the graph of a function in coordinates along the curve. If the distance from the curve tends
to zero, the quotients of the functions by the distances may converge. Their limit is a normal field
of the curve, which does not depend on the coordinates.

## Main definitions

* `SeibergWitten.VortexPosition.IsSheetChart`: coordinates in which the subsets are nearly graphs.

## Main results

* `SeibergWitten.VortexPosition.IsSheetChart.exists_fderiv_eq`: **the displacement** determines the
  function.
-/

open Complex Filter Function Metric Set
open StableMappingClass.Moduli (wirtingerBar)
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- In the coordinates `Ψ n` along the surfaces `Z n`, which tend to the coordinates `Ψ'` along
`Z'`, the subsets `S n` are nearly the graphs of `δ n * g`, and `g` solves the linearised equation
of complex curves for the structure `J'`. -/
structure IsSheetChart (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (v : ℕ → ℝ → Y → Fin 3 → ℝ) (v' : ℝ → Y → Fin 3 → ℝ) (Z S : ℕ → Set (ℝ × Y))
    (Z' : Set (ℝ × Y)) (δ : ℕ → ℝ) (K : ℝ) (Ψ : ℕ → ℂ × ℂ → ℝ × Y)
    (J : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (Ψ' : ℂ × ℂ → ℝ × Y) (J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ)
    (g : ℂ → ℂ) : Prop where
  isAxisChart : MovingPath.IsAxisChart he v' K Z' Ψ' J'
  eventually_isAxisChart : ∀ᶠ n in atTop, MovingPath.IsAxisChart he (v n) K (Z n) (Ψ n) (J n)
  tendsto (p : ℂ × ℂ) (hp : p ∈ ball 0 2) : Tendsto (fun n => Ψ n p) atTop (𝓝 (Ψ' p))
  contDiffOn : ContDiffOn ℝ ∞ g (ball 0 1)
  wirtingerBar_eq (ζ : ℂ) (hζ : ζ ∈ ball 0 1) :
    wirtingerBar g ζ = I / 2 * (fderiv ℝ J' (ζ, 0) (0, g ζ) (1, 0)).2
  eventually_norm_sub_le (s η : ℝ) (hs : s < 1) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ ζ ∈ closedBall (0 : ℂ) s, (∃ z ∈ ball (0 : ℂ) 1, Ψ n (ζ, z) ∈ S n) ∧
      ∀ z ∈ ball (0 : ℂ) 1, Ψ n (ζ, z) ∈ S n → ‖z - δ n * g ζ‖ ≤ η * δ n

namespace IsSheetChart

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {v : ℕ → ℝ → Y → Fin 3 → ℝ} {v' : ℝ → Y → Fin 3 → ℝ} {Z S : ℕ → Set (ℝ × Y)}
  {Z' : Set (ℝ × Y)} {δ : ℕ → ℝ} {K : ℝ} {Ψ : ℕ → ℂ × ℂ → ℝ × Y}
  {J : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {Ψ' : ℂ × ℂ → ℝ × Y} {J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
  {g : ℂ → ℂ}

/-- Subsequences. -/
theorem comp_of_eventuallyEq {φ ψ χ : ℕ → ℕ}
    (h : IsSheetChart he (v ∘ φ) v' (Z ∘ φ) (S ∘ φ) Z' (δ ∘ φ) K Ψ J Ψ' J' g) (hχ : StrictMono χ)
    (hψ : ψ =ᶠ[atTop] φ ∘ χ) :
    IsSheetChart he (v ∘ ψ) v' (Z ∘ ψ) (S ∘ ψ) Z' (δ ∘ ψ) K (Ψ ∘ χ) (J ∘ χ) Ψ' J' g where
  isAxisChart := h.isAxisChart
  eventually_isAxisChart := by
    filter_upwards [hχ.tendsto_atTop.eventually h.eventually_isAxisChart, hψ] with n hn hn'
    rwa [comp_apply, comp_apply, hn']
  tendsto p hp := (h.tendsto p hp).comp hχ.tendsto_atTop
  contDiffOn := h.contDiffOn
  wirtingerBar_eq := h.wirtingerBar_eq
  eventually_norm_sub_le s η hs hη := by
    filter_upwards [hχ.tendsto_atTop.eventually (h.eventually_norm_sub_le s η hs hη), hψ]
      with n hn hn'
    simp only [comp_apply] at hn hn' ⊢
    rwa [hn']

/-- **Smaller balls** near a point of the surface. -/
theorem comp_smul (h : IsSheetChart he v v' Z S Z' δ K Ψ J Ψ' J' g) (hδ : Tendsto δ atTop (𝓝[>] 0))
    {t : ℝ} {ζ : ℂ} (h0 : 0 < t) (hζ : ‖ζ‖ + t ≤ 1) :
    IsSheetChart he v v' Z S Z' δ (K / t) (fun n p => Ψ n ((ζ, 0) + t • p))
      (fun n p => J n ((ζ, 0) + t • p)) (fun p => Ψ' ((ζ, 0) + t • p))
        (fun p => J' ((ζ, 0) + t • p)) fun x => t⁻¹ • g (ζ + t • x) := by
  have h1 : t ≤ 1 := (le_add_of_nonneg_left (norm_nonneg ζ)).trans hζ
  have h2 : ‖ζ‖ + 2 * t ≤ 2 := by linarith
  have h3 {x : ℂ} {s : ℝ} (hx : ‖x‖ ≤ s) : ‖ζ + t • x‖ ≤ ‖ζ‖ + t * s := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg h0.le]
    gcongr
  have h4 {x : ℂ} (hx : x ∈ ball (0 : ℂ) 1) : ζ + t • x ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at hx ⊢
    refine (h3 le_rfl).trans_lt ?_
    nlinarith
  have h5 {x : ℂ} (hx : x ∈ ball (0 : ℂ) 1) : ContDiffAt ℝ ∞ g (ζ + t • x) :=
    h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (h4 hx))
  have h6 (x z : ℂ) : (ζ, (0 : ℂ)) + t • (x, z) = (ζ + t • x, t • z) := by simp
  refine ⟨h.isAxisChart.comp_smul h0 h1 h2, h.eventually_isAxisChart.mono fun n hn =>
    hn.comp_smul h0 h1 h2, fun p hp => h.tendsto _ (add_smul_mem_ball h0 h2 hp), fun x hx =>
      (((h5 hx).comp x (contDiffAt_const.add (contDiffAt_id.const_smul t))).const_smul
        t⁻¹).contDiffWithinAt, fun x hx => ?_, fun s η hs hη => ?_⟩
  · have h7 : fderiv ℝ (fun x => t⁻¹ • g (ζ + t • x)) x = fderiv ℝ g (ζ + t • x) := by
      have h8 := ((((h5 hx).differentiableAt (by simp)).hasFDerivAt.comp x
        (((hasFDerivAt_id x).const_smul t).const_add ζ)).const_smul t⁻¹).fderiv
      refine h8.trans ?_
      rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, inv_smul_smul₀ h0.ne']
    have h8 : fderiv ℝ (fun p => J' ((ζ, 0) + t • p)) (x, 0) = t • fderiv ℝ J' (ζ + t • x, 0) := by
      rw [fderiv_comp_smul (f := fun p => J' ((ζ, 0) + p)), fderiv_comp_add_left]
      simp
    have h9 := h.wirtingerBar_eq _ (h4 hx)
    rw [wirtingerBar] at h9 ⊢
    rw [h7, h8, h9, smul_apply, ← map_smul, Prod.smul_mk, smul_zero, smul_inv_smul₀ h0.ne']
  · have h7 : ‖ζ‖ + t * s < 1 := by nlinarith
    obtain ⟨G, hG⟩ := (isCompact_closedBall (0 : ℂ) (‖ζ‖ + t * s)).exists_bound_of_continuousOn
      (h.contDiffOn.continuousOn.mono (closedBall_subset_ball h7))
    have h8 : ∀ᶠ n in atTop, δ n * (|G| + t * η) < t := by
      have h9 := (tendsto_nhdsWithin_iff.1 hδ).1.mul_const (|G| + t * η)
      rw [zero_mul] at h9
      exact h9.eventually_lt_const h0
    filter_upwards [h.eventually_norm_sub_le _ (t * η) h7 (mul_pos h0 hη), h8,
      (tendsto_nhdsWithin_iff.1 hδ).2] with n h8 h9 (hn : 0 < δ n) x hx
    obtain ⟨⟨z, hz, hzS⟩, h10⟩ := h8 (ζ + t • x)
      (mem_closedBall_zero_iff.2 (h3 (mem_closedBall_zero_iff.1 hx)))
    have h11 := hG _ (mem_closedBall_zero_iff.2 (h3 (mem_closedBall_zero_iff.1 hx)))
    refine ⟨⟨t⁻¹ • z, ?_, ?_⟩, fun y hy hyS => ?_⟩
    · have h12 := h10 z hz hzS
      have h13 := norm_le_norm_add_norm_sub (δ n * g (ζ + t • x)) z
      rw [norm_sub_rev, norm_mul, norm_real, Real.norm_of_nonneg hn.le] at h13
      have h14 := mul_le_mul_of_nonneg_left (h11.trans (le_abs_self G)) hn.le
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_lt_one₀ h0]
      linarith
    · rwa [h6, smul_inv_smul₀ h0.ne']
    · rw [h6] at hyS
      have h12 := h10 (t • y) ?_ hyS
      · have h13 : t • y - δ n * g (ζ + t • x) = t • (y - δ n * t⁻¹ • g (ζ + t • x)) := by
          rw [smul_sub, mul_smul_comm, smul_inv_smul₀ h0.ne']
        rw [h13, norm_smul, Real.norm_of_nonneg h0.le, mul_assoc] at h12
        exact le_of_mul_le_mul_left h12 h0
      · rw [mem_ball_zero_iff] at hy ⊢
        rw [norm_smul, Real.norm_of_nonneg h0.le]
        nlinarith [norm_nonneg y]

variable [CompactSpace Y] [T2Space Y]

/-- **The displacement** determines the function. -/
theorem exists_fderiv_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (h : IsSheetChart he v v' Z S Z' δ K Ψ J Ψ' J' g)
    (hδ : Tendsto δ atTop (𝓝[>] 0)) {f : ℝ × Y → V}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ f) {ζ : ℂ} (hζ : ζ ∈ ball 0 1)
    (hi : Injective (fderiv ℝ (fun q => f (Ψ' q)) (ζ, 0))) {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    {P Q : ℕ → ℝ × Y} (hP : Tendsto P l (𝓝 (Ψ' (ζ, 0)))) (hPS : ∀ᶠ n in l, P n ∈ S n)
    (hQ : Tendsto Q l (𝓝 (Ψ' (ζ, 0)))) (hQZ : ∀ᶠ n in l, Q n ∈ Z n) {W : V}
    (hW : Tendsto (fun n => (δ n)⁻¹ • (f (P n) - f (Q n))) l (𝓝 W)) :
    ∃ a, fderiv ℝ (fun q => f (Ψ' q)) (ζ, 0) (a, g ζ) = W := by
  have hp : (ζ, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) 2 := by
    simpa using (mem_ball_zero_iff.1 hζ).trans one_lt_two
  obtain ⟨h1, h2⟩ := tendsto_invFunOn_axisChart h.isAxisChart h.eventually_isAxisChart h.tendsto hp
  have hδ0 : ∀ᶠ n in l, 0 < δ n := hl (tendsto_nhdsWithin_iff.1 hδ).2
  -- the coordinates of the two points
  have key {R : ℕ → ℝ × Y} (hR : Tendsto R l (𝓝 (Ψ' (ζ, 0)))) : ∃ x : ℕ → ℂ × ℂ,
      Tendsto x l (𝓝 (ζ, 0)) ∧ ∀ᶠ n in l, x n ∈ ball 0 2 ∧ Ψ n (x n) = R n := by
    have h3 : Tendsto (fun n => (n, R n)) l (atTop ×ˢ 𝓝 (Ψ' (ζ, 0))) :=
      (tendsto_id.mono_right hl).prodMk hR
    refine ⟨fun n => invFunOn (Ψ n) (ball 0 2) (R n), h2.comp h3, ?_⟩
    filter_upwards [h3.eventually h1] with n hn using ⟨invFunOn_mem hn, invFunOn_eq hn⟩
  obtain ⟨x, hx, hxP⟩ := key hP
  obtain ⟨y, hy, hyQ⟩ := key hQ
  set D := fderiv ℝ (fun q => f (Ψ' q)) (ζ, 0)
  obtain ⟨L, hL⟩ : ∃ L : V →L[ℝ] ℂ × ℂ, ∀ u, L (D u) = u := by
    obtain ⟨L, hL⟩ :=
      (D : ℂ × ℂ →ₗ[ℝ] V).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
    exact ⟨L.toContinuousLinearMap, fun u => DFunLike.congr_fun hL u⟩
  have hr : (fun n => f (P n) - f (Q n) - D (x n - y n)) =o[l] fun n => x n - y n := by
    refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
    have h3 := eventually_norm_axisChart_sub_le h.isAxisChart h.eventually_isAxisChart h.tendsto
      hf hp hc
    have h4 : Tendsto (fun n => (n, x n, y n)) l (atTop ×ˢ 𝓝 ((ζ, 0), (ζ, 0))) :=
      (tendsto_id.mono_right hl).prodMk (hx.prodMk_nhds hy)
    filter_upwards [h4.eventually h3, hxP, hyQ] with n h5 h6 h7
    rwa [h6.2, h7.2] at h5
  have hw : (fun n => f (P n) - f (Q n)) =O[l] δ := by
    have h3 := (Asymptotics.isBigO_refl δ l).smul (hW.isBigO_one ℝ)
    refine (h3.congr' ?_ ?_)
    · filter_upwards [hδ0] with n hn using smul_inv_smul₀ hn.ne' _
    · exact .of_forall fun n => by simp
  have hd : (fun n => x n - y n) =O[l] δ := by
    have h3 := ((L.isBigO_comp _ l).trans_isLittleO hr).right_isBigO_add
    refine (h3.trans ?_).trans hw
    refine ((L.isBigO_comp (fun n => f (P n) - f (Q n)) l).congr_left fun n => ?_)
    simp [map_sub, hL]
  have hr' := (hr.trans_isBigO hd).tendsto_inv_smul_nhds_zero
  have h3 : Tendsto (fun n => (δ n)⁻¹ • (x n - y n)) l (𝓝 (L W)) := by
    have h4 := (L.continuous.tendsto _).comp (hW.sub hr')
    rw [sub_zero] at h4
    refine h4.congr fun n => ?_
    rw [comp_apply, ← smul_sub, sub_sub_cancel, map_smul, hL]
  have h4 : D (L W) = W := by
    refine tendsto_nhds_unique ((D.continuous.tendsto _).comp h3) ?_
    have h5 := hW.sub hr'
    rw [sub_zero] at h5
    refine h5.congr fun n => ?_
    rw [comp_apply, ← smul_sub, sub_sub_cancel, map_smul]
  have h5 : (L W).2 = g ζ := by
    have h6 : Tendsto (fun n => g (x n).1) l (𝓝 (g ζ)) :=
      (h.contDiffOn.continuousOn.continuousAt (isOpen_ball.mem_nhds hζ)).tendsto.comp hx.fst_nhds
    have h7 : Tendsto (fun n => (δ n)⁻¹ • (x n).2 - g (x n).1) l (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun η hη => ?_
      obtain ⟨s, hs, hs1⟩ := exists_between (mem_ball_zero_iff.1 hζ)
      filter_upwards [hl (h.eventually_norm_sub_le s (η / 2) hs1 (half_pos hη)), hδ0, hPS, hxP,
        hx.fst_nhds.norm.eventually_lt_const hs,
        hx.snd_nhds.eventually_mem (ball_mem_nhds 0 one_pos)] with n a1 a2 a3 a4 a5 a6
      have a7 := (a1 _ (mem_closedBall_zero_iff.2 a5.le)).2 _ a6 (by rwa [a4.2])
      have a8 : (x n).2 - δ n * g (x n).1 = δ n • ((δ n)⁻¹ • (x n).2 - g (x n).1) := by
        rw [smul_sub, smul_inv_smul₀ a2.ne', real_smul]
      rw [a8, norm_smul, Real.norm_of_nonneg a2.le, mul_comm] at a7
      rw [dist_zero_right]
      linarith [le_of_mul_le_mul_right a7 a2]
    refine tendsto_nhds_unique h3.snd_nhds ?_
    have h8 := h7.add h6
    rw [zero_add] at h8
    refine h8.congr' ?_
    filter_upwards [hyQ, hQZ, hl h.eventually_isAxisChart] with n a1 a2 a3
    have a4 := (a3.mem_iff _ a1.1).1 (by rwa [a1.2])
    rw [sub_add_cancel, Prod.smul_snd, Prod.snd_sub, a4, sub_zero]
  exact ⟨(L W).1, by rw [← h5]; exact h4⟩

end IsSheetChart

end SeibergWitten.VortexPosition
