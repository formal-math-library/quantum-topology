/-
Functions that grow along the fields that follow a holomorphic disc.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.RibbonGraph.SmoothStep
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedDirection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Current
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaledCurve
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TrajectoryTime

/-!
# Functions that grow along a moving field

A field that follows a holomorphic disc runs through the pages, along the lines behind them, and in
the handles. We show that some functions do not fall along this field, at all times: the time in the
pages, off the short orbit, functions of the time on the lines behind the pages, and in the handles
the square of the distance from the axis `p 0 = p 1 = 0`.

## Main definitions

* `SeibergWitten.HeegaardPlug.GrowsAt`: functions that grow along moving fields.
* `SeibergWitten.HeegaardPlug.pageTime`: the time in the pages, constant near the short orbit.

## Main results

* `SeibergWitten.HeegaardPlug.exists_isOpen_growsAt`: functions that grow near a compact set.
* `SeibergWitten.HeegaardPlug.growsAt_line`, `SeibergWitten.HeegaardPlug.growsAt_axis`,
  `SeibergWitten.HeegaardPlug.growsAt_page`: functions that grow.
-/

open Complex Filter HeegaardFloer Manifold Metric RibbonGraphB Set SymmetricProductSpace Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The derivative of a function along a vector. -/
theorem ExactField.gradient_dotProduct (N : ExactField o) (f : M → ℝ) (x : M) (u : Fin 3 → ℝ) :
    N.gradient f x ⬝ᵥ u = (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) f x (N.vector u x)) := by
  have h1 := map_sum (mfderiv (𝓡 3) 𝓘(ℝ) f x) (fun k => u k • N.frame k x) Finset.univ
  refine Eq.trans ?_ h1.symm
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (mul_comm _ _).trans (map_smul (mfderiv (𝓡 3) 𝓘(ℝ) f x) (u k) (N.frame k x)).symm

/-- Near the point `x` the function `f` does not fall along the fields `G s`: its rate is at least a
multiple of the square of its gradient. Off the set `Z` it grows at a positive rate. -/
def GrowsAt (G : ℝ → ExactField o) (Z : Set M) (f : M → ℝ) (x : M) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 x, ∀ s, let l := (G s).gradient f y ⬝ᵥ (G s).field y
    c * ((G s).gradient f y ⬝ᵥ (G s).gradient f y) ≤ l ∧ (y ∉ Z → c ≤ l)

variable {G : ℝ → ExactField o} {Z : Set M} {f : M → ℝ} {x : M}

/-- Where functions grow at each point of a compact set, they grow at one rate. -/
theorem exists_isOpen_growsAt {C : Set M} (hC : IsCompact C)
    (h : ∀ x ∈ C, GrowsAt G Z f x) : ∃ (W : Set M) (c : ℝ), IsOpen W ∧ C ⊆ W ∧ 0 < c ∧ ∀ s, ∀ y ∈ W,
      let l := (G s).gradient f y ⬝ᵥ (G s).field y
      c * ((G s).gradient f y ⬝ᵥ (G s).gradient f y) ≤ l ∧ (y ∉ Z → c ≤ l) := by
  have h0 {c c' : ℝ} (h : c ≤ c') (s : ℝ) (y : M) :
      c * ((G s).gradient f y ⬝ᵥ (G s).gradient f y) ≤
        c' * ((G s).gradient f y ⬝ᵥ (G s).gradient f y) :=
    mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun k _ => mul_self_nonneg _)
  refine hC.induction_on ?_ ?_ ?_ ?_
  · exact ⟨∅, 1, isOpen_empty, subset_rfl, one_pos, fun s y hy => hy.elim⟩
  · exact fun s t hst ⟨W, c, hW, ht, h⟩ => ⟨W, c, hW, hst.trans ht, h⟩
  · intro s t ⟨W, c, hW, hs, hc, h1⟩ ⟨W', c', hW', ht, hc', h2⟩
    refine ⟨W ∪ W', min c c', hW.union hW', union_subset_union hs ht, lt_min hc hc', ?_⟩
    rintro s y (hy | hy)
    · exact ⟨(h0 (min_le_left _ _) s y).trans (h1 s y hy).1,
        fun h3 => (min_le_left _ _).trans ((h1 s y hy).2 h3)⟩
    · exact ⟨(h0 (min_le_right _ _) s y).trans (h2 s y hy).1,
        fun h3 => (min_le_right _ _).trans ((h2 s y hy).2 h3)⟩
  · intro x hx
    obtain ⟨c, hc, h1⟩ := h x hx
    obtain ⟨W, hW, hWo, hxW⟩ := _root_.mem_nhds_iff.1 h1
    exact ⟨W, mem_nhdsWithin_of_mem_nhds (hWo.mem_nhds hxW), W, c, hWo, subset_rfl, hc,
      fun s y hy => hW hy s⟩

/-- In the set `Z` functions may be constant. -/
theorem growsAt_of_const {r : ℝ} (hf : f =ᶠ[𝓝 x] fun _ => r) (hZ : Z ∈ 𝓝 x) : GrowsAt G Z f x := by
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [hf.eventuallyEq_nhds, hZ] with y hfy hyZ s
  have h1 : (G s).gradient f y = 0 := funext fun k => by
    rw [ExactField.gradient, frameDeriv, hfy.mfderiv_eq.trans mfderiv_const]
    rfl
  rw [h1]
  exact ⟨by simp, fun h2 => absurd hyZ h2⟩

/-- A function grows where its rate is positive. -/
theorem growsAt_of_le (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) {N : ExactField o}
    (hN : ∀ s, (G s).frame = N.frame) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ y in 𝓝 x, ∀ s, c ≤ (G s).gradient f y ⬝ᵥ (G s).field y) : GrowsAt G Z f x := by
  have h0 (k : Fin 3) := (contMDiff_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn N.isFrame k) hf).continuous
  have h1 : Continuous fun y => N.gradient f y ⬝ᵥ N.gradient f y :=
    continuous_finsetSum _ fun k _ => (h0 k).mul (h0 k)
  have h2 : 0 ≤ N.gradient f x ⬝ᵥ N.gradient f x :=
    Finset.sum_nonneg fun k _ => mul_self_nonneg _
  set C := N.gradient f x ⬝ᵥ N.gradient f x + 1
  refine ⟨min c (c / C), by positivity, ?_⟩
  filter_upwards [h, h1.continuousAt.eventually (gt_mem_nhds (lt_add_one _))] with y hy hy' s
  have h3 : (G s).gradient f y = N.gradient f y := funext fun k => by
    rw [ExactField.gradient, ExactField.gradient, hN]
  refine ⟨le_trans ?_ (hy s), fun _ => (min_le_left _ _).trans (hy s)⟩
  rw [h3]
  calc _ ≤ c / C * C := mul_le_mul (min_le_right _ _) hy'.le
        (Finset.sum_nonneg fun k _ => mul_self_nonneg _) (by positivity)
    _ = c := div_mul_cancel₀ c (by positivity)

/-- Where the field does not move, it is enough that the function grows at the point. -/
theorem growsAt_of_still (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) {N : ExactField o}
    (hG : ∀ᶠ y in 𝓝 x, ∀ s, (G s).field y = N.field y) (hN : ∀ s, (G s).frame = N.frame)
    (h : 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) f x (N.vector (N.field x) x))) :
    GrowsAt G Z f x := by
  refine growsAt_of_le hf hN (half_pos h) ?_
  filter_upwards [hG, (N.continuous_mfderiv_vector hf).continuousAt.eventually
    (lt_mem_nhds (half_lt_self h))] with y hy hy' s
  have h1 : (G s).vector ((G s).field y) y = N.vector (N.field y) y := by
    rw [hy, ExactField.vector, hN]
    rfl
  rw [ExactField.gradient_dotProduct, h1]
  exact hy'.le

variable {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}

/-- A function that falls along the lines. -/
theorem growsAt_line [T2Space M] (h : N.IsGuided K κ ℓ η q G ξ V) (hμ : 0 < μ)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) {j : Fin g ⊕ Fin g} {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    {p : ℂ × ℝ} (hp : p ∈ lineDomain δ μ (-δ) (N.delay j)) (hkp : deriv k p.2 < 0)
    (hp' : p.2 ≤ 0 ∨ p ∈ N.strip η j)
    (hfk : ∀ᶠ y in 𝓝 p, f (N.line j y) = zeroSign j * k y.2) : GrowsAt G Z f (N.line j p) := by
  have hD := (N.isLineStrip j).isOpen.mem_nhds hp
  have h1 : ∀ᶠ y in 𝓝 p, ∀ v : ℂ × ℝ, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) f (N.line j y)
      (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) y v)) = zeroSign j * (deriv k y.2 * v.2) := by
    filter_upwards [hD, eventually_eventually_nhds.2 hfk] with y hy hfy v
    have h2 := (hf.mdifferentiableAt (by simp) (x := N.line j y)).hasMFDerivAt.comp y
      (((N.isLineStrip j).contMDiffAt y hy).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := (((hk.differentiable (by simp) y.2).hasDerivAt.comp_hasFDerivAt y
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℝ))).const_mul (zeroSign j)).hasMFDerivAt
    have h4 := hasMFDerivAt_unique h2 (h3.congr_of_eventuallyEq hfy)
    refine (congrArg (fun L : ℂ × ℝ →L[ℝ] ℝ => L v) h4).trans ?_
    simp
  have hσ : zeroSign j * zeroSign j = 1 := by obtain hσ | hσ := zeroSign_eq j <;> simp [hσ]
  rcases hp' with hp' | hp'
  · -- near the pages the field does not move
    obtain ⟨c, hc, h2⟩ := (N.isLineStrip j).exists_smul p hp
    refine growsAt_of_still hf (h.eventually_field_eq_line hμ hp fun h3 => ?_) h.frame_eq ?_
    · linarith [h3.1]
    have h3 := h1.self_of_nhds (0, 1)
    rw [h2, map_smul] at h3
    set l : ℝ := mfderiv (𝓡 3) 𝓘(ℝ) f (N.line j p) (N.vector (N.field (N.line j p)) (N.line j p))
    replace h3 : -zeroSign j * c * l = zeroSign j * (deriv k p.2 * 1) := h3
    refine (mul_pos_iff_of_pos_left hc).1 (?_ : 0 < c * l)
    have h4 : c * l = -deriv k p.2 := by
      linear_combination (-zeroSign j) * h3 - (c * l + deriv k p.2) * hσ
    linarith
  · refine growsAt_of_le hf h.frame_eq (by linarith : 0 < -deriv k p.2 / 4) ?_
    rw [← ((N.isLineStrip j).isLocalDiffeomorphAt
      (neg_ne_zero.2 (left_ne_zero_of_mul_eq_one hσ)) hp).map_nhds_eq', eventually_map]
    filter_upwards [h1, (N.isOpen_strip η j).mem_nhds hp', ((hk.continuous_deriv (by simp)).comp
      continuous_snd).continuousAt.eventually (gt_mem_nhds (by linarith : deriv k p.2 <
        deriv k p.2 / 2))] with y h2 hy h3 s
    have h4 := (h.isGuide j).stripNorm_sub_le s y hy
    have h5 : |(V j (s, y)).2 - 1| ≤ 1 / 16 := by
      refine le_trans ?_ h4
      rw [stripNorm]
      exact le_add_of_nonneg_left (by positivity)
    have h6 : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) f (N.line j y)
        ((G s).vector ((G s).field (N.line j y)) (N.line j y))) =
          -deriv k y.2 * (V j (s, y)).2 := by
      rw [h.vector_field j s y hy]
      refine (map_smul (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
        mfderiv (𝓡 3) 𝓘(ℝ) f (N.line j y)) _ _).trans ?_
      refine (congrArg (-zeroSign j * ·) (h2 (V j (s, y)))).trans ?_
      linear_combination -deriv k y.2 * (V j (s, y)).2 * hσ
    have h7 : -deriv k p.2 / 4 ≤ -deriv k y.2 * (V j (s, y)).2 := by
      have h8 := (abs_le.1 h5).1
      change deriv k y.2 < _ at h3
      nlinarith
    rw [ExactField.gradient_dotProduct]
    exact h7.trans_eq h6.symm

/-- A function of the distance from the axis of a zero grows on the ray of a handle. -/
theorem growsAt_axis {N : ExactField o} (hN : ∀ s, (G s).frame = N.frame) (hμ : 0 < μ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M}
    (h : N.IsScaled H.toExactField σ μ B φ) {r C : ℝ} (hr : 0 ≤ r)
    (hrB : spacePoint (r, 0) ∈ ball 0 B)
    (hG : ∀ᶠ x in 𝓝 (φ (spacePoint (r, 0))), ∀ s, (G s).field x = N.field x) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ x, 0 ≤ deriv ψ x) (hψ1 : ∀ᶠ x in 𝓝 0, deriv ψ x = 0)
    (hZ : deriv ψ (r ^ 2) = 0 → Z ∈ 𝓝 (φ (spacePoint (r, 0)))) (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f)
    (hfψ : ∀ᶠ p in 𝓝 (spacePoint (r, 0)), f (φ p) = σ * (ψ (p 0 ^ 2 + p 1 ^ 2) - C)) :
    GrowsAt G Z f (φ (spacePoint (r, 0))) := by
  let ρ (p : EuclideanSpace ℝ (Fin 3)) : ℝ := p 0 ^ 2 + p 1 ^ 2
  have hρ : ContDiff ℝ ∞ ρ := by fun_prop
  have h1 : ∀ᶠ p in 𝓝 (spacePoint (r, 0)),
      N.gradient f (φ p) = (σ * deriv ψ (ρ p) / μ) • H.gradient ρ p := by
    filter_upwards [isOpen_ball.mem_nhds hrB, eventually_eventually_nhds.2 hfψ] with p hp hfp
    have h2 := (hf.mdifferentiableAt (by simp) (x := φ p)).hasMFDerivAt.comp p
      (h.isSmoothChart.mdifferentiable.mdifferentiableAt (h.source_eq ▸ hp)).hasMFDerivAt
    have h3 := (((hψ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p
      (hρ.differentiable (by simp) p).hasFDerivAt).sub_const C).const_mul σ
    have h4 := hasMFDerivAt_unique h2 (h3.hasMFDerivAt.congr_of_eventuallyEq hfp)
    funext k
    set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ) f (φ p)
    have h5 : μ * D (N.frame k (φ p)) = σ * deriv ψ (ρ p) * H.gradient ρ p k := by
      refine (map_smul D μ _).symm.trans ((congrArg D (h.mfderiv_frame p hp k).symm).trans
        ((congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => A (H.frame k p)) h4).trans ?_))
      rw [ExactField.gradient, frameDeriv, mfderiv_eq_fderiv]
      exact (mul_assoc σ (deriv ψ (ρ p)) _).symm
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hμ.ne', mul_comm]
    exact h5
  have h2 : ∀ᶠ p in 𝓝 (spacePoint (r, 0)), ∀ s, let g := (G s).gradient f (φ p)
      g ⬝ᵥ g = deriv ψ (ρ p) / μ * (deriv ψ (ρ p) / μ * (H.gradient ρ p ⬝ᵥ H.gradient ρ p)) ∧
        g ⬝ᵥ (G s).field (φ p) = deriv ψ (ρ p) / μ * (H.gradient ρ p ⬝ᵥ H.field p) := by
    filter_upwards [h1, isOpen_ball.mem_nhds hrB,
      (φ.eventually_nhds _ (h.source_eq ▸ hrB)).1 hG] with p h3 hp h4 s
    have h5 : (G s).gradient f (φ p) = N.gradient f (φ p) := funext fun k => by
      rw [ExactField.gradient, ExactField.gradient, hN]
    have h6 : σ * σ = 1 := by obtain rfl | rfl := hσ <;> norm_num
    rw [h5, h3, h4, h.field_apply p hp]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    constructor
    · linear_combination deriv ψ (ρ p) / μ * (deriv ψ (ρ p) / μ *
        (H.gradient ρ p ⬝ᵥ H.gradient ρ p)) * h6
    · linear_combination deriv ψ (ρ p) / μ * (H.gradient ρ p ⬝ᵥ H.field p) * h6
  have h3 : Tendsto ρ (𝓝 (spacePoint (r, 0))) (𝓝 (r ^ 2)) :=
    hρ.continuous.tendsto' _ _ (by simp [ρ, spacePoint])
  rcases hr.eq_or_lt with rfl | hr
  · refine ⟨1, one_pos, (φ.eventually_nhds _ (h.source_eq ▸ hrB)).2 ?_⟩
    rw [zero_pow two_ne_zero] at h3 hZ
    filter_upwards [h2, h3.eventually hψ1,
      (φ.eventually_nhds _ (h.source_eq ▸ hrB)).1 (hZ hψ1.self_of_nhds)] with p h4 h5 h6 s
    obtain ⟨h7, h8⟩ := h4 s
    intro l
    rw [show l = _ from h8, h7, h5]
    exact ⟨by simp, fun h9 => absurd h6 h9⟩
  -- the function grows where `ψ` does
  have hm : Continuous fun p => H.gradient ρ p ⬝ᵥ H.field p :=
    (H.continuous_mfderiv_vector hρ.contMDiff).congr fun p =>
      (ExactField.gradient_dotProduct _ _ _ _).symm
  have hn : Continuous fun p => deriv ψ (ρ p) / μ * (H.gradient ρ p ⬝ᵥ H.gradient ρ p) := by
    have h4 (k : Fin 3) := (contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn H.isFrame k) hρ.contMDiff).continuous
    exact (((hψ.continuous_deriv (by simp)).comp hρ.continuous).div_const μ).mul
      (continuous_finsetSum _ fun k _ => (h4 k).mul (h4 k))
  have hm0 : 0 < H.gradient ρ (spacePoint (r, 0)) ⬝ᵥ H.field (spacePoint (r, 0)) := by
    obtain ⟨c, hc, h4⟩ := H.axis r hr
    have h5 (i : Fin 3) := ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
      (x := spacePoint (r, 0))).pow 2
    have h6 : fderiv ℝ ρ (spacePoint (r, 0)) (c • EuclideanSpace.single 0 1) = c * (2 * r) := by
      rw [show fderiv ℝ ρ (spacePoint (r, 0)) = _ from ((h5 0).add (h5 1)).fderiv]
      simp [spacePoint]
    rw [ExactField.gradient_dotProduct, h4, mfderiv_eq_fderiv]
    exact (by positivity : 0 < c * (2 * r)).trans_eq h6.symm
  set a := H.gradient ρ (spacePoint (r, 0)) ⬝ᵥ H.field (spacePoint (r, 0))
  obtain ⟨C, hC, h4⟩ : ∃ C > 0, ∀ᶠ p in 𝓝 (spacePoint (r, 0)),
      deriv ψ (ρ p) / μ * (H.gradient ρ p ⬝ᵥ H.gradient ρ p) ≤ C :=
    ⟨_, add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos, (hn.continuousAt.eventually
      (gt_mem_nhds (lt_add_one _))).mono fun p hp => hp.le.trans
        (add_le_add_left (le_abs_self _) 1)⟩
  obtain ⟨b, hb, h5⟩ : ∃ b > 0, ∀ᶠ p in 𝓝 (spacePoint (r, 0)), φ p ∉ Z →
      b ≤ deriv ψ (ρ p) / μ := by
    rcases (hψ0 (r ^ 2)).eq_or_lt with h5 | h5
    · exact ⟨1, one_pos, ((φ.eventually_nhds _ (h.source_eq ▸ hrB)).1 (hZ h5.symm)).mono
        fun p hp hp' => absurd hp hp'⟩
    · refine ⟨deriv ψ (r ^ 2) / 2 / μ, by positivity, ?_⟩
      filter_upwards [((hψ.continuous_deriv (by simp)).continuousAt.tendsto.comp h3).eventually
        (lt_mem_nhds (half_lt_self h5))] with p hp _
      exact div_le_div_of_nonneg_right hp.le hμ.le
  refine ⟨min (a / 2 / C) (b * (a / 2)), by positivity,
    (φ.eventually_nhds _ (h.source_eq ▸ hrB)).2 ?_⟩
  filter_upwards [h2, h4, h5, hm.continuousAt.eventually (lt_mem_nhds (half_lt_self hm0))]
    with p h6 h7 h8 h9 s
  obtain ⟨h10, h11⟩ := h6 s
  have h12 : 0 ≤ deriv ψ (ρ p) / μ := div_nonneg (hψ0 _) hμ.le
  intro l
  rw [show l = _ from h11, h10]
  refine ⟨?_, fun hp => (min_le_right _ _).trans (mul_le_mul (h8 hp) h9.le (by positivity) h12)⟩
  calc _ ≤ a / 2 / C * (deriv ψ (ρ p) / μ * C) := mul_le_mul (min_le_left _ _)
        (mul_le_mul_of_nonneg_left h7 h12) (mul_nonneg h12 (mul_nonneg h12
          (Finset.sum_nonneg fun k _ => mul_self_nonneg _))) (by positivity)
    _ = deriv ψ (ρ p) / μ * (a / 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h9.le h12

/-- The time in the pages, which is replaced by a constant near the short orbit. -/
def pageTime (F : PlugField o ι a b c thin T L) (r : ℝ) (x : M) : ℝ :=
  smoothStep (r ^ 2 / 4) (r ^ 2) (‖F.winding x‖ ^ 2) ^ 2 * ((F.page.symm x).2 - 3 / 2)

/-- Near the short orbit the time in the pages is replaced by a constant. -/
theorem eventually_pageTime_eq_zero {r : ℝ} (hr : 0 < r) (h0 : F.winding x = 0) :
    ∀ᶠ y in 𝓝 x, ‖F.winding y‖ < r ∧ pageTime F r y = 0 := by
  filter_upwards [(F.contMDiff_winding.continuous.norm.tendsto' x 0 (by simp [h0])).eventually
    (gt_mem_nhds (half_pos hr))] with y hy
  refine ⟨hy.trans (half_lt_self hr), ?_⟩
  rw [pageTime, smoothStep_of_le (by linarith [pow_pos hr 2]), zero_pow two_ne_zero, zero_mul]
  nlinarith [norm_nonneg (F.winding y)]

/-- The product of a square `s ^ 2` and another function changes at most at the rate `s`. -/
theorem exists_gradient_sq_mul_le (N : ExactField o) {s τ : M → ℝ}
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ s) (hτ : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ τ y)
    (hf : f =ᶠ[𝓝 x] fun y => s y ^ 2 * τ y) :
    ∃ C > 0, ∀ᶠ y in 𝓝 x, N.gradient f y ⬝ᵥ N.gradient f y ≤ C * s y ^ 2 := by
  have he (k : Fin 3) := contMDiff_totalSpace_of_isLocalFrameOn N.isFrame k
  let V (y : M) : Fin 3 → ℝ := s y • N.gradient τ y + (2 * τ y) • N.gradient s y
  have h1 : ContinuousAt (fun y => V y ⬝ᵥ V y) x := by
    have h1 (k : Fin 3) : ContinuousAt (fun y => V y k) x :=
      (hs.continuous.continuousAt.mul (FurtherProofs.InstantonKnot.contMDiffAt_frameDeriv (he k x)
        hτ.self_of_nhds).continuousAt).add
        ((continuousAt_const.mul hτ.self_of_nhds.continuousAt).mul
          (contMDiff_frameDeriv (he k) hs).continuous.continuousAt)
    exact tendsto_finsetSum _ fun k _ => (h1 k).mul (h1 k)
  refine ⟨V x ⬝ᵥ V x + 1, add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ =>
    mul_self_nonneg _) one_pos, ?_⟩
  filter_upwards [h1.eventually (gt_mem_nhds (lt_add_one _)), hτ, hf.eventuallyEq_nhds]
    with y hy hτy hfy
  have h3 : N.gradient f y = s y • V y := by
    have h4 := hs.mdifferentiableAt (by simp) (x := y)
    funext k
    have h5 : N.gradient f y k = N.gradient (fun z => s z * (s z * τ z)) y k := by
      rw [ExactField.gradient, ExactField.gradient, frameDeriv, frameDeriv]
      exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (N.frame k y))
        (hfy.trans (.of_forall fun z => by ring)).mfderiv_eq
    have h6 : frameDeriv N.frame k (fun z => s z * (s z * τ z)) y = s y *
        frameDeriv N.frame k (fun z => s z * τ z) y + frameDeriv N.frame k s y * (s y * τ y) :=
      frameDeriv_fun_mul N.frame k h4 (h4.mul (hτy.mdifferentiableAt (by simp)))
    have h7 := frameDeriv_fun_mul N.frame k h4 (hτy.mdifferentiableAt (by simp))
    refine (h5.trans h6).trans ((congrArg (s y * · + _) h7).trans ?_)
    change _ = s y * (s y * frameDeriv N.frame k τ y + 2 * τ y * frameDeriv N.frame k s y)
    ring
  rw [h3, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  nlinarith [sq_nonneg (s y)]

/-- The time grows in the pages. -/
theorem growsAt_page [T2Space M] (h : N.IsGuided K κ ℓ η q G ξ V) (hT : 6 < T) (hA : IsClosed A)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.IsProductAt F.height F.page q) (hμ : 0 < μ) (hε : 0 ≤ ε)
    (hB : H.radius 0 < B) (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) {r : ℝ} (hr : 0 < r) {t t' : ℝ}
    (ht : 1 + ε < t) (ht' : t' < 2 - ε) (hx : x ∈ F.slab t t') (hfx : f =ᶠ[𝓝 x] pageTime F r)
    (hZ : ∀ y, ‖F.winding y‖ < r → y ∈ Z) : GrowsAt G Z f x := by
  have hr2 : r ^ 2 / 4 < r ^ 2 := by linarith [pow_pos hr 2]
  by_cases h0 : F.winding x = 0
  · have h1 := eventually_pageTime_eq_zero hr h0
    exact growsAt_of_const (hfx.trans (h1.mono fun y hy => hy.2)) (h1.mono fun y hy => hZ y hy.1)
  obtain ⟨p, hp, hp2, rfl⟩ := F.exists_page_eq hT (by linarith) (by linarith) hx h0
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => smoothStep (r ^ 2 / 4) (r ^ 2) (‖F.winding y‖ ^ 2) :=
    ((contDiff_smoothStep _ _).comp (contDiff_norm_sq ℝ)).contMDiff.comp F.contMDiff_winding
  obtain ⟨C, hC, h0⟩ := exists_gradient_sq_mul_le N.toExactField hs
    ((F.page.open_target.eventually_mem (F.page.map_source hp)).mono fun y hy =>
      (contMDiffAt_snd.comp y (F.isSmoothChart_page.contMDiffOn_symm.contMDiffAt
        (F.page.open_target.mem_nhds hy))).sub contMDiffAt_const) hfx
  refine ⟨min C⁻¹ 1, by positivity, (F.page.eventually_nhds _ hp).2 ?_⟩
  have h1 : ∀ᶠ y in 𝓝 p, y ∈ F.page.source ∧ y.2 ∈ Ioo (1 + ε) (2 - ε) :=
    (F.page.open_source.eventually_mem hp).and (continuousAt_snd.eventually
      (isOpen_Ioo.mem_nhds ⟨ht.trans_le hp2.1, hp2.2.trans_lt ht'⟩))
  filter_upwards [h1, (F.page.eventually_nhds _ hp).1 hfx.eventuallyEq_nhds,
    (F.page.eventually_nhds _ hp).1 h0] with y ⟨hys, hy2⟩ hfy h0 s
  obtain ⟨hyA, hyP⟩ := hF y hys hy2
  have h2 : (G s).field (F.page y) = F.field (F.page y) :=
    ((h.eventually_field_eq_of_notMem hμ hyA).self_of_nhds s).trans
      (N.field_eq_of_notMem hA hB hyA).1
  have h3 : (G s).vector ((G s).field (F.page y)) (F.page y) =
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page y ((0 : ℂ), (1 : ℝ)) := by
    rw [hyP.mfderiv_apply, h2, ExactField.vector, ExactField.vector, h.frame_eq]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (N.frame_eq _ hyA k)
  -- along the lines the time is a multiple of that of the pages
  set k := smoothStep (r ^ 2 / 4) (r ^ 2) (‖F.winding (F.page y)‖ ^ 2) with hk
  have h4 : ContinuousAt (fun t : ℝ => (y.1, t)) y.2 := by fun_prop
  have h5 : (fun t => f (F.page (y.1, t))) =ᶠ[𝓝 y.2] fun t => k ^ 2 * (t - 3 / 2) := by
    filter_upwards [h4.eventually (F.page.open_source.mem_nhds hys),
      h4.eventually ((F.page.eventually_nhds _ hys).1 hfy)] with t h5 h6
    rw [h6, pageTime, F.page.left_inv h5, hk, F.winding_page _ h5, F.winding_page _ hys,
      norm_exp_time, norm_exp_time]
  have h6 := ((hf.mdifferentiableAt (by simp) (x := F.page y)).hasMFDerivAt.comp y
    (F.isSmoothChart_page.mdifferentiable.mdifferentiableAt hys).hasMFDerivAt)
  have h7 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (y.1, t)) y.2
      (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const y.1 y.2).prodMk (hasMFDerivAt_id y.2)
  have h8 := (((hasDerivAt_id y.2).sub_const (3 / 2)).const_mul (k ^ 2)).hasFDerivAt.hasMFDerivAt
  replace h8 := h8.congr_of_eventuallyEq h5
  replace h8 := hasMFDerivAt_unique (HasMFDerivAt.comp y.2 h6 h7) h8
  have h9 : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) f (F.page y)
      ((G s).vector ((G s).field (F.page y)) (F.page y))) = k ^ 2 := by
    rw [h3]
    refine (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h8).trans ?_
    simp
  intro l
  have h10 : (G s).gradient f (F.page y) = N.gradient f (F.page y) := funext fun k => by
    rw [ExactField.gradient, ExactField.gradient, h.frame_eq]
  rw [show l = k ^ 2 from (ExactField.gradient_dotProduct _ _ _ _).trans h9, h10]
  constructor
  · calc _ ≤ C⁻¹ * (C * k ^ 2) := mul_le_mul (min_le_left _ _) h0 (Finset.sum_nonneg fun k _ =>
          mul_self_nonneg _) (by positivity)
      _ = k ^ 2 := inv_mul_cancel_left₀ hC.ne' _
  · refine fun h11 => (min_le_right _ _).trans ?_
    rw [hk, smoothStep_of_ge hr2, one_pow]
    exact pow_le_pow_left₀ hr.le (not_lt.1 fun h12 => h11 (hZ _ h12)) 2

end SeibergWitten.HeegaardPlug
