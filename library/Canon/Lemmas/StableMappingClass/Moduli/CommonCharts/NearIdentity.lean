/-
Maps of the plane that tend to the identity with their derivatives.
-/
import Canon.Lemmas.Analysis.EquicontinuousDerivative
import Canon.Lemmas.StableMappingClass.Moduli.Compact.PointMove
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Maps tending to the identity

Maps `T a` of the plane tend near a point to the identity in the sense of `C¹` along a filter.  They
are then injective and almost conformal near the point.  They still tend to the identity after a
holomorphic change of coordinates or when they are damped by a cut-off.

## Main definitions

* `StableMappingClass.Moduli.TendsToId`: the notion.

## Main results

* `StableMappingClass.Moduli.TendsToId.eventually_eq_of_apply_eq`,
  `StableMappingClass.Moduli.TendsToId.eventually_exists_apply_eq`,
  `StableMappingClass.Moduli.TendsToId.eventually_hasDilatationLE`: near the point the maps are
  injective, onto and almost conformal.
* `StableMappingClass.Moduli.TendsToId.conj`: change of coordinates.
* `StableMappingClass.Moduli.TendsToId.damp`: damped maps.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {α : Type*} {l : Filter α}

/-- Holomorphic functions that converge near a point converge with their derivatives. -/
theorem tendsto_deriv_of_tendsto {G : α → ℂ → ℂ} {g : ℂ → ℂ} {c : ℂ}
    (hG : ∀ᶠ p in l ×ˢ 𝓝 c, DifferentiableAt ℂ (G p.1) p.2)
    (hg : ∀ᶠ w in 𝓝 c, DifferentiableAt ℂ g w)
    (h : ∀ᶠ w in 𝓝 c, Tendsto (fun p : α × ℂ => G p.1 p.2) (l ×ˢ 𝓝 w) (𝓝 (g w))) :
    Tendsto (fun p : α × ℂ => deriv (G p.1) p.2) (l ×ˢ 𝓝 c) (𝓝 (deriv g c)) := by
  obtain ⟨pa, ha, pb, hb, hG⟩ := eventually_prod_iff.1 hG
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff_ball.1 (hb.and (hg.and h))
  have hd : DifferentiableOn ℂ g (ball c r) := fun w hw => (hrb w hw).2.1.differentiableWithinAt
  have hu : TendstoLocallyUniformlyOn G g l (ball c r) := by
    refine tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun w hw => ?_
    obtain ⟨-, h1, h2⟩ := hrb w hw
    refine Tendsto.mono_right ?_ (nhds_le_uniformity (g w))
    rw [isOpen_ball.nhdsWithin_eq hw]
    exact (h1.continuousAt.tendsto.comp tendsto_snd).prodMk_nhds h2
  have hu' := hu.deriv (ha.mono fun a ha w hw => (hG ha (hrb w hw).1).differentiableWithinAt)
    isOpen_ball
  have h3 := tendstoLocallyUniformlyOn_iff_forall_tendsto.1 hu' c (mem_ball_self hr)
  rw [isOpen_ball.nhdsWithin_eq (mem_ball_self hr), tendsto_uniformity_iff_dist_tendsto_zero] at h3
  have h4 : ContinuousAt (deriv g) c :=
    (hd.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  exact (h4.tendsto.comp tendsto_snd).congr_dist h3

/-- The real derivative of a holomorphic function is the multiplication by its derivative. -/
theorem fderiv_real_eq_mul {f : ℂ → ℂ} {w : ℂ} (hf : DifferentiableAt ℂ f w) :
    fderiv ℝ f w = ContinuousLinearMap.mul ℝ ℂ (deriv f w) := by
  rw [(hf.hasFDerivAt.restrictScalars ℝ).fderiv]
  ext v
  simp [mul_comm]

/-- The maps `T a` of the plane **tend to the identity** near the point `c`, with their
derivatives. -/
structure TendsToId (l : Filter α) (T : α → ℂ → ℂ) (c : ℂ) : Prop where
  contDiffAt : ∀ᶠ p in l ×ˢ 𝓝 c, ContDiffAt ℝ 1 (T p.1) p.2
  tendsto : Tendsto (fun p : α × ℂ => T p.1 p.2) (l ×ˢ 𝓝 c) (𝓝 c)
  tendsto_fderiv : Tendsto (fun p : α × ℂ => fderiv ℝ (T p.1) p.2) (l ×ˢ 𝓝 c) (𝓝 (.id ℝ ℂ))

namespace TendsToId

variable {T T' : α → ℂ → ℂ} {c : ℂ}

/-- The notion depends on the maps near the point only. -/
theorem congr (h : TendsToId l T c) (he : ∀ᶠ p in l ×ˢ 𝓝 c, T p.1 p.2 = T' p.1 p.2) :
    TendsToId l T' c where
  contDiffAt := by
    filter_upwards [h.contDiffAt, eventually_prod_eventually_nhds he] with p h1 h2
    exact h1.congr_of_eventuallyEq (h2.mono fun _ h => h.symm)
  tendsto := h.tendsto.congr' he
  tendsto_fderiv := h.tendsto_fderiv.congr' <| by
    filter_upwards [eventually_prod_eventually_nhds he] with p hp
    exact EventuallyEq.fderiv_eq hp

/-- Subsequences tend to the identity. -/
theorem comp (h : TendsToId l T c) {β : Type*} {l' : Filter β} {s : β → α} (hs : Tendsto s l' l) :
    TendsToId l' (fun b => T (s b)) c :=
  have h1 := hs.prodMap (tendsto_id (x := 𝓝 c))
  ⟨h1.eventually h.contDiffAt, h.tendsto.comp h1, h.tendsto_fderiv.comp h1⟩

variable (l c) in
/-- The identity. -/
theorem id : TendsToId l (fun _ w => w) c where
  contDiffAt := .of_forall fun _ => contDiffAt_id
  tendsto := tendsto_snd
  tendsto_fderiv := by
    simp only [fderiv_fun_id]
    exact tendsto_const_nhds

/-- **The maps are injective** near the point. -/
theorem eventually_eq_of_apply_eq (h : TendsToId l T c) :
    ∀ᶠ p in l ×ˢ 𝓝 (c, c), T p.1 p.2.1 = T p.1 p.2.2 → p.2.1 = p.2.2 := by
  filter_upwards [eventually_norm_sub_sub_le (h.contDiffAt.mono fun p hp =>
    hp.differentiableAt one_ne_zero) h.tendsto_fderiv one_half_pos] with p hp he
  rw [he, sub_self, zero_sub, norm_neg, ContinuousLinearMap.id_apply] at hp
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))

/-- **The maps are onto** a neighbourhood of the point. -/
theorem eventually_exists_apply_eq (h : TendsToId l T c) {N : Set ℂ} (hN : N ∈ 𝓝 c) :
    ∀ᶠ p in l ×ˢ 𝓝 c, ∃ w ∈ N, T p.1 w = p.2 :=
  _root_.eventually_exists_apply_eq (h.contDiffAt.mono fun _ hp => hp.differentiableAt one_ne_zero)
    h.tendsto_fderiv (h.tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)) hN

/-- **The maps are almost conformal** near the point. -/
theorem eventually_hasDilatationLE (h : TendsToId l T c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in l ×ˢ 𝓝 c, HasDilatationLE (T p.1) {p.2} ε := by
  set κ := min (1 / 2) (ε / 2)
  have hκ : 0 < κ := by positivity
  have h1 : κ ≤ 1 / 2 := min_le_left _ _
  have h2 : κ / (1 - κ) ≤ ε := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [min_le_right (1 / 2) (ε / 2)]
  filter_upwards [h.tendsto_fderiv.eventually (closedBall_mem_nhds _ hκ)] with p hp
  intro w hw L hL
  obtain rfl : w = p.2 := hw
  rw [mfderiv_eq_fderiv] at hL
  obtain rfl := hL
  set A := fderiv ℝ (T p.1) p.2
  refine ((hasDilatationLE_add (A - .id ℝ ℂ).differentiable (κ := κ) (fun w => ?_)
    (by linarith)).mono Subset.rfl h2) 0 (mem_univ _) A ?_
  · rwa [ContinuousLinearMap.fderiv, ← dist_eq_norm]
  · rw [mfderiv_eq_fderiv]
    simp

/-- **Change of coordinates.**  Maps that tend to the identity do so in other coordinates, where the
changes of coordinates `G a` and `k` are holomorphic and the first converge to the inverse of the
second. -/
theorem conj (h : TendsToId l T c) {G : α → ℂ → ℂ} {g k : ℂ → ℂ} {c' : ℂ}
    (hG : ∀ᶠ p in l ×ˢ 𝓝 c, DifferentiableAt ℂ (G p.1) p.2)
    (hg : ∀ᶠ w in 𝓝 c, DifferentiableAt ℂ g w)
    (hlim : ∀ᶠ w in 𝓝 c, Tendsto (fun p : α × ℂ => G p.1 p.2) (l ×ˢ 𝓝 w) (𝓝 (g w)))
    (hk : ∀ᶠ w in 𝓝 c', DifferentiableAt ℂ k w) (hkc : k c' = c)
    (hgk : ∀ᶠ w in 𝓝 c', g (k w) = w) :
    TendsToId l (fun a w => G a (T a (k w))) c' := by
  have hkt : Tendsto k (𝓝 c') (𝓝 c) := hkc ▸ hk.self_of_nhds.continuousAt.tendsto
  have hk1 : Tendsto (fun p : α × ℂ => (p.1, k p.2)) (l ×ˢ 𝓝 c') (l ×ˢ 𝓝 c) :=
    tendsto_fst.prodMk (hkt.comp tendsto_snd)
  have hT1 : Tendsto (fun p : α × ℂ => (p.1, T p.1 p.2)) (l ×ˢ 𝓝 c) (l ×ˢ 𝓝 c) :=
    tendsto_fst.prodMk h.tendsto
  have hTk := hT1.comp hk1
  have hd : ∀ᶠ p in l ×ˢ 𝓝 c', (∀ᶠ y in 𝓝 (T p.1 (k p.2)), DifferentiableAt ℂ (G p.1) y) ∧
      ContDiffAt ℝ 1 (T p.1) (k p.2) ∧ ∀ᶠ w in 𝓝 p.2, DifferentiableAt ℂ k w :=
    (hTk.eventually (eventually_prod_eventually_nhds hG)).and ((hk1.eventually h.contDiffAt).and
      (tendsto_snd.eventually (eventually_eventually_nhds.2 hk)))
  have hgc : g c = c' := hkc ▸ hgk.self_of_nhds
  have han : ∀ {f : ℂ → ℂ} {y : ℂ}, (∀ᶠ y in 𝓝 y, DifferentiableAt ℂ f y) → ContDiffAt ℝ 1 f y :=
    fun hf => ((Complex.analyticAt_iff_eventually_differentiableAt.2 hf).contDiffAt (n := 1)
      ).restrict_scalars ℝ
  refine ⟨hd.mono fun p hp => (han hp.1).comp (f := fun w => T p.1 (k w)) p.2
    (hp.2.1.comp p.2 (han hp.2.2)), ?_, ?_⟩
  · exact (hlim.self_of_nhds.comp hTk).trans_eq (congrArg 𝓝 hgc)
  have h1 : deriv g c * deriv k c' = 1 := by
    have h2 := (hkc ▸ hg.self_of_nhds : DifferentiableAt ℂ g (k c')).hasDerivAt.comp c'
      hk.self_of_nhds.hasDerivAt
    rw [hkc] at h2
    exact h2.unique ((hasDerivAt_id c').congr_of_eventuallyEq hgk)
  have hk2 : Tendsto (fun p : α × ℂ => deriv k p.2) (l ×ˢ 𝓝 c') (𝓝 (deriv k c')) :=
    (Complex.analyticAt_iff_eventually_differentiableAt.2 hk).deriv.continuousAt.tendsto.comp
      tendsto_snd
  have hΦ : Continuous fun q : ℂ × (ℂ →L[ℝ] ℂ) × ℂ => (ContinuousLinearMap.mul ℝ ℂ q.1).comp
      (q.2.1.comp (ContinuousLinearMap.mul ℝ ℂ q.2.2)) := by fun_prop
  have h3 := (hΦ.tendsto _).comp (((tendsto_deriv_of_tendsto hG hg hlim).comp hTk).prodMk_nhds
    ((h.tendsto_fderiv.comp hk1).prodMk_nhds hk2))
  refine (h3.congr' ?_).trans_eq (congrArg 𝓝 ?_)
  · filter_upwards [hd] with p ⟨hp1, hp2, hp3⟩
    have e1 := hp1.self_of_nhds.restrictScalars ℝ
    have e2 := hp2.differentiableAt one_ne_zero
    have e3 := hp3.self_of_nhds.restrictScalars ℝ
    rw [fderiv_fun_comp (f := fun w => T p.1 (k w)) p.2 e1 (e2.comp p.2 e3),
      fderiv_fun_comp _ e2 e3, fderiv_real_eq_mul hp1.self_of_nhds,
      fderiv_real_eq_mul hp3.self_of_nhds]
    rfl
  · ext v
    simp [← mul_assoc, h1]

/-- **Damped maps.**  If the maps tend to the identity where the cut-off `χ` is not zero, then so do
the maps damped by it. -/
theorem damp {χ : ℂ → ℝ} (hχ : ContDiffAt ℝ 1 χ c) (h : (∀ᶠ w in 𝓝 c, χ w = 0) ∨ TendsToId l T c) :
    TendsToId l (fun a w => w + χ w • (T a w - w)) c := by
  rcases h with h | h
  · refine (TendsToId.id l c).congr ((tendsto_snd.eventually h).mono fun p hp => ?_)
    simp [hp]
  have hχ2 : ∀ᶠ p in l ×ˢ 𝓝 c, ContDiffAt ℝ 1 χ p.2 :=
    tendsto_snd.eventually (hχ.eventually (by simp))
  have hT := h.tendsto.sub tendsto_snd
  rw [sub_self] at hT
  have hχt : Tendsto (fun p : α × ℂ => χ p.2) (l ×ˢ 𝓝 c) (𝓝 (χ c)) :=
    hχ.continuousAt.tendsto.comp tendsto_snd
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h.contDiffAt, hχ2] with p h1 h2
    exact contDiffAt_id.add (h2.smul (h1.sub contDiffAt_id))
  · simpa using (tendsto_snd (f := l) (g := 𝓝 c)).add (hχt.smul hT)
  · have hΦ : Continuous fun q : (ℂ →L[ℝ] ℂ) × ℂ × ℝ × (ℂ →L[ℝ] ℝ) =>
        ContinuousLinearMap.id ℝ ℂ + (q.2.2.1 • (q.1 - .id ℝ ℂ) + q.2.2.2.smulRight q.2.1) := by
      fun_prop
    have h3 := (hΦ.tendsto _).comp (h.tendsto_fderiv.prodMk_nhds (hT.prodMk_nhds
      (hχt.prodMk_nhds ((hχ.continuousAt_fderiv one_ne_zero).tendsto.comp tendsto_snd))))
    refine (h3.congr' ?_).trans_eq (congrArg 𝓝 (by simp))
    filter_upwards [h.contDiffAt, hχ2] with p h1 h2
    have e1 := h1.differentiableAt one_ne_zero
    have e2 := h2.differentiableAt one_ne_zero
    have e3 := (((hasFDerivAt_id p.2).add (e2.hasFDerivAt.smul
      (e1.hasFDerivAt.sub (hasFDerivAt_id p.2))))).fderiv
    exact e3.symm

end TendsToId

end StableMappingClass.Moduli
