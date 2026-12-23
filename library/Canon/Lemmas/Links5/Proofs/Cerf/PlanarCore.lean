/-
A planar arc of the core of a tube is made straight.
-/
import Canon.Lemmas.Links5.Proofs.Cerf.CoreCoord
import Canon.Lemmas.Links5.Proofs.Cerf.FramedArc
import Canon.Lemmas.Links5.Proofs.Cerf.Normals
import Canon.Lemmas.Links5.Proofs.Cerf.PlanarParameter

/-!
# Planar arcs of cores

An arc of the core of a tube which lies in a plane of a chart of the level, framed to one side of
the plane, is made straight by an isotopy of the tubes.

## Main definitions

* `Links5.Cerf.squareBox u₀ δ`: the open box about the unit square at the depth `u₀`;
* `Links5.Cerf.toBox u₀ δ ζ`: the affine map of the unit cube to a part of this box.

## Main results

* `Links5.Cerf.exists_areIsotopicTubes_of_planar`.
-/

open Set Filter Function Metric Manifold HandleCalculus.Cerf
open RibbonGraphB RibbonGraphB.PlanarArc
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

/-- The open box of half the depth `δ` about the unit square at the depth `u₀`. -/
def squareBox (u₀ δ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Ioo (u₀ - δ) (u₀ + δ) ×ˢ Ioo (-δ) (1 + δ) ×ˢ Ioo (-δ) (1 + δ)

theorem isOpen_squareBox (u₀ δ : ℝ) : IsOpen (squareBox u₀ δ) :=
  isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

/-- The linear part of the affine map of the unit cube to a box. -/
def boxLin (δ ζ : ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  ((2 * δ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((1 + 2 * δ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((1 + 2 * ζ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

theorem boxLin_apply (δ ζ : ℝ) (q : ℝ × ℝ × ℝ) :
    boxLin δ ζ q = (2 * δ * q.1, (1 + 2 * δ) * q.2.1, (1 + 2 * ζ) * q.2.2) := rfl

theorem injective_boxLin {δ ζ : ℝ} (hδ : 0 < δ) (hζ : 0 < ζ) : Injective (boxLin δ ζ) := by
  intro q q' e
  simp only [boxLin_apply, Prod.mk.injEq] at e
  exact Prod.ext (mul_left_cancel₀ (by positivity) e.1)
    (Prod.ext (mul_left_cancel₀ (by positivity) e.2.1) (mul_left_cancel₀ (by positivity) e.2.2))

/-- The affine map of the unit cube to the part of a box between the heights `-ζ` and `1 + ζ`. -/
def toBox (u₀ δ ζ : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (u₀ - δ, -δ, -ζ) + boxLin δ ζ q

theorem toBox_mem {u₀ δ ζ : ℝ} (hδ : 0 < δ) (hζ : 0 < ζ) (hζδ : ζ < δ) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ openCube) :
    toBox u₀ δ ζ q ∈ squareBox u₀ δ ∧ (toBox u₀ δ ζ q).2.2 ∈ Ioo (-ζ) (1 + ζ) := by
  obtain ⟨⟨⟨a1, a2⟩, b1, b2⟩, c1, c2⟩ := hq
  have key : ∀ {r x : ℝ}, 0 < r → 0 < x → x < 1 → 0 < r * x ∧ r * x < r := fun hr h0 h1 =>
    ⟨mul_pos hr h0, mul_lt_of_lt_one_right hr h1⟩
  have hA := key (show 0 < 2 * δ by positivity) a1 a2
  have hB := key (show 0 < 1 + 2 * δ by positivity) b1 b2
  have hC := key (show 0 < 1 + 2 * ζ by positivity) c1 c2
  simp only [toBox, boxLin_apply, squareBox, mem_prod, mem_Ioo, Prod.fst_add, Prod.snd_add]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith [hA.1, hA.2, hB.1, hB.2, hC.1, hC.2]

section Family

variable {c f : ℝ → ℝ × ℝ × ℝ} {t₀ t₁ u₀ δ ζ : ℝ}

/-- An arc of a vertical plane of a box is the image of a planar arc of the cube in a good
parameter. -/
theorem exists_isPlanarArc_toBox (h01 : t₀ < t₁) (hδ : 0 < δ) (hζ : 0 < ζ)
    (hc : ∀ t ∈ Icc t₀ t₁, ∀ᶠ s in 𝓝 t, ContDiffAt ℝ ∞ c s ∧ (c s).1 = u₀)
    (hci : InjOn c (Icc t₀ t₁)) (hcd : ∀ t ∈ Icc t₀ t₁, deriv c t ≠ 0)
    (h0 : c t₀ = (u₀, 0, -ζ)) (h1 : c t₁ = (u₀, 0, 1 + ζ))
    (h0' : ∀ᶠ t in 𝓝 t₀, (c t).2.1 = 0) (h1' : ∀ᶠ t in 𝓝 t₁, (c t).2.1 = 0)
    (hm : ∀ t ∈ Ioo t₀ t₁, (c t).2 ∈ Ioo (-δ) (1 + δ) ×ˢ Ioo (-ζ) (1 + ζ)) :
    ∃ (ξ : ℝ → ℝ) (γ : ℝ → ℝ × ℝ × ℝ), TangleB.IsIncrDiffeo ξ ∧ ξ t₀ = 0 ∧ ξ t₁ = 1 ∧
      (∀ t ∈ Icc t₀ t₁, toBox u₀ δ ζ (γ (ξ t)) = c t) ∧
      ∀ᶠ d in 𝓝[>] (0 : ℝ), IsPlanarArc γ (1 / 2) (δ / (1 + 2 * δ)) (δ / (1 + 2 * δ)) d := by
  set y : ℝ := δ / (1 + 2 * δ)
  set p : ℝ → ℝ × ℝ := fun t => (((c t).2.1 + δ) / (1 + 2 * δ), ((c t).2.2 + ζ) / (1 + 2 * ζ))
  have hδ' : 0 < 1 + 2 * δ := by positivity
  have hζ' : 0 < 1 + 2 * ζ := by positivity
  have hpy : ∀ t, (c t).2.1 = 0 → (p t).1 = y := fun t ht => by simp [p, y, ht]
  have hpc : ∀ t ∈ Icc t₀ t₁, toBox u₀ δ ζ (1 / 2, p t) = c t := fun t ht => by
    simp only [toBox, boxLin_apply, p]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [Prod.fst_add, (hc t ht).self_of_nhds.2]
      ring
    · simp only [Prod.snd_add, Prod.fst_add]
      field_simp
      ring
    · simp only [Prod.snd_add]
      field_simp
      ring
  have hps : ∀ t ∈ Icc t₀ t₁, ∀ᶠ s in 𝓝 t, ContDiffAt ℝ ∞ p s := fun t ht =>
    (hc t ht).mono fun s hs => ((hs.1.snd.fst.add contDiffAt_const).div_const _).prodMk
      ((hs.1.snd.snd.add contDiffAt_const).div_const _)
  have hpd : ∀ t ∈ Icc t₀ t₁, deriv p t ≠ 0 := fun t ht e => by
    have hdc := ((hc t ht).self_of_nhds.1.differentiableAt (by simp)).hasDerivAt
    have h2 : HasDerivAt (fun t => (c t).1) (deriv c t).1 t := hdc.fst
    have h3 : HasDerivAt (fun t => (c t).2.1) (deriv c t).2.1 t := hdc.snd.fst
    have h4 : HasDerivAt (fun t => (c t).2.2) (deriv c t).2.2 t := hdc.snd.snd
    rw [(((h3.add_const δ).div_const (1 + 2 * δ)).prodMk
      ((h4.add_const ζ).div_const (1 + 2 * ζ))).deriv] at e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact hcd t ht (Prod.ext (h2.unique ((hasDerivAt_const t u₀).congr_of_eventuallyEq
      ((hc t ht).mono fun s hs => hs.2))) (Prod.ext
        ((div_eq_zero_iff.1 e1).resolve_right hδ'.ne')
        ((div_eq_zero_iff.1 e2).resolve_right hζ'.ne')))
  have hy : y ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, (div_lt_one hδ').2 (by linarith)⟩
  obtain ⟨ξ, γ, hξ, hξ0, hξ1, hγ, hγδ⟩ := exists_isPlanarArc h01 hps
    (fun t ht t' ht' e => hci ht ht' (by rw [← hpc t ht, ← hpc t' ht', e])) hpd (y₀ := y) (y₁ := y)
    (Prod.ext (hpy t₀ (by rw [h0])) (by simp [p, h0]))
    (Prod.ext (hpy t₁ (by rw [h1])) (by
      simp only [p, h1]
      field_simp
      ring)) (h0'.mono hpy) (h1'.mono hpy) hy hy fun t ht => by
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hm t ht
        exact ⟨⟨div_pos (by linarith) hδ', (div_lt_one hδ').2 (by linarith)⟩,
          div_pos (by linarith) hζ', (div_lt_one hζ').2 (by linarith)⟩
  exact ⟨ξ, γ, hξ, hξ0, hξ1, fun t ht => by rw [hγ t ht, hpc t ht], hγδ⟩

/-- **The moving framed arc that makes a planar arc straight.** -/
theorem exists_straight_family (h01 : t₀ < t₁) (hδ : 0 < δ) (hζ : 0 < ζ) (hζδ : ζ < δ)
    (hc : ∀ t ∈ Icc t₀ t₁, ∀ᶠ s in 𝓝 t, ContDiffAt ℝ ∞ c s ∧ (c s).1 = u₀)
    (hci : InjOn c (Icc t₀ t₁)) (hcd : ∀ t ∈ Icc t₀ t₁, deriv c t ≠ 0)
    (h0 : c t₀ = (u₀, 0, -ζ)) (h1 : c t₁ = (u₀, 0, 1 + ζ))
    (h0' : ∀ᶠ t in 𝓝 t₀, (c t).2.1 = 0) (h1' : ∀ᶠ t in 𝓝 t₁, (c t).2.1 = 0)
    (hm : ∀ t ∈ Ioo t₀ t₁, (c t).2 ∈ Ioo (-δ) (1 + δ) ×ˢ Ioo (-ζ) (1 + ζ))
    (hf : ContDiffOn ℝ ∞ f (Ioo t₀ t₁)) (hf1 : ∀ t ∈ Ioo t₀ t₁, 0 < (f t).1)
    {η : ℝ} (hη : 0 < η) :
    ∃ C G : ℝ → ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ (fun q : ℝ × ℝ => C q.1 q.2) ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => G q.1 q.2) (univ ×ˢ Ioo t₀ t₁) ∧
      (∀ v, ∀ t ∈ Ioo t₀ t₁, C v t ∈ squareBox u₀ δ ∧ (C v t).2.2 ∈ Ioo (-ζ) (1 + ζ)) ∧
      (∀ v, InjOn (C v) (Ioo t₀ t₁)) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo t₀ t₁, LinearIndependent ℝ ![deriv (C v) t, G v t]) ∧
      (∃ ε > 0, ∀ v, ∀ t ∈ Ioo t₀ t₁, t < t₀ + ε ∨ t₁ - ε < t → C v t = C 0 t ∧ G v t = G 0 t) ∧
      ∃ κ > (0 : ℝ), ∀ t ∈ Ioo t₀ t₁, C 0 t = c t ∧
        G 0 t ∈ segment ℝ (κ • ((1, 0, 0) : ℝ × ℝ × ℝ)) (f t) ∧
        (t₀ + η ≤ t → t ≤ t₁ - η → G 0 t = f t) ∧
        (∃ x ∈ Ioo (-ζ) (1 + ζ), C 1 t = (u₀, 0, x)) ∧ G 1 t = κ • ((1, 0, 0) : ℝ × ℝ × ℝ) := by
  obtain ⟨ξ, γ, hξ, hξ0, hξ1, hγ, hγδ⟩ :=
    exists_isPlanarArc_toBox h01 hδ hζ hc hci hcd h0 h1 h0' h1' hm
  set y : ℝ := δ / (1 + 2 * δ)
  have hξm := hξ.strictMono
  have hξI : ∀ t ∈ Ioo t₀ t₁, ξ t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨hξ0 ▸ hξm ht.1, hξ1 ▸ hξm ht.2⟩
  obtain ⟨d, hγd, hd0, hdη⟩ := (hγδ.and (Ioo_mem_nhdsGT (lt_min
    (show 0 < ξ (t₀ + η) from hξ0 ▸ hξm (by linarith))
    (show 0 < 1 - ξ (t₁ - η) from sub_pos.2 (hξ1 ▸ hξm (by linarith)))))).exists
  have hκ := kap_pos hγd
  set e : ℝ × ℝ × ℝ := boxLin δ ζ (kap (1 / 2), 0, 0)
  have he : e = (2 * δ * kap (1 / 2)) • ((1, 0, 0) : ℝ × ℝ × ℝ) := by simp [e, boxLin_apply]
  -- first the framing turns, then the arc becomes straight
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, w = fun v => 1 - Real.smoothTransition (2 * v - 1) := ⟨_, rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ → ℝ → ℝ, χ = fun v t =>
    (1 - Real.smoothTransition (2 * v)) * bump d (ξ t) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ → ℝ → ℝ × ℝ × ℝ, C = fun v t =>
    toBox u₀ δ ζ (famCurve γ (1 / 2) y y d (w v) (ξ t)) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ → ℝ × ℝ × ℝ, G = fun v t =>
    boxLin δ ζ (famFrame γ (1 / 2) y y d (w v) (ξ t)) + χ v t • (f t - e) := ⟨_, rfl⟩
  have hws : ContDiff ℝ ∞ fun q : ℝ × ℝ => (w q.1, ξ q.2) := by
    rw [hw]
    exact (contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_const.mul
      contDiff_fst).sub contDiff_const))).prodMk (hξ.contDiff.comp contDiff_snd)
  have hχs : ContDiff ℝ ∞ fun q : ℝ × ℝ => χ q.1 q.2 := by
    rw [hχ]
    exact (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_const.mul
      contDiff_fst))).mul ((contDiff_bump d).comp (hξ.contDiff.comp contDiff_snd))
  have hCs : ContDiff ℝ ∞ fun q : ℝ × ℝ => C q.1 q.2 := by
    have h1 := (contDiff_famCurve hγd).comp hws
    rw [hC]
    exact contDiff_const.add ((boxLin δ ζ).contDiff.comp h1)
  have hGs : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => G q.1 q.2) (univ ×ˢ Ioo t₀ t₁) := by
    have h1 := (contDiff_famFrame hγd).comp hws
    rw [hG]
    exact ((boxLin δ ζ).contDiff.comp h1).contDiffOn.add
      (hχs.contDiffOn.smul ((hf.comp contDiffOn_snd fun q hq => hq.2).sub contDiffOn_const))
  have hw0 : ∀ v ≤ 1 / 2, w v = 1 := fun v hv => by
    simp only [hw]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  have hC0 : ∀ v ≤ 1 / 2, ∀ t ∈ Ioo t₀ t₁, C v t = c t := fun v hv t ht => by
    simp only [hC, hw0 v hv]
    rw [famCurve_one hγd (by linarith [(hξI t ht).1]) (by linarith [(hξI t ht).2]),
      hγ t (Ioo_subset_Icc_self ht)]
  have hG0 : ∀ v ≤ 1 / 2, ∀ t, G v t = e + χ v t • (f t - e) := fun v hv t => by
    simp only [hG, hw0 v hv]
    rw [famFrame_one]
  have hG1 : ∀ v, 1 / 2 ≤ v → ∀ t, G v t = boxLin δ ζ (famFrame γ (1 / 2) y y d (w v) (ξ t)) :=
    fun v hv t => by
      simp only [hG, hχ]
      rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self, zero_mul, zero_smul,
        add_zero]
  have hχI : ∀ v t, χ v t ∈ Icc (0 : ℝ) 1 := fun v t => by
    have h1 := Real.smoothTransition.nonneg (2 * v)
    have h2 := Real.smoothTransition.le_one (2 * v)
    simp only [hχ]
    exact ⟨mul_nonneg (sub_nonneg.2 h2) (bump_nonneg _ _),
      mul_le_one₀ (by linarith) (bump_nonneg _ _) (bump_le_one _ _)⟩
  refine ⟨C, G, hCs, hGs, fun v t ht => ?_, fun v t ht t' ht' h => ?_, fun v hv t ht => ?_, ?_,
    2 * δ * kap (1 / 2), by positivity, fun t ht => ?_⟩
  · rw [hC]
    exact toBox_mem hδ hζ hζδ (famCurve_mem_openCube hγd _ (hξI t ht))
  · rw [hC] at h
    exact hξm.injective (famCurve_injective hγd (w v) (Ioo_subset_Icc_self (hξI t ht))
      (Ioo_subset_Icc_self (hξI t' ht')) (injective_boxLin hδ hζ (add_left_cancel h)))
  · rw [LinearIndependent.pair_iff]
    intro a b hab
    rcases le_total v (1 / 2) with h | h
    · have ht' := hc t (Ioo_subset_Icc_self ht)
      have h2 : HasDerivAt (fun t => (c t).1) (deriv c t).1 t :=
        (ht'.self_of_nhds.1.differentiableAt (by simp)).hasDerivAt.fst
      have h3 : (deriv c t).1 = 0 := h2.unique
        ((hasDerivAt_const t u₀).congr_of_eventuallyEq (ht'.mono fun s hs => hs.2))
      rw [(show C v =ᶠ[𝓝 t] c by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hC0 v h s hs).deriv_eq, hG0 v h,
        he] at hab
      have h4 : b * ((1 - χ v t) * (2 * δ * kap (1 / 2)) + χ v t * (f t).1) = 0 := by
        have := congrArg Prod.fst hab
        simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, h3, smul_eq_mul, mul_one,
          Prod.fst_zero] at this
        linear_combination this
      have h5 : 0 < (1 - χ v t) * (2 * δ * kap (1 / 2)) + χ v t * (f t).1 :=
        convex_Ioi (0 : ℝ) (show 0 < 2 * δ * kap (1 / 2) by positivity) (hf1 t ht)
          (sub_nonneg.2 (hχI v t).2) (hχI v t).1 (by ring)
      obtain rfl := (mul_eq_zero.1 h4).resolve_right h5.ne'
      rw [zero_smul, add_zero] at hab
      exact ⟨(smul_eq_zero.1 hab).resolve_right (hcd t (Ioo_subset_Icc_self ht)), rfl⟩
    · have h2 := (contDiff_famCurve hγd).comp (contDiff_const (c := w v) |>.prodMk contDiff_id)
      have h3 : HasDerivAt (famCurve γ (1 / 2) y y d (w v))
          (deriv (famCurve γ (1 / 2) y y d (w v)) (ξ t)) (ξ t) :=
        (h2.differentiable (by simp) (ξ t)).hasDerivAt
      have h4 := ((boxLin δ ζ).hasFDerivAt.comp_hasDerivAt t
        (h3.scomp t (hξ.hasDerivAt t))).const_add (u₀ - δ, -δ, -ζ)
      rw [hG1 v h, show C v = fun t => (u₀ - δ, -δ, -ζ) + (boxLin δ ζ ∘
        famCurve γ (1 / 2) y y d (w v) ∘ ξ) t by rw [hC]; rfl, h4.deriv, ← map_smul, ← map_smul,
        ← map_add, ← map_zero (boxLin δ ζ)] at hab
      have h5 := LinearIndependent.pair_iff.1 (linearIndependent_fam hγd (w v)
        (Ioo_subset_Icc_self (hξI t ht))) (a * deriv ξ t) b (by
          rw [mul_smul]
          exact injective_boxLin hδ hζ hab)
      exact ⟨(mul_eq_zero.1 h5.1).resolve_right (hξ.deriv_pos t).ne', h5.2⟩
  · obtain ⟨s₀, hs₀⟩ := hξ.surjective (d / 4)
    obtain ⟨s₁, hs₁⟩ := hξ.surjective (1 - d / 4)
    have hs₀' : t₀ < s₀ := hξm.lt_iff_lt.1 (by rw [hξ0, hs₀]; positivity)
    have hs₁' : s₁ < t₁ := hξm.lt_iff_lt.1 (by rw [hξ1, hs₁]; linarith)
    refine ⟨min (s₀ - t₀) (t₁ - s₁), lt_min (by linarith) (by linarith), fun v t ht h => ?_⟩
    have h2 : ξ t ≤ d / 4 ∨ 1 - d / 4 ≤ ξ t := by
      rw [← hs₁, ← hs₀, hξm.le_iff_le, hξm.le_iff_le]
      exact h.imp (fun h => by linarith [min_le_left (s₀ - t₀) (t₁ - s₁)])
        fun h => by linarith [min_le_right (s₀ - t₀) (t₁ - s₁)]
    have h3 := fam_of_le_or_ge hγd (w v) h2
    have h4 := fam_of_le_or_ge hγd (w 0) h2
    simp only [hC, hG, hχ, h3, h4, bump_eq_zero hd0 h2, mul_zero, and_self]
  · have h2 : χ 0 t = bump d (ξ t) := by
      simp only [hχ]
      rw [mul_zero, Real.smoothTransition.zero, sub_zero, one_mul]
    have h3 : w 1 = 0 := by
      simp only [hw]
      rw [Real.smoothTransition.one_of_one_le (by norm_num), sub_self]
    refine ⟨hC0 0 (by norm_num) t ht, ?_, fun h4 h5 => ?_, ?_, ?_⟩
    · rw [hG0 0 (by norm_num), ← he]
      exact ⟨1 - χ 0 t, χ 0 t, sub_nonneg.2 (hχI 0 t).2, (hχI 0 t).1, by ring, by module⟩
    · have h6 := hdη.trans_le (min_le_left _ _)
      have h7 := hdη.trans_le (min_le_right _ _)
      rw [hG0 0 (by norm_num), h2, bump_eq_one hd0 (by linarith [hξm.monotone h4])
        (by linarith [hξm.monotone h5]), one_smul, add_sub_cancel]
    · have h4 := (toBox_mem hδ hζ hζδ (famCurve_mem_openCube hγd 0 (hξI t ht)) (u₀ := u₀)).2
      refine ⟨_, h4, ?_⟩
      simp only [hC, h3, famCurve_zero, line, slideY, sub_self, mul_zero, add_zero, toBox,
        boxLin_apply, y]
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · simp only [Prod.fst_add]
        ring
      · simp only [Prod.fst_add, Prod.snd_add]
        field_simp
        ring
    · rw [hG1 1 (by norm_num), h3, famFrame_zero, ← he]

end Family

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {h : M → ℝ} {m : ℕ}

/-- **A planar arc of the core of a tube is made straight.** -/
theorem exists_areIsotopicTubes_of_planar (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) {T : Fin m → ℝ × ℂ → M}
    (hT : IsTubeSystem {x | h x = 0} T) (i : Fin m)
    -- the chart
    {β : ℝ × ℝ × ℝ → M} {u₀ δ : ℝ} (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) ∞ β (squareBox u₀ δ))
    (hβi : InjOn β (squareBox u₀ δ))
    (hβd : ∀ q ∈ squareBox u₀ δ, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β q))
    (hβl : ∀ q ∈ squareBox u₀ δ, h (β q) = 0)
    -- the core runs from the height `-ζ` to `1 + ζ`, near the ends on the line `s = 0`
    {t₀ t₁ ζ : ℝ} (h01 : t₀ < t₁) (h10 : t₁ < t₀ + 2 * π) (hζ : 0 < ζ) (hζδ : ζ < δ)
    (h0 : T i (t₀, 0) = β (u₀, 0, -ζ)) (h1 : T i (t₁, 0) = β (u₀, 0, 1 + ζ))
    (hend : ∀ᶠ t in 𝓝 t₀, ∃ x ∈ Ioo (-δ) (1 + δ), T i (t, 0) = β (u₀, 0, x) ∧
      IsFramed (T i) t (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β (u₀, 0, x) (1, 0, 0)))
    (hend' : ∀ᶠ t in 𝓝 t₁, ∃ x ∈ Ioo (-δ) (1 + δ), T i (t, 0) = β (u₀, 0, x) ∧
      IsFramed (T i) t (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β (u₀, 0, x) (1, 0, 0)))
    -- it stays in the plane, framed to the side of growing depth
    (hi : ∀ t ∈ Ioo t₀ t₁, ∃ x ∈ Ioo (-δ) (1 + δ) ×ˢ Ioo (-ζ) (1 + ζ), T i (t, 0) = β (u₀, x) ∧
      ∃ v : ℝ × ℝ × ℝ, 0 < v.1 ∧ IsFramed (T i) t (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β (u₀, x) v))
    -- nothing else is in the box
    (hrest : ∀ q ∈ squareBox u₀ δ, q.2.2 ∈ Ioo (-ζ) (1 + ζ) → ∀ t ∈ Icc t₁ (t₀ + 2 * π),
      β q ≠ T i (t, 0))
    (hoff : ∀ q ∈ squareBox u₀ δ, ∀ k, k ≠ i → ∀ t, β q ≠ T k (t, 0)) :
    ∃ T' : Fin m → ℝ × ℂ → M, AreIsotopicTubes {x | h x = 0} T T' ∧
      (∀ k, k ≠ i → ∀ t, T' k (t, 0) = T k (t, 0) ∧ IsFramed (T' k) t (frameVec (T k) t)) ∧
      (∀ t ∈ Icc t₁ (t₀ + 2 * π), T' i (t, 0) = T i (t, 0) ∧
        IsFramed (T' i) t (frameVec (T i) t)) ∧
      ∀ t ∈ Icc t₀ t₁, ∃ x ∈ Icc (-ζ) (1 + ζ), T' i (t, 0) = β (u₀, 0, x) ∧
        IsFramed (T' i) t (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β (u₀, 0, x) (1, 0, 0)) := by
  have hδ : 0 < δ := hζ.trans hζδ
  have hO := isOpen_squareBox u₀ δ
  have hu₀ : u₀ ∈ Ioo (u₀ - δ) (u₀ + δ) := ⟨by linarith, by linarith⟩
  -- the coordinates of the core and of its framing
  obtain ⟨c, f, hcf⟩ := exists_core_coordinates hh hreg (by simp) hO hβ hβi hβd hβl
    (hT.contMDiff i) (hT.mem i) (J := {t | T i (t, 0) ∈ β '' squareBox u₀ δ}) fun t ht => ht
  set J : Set ℝ := {t | T i (t, 0) ∈ β '' squareBox u₀ δ}
  have hceq : ∀ t, ∀ q ∈ squareBox u₀ δ, T i (t, 0) = β q → t ∈ J ∧ c t = q := fun t q hq e =>
    have hJ : t ∈ J := ⟨q, hq, e.symm⟩
    ⟨hJ, hβi (hcf t hJ).2.2.1 hq ((hcf t hJ).2.2.2.1.symm.trans e)⟩
  have hnear : ∀ t, (∀ᶠ t in 𝓝 t, ∃ x ∈ Ioo (-δ) (1 + δ), T i (t, 0) = β (u₀, 0, x) ∧
      IsFramed (T i) t (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β (u₀, 0, x) (1, 0, 0))) →
      ∀ᶠ t in 𝓝 t, t ∈ J ∧ (c t).1 = u₀ ∧ (c t).2.1 = 0 ∧
        IsFramed (T i) t (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β (c t) (1, 0, 0)) := fun t h => by
    filter_upwards [h] with t ⟨x, hx, e, hf⟩
    obtain ⟨hJ, e'⟩ := hceq t (u₀, 0, x) ⟨hu₀, ⟨by linarith, by linarith⟩, hx⟩ e
    rw [e']
    exact ⟨hJ, rfl, rfl, hf⟩
  have hmid : ∀ t ∈ Ioo t₀ t₁, t ∈ J ∧ (c t).1 = u₀ ∧
      (c t).2 ∈ Ioo (-δ) (1 + δ) ×ˢ Ioo (-ζ) (1 + ζ) ∧ ∃ v : ℝ × ℝ × ℝ, 0 < v.1 ∧
        IsFramed (T i) t (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β (c t) v) := fun t ht => by
    obtain ⟨x, hx, e, hv⟩ := hi t ht
    obtain ⟨hJ, e'⟩ := hceq t (u₀, x) ⟨hu₀, hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩ e
    rw [e']
    exact ⟨hJ, rfl, hx, hv⟩
  have hJ : ∀ t ∈ Icc t₀ t₁, (∀ᶠ s in 𝓝 t, s ∈ J ∧ (c s).1 = u₀) ∧ ∃ v : ℝ × ℝ × ℝ, 0 < v.1 ∧
      IsFramed (T i) t (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β (c t) v) := fun t ht => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    · exact ⟨(hnear t hend).mono fun s hs => ⟨hs.1, hs.2.1⟩, _, one_pos,
        (hnear t hend).self_of_nhds.2.2.2⟩
    · exact ⟨(hnear t hend').mono fun s hs => ⟨hs.1, hs.2.1⟩, _, one_pos,
        (hnear t hend').self_of_nhds.2.2.2⟩
    · exact ⟨(isOpen_Ioo.eventually_mem h).mono fun s hs => ⟨(hmid s hs).1, (hmid s hs).2.1⟩,
        (hmid t h).2.2.2⟩
  have hd : ∀ t ∈ Icc t₀ t₁, deriv c t ≠ 0 ∧ 0 < (f t).1 := by
    intro t ht
    obtain ⟨hev, v, hv, a, b, ha, e⟩ := hJ t ht
    obtain ⟨hc, -, hcO, -, hcv, hfv⟩ := hcf t hev.self_of_nhds.1
    have hc1 : HasDerivAt (fun t => (c t).1) (deriv c t).1 t :=
      (hc.differentiableAt (by simp)).hasDerivAt.fst
    have h2 : (deriv c t).1 = 0 := hc1.unique
      ((hasDerivAt_const t u₀).congr_of_eventuallyEq (hev.mono fun s hs => hs.2))
    let D : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β (c t)
    refine ⟨fun h3 => ?_, ?_⟩
    · have h4 : coreVec (T i) t = D 0 := hcv.trans (congrArg D h3)
      rw [map_zero] at h4
      exact one_ne_zero (congrArg Prod.fst (hT.mfderiv_injective i (t, 0) (a₁ := ((1 : ℝ), (0 : ℂ)))
        (a₂ := 0) (h4.trans (map_zero _).symm)))
    · have h4 : D v = D (a • f t + b • deriv c t) := by
        rw [map_add, map_smul, map_smul]
        exact e.trans (congrArg₂ (fun x y => a • x + b • y) hfv hcv)
      have h5 := congrArg Prod.fst (hβd _ hcO h4)
      simp only [Prod.fst_add, Prod.smul_fst, h2, smul_eq_mul, mul_zero, add_zero] at h5
      exact (mul_pos_iff_of_pos_left ha).1 (h5 ▸ hv)
  have hci : InjOn c (Icc t₀ t₁) := fun t ht t' ht' e => by
    obtain ⟨-, -, k, hk⟩ := hT.injective i i t t' 0 0 (by
      rw [(hcf t (hJ t ht).1.self_of_nhds.1).2.2.2.1, (hcf t' (hJ t' ht').1.self_of_nhds.1).2.2.2.1,
        e])
    have hk0 : |(k : ℝ)| * (2 * π) < 1 * (2 * π) := by
      rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos, ← hk, abs_lt]
      constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
    have hk1 : |k| < 1 := by exact_mod_cast lt_of_mul_lt_mul_right hk0 Real.two_pi_pos.le
    rw [Int.abs_lt_one_iff.1 hk1, Int.cast_zero, zero_mul] at hk
    exact sub_eq_zero.1 hk
  -- the moving arc
  obtain ⟨η₀, hη₀, hn₀⟩ := Metric.eventually_nhds_iff.1 (hnear t₀ hend)
  obtain ⟨η₁, hη₁, hn₁⟩ := Metric.eventually_nhds_iff.1 (hnear t₁ hend')
  have hc0 := (hceq t₀ _ ⟨hu₀, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩ h0).2
  have hc1 := (hceq t₁ _ ⟨hu₀, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩ h1).2
  obtain ⟨C, G, hC, hG, hCm, hCi, hli, ⟨ε, hε, hst⟩, κ, hκ, hCG⟩ := exists_straight_family h01 hδ hζ
    hζδ (fun t ht => (hJ t ht).1.mono fun s hs => ⟨(hcf s hs.1).1, hs.2⟩) hci
    (fun t ht => (hd t ht).1) hc0 hc1
    ((hnear t₀ hend).mono fun s hs => hs.2.2.1) ((hnear t₁ hend').mono fun s hs => hs.2.2.1)
    (fun t ht => (hmid t ht).2.2.1) (fun t ht => (hcf t (hmid t ht).1).2.1.contDiffWithinAt)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).2) (lt_min hη₀ hη₁)
  obtain ⟨T', hT', hoff', hstay, harc⟩ := exists_areIsotopicTubes_of_arc hh hreg hT i hO hβ hβi hβd
    hβl h01 h10.le hC.contDiffOn hG (fun v _ t ht => (hCm v t ht).1) (fun v _ => hCi v) hli hε
    (fun v _ => hst v) (fun t ht => by
      obtain ⟨e, hseg, hG0, -⟩ := hCG t ht
      obtain ⟨-, -, -, hTc, -, hfv⟩ := hcf t (hmid t ht).1
      rw [e]
      refine ⟨hTc, ?_⟩
      let D : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β (c t)
      have hf : IsFramed (T i) t (D (f t)) := hfv ▸ isFramed_frameVec (T i) t
      have hseg' : IsFramed (T i) t (D (1, 0, 0)) → IsFramed (T i) t (D (G 0 t)) := fun h =>
        ((convex_isFramed (T i) t).linear_preimage D.toLinearMap).segment_subset
          (show IsFramed (T i) t (D (κ • (1, 0, 0))) by
            rw [map_smul]
            exact h.smul hκ) hf hseg
      rcases lt_or_ge t (t₀ + min η₀ η₁) with h2 | h2
      · exact hseg' (hn₀ (by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [ht.1, min_le_left η₀ η₁])).2.2.2
      · rcases lt_or_ge (t₁ - min η₀ η₁) t with h3 | h3
        · exact hseg' (hn₁ (by
            rw [Real.dist_eq, abs_lt]
            constructor <;> linarith [ht.2, min_le_right η₀ η₁])).2.2.2
        · rw [hG0 h2 h3]
          exact hf)
    (fun v _ t ht => hrest _ (hCm v t ht).1 (hCm v t ht).2) fun v _ t ht => hoff _ (hCm v t ht).1
  refine ⟨T', hT', fun k hk t => isFramed_frameVec_of_eventuallyEq (hoff' k hk t),
    fun t ht => isFramed_frameVec_of_eventuallyEq (hstay t ht), fun t ht => ?_⟩
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht
  · have h2 : Tendsto (fun p : ℝ × ℂ => (p.1 + 2 * π, p.2)) (𝓝 (t, 0)) (𝓝 (t + 2 * π, 0)) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    have h3 : T' i =ᶠ[𝓝 (t, 0)] T i := by
      filter_upwards [h2.eventually (hstay (t + 2 * π) ⟨h10.le, le_rfl⟩)] with p hp
      rwa [hT'.right.periodic, hT.periodic] at hp
    have h4 := (hnear t hend).self_of_nhds.2.2.2
    rw [hc0] at h4
    exact ⟨-ζ, ⟨le_rfl, by linarith⟩, h3.self_of_nhds.trans h0, (isFramed_congr h3).2 h4⟩
  · have h3 := hstay t ⟨le_rfl, h10.le⟩
    have h4 := (hnear t hend').self_of_nhds.2.2.2
    rw [hc1] at h4
    exact ⟨1 + ζ, ⟨by linarith, le_rfl⟩, h3.self_of_nhds.trans h1, (isFramed_congr h3).2 h4⟩
  · obtain ⟨-, -, -, ⟨x, hx, e⟩, hG1⟩ := hCG t ht
    have h2 := harc t ht
    rw [e, hG1] at h2
    let D : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) β (u₀, 0, x)
    have h3 : D (1, 0, 0) = κ⁻¹ • D (κ • (1, 0, 0)) := by rw [map_smul, inv_smul_smul₀ hκ.ne']
    refine ⟨x, Ioo_subset_Icc_self hx, h2.1, ?_⟩
    show IsFramed (T' i) t (D (1, 0, 0))
    rw [h3]
    exact h2.2.smul (inv_pos.2 hκ)

end Links5.Cerf
