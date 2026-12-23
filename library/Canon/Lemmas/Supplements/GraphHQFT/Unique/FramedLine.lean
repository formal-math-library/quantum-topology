/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.GraphHQFT.Unique.GermFamily
import Canon.Lemmas.Manifold.SupportedFamilyFibre
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.TileIsotopy
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Isotopies of space that keep a framed line

The middle line of a box of coordinates `(s, t, z)` is framed by the direction of `z`.  Two kinds of
isotopies with small support keep this line and its framing: those that shrink the unit square
`z = 0` towards its middle, and those with the germ of a given map at a point of the line.

## Main definitions

* `Supplements.GraphHQFT.axis`: the middle line.
* `Supplements.GraphHQFT.KeepsAxis`: isotopies that keep it with its framing.

## Main results

* `Supplements.GraphHQFT.exists_shrink`: shrinking the square.
* `Supplements.GraphHQFT.exists_germ`: isotopies with a given germ.
-/

open Set Function Filter Topology Clasper Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheorems.GraphHQFT.Thickening (exists_isotopy_of_family)

/-- The middle line `s = 1 / 2`, `z = 0`. -/
def axis : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 = 1 / 2 ∧ p.2.2 = 0}

/-- The isotopy keeps the middle line and the direction of the framing there. -/
def KeepsAxis (ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) : Prop :=
  ∀ t, ∀ p ∈ axis, ψ.toFun t p ∈ axis ∧
    ∃ l > (0 : ℝ), fderiv ℝ (ψ.toFun t) p (0, 0, 1) = (0, 0, l)

variable {ψ φ : SupportedIsotopy 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)}

theorem differentiable_toFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : SupportedIsotopy 𝓘(ℝ, E) E) (t : ℝ) : Differentiable ℝ (ψ.toFun t) :=
  (ψ.contMDiff t).contDiff.differentiable (by simp)

theorem hasDerivAt_framing (s t z : ℝ) :
    HasDerivAt (fun z : ℝ => ((s, t, z) : ℝ × ℝ × ℝ)) (0, 0, 1) z :=
  HasDerivAt.prodMk (hasDerivAt_const z s) (HasDerivAt.prodMk (hasDerivAt_const z t)
    (hasDerivAt_id z))

/-- The derivative in the direction of the framing. -/
theorem fderiv_framing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℝ × ℝ → E}
    {p : ℝ × ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ f p (0, 0, 1) = deriv (fun z => f (p.1, p.2.1, z)) p.2.2 :=
  (hf.hasFDerivAt.comp_hasDerivAt p.2.2 (hasDerivAt_framing _ _ _)).deriv.symm

theorem KeepsAxis.trans (hψ : KeepsAxis ψ) (hφ : KeepsAxis φ) : KeepsAxis (ψ.trans φ) := by
  intro t p hp
  obtain ⟨hp', l, hl, h⟩ := hψ t p hp
  obtain ⟨hp'', l', hl', h'⟩ := hφ t _ hp'
  refine ⟨hp'', l * l', mul_pos hl hl', ?_⟩
  have e : ((0, 0, l) : ℝ × ℝ × ℝ) = l • (0, 0, 1) := by simp
  rw [show (ψ.trans φ).toFun t = φ.toFun t ∘ ψ.toFun t from rfl,
    fderiv_comp p (differentiable_toFun φ t _) (differentiable_toFun ψ t p),
    ContinuousLinearMap.comp_apply, h, e, map_smul, h']
  simp

/-- Only points of the middle line are moved to the middle line. -/
theorem KeepsAxis.mem_iff (hψ : KeepsAxis ψ) (t : ℝ) (p : ℝ × ℝ × ℝ) :
    ψ.toFun t p ∈ axis ↔ p ∈ axis := by
  refine ⟨fun hp => ?_, fun hp => (hψ t p hp).1⟩
  have hc : Continuous fun x : ℝ => (ψ.toFun t (1 / 2, x, 0)).2.1 :=
    ((differentiable_toFun ψ t).continuous.comp (by fun_prop : Continuous fun x : ℝ =>
      ((1 / 2, x, 0) : ℝ × ℝ × ℝ))).snd.fst
  obtain ⟨R, hR⟩ := ψ.isCompact_support.isBounded.exists_norm_le
  have hfix : ∀ x : ℝ, R < |x| → (ψ.toFun t (1 / 2, x, 0)).2.1 = x := fun x hx => by
    rw [ψ.fixed t _ fun h => hx.not_ge ?_]
    exact ((norm_fst_le _).trans (norm_snd_le _)).trans (hR _ h)
  obtain ⟨x, hx⟩ := hc.surjective
    (tendsto_id.congr' ((eventually_gt_atTop R).mono fun x hx =>
      (hfix x (hx.trans_le (le_abs_self x))).symm))
    (tendsto_id.congr' ((eventually_lt_atBot (-R)).mono fun x hx =>
      (hfix x ((lt_neg.1 hx).trans_le (neg_le_abs x))).symm)) (ψ.toFun t p).2.1
  have hx' : ((1 / 2, x, 0) : ℝ × ℝ × ℝ) ∈ axis := ⟨rfl, rfl⟩
  have h := (hψ t _ hx').1
  have e : ψ.toFun t (1 / 2, x, 0) = ψ.toFun t p :=
    Prod.ext (h.1.trans hp.1.symm) (Prod.ext hx (h.2.trans hp.2.symm))
  rwa [← ψ.left_inv t p, ← e, ψ.left_inv]

/-- A supported family in linear coordinates. -/
theorem isSupportedFamily_conj {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (e : E ≃L[ℝ] E') {O : Set E} {Θ : ℝ → E → E}
    (h : IsSupportedFamily O Θ) : IsSupportedFamily (e '' O) fun t x => e (Θ t (e.symm x)) := by
  obtain ⟨h₁, h₂, ⟨Θ', h₃, h₄⟩, C, hC, hCO, h₅⟩ := h
  have hs : ContDiff ℝ ∞ fun p : ℝ × E' => (p.1, e.symm p.2) :=
    contDiff_fst.prodMk (e.symm.contDiff.comp contDiff_snd)
  refine ⟨e.contDiff.comp (h₁.comp hs), fun x => by simp [h₂], ⟨fun t x => e (Θ' t (e.symm x)),
    e.contDiff.comp (h₃.comp hs), fun t x => by simp [h₄]⟩, e '' C, hC.image e.continuous,
    image_mono hCO, fun t x hx => ?_⟩
  simp only
  rw [h₅ t _ fun h => hx ⟨_, h, e.apply_symm_apply x⟩, e.apply_symm_apply]

/-- **Shrinking the unit square** towards its middle, near the square. -/
theorem exists_shrink {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hSU : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)} ⊆ U) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ), ψ.support ⊆ U ∧ KeepsAxis ψ ∧
      ∀ᶠ p in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}),
        ψ.toFun 1 p = (1 / 2 + r * (p.1 - 1 / 2), 1 / 2 + r * (p.2.1 - 1 / 2), p.2.2) := by
  let e : ((ℝ × ℝ) × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ := ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ
  obtain ⟨u, v, hu, hv, hKu, hv₀, huv⟩ := generalized_tube_lemma
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
    (isCompact_singleton (x := (0 : ℝ))) (hU.preimage e.continuous)
    fun p hp => hSU ⟨hp.1.1, hp.1.2, hp.2⟩
  -- the isotopy of the plane
  let g : ℝ → ℝ := fun s => 1 - s * (1 - r)
  have hg : ∀ s ∈ Icc (0 : ℝ) 1, g s ∈ Ioc (0 : ℝ) 1 := fun s hs => by
    obtain ⟨h₁, h₂⟩ := hr
    constructor <;> simp only [g] <;> nlinarith [hs.1, hs.2]
  let f : ℝ → ℝ × ℝ → ℝ × ℝ := fun s y => (1 / 2, 1 / 2) + g s • (y - (1 / 2, 1 / 2))
  have hD : ∀ s y, HasFDerivAt (f s) (g s • ContinuousLinearMap.id ℝ (ℝ × ℝ)) y := fun s y =>
    (((hasFDerivAt_id y).sub_const _).const_smul (g s)).const_add _
  have hfs : ∀ s y, f s y = (1 / 2 + g s * (y.1 - 1 / 2), 1 / 2 + g s * (y.2 - 1 / 2)) :=
    fun s y => rfl
  obtain ⟨Φ, τ, hΦ, hΦs, -, -, hτ₁, hτ, hΦf⟩ := exists_supportedFamily_extending
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
    isOpen_univ (subset_univ _) (f := f) (O := u) (V := ∅) (by simp only [f, g]; fun_prop)
    (fun y _ => by simp [f, g]) hu isOpen_empty (by simp)
    (fun s hs y _ z _ h => by simpa [f, (hg s hs).1.ne'] using h) (fun s hs y _ => by
      rw [(hD s y).fderiv]
      have hs := (hg s hs).1.ne'
      exact ⟨fun v w h => smul_right_injective _ hs h, fun v => ⟨(g s)⁻¹ • v, by simp [hs]⟩⟩)
    fun s hs y hy => Or.inl (hKu (by
      obtain ⟨h₁, h₂⟩ := hg s hs
      have key : ∀ a ∈ Icc (0 : ℝ) 1, 1 / 2 + g s * (a - 1 / 2) ∈ Icc (0 : ℝ) 1 := fun a ha => by
        constructor <;> nlinarith [ha.1, ha.2]
      exact ⟨key _ hy.1, key _ hy.2⟩))
  have hΦa : ∀ t y, y.1 = 1 / 2 → (Φ t y).1 = 1 / 2 := fun t y hy => by
    have h := hΦs (ContinuousLinearMap.fst ℝ ℝ ℝ) (1 / 2) (1, 0) rfl
      (mul_le_one₀ (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) (norm_nonneg _) (by simp))
      (fun s hs y _ => by simp [hfs, (hg s hs).1.ne', sub_eq_zero]) t y
    simpa [hy, sub_eq_zero] using h
  -- its time depends on the third coordinate
  obtain ⟨β, hβ, -, hβ₁, C, hC, hCv, hβ₀⟩ :=
    exists_contDiff_eq_one_near (isCompact_singleton (x := (0 : ℝ))) hv hv₀
  rw [nhdsSet_singleton] at hβ₁
  obtain ⟨ψ, hψ, hψΦ⟩ := exists_isotopy_of_family
    (isSupportedFamily_conj e (hΦ.fibre_fst hβ hC hCv hβ₀))
  have hψΦ' : ∀ t p, ψ.toFun t p = ((Φ (t * β p.2.2) (p.1, p.2.1)).1,
      (Φ (t * β p.2.2) (p.1, p.2.1)).2, p.2.2) := fun t p => by
    rw [hψΦ]
    rfl
  refine ⟨ψ, hψ.trans (image_subset_iff.2 huv), fun t p hp => ⟨?_, 1, one_pos, ?_⟩, ?_⟩
  · rw [hψΦ']
    exact ⟨hΦa _ _ hp.1, hp.2⟩
  · have h : (fun z => ψ.toFun t (p.1, p.2.1, z)) =ᶠ[𝓝 p.2.2] fun z =>
        ((Φ t (p.1, p.2.1)).1, (Φ t (p.1, p.2.1)).2, z) := by
      rw [hp.2]
      filter_upwards [hβ₁] with z hz
      rw [hψΦ', hz, mul_one]
    rw [fderiv_framing (differentiable_toFun ψ t p), h.deriv_eq]
    exact (hasDerivAt_framing _ _ _).deriv
  · rw [eventually_nhdsSet_iff_forall] at hΦf ⊢
    intro p hp
    have h₁ : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.1) := by fun_prop
    have h₂ : Continuous fun p : ℝ × ℝ × ℝ => p.2.2 := by fun_prop
    filter_upwards [h₁.continuousAt.eventually (hΦf (p.1, p.2.1) ⟨hp.1, hp.2.1⟩),
      (h₂.tendsto' p 0 hp.2.2).eventually hβ₁] with q hq hq'
    rw [hψΦ', hq', hq, mul_one, hτ₁, hfs]
    simp [g]

theorem sum_sq_pos {a b c x y z : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : x = 0 → y = 0 → z ≠ 0) : 0 < a * x ^ 2 + b * y ^ 2 + c * z ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · rcases eq_or_ne y 0 with rfl | hy
    · have := h rfl rfl
      positivity
    · positivity
  · positivity

/-- A linear map that scales the directions of the middle line and of its framing and moves the
first vector to the right turns no vector by a right angle, for a suitable form. -/
theorem exists_form {L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ} {a l : ℝ} (ha : 0 < a) (hl : 0 < l)
    (ht : L (0, 1, 0) = (0, a, 0)) (hz : L (0, 0, 1) = (0, 0, l)) (hs : 0 < (L (1, 0, 0)).1) :
    ∃ (w : ℝ) (B : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ →L[ℝ] ℝ),
      (∀ u v, B u v = w * (u.1 * v.1) + u.2.1 * v.2.1 + u.2.2 * v.2.2) ∧
        ∀ v, v ≠ 0 → 0 < B v v ∧ 0 < B (L v) v := by
  obtain ⟨⟨α, β, γ⟩, hL⟩ : ∃ x, L (1, 0, 0) = x := ⟨_, rfl⟩
  rw [hL] at hs
  change 0 < α at hs
  let w : ℝ := (β ^ 2 / (4 * a) + γ ^ 2 / (4 * l) + 1) / α
  have hw : 0 < w := by positivity
  let ℓ₁ : ℝ × ℝ × ℝ →L[ℝ] ℝ := .fst ℝ ℝ (ℝ × ℝ)
  let ℓ₂ : ℝ × ℝ × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))
  let ℓ₃ : ℝ × ℝ × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))
  have hB : ∀ u v, (w • ℓ₁.smulRight ℓ₁ + ℓ₂.smulRight ℓ₂ + ℓ₃.smulRight ℓ₃) u v =
      w * (u.1 * v.1) + u.2.1 * v.2.1 + u.2.2 * v.2.2 := fun u v => by simp [ℓ₁, ℓ₂, ℓ₃]
  refine ⟨w, _, hB, fun ⟨s, t, z⟩ hv => ⟨?_, ?_⟩⟩
  · rw [hB]
    have h := sum_sq_pos (x := s) (y := t) (z := z) hw one_pos one_pos fun hs ht hz =>
      hv (by rw [hs, ht, hz]; rfl)
    simp only
    linarith
  · have e : L (s, t, z) = (α * s, β * s + a * t, γ * s + l * z) := by
      have h : ((s, t, z) : ℝ × ℝ × ℝ) = s • (1, 0, 0) + t • (0, 1, 0) + z • (0, 0, 1) := by simp
      rw [h, map_add, map_add, map_smul, map_smul, map_smul, hL, ht, hz]
      simp [mul_comm]
    have h := sum_sq_pos (x := s) (y := t + β * s / (2 * a)) (z := z + γ * s / (2 * l)) one_pos ha
      hl fun hs ht hz => hv (by simp_all)
    have h' : w * (α * s * s) + (β * s + a * t) * t + (γ * s + l * z) * z =
        1 * s ^ 2 + a * (t + β * s / (2 * a)) ^ 2 + l * (z + γ * s / (2 * l)) ^ 2 := by
      simp only [w]
      field_simp
      ring
    rw [hB, e]
    simp only
    rwa [h']

/-- **Isotopies with a given germ** at a point of the middle line. -/
theorem exists_germ {κ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {c : ℝ × ℝ × ℝ} (hc : c ∈ axis)
    {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O) (hcO : c ∈ O) (hκ : ContDiffOn ℝ ∞ κ O) (hκc : κ c = c)
    (hax : ∀ p ∈ O, p ∈ axis → κ p ∈ axis ∧ ∃ l > (0 : ℝ), fderiv ℝ κ p (0, 0, 1) = (0, 0, l))
    {a : ℝ} (ha : 0 < a) (ht : fderiv ℝ κ c (0, 1, 0) = (0, a, 0))
    (hs : 0 < (fderiv ℝ κ c (1, 0, 0)).1) :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ), ψ.support ⊆ O ∧ KeepsAxis ψ ∧
      ∀ᶠ p in 𝓝 c, ψ.toFun 1 p = κ p := by
  obtain ⟨-, l, hl, hz⟩ := hax c hcO hc
  obtain ⟨w, B, hB, hBL⟩ := exists_form ha hl ht hz hs
  obtain ⟨χ, hχ, hχI, hχ₁, hχd, hΘ⟩ := exists_supportedFamily_of_germ B (fun v hv => (hBL v hv).1)
    hO hcO hκ hκc fun v hv => (hBL v hv).2
  obtain ⟨ψ, hψ, hψΘ⟩ := exists_isotopy_of_family hΘ
  refine ⟨ψ, hψ, fun t p hp => ?_, ?_⟩
  · by_cases hpO : p ∈ O
    · obtain ⟨hκp, l, hl, hκz⟩ := hax p hpO hp
      set a : ℝ := Real.smoothTransition t * χ p with ha
      have ha₀ : 0 ≤ a := mul_nonneg (Real.smoothTransition.nonneg t) (hχI p).1
      have ha₁ : a ≤ 1 := mul_le_one₀ (Real.smoothTransition.le_one t) (hχI p).1 (hχI p).2
      have hψt : ψ.toFun t = fun x => x + (Real.smoothTransition t * χ x) • (κ x - x) := by
        rw [hψΘ]
      refine ⟨?_, 1 + a * (l - 1), ?_, ?_⟩
      · simp only [hψt]
        exact ⟨by simp [hp.1, hκp.1], by simp [hp.2, hκp.2]⟩
      · rcases ha₀.eq_or_lt with h | h
        · simp [← h]
        · nlinarith [mul_pos h hl]
      · have h₁ : HasFDerivAt (ψ.toFun t) _ p := ((hasFDerivAt_id p).add
          (((hχ.differentiable (by simp) p).hasFDerivAt.const_mul (Real.smoothTransition t)).smul
            (((hκ.contDiffAt (hO.mem_nhds hpO)).differentiableAt (by simp)).hasFDerivAt.sub
              (hasFDerivAt_id p)))).congr_of_eventuallyEq (Eventually.of_forall (congrFun hψt))
        have h₂ : fderiv ℝ χ p (0, 0, 1) = 0 := hχd p _ (by simp [hB, hp.2, hc.2])
          (by simp [hB, hp.2, hc.2])
        rw [h₁.fderiv]
        simp [h₂, hκz, ← ha]
    · have h : ψ.toFun t =ᶠ[𝓝 p] id := by
        filter_upwards [ψ.isCompact_support.isClosed.isOpen_compl.mem_nhds fun h => hpO (hψ h)]
          with q hq using ψ.fixed t q hq
      rw [h.fderiv_eq, h.self_of_nhds]
      exact ⟨hp, 1, one_pos, by simp⟩
  · filter_upwards [hχ₁] with p hp
    simp [hψΘ, hp]

end Supplements.GraphHQFT

end
