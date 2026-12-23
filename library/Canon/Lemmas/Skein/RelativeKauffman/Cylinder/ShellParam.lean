/-
The relative Kauffman skein module of the cylinder: the parametrisation of the shell of a coned
link.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Shell
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# The parametrisation of the shell of a coned link

The rectangles of the shell of a coned relative link (`Skein.RelKauffmanCylinder.shellRect`) are
reparametrised lengthwise so that they are cones over their ends again and so that the middle half
of each is the homothetic image of the rectangle it comes from, run through at twice the speed.

## Main results

* `Skein.RelKauffmanCylinder.isRelLinkParam_reparam`,
  `Skein.RelKauffmanCylinder.arcSet_reparam`: the rectangles of a relative link may be
  reparametrised lengthwise by a smooth increasing function that fixes `0` and `1`.
* `Skein.RelKauffmanCylinder.exists_shellReparam`: the reparametrisation of the shell rectangles.
* `Skein.RelKauffmanCylinder.exists_param_shellSet`: the parametrisation of the shell of a coned
  link.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-! ## Reparametrisation of the rectangles of a relative link -/

section Reparam

variable {τ : ℝ → ℝ}

/-- An increasing function that fixes `0` and `1` maps the interval `[0, 1]` into itself. -/
theorem reparam_mem (hτ : StrictMono τ) (h0 : τ 0 = 0) (h1 : τ 1 = 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : τ s ∈ Icc (0 : ℝ) 1 :=
  ⟨h0.symm.le.trans (hτ.monotone hs.1), (hτ.monotone hs.2).trans h1.le⟩

/-- A continuous function that fixes `0` and `1` takes every value of the interval `[0, 1]` on
it. -/
theorem exists_reparam_eq (hc : Continuous τ) (h0 : τ 0 = 0) (h1 : τ 1 = 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : ∃ s' ∈ Icc (0 : ℝ) 1, τ s' = s := by
  have h := intermediate_value_Icc (zero_le_one' ℝ) hc.continuousOn
  rw [h0, h1] at h
  exact h hs

/-- Reparametrising rectangles lengthwise does not change the set that they sweep out. -/
theorem arcSet_reparam {m : ℕ} (a : Fin m → ℝ × ℝ → E3) (hc : Continuous τ) (hτ : StrictMono τ)
    (h0 : τ 0 = 0) (h1 : τ 1 = 1) : arcSet (fun j p => a j (τ p.1, p.2)) = arcSet a := by
  ext x
  constructor
  · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
    have hm := reparam_mem hτ h0 h1 ⟨hs0, hs1⟩
    exact ⟨j, τ s, t, hm.1, hm.2, ht, rfl⟩
  · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
    obtain ⟨s', hs', rfl⟩ := exists_reparam_eq hc h0 h1 ⟨hs0, hs1⟩
    exact ⟨j, s', t, hs'.1, hs'.2, ht, rfl⟩

/-- **The rectangles of a relative link may be reparametrised lengthwise** by a smooth function
with positive derivative that fixes `0` and `1`. -/
theorem isRelLinkParam_reparam {N : Set E3} {k n m : ℕ} {ξ : Fin k → ℝ → E3}
    {b : Fin n → ℝ × ℝ → E3} {a : Fin m → ℝ × ℝ → E3} (h : IsRelLinkParam 𝓘(ℝ, E3) N ξ b a)
    (hτ : ContDiff ℝ ∞ τ) (hτ' : ∀ s, 0 < deriv τ s) (h0 : τ 0 = 0) (h1 : τ 1 = 1) :
    IsRelLinkParam 𝓘(ℝ, E3) N ξ b (fun j p => a j (τ p.1, p.2)) := by
  have hmono : StrictMono τ := strictMono_of_deriv_pos hτ'
  have hmem : MapsTo (fun p : ℝ × ℝ => ((τ p.1, p.2) : ℝ × ℝ))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    fun p hp => ⟨reparam_mem hmono h0 h1 hp.1, hp.2⟩
  have hT : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((τ p.1, p.2) : ℝ × ℝ) :=
    (hτ.comp contDiff_fst).prodMk contDiff_snd
  obtain ⟨hb, hbint, hsm, hinj, hemb, hba, hN, hends, hall⟩ := h
  refine ⟨hb, hbint, fun j => ?_, fun j p hp => ?_, fun j j' p hp p' hp' e => ?_,
    fun i j s t ht p hp => ?_, fun j p hp => ?_, fun j => ?_, fun i => ?_⟩
  · have h2 : ContDiffOn ℝ ∞ (a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
      contMDiffOn_iff_contDiffOn.1 (hsm j)
    have h3 : ContDiffOn ℝ ∞ ((a j) ∘ (fun p : ℝ × ℝ => ((τ p.1, p.2) : ℝ × ℝ)))
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := ContDiffOn.comp h2 hT.contDiffOn hmem
    exact contMDiffOn_iff_contDiffOn.2 h3
  · have hinj' : Function.Injective
        (fderivWithin ℝ (a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (τ p.1, p.2)) := by
      have h2 := hinj j _ (hmem hp)
      rwa [mfderivWithin_eq_fderivWithin] at h2
    have hda : HasFDerivWithinAt (a j)
        (fderivWithin ℝ (a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (τ p.1, p.2))
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (τ p.1, p.2) :=
      ((contMDiffOn_iff_contDiffOn.1 (hsm j)).differentiableOn (by simp) _
        (hmem hp)).hasFDerivWithinAt
    have hA : HasFDerivAt (fun q : ℝ × ℝ => ((τ q.1, q.2) : ℝ × ℝ))
        ((deriv τ p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
        p := by
      have h2 : HasFDerivAt (fun q : ℝ × ℝ => τ q.1)
          (deriv τ p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        ((hτ.differentiable (by simp) p.1).hasDerivAt).comp_hasFDerivAt p hasFDerivAt_fst
      exact h2.prodMk hasFDerivAt_snd
    have hcomp : HasFDerivWithinAt (fun q : ℝ × ℝ => a j (τ q.1, q.2))
        ((fderivWithin ℝ (a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (τ p.1, p.2)).comp
          ((deriv τ p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)))
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p :=
      hda.comp p hA.hasFDerivWithinAt hmem
    have hud : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p :=
      (uniqueDiffOn_Icc_zero_one.prod (uniqueDiffOn_Icc (by norm_num))) p hp
    have key : Function.Injective (fderivWithin ℝ (fun q : ℝ × ℝ => a j (τ q.1, q.2))
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p) := by
      rw [hcomp.fderivWithin hud]
      intro v v' hvv
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul] at hvv
      have h2 := hinj' hvv
      rw [Prod.mk.injEq] at h2
      exact Prod.ext (mul_left_cancel₀ (hτ' p.1).ne' h2.1) h2.2
    rw [mfderivWithin_eq_fderivWithin]
    exact key
  · obtain ⟨rfl, e2⟩ := hemb j j' _ (hmem hp) _ (hmem hp') e
    rw [Prod.mk.injEq] at e2
    exact ⟨rfl, Prod.ext (hmono.injective e2.1) e2.2⟩
  · exact hba i j s t ht _ (hmem hp)
  · obtain ⟨hn, hbd⟩ := hN j _ (hmem hp)
    refine ⟨hn, hbd.trans ⟨?_, ?_⟩⟩
    · rintro (e | e)
      · exact Or.inl (hmono.injective (e.trans h0.symm))
      · exact Or.inr (hmono.injective (e.trans h1.symm))
    · rintro (e | e)
      · left
        show τ p.1 = 0
        rw [e, h0]
      · right
        show τ p.1 = 1
        rw [e, h1]
  · obtain ⟨i, i', hi⟩ := hends j
    refine ⟨i, i', fun t ht => ?_⟩
    show a j (τ 0, t) = ξ i (-t) ∧ a j (τ 1, t) = ξ i' t
    rw [h0, h1]
    exact hi t ht
  · obtain ⟨j, hj⟩ := hall i
    refine ⟨j, ?_⟩
    show a j (τ 0, 0) = ξ i 0 ∨ a j (τ 1, 0) = ξ i 0
    rw [h0, h1]
    exact hj

end Reparam

/-! ## The reparametrisation of the shell rectangles -/

/-- **The reparametrisation of the shell rectangles**: a smooth function with positive derivative
which near `0` and near `1` runs through the two strips of a shell rectangle at the speed of a
cone, and which on `[1/4, 3/4]` runs through its middle part, the rectangle made smaller, at
twice the speed of the rectangle. -/
theorem exists_shellReparam {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    ∃ (c : ℝ) (τ : ℝ → ℝ), 0 < c ∧ c < 1 - ρ ∧ ContDiff ℝ ∞ τ ∧ (∀ s, 0 < deriv τ s) ∧
      (∀ s, s ≤ c → τ s = s / (2 - ρ)) ∧
      (∀ s, 1 / 4 ≤ s → s ≤ 3 / 4 → τ s = (2 * ρ * s - 3 * ρ / 2 + 1) / (2 - ρ)) ∧
      ∀ s, 1 - c ≤ s → τ s = 1 - (1 - s) / (2 - ρ) := by
  have hd : 0 < 2 - ρ := by linarith
  have hc0 : 0 < min (1 / 8 : ℝ) ((1 - ρ) / 2) := lt_min (by norm_num) (by linarith)
  have hc1 : min (1 / 8 : ℝ) ((1 - ρ) / 2) ≤ 1 / 8 := min_le_left _ _
  have hc2 : min (1 / 8 : ℝ) ((1 - ρ) / 2) < 1 - ρ :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith)
  generalize min (1 / 8 : ℝ) ((1 - ρ) / 2) = c at hc0 hc1 hc2
  have hf₁ : ContDiff ℝ ∞ fun s : ℝ => s / (2 - ρ) := contDiff_id.div_const _
  have hf₂ : ContDiff ℝ ∞ fun s : ℝ => (2 * ρ * s - 3 * ρ / 2 + 1) / (2 - ρ) :=
    (((contDiff_const.mul contDiff_id).sub contDiff_const).add contDiff_const).div_const _
  have hf₃ : ContDiff ℝ ∞ fun s : ℝ => 1 - (1 - s) / (2 - ρ) :=
    contDiff_const.sub ((contDiff_const.sub contDiff_id).div_const _)
  have hd₁ : ∀ t : ℝ, 0 < deriv (fun s : ℝ => s / (2 - ρ)) t := by
    intro t
    have e : HasDerivAt (fun s : ℝ => s / (2 - ρ)) (1 / (2 - ρ)) t :=
      (hasDerivAt_id t).div_const _
    rw [e.deriv]
    exact div_pos one_pos hd
  have hd₂ : ∀ t : ℝ, 0 < deriv (fun s : ℝ => (2 * ρ * s - 3 * ρ / 2 + 1) / (2 - ρ)) t := by
    intro t
    have e : HasDerivAt (fun s : ℝ => (2 * ρ * s - 3 * ρ / 2 + 1) / (2 - ρ))
        (2 * ρ * 1 / (2 - ρ)) t :=
      ((((hasDerivAt_id t).const_mul (2 * ρ)).sub_const _).add_const _).div_const _
    rw [e.deriv]
    exact div_pos (by linarith) hd
  have hd₃ : ∀ t : ℝ, 0 < deriv (fun s : ℝ => 1 - (1 - s) / (2 - ρ)) t := by
    intro t
    have e : HasDerivAt (fun s : ℝ => 1 - (1 - s) / (2 - ρ)) (-(-1 / (2 - ρ))) t :=
      (((hasDerivAt_id t).const_sub 1).div_const _).const_sub 1
    have e' : -(-1 / (2 - ρ)) = 1 / (2 - ρ) := by ring
    rw [e.deriv, e']
    exact div_pos one_pos hd
  obtain ⟨h₁, hh₁, hh₁', hh₁l, hh₁r⟩ := RibbonGraphB.exists_smooth_increasing_glue hf₁ hf₂ hd₁ hd₂
    (a := c) (b := 1 / 4) (by linarith) (by
      show c / (2 - ρ) < (2 * ρ * (1 / 4) - 3 * ρ / 2 + 1) / (2 - ρ)
      exact (div_lt_div_iff_of_pos_right hd).2 (by linarith))
  obtain ⟨τ, hτ, hτ', hτl, hτr⟩ := RibbonGraphB.exists_smooth_increasing_glue hh₁ hf₃ hh₁' hd₃
    (a := 3 / 4) (b := 1 - c) (by linarith) (by
      rw [hh₁r (3 / 4) (by norm_num)]
      show (2 * ρ * (3 / 4) - 3 * ρ / 2 + 1) / (2 - ρ) < 1 - (1 - (1 - c)) / (2 - ρ)
      rw [div_lt_iff₀ hd]
      have e : (1 - (1 - (1 - c)) / (2 - ρ)) * (2 - ρ) = 2 - ρ - c := by
        field_simp
        ring
      rw [e]
      linarith)
  refine ⟨c, τ, hc0, hc2, hτ, hτ', fun s hs => ?_, fun s hs hs' => ?_, fun s hs => hτr s hs⟩
  · rw [hτl s (by linarith), hh₁l s hs]
  · rw [hτl s hs', hh₁r s hs]

/-! ## The parametrisation of the shell -/

/-- **The parametrisation of the shell of a coned link.**  The annuli of the shell are the
homothetic images of the annuli, the middle half of each rectangle of the shell is the homothetic
image of the rectangle, run through at twice the speed (affine in `s`, so that cross strips stay
cross strips), and each rectangle of the shell ends at the moved framed points of the rectangle
it comes from. -/
theorem exists_param_shellSet {k n m : ℕ} {P : ℝ → Fin k → ℝ → E3} (hP : IsMotion P)
    {ρ κ g₀ g₁ : ℝ} {g : ℝ → ℝ} (hg : IsShellTime ρ κ g g₀ g₁) {ε : ℝ} (hε : 0 < ε)
    {b : Fin n → ℝ × ℝ → E3} {a : Fin m → ℝ × ℝ → E3}
    (h : IsRelLinkParam 𝓘(ℝ, E3) cyl (P g₀) b a) (ha : IsConed ε a) :
    ∃ (ε' : ℝ) (a' : Fin m → ℝ × ℝ → E3), 0 < ε' ∧
      IsRelLinkParam 𝓘(ℝ, E3) cyl (P g₁) (fun i p => homothety ρ (b i p)) a' ∧ IsConed ε' a' ∧
      shellSet P ρ g (bandSet b ∪ arcSet a) =
        bandSet (fun i p => homothety ρ (b i p)) ∪ arcSet a' ∧
      (∀ j s t, 1 / 4 ≤ s → s ≤ 3 / 4 → |t| ≤ 1 →
        a' j (s, t) = homothety ρ (a j (2 * s - 1 / 2, t))) ∧
      (∀ j i, a j (0, 0) = P g₀ i 0 → a' j (0, 0) = P g₁ i 0) ∧
      ∀ j i, a j (1, 0) = P g₀ i 0 → a' j (1, 0) = P g₁ i 0 := by
  obtain ⟨i₀, i₁, hD⟩ := exists_isShellData hP hg hε h ha
  have hρ := hD.ratio_pos
  have hρ1 := hD.ratio_lt_one
  have hκ : 0 < κ := hg.radius.2.1
  obtain ⟨c, τ, hc0, hc1, hτ, hτ', hτ0, hτm, hτ1⟩ := exists_shellReparam hρ hρ1
  have h0 : τ 0 = 0 := by rw [hτ0 0 hc0.le, zero_div]
  have h1 : τ 1 = 1 := by rw [hτ1 1 (by linarith), sub_self, zero_div, sub_zero]
  have hmono : StrictMono τ := strictMono_of_deriv_pos hτ'
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hd : (0 : ℝ) < 2 - ρ := by linarith
  refine ⟨min c κ, fun j p => shellRect P ρ g (i₀ j) (i₁ j) (a j) (τ p.1, p.2), lt_min hc0 hκ,
    isRelLinkParam_reparam hD.isRelLinkParam_shell hτ hτ' h0 h1, ?_, ?_, ?_, ?_, ?_⟩
  · intro j s hs t ht
    have hsc : s ≤ c := hs.2.trans (min_le_left _ _)
    have hsκ : s ≤ κ := hs.2.trans (min_le_right _ _)
    constructor
    · show shellRect P ρ g (i₀ j) (i₁ j) (a j) (τ s, t) =
        coneArc (shellRect P ρ g (i₀ j) (i₁ j) (a j) (τ 0, t)) s
      have hmul : s / (2 - ρ) * (2 - ρ) = s := div_mul_cancel₀ _ hd.ne'
      have e := shellRect_of_lt (P := P) (g := g) (i₀ := i₀ j) (i₁ := i₁ j) (a := a j)
        (p := (s / (2 - ρ), t)) hρ (by
          show s / (2 - ρ) * (2 - ρ) < 1 - ρ
          rw [hmul]
          linarith)
      rw [h0, hD.shellRect_zero, hτ0 s hsc, e]
      show homothety (1 - s / (2 - ρ) * (2 - ρ)) (P (g (1 - s / (2 - ρ) * (2 - ρ))) (i₀ j) (-t)) =
        coneArc (P g₁ (i₀ j) (-t)) s
      rw [hmul, hg.outer (1 - s) (by linarith)]
      rfl
    · show shellRect P ρ g (i₀ j) (i₁ j) (a j) (τ (1 - s), t) =
        coneArc (shellRect P ρ g (i₀ j) (i₁ j) (a j) (τ 1, t)) s
      have hmul : (1 - (1 - (1 - s)) / (2 - ρ)) * (2 - ρ) = 2 - ρ - s := by
        field_simp
        ring
      have e := shellRect_of_gt (P := P) (g := g) (i₀ := i₀ j) (i₁ := i₁ j) (a := a j)
        (p := (1 - (1 - (1 - s)) / (2 - ρ), t)) hρ (by
          show 1 < (1 - (1 - (1 - s)) / (2 - ρ)) * (2 - ρ)
          rw [hmul]
          linarith)
      rw [h1, hD.shellRect_one, hτ1 (1 - s) (by linarith), e]
      show homothety (ρ - 1 + (1 - (1 - (1 - s)) / (2 - ρ)) * (2 - ρ))
          (P (g (ρ - 1 + (1 - (1 - (1 - s)) / (2 - ρ)) * (2 - ρ))) (i₁ j) t) =
        coneArc (P g₁ (i₁ j) t) s
      have e2 : ρ - 1 + (2 - ρ - s) = 1 - s := by ring
      rw [hmul, e2, hg.outer (1 - s) (by linarith)]
      rfl
  · rw [← hD.bandSet_union_arcSet_shell]
    congr 1
    exact (arcSet_reparam _ hτ.continuous hmono h0 h1).symm
  · intro j s t hs0 hs1 ht
    show shellRect P ρ g (i₀ j) (i₁ j) (a j) (τ s, t) = homothety ρ (a j (2 * s - 1 / 2, t))
    have hmul : (2 * ρ * s - 3 * ρ / 2 + 1) / (2 - ρ) * (2 - ρ) = 2 * ρ * s - 3 * ρ / 2 + 1 :=
      div_mul_cancel₀ _ hd.ne'
    have e := shellRect_of_mem (P := P) (g := g) (i₀ := i₀ j) (i₁ := i₁ j) (a := a j)
      (p := ((2 * ρ * s - 3 * ρ / 2 + 1) / (2 - ρ), t)) hρ (by
        show 1 - ρ ≤ (2 * ρ * s - 3 * ρ / 2 + 1) / (2 - ρ) * (2 - ρ)
        rw [hmul]
        nlinarith [mul_nonneg hρ.le (sub_nonneg.2 hs0)]) (by
        show (2 * ρ * s - 3 * ρ / 2 + 1) / (2 - ρ) * (2 - ρ) ≤ 1
        rw [hmul]
        nlinarith [mul_nonneg hρ.le (sub_nonneg.2 hs1)])
    have e2 : 1 - 1 / ρ + (2 * ρ * s - 3 * ρ / 2 + 1) / (2 - ρ) * (2 / ρ - 1) =
        2 * s - 1 / 2 := by
      have e' := mul_shellParam hρ.ne' ((2 * ρ * s - 3 * ρ / 2 + 1) / (2 - ρ))
      rw [hmul] at e'
      exact mul_left_cancel₀ hρ.ne' (by rw [e']; ring)
    rw [hτm s hs0 hs1, e]
    show homothety ρ (a j (1 - 1 / ρ + (2 * ρ * s - 3 * ρ / 2 + 1) / (2 - ρ) * (2 / ρ - 1), t)) =
      homothety ρ (a j (2 * s - 1 / 2, t))
    rw [e2]
  · intro j i e
    show shellRect P ρ g (i₀ j) (i₁ j) (a j) (τ 0, 0) = P g₁ i 0
    rw [hD.start j 0 h00] at e
    have e' := (hP.eq_of_eq hD.time_zero_mem (by rw [neg_zero]; exact h00) h00 e).1
    rw [h0, hD.shellRect_zero, e', neg_zero]
  · intro j i e
    show shellRect P ρ g (i₀ j) (i₁ j) (a j) (τ 1, 0) = P g₁ i 0
    rw [hD.finish j 0 h00] at e
    have e' := (hP.eq_of_eq hD.time_zero_mem h00 h00 e).1
    rw [h1, hD.shellRect_one, e']

end RelKauffmanCylinder

end Skein
