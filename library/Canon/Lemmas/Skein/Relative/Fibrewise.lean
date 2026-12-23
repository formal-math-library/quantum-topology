/-
Relative framed links with rectangles reparametrised along each of their lengthwise lines.
-/
import Canon.Lemmas.Skein.Relative.Classes
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Rectangles reparametrised along their lengthwise lines

The rectangles of a relative framed link can be run through at another speed along each line of
constant second parameter: if `ψ j (·, t)` rises from `0` to `1` with positive derivative, the
rectangles `(s, t) ↦ a j (ψ j (s, t), t)` parametrise the same link and have the same lines.

## Main results

* `Skein.IsRelLinkParam.comp_fibrewise`: the parametrisation.
* `Skein.exists_isFibreChange_eq`: changes of parameter with given germs at both ends.
* `Skein.arcSet_comp_fibrewise`, `Skein.image_line_comp_fibrewise`: the same set and lines.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- A change of the lengthwise parameter on the unit rectangle: along every line of constant
second parameter it rises smoothly from `0` to `1` with positive derivative. -/
structure IsFibreChange (ψ : ℝ × ℝ → ℝ) : Prop where
  /-- It is smooth on the rectangle. -/
  contDiffOn : ContDiffOn ℝ ∞ ψ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  /-- It rises along the lines. -/
  deriv_pos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
    ∃ d : ℝ, 0 < d ∧ HasDerivWithinAt (fun s => ψ (s, t)) d (Icc 0 1) s
  /-- It starts at `0`. -/
  zero : ∀ t ∈ Icc (-1 : ℝ) 1, ψ (0, t) = 0
  /-- It ends at `1`. -/
  one : ∀ t ∈ Icc (-1 : ℝ) 1, ψ (1, t) = 1

namespace IsFibreChange

variable {ψ : ℝ × ℝ → ℝ} (h : IsFibreChange ψ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
include h ht

/-- It rises strictly along a line. -/
theorem strictMonoOn : StrictMonoOn (fun s => ψ (s, t)) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (h.contDiffOn.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs => ⟨hs, ht⟩) fun s hs => ?_
  rw [interior_Icc] at hs
  obtain ⟨d, hd, hder⟩ := h.deriv_pos s (Ioo_subset_Icc_self hs) t ht
  rwa [(hder.hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv]

/-- It maps a line onto itself. -/
theorem bijOn : BijOn (fun s => ψ (s, t)) (Icc 0 1) (Icc 0 1) := by
  have hm := h.strictMonoOn ht
  refine ⟨fun s hs => ?_, hm.injOn, ?_⟩
  · have h1 := hm.monotoneOn (left_mem_Icc.2 zero_le_one) hs hs.1
    have h2 := hm.monotoneOn hs (right_mem_Icc.2 zero_le_one) hs.2
    rw [h.zero t ht] at h1
    rw [h.one t ht] at h2
    exact ⟨h1, h2⟩
  · have h1 := intermediate_value_Icc (f := fun s => ψ (s, t)) zero_le_one
      (h.contDiffOn.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs => ⟨hs, ht⟩)
    beta_reduce at h1
    rwa [h.zero t ht, h.one t ht] at h1

end IsFibreChange

/-- Rectangles reparametrised along their lines sweep out the same set. -/
theorem arcSet_comp_fibrewise {W : Type*} {m : ℕ} (a : Fin m → ℝ × ℝ → W)
    {ψ : Fin m → ℝ × ℝ → ℝ} (hψ : ∀ j, IsFibreChange (ψ j)) :
    arcSet (fun j p => a j (ψ j p, p.2)) = arcSet a := by
  ext x
  constructor
  · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
    have hs := ((hψ j).bijOn (abs_le.1 ht)).mapsTo (⟨hs0, hs1⟩ : s ∈ Icc (0 : ℝ) 1)
    exact ⟨j, ψ j (s, t), t, hs.1, hs.2, ht, rfl⟩
  · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
    obtain ⟨s', hs', e⟩ := ((hψ j).bijOn (abs_le.1 ht)).surjOn
      (⟨hs0, hs1⟩ : s ∈ Icc (0 : ℝ) 1)
    exact ⟨j, s', t, hs'.1, hs'.2, ht, by rw [← e]⟩

/-- A rectangle reparametrised along its lines has the same lines. -/
theorem image_line_comp_fibrewise {W : Type*} (a : ℝ × ℝ → W) {ψ : ℝ × ℝ → ℝ}
    (hψ : IsFibreChange ψ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (fun s => a (ψ (s, t), t)) '' Icc 0 1 = (fun s => a (s, t)) '' Icc 0 1 := by
  conv_rhs => rw [← (hψ.bijOn ht).image_eq]
  rw [image_image]

/-- **A change of parameter with given germs at both ends.**  If along every line `T₀` stays below
`T₁` and both rise with positive derivative, some change of parameter reads the interval from
`T₀ (0, t)` to `T₁ (1, t)` as `T₀` up to `1 / 3` and as `T₁` from `2 / 3` on. -/
theorem exists_isFibreChange_eq {T₀ T₁ : ℝ × ℝ → ℝ}
    (h₀ : ContDiffOn ℝ ∞ T₀ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (h₁ : ContDiffOn ℝ ∞ T₁ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hd₀ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      ∃ d : ℝ, 0 < d ∧ HasDerivWithinAt (fun s => T₀ (s, t)) d (Icc 0 1) s)
    (hd₁ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      ∃ d : ℝ, 0 < d ∧ HasDerivWithinAt (fun s => T₁ (s, t)) d (Icc 0 1) s)
    (hlt : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      T₀ (s, t) < T₁ (s', t)) :
    ∃ ψ : ℝ × ℝ → ℝ, IsFibreChange ψ ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
      (∀ s ∈ Icc (0 : ℝ) (1 / 3),
        T₀ (0, t) + ψ (s, t) * (T₁ (1, t) - T₀ (0, t)) = T₀ (s, t)) ∧
      ∀ s ∈ Icc (2 / 3 : ℝ) 1,
        T₀ (0, t) + ψ (s, t) * (T₁ (1, t) - T₀ (0, t)) = T₁ (s, t) := by
  have h13 : (1 / 3 : ℝ) < 2 / 3 := by norm_num
  set χ : ℝ → ℝ := MonotoneInterpolation.switch (1 / 3) (2 / 3) with hχdef
  have hχ0 : ∀ s, s ≤ 1 / 3 → χ s = 0 := fun s hs => MonotoneInterpolation.switch_of_le h13 hs
  have hχ1 : ∀ s, 2 / 3 ≤ s → χ s = 1 := fun s hs => MonotoneInterpolation.switch_of_ge h13 hs
  set Θ : ℝ × ℝ → ℝ := fun p => (1 - χ p.1) * T₀ p + χ p.1 * T₁ p with hΘ
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hlen : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < T₁ (1, t) - T₀ (0, t) := fun t ht =>
    sub_pos.2 (hlt 0 h01 1 h11 t ht)
  refine ⟨fun p => (Θ p - T₀ (0, p.2)) / (T₁ (1, p.2) - T₀ (0, p.2)), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · have hc : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => χ p.1) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
      ((MonotoneInterpolation.contDiff_switch _ _).comp contDiff_fst).contDiffOn
    have e₀ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => T₀ (0, p.2))
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
      h₀.comp (contDiffOn_const.prodMk contDiffOn_snd) fun p hp => ⟨h01, hp.2⟩
    have e₁ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => T₁ (1, p.2))
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
      h₁.comp (contDiffOn_const.prodMk contDiffOn_snd) fun p hp => ⟨h11, hp.2⟩
    exact ((((contDiffOn_const.sub hc).mul h₀).add (hc.mul h₁)).sub e₀).div (e₁.sub e₀)
      fun p hp => (hlen p.2 hp.2).ne'
  · intro s hs t ht
    obtain ⟨d₀, hp₀, hder₀⟩ := hd₀ s hs t ht
    obtain ⟨d₁, hp₁, hder₁⟩ := hd₁ s hs t ht
    have hc : HasDerivWithinAt χ (deriv χ s) (Icc 0 1) s :=
      (MonotoneInterpolation.hasDerivAt_of_contDiff
        (MonotoneInterpolation.contDiff_switch _ _) s).hasDerivWithinAt
    refine ⟨_, ?_, ((((((hasDerivWithinAt_const s (Icc 0 1) (1 : ℝ)).sub hc).mul hder₀).add
      (hc.mul hder₁)).sub_const (T₀ (0, t))).div_const (T₁ (1, t) - T₀ (0, t))).congr
        (fun x _ => by simp [hΘ]) (by simp [hΘ])⟩
    refine div_pos ?_ (hlen t ht)
    have q0 : 0 ≤ χ s := MonotoneInterpolation.switch_nonneg _ _ _
    have q1 : χ s ≤ 1 := MonotoneInterpolation.switch_le_one _ _ _
    have q2 := mul_nonneg (MonotoneInterpolation.deriv_switch_nonneg h13 s)
      (sub_pos.2 (hlt s hs s hs t ht)).le
    rw [← hχdef] at q2
    rcases q0.eq_or_lt with h | h
    · simp only [← h, Pi.sub_apply]
      nlinarith
    · have := mul_pos h hp₁
      have := mul_nonneg (sub_nonneg.2 q1) hp₀.le
      simp only [Pi.sub_apply]
      nlinarith
  · intro t _
    simp [hΘ, hχ0 0 (by norm_num)]
  · intro t ht
    simp [hΘ, hχ1 1 (by norm_num), (hlen t ht).ne']
  · intro t ht
    have e : ∀ s, T₀ (0, t) + (Θ (s, t) - T₀ (0, t)) / (T₁ (1, t) - T₀ (0, t)) *
        (T₁ (1, t) - T₀ (0, t)) = Θ (s, t) := fun s => by
      rw [div_mul_cancel₀ _ (hlen t ht).ne']
      ring
    exact ⟨fun s hs => (e s).trans (by simp [hΘ, hχ0 s hs.2]),
      fun s hs => (e s).trans (by simp [hΘ, hχ1 s hs.1])⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W]
  {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W}
  {a : Fin m → ℝ × ℝ → W}

/-- **A relative framed link with rectangles reparametrised along their lines.** -/
theorem IsRelLinkParam.comp_fibrewise (h : IsRelLinkParam I N ξ b a)
    {ψ : Fin m → ℝ × ℝ → ℝ} (hψ : ∀ j, IsFibreChange (ψ j)) :
    IsRelLinkParam I N ξ b fun j p => a j (ψ j p, p.2) := by
  obtain ⟨hb, hbN, hsm, hder, hemb, hba, haN, hends, hall⟩ := h
  have hR : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  have hmaps : ∀ j, MapsTo (fun p : ℝ × ℝ => (ψ j p, p.2)) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun j p hp =>
    ⟨((hψ j).bijOn hp.2).mapsTo hp.1, hp.2⟩
  have hΘ : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (ψ j p, p.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun j =>
    (hψ j).contDiffOn.prodMk contDiffOn_snd
  refine ⟨hb, hbN, fun j => ?_, fun j p hp => ?_, fun j j' p hp p' hp' he => ?_,
    fun i j s t ht p hp => hba i j s t ht _ (hmaps j hp), fun j p hp => ?_, fun j => ?_,
    fun i => ?_⟩
  · exact (hsm j).comp (contMDiffOn_iff_contDiffOn.2 (hΘ j)) (hmaps j)
  · have hd1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I (a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
        (ψ j p, p.2) := ((hsm j).mdifferentiableOn (by simp)) _ (hmaps j hp)
    have hd2 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
        (fun p : ℝ × ℝ => (ψ j p, p.2)) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p :=
      ((contMDiffOn_iff_contDiffOn.2 (hΘ j)).mdifferentiableOn (by simp)) p hp
    have hcomp := mfderivWithin_comp p hd1 hd2 (hmaps j) (hR p hp).uniqueMDiffWithinAt
    change Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (a j ∘ fun p : ℝ × ℝ => (ψ j p, p.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p)
    rw [hcomp, mfderivWithin_eq_fderivWithin]
    refine (hder j _ (hmaps j hp)).comp ?_
    obtain ⟨d, hd, hline⟩ := (hψ j).deriv_pos p.1 hp.1 p.2 hp.2
    have hψd := ((hψ j).contDiffOn.differentiableOn (by simp) p hp).hasFDerivWithinAt
    have hj := hψd.comp_hasDerivWithinAt (f := fun s : ℝ => (s, p.2)) p.1
      (HasDerivWithinAt.prodMk (f₁ := fun s : ℝ => s) (hasDerivWithinAt_id p.1 (Icc 0 1))
        (hasDerivWithinAt_const p.1 (Icc 0 1) p.2))
      fun s hs => ⟨hs, hp.2⟩
    have e : fderivWithin ℝ (ψ j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p (1, 0) = d :=
      ((uniqueDiffOn_Icc zero_lt_one) p.1 hp.1).eq_deriv _ hj hline
    have hD : fderivWithin ℝ (fun p : ℝ × ℝ => (ψ j p, p.2))
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p =
        (fderivWithin ℝ (ψ j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
      (hψd.prodMk hasFDerivWithinAt_snd).fderivWithin (hR p hp)
    rw [hD]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨hv1, hv2⟩ := Prod.ext_iff.1 hv
    have hv2' : v.2 = 0 := hv2
    have hv1' : fderivWithin ℝ (ψ j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p v = 0 := hv1
    rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) from Prod.ext (by simp) (by simp [hv2']), map_smul, e,
      smul_eq_mul, mul_eq_zero] at hv1'
    exact Prod.ext (hv1'.resolve_right hd.ne') hv2'
  · obtain ⟨rfl, hpp⟩ := hemb j j' _ (hmaps j hp) _ (hmaps j' hp') he
    obtain ⟨h1, h2⟩ := Prod.mk.inj hpp
    refine ⟨rfl, Prod.ext (((hψ j).strictMonoOn hp.2).injOn hp.1 hp'.1 ?_) h2⟩
    rw [show (p'.1, p.2) = p' from Prod.ext rfl h2]
    exact h1
  · refine ⟨(haN j _ (hmaps j hp)).1, ((haN j _ (hmaps j hp)).2).trans ?_⟩
    have hm := ((hψ j).strictMonoOn hp.2).injOn
    change ψ j p = 0 ∨ ψ j p = 1 ↔ p.1 = 0 ∨ p.1 = 1
    refine or_congr ?_ ?_
    · conv_lhs => rw [← (hψ j).zero p.2 hp.2]
      exact hm.eq_iff hp.1 (left_mem_Icc.2 zero_le_one)
    · conv_lhs => rw [← (hψ j).one p.2 hp.2]
      exact hm.eq_iff hp.1 (right_mem_Icc.2 zero_le_one)
  · obtain ⟨i, i', hii⟩ := hends j
    refine ⟨i, i', fun t ht => ?_⟩
    simp only [(hψ j).zero t ht, (hψ j).one t ht]
    exact hii t ht
  · obtain ⟨j, hj⟩ := hall i
    refine ⟨j, ?_⟩
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    simp only [(hψ j).zero 0 h0, (hψ j).one 0 h0]
    exact hj

end Skein

end
