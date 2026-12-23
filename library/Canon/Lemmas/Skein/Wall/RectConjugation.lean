/-
Conjugation of a diffeomorphism of the rectangle by an embedding, and the normal form of an
embedded strand in a rectangle.
-/
import Canon.Lemmas.Skein.Wall.ArcTransition
import Canon.Lemmas.Skein.Wall.EndCollar
import Canon.Lemmas.Skein.Wall.RectInverse
import Canon.Lemmas.Skein.Wall.Reparam
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Conjugation by an embedding of the rectangle

Two-dimensional calculus on the rectangle `[0, 1] × [-1, 1]` for the normal form of an arc of a
boundary tangle along a strand.

## Main results

* `Skein.exists_rectConjugation`: for an embedding `E` of the rectangle into itself whose image
  is a neighbourhood in the rectangle of the images of the points with `t < xa`, and a
  diffeomorphism `M` of the rectangle which is the identity where `t ≥ xb`, `xb < xa`, the map
  `E ∘ M ∘ E⁻¹` on the image of `E`, extended by the identity, is a diffeomorphism of the
  rectangle.
* `Skein.exists_rectRescaling`: a diffeomorphism of the rectangle which multiplies the first
  variable by `κ ≥ 1` near the end `t = 0` and is the identity near the end `t = 1`.
* `Skein.exists_rect_normalForm`: the normal form `Θ (t, s) = E (8 ρ t, s)`, `t ≤ 1/8`, of an
  embedded strand `E` in the rectangle; `Skein.exists_rect_normalForm_of_endCollar` is the step
  from a normal form in a collar of the end.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- One half of `exists_rectConjugation`: the conjugate of a smooth self-map `M` of the
rectangle, the identity where `t ≥ xb`, by an embedding `E` of the rectangle into itself whose
image is a neighbourhood in the rectangle of the images of the points with `t < xa`, `xb < xa`,
is smooth on the rectangle. -/
theorem exists_rectConjugation_aux {E : ℝ × ℝ → ℝ × ℝ} (hE : ContDiffOn ℝ ∞ E bandRect)
    (hmaps : MapsTo E bandRect bandRect) (hinj : InjOn E bandRect)
    (hder : ∀ p ∈ bandRect, Injective (fderivWithin ℝ E bandRect p)) {xa xb : ℝ}
    (hab : xb < xa)
    (hopen : ∀ p ∈ bandRect, p.1 < xa → E '' bandRect ∈ 𝓝[bandRect] (E p))
    {M : ℝ × ℝ → ℝ × ℝ} (hM : ContDiffOn ℝ ∞ M bandRect)
    (hMm : MapsTo M bandRect bandRect) (hMid : ∀ p ∈ bandRect, xb ≤ p.1 → M p = p) :
    ∃ Ξ : ℝ × ℝ → ℝ × ℝ, ContDiffOn ℝ ∞ Ξ bandRect ∧ MapsTo Ξ bandRect bandRect ∧
      (∀ p ∈ bandRect, Ξ (E p) = E (M p)) ∧ ∀ p ∈ bandRect, p ∉ E '' bandRect → Ξ p = p := by
  classical
  -- the conjugate
  let Ξ : ℝ × ℝ → ℝ × ℝ := fun y =>
    if y ∈ E '' bandRect then E (M (invFunOn E bandRect y)) else y
  have hΞE : ∀ p ∈ bandRect, Ξ (E p) = E (M p) := by
    intro p hp
    have hmem : E p ∈ E '' bandRect := mem_image_of_mem E hp
    have : Ξ (E p) = E (M (invFunOn E bandRect (E p))) := if_pos hmem
    rw [this, hinj.leftInvOn_invFunOn hp]
  have hΞoff : ∀ y, y ∉ E '' bandRect → Ξ y = y := fun y hy => if_neg hy
  -- off the compact set `E '' {t ≤ xb}` the conjugate is the identity
  have hΞid : ∀ y, y ∉ E '' (bandRect ∩ {p | p.1 ≤ xb}) → Ξ y = y := by
    intro y hy
    by_cases hyE : y ∈ E '' bandRect
    · obtain ⟨q, hq, rfl⟩ := hyE
      rw [hΞE q hq, hMid q hq]
      by_contra hlt
      exact hy ⟨q, ⟨hq, (not_le.1 hlt).le⟩, rfl⟩
    · exact hΞoff y hyE
  have hEc : ContinuousOn E bandRect := hE.continuousOn
  have hK : IsClosed (E '' (bandRect ∩ {p | p.1 ≤ xb})) := by
    refine IsCompact.isClosed ((isCompact_bandRect.inter_right ?_).image_of_continuousOn
      (hEc.mono inter_subset_left))
    exact isClosed_le continuous_fst continuous_const
  refine ⟨Ξ, fun x hx => ?_, ?_, hΞE, fun p _ hp => hΞoff p hp⟩
  · by_cases hcase : ∃ p ∈ bandRect, p.1 < xa ∧ E p = x
    · -- near `E p`, `t < xa`: the conjugate is `E ∘ M` after a local left inverse of `E`
      obtain ⟨p, hp, hpa, rfl⟩ := hcase
      obtain ⟨h, hh, hleft⟩ := exists_contMDiffAt_leftInverse (I := 𝓘(ℝ, ℝ × ℝ))
        (contMDiffOn_iff_contDiffOn.2 hE) hp
        (by rw [mfderivWithin_eq_fderivWithin]; exact hder p hp)
      have hh' : ContDiffAt ℝ ∞ h (E p) := contMDiffAt_iff_contDiffAt.1 hh
      obtain ⟨V, hV, hpV, hVsub⟩ := mem_nhdsWithin.1 hleft
      -- the image of the part of the rectangle off `V` is closed and misses `E p`
      have hC : IsClosed (E '' (bandRect \ V)) :=
        ((isCompact_bandRect.diff hV).image_of_continuousOn (hEc.mono sdiff_subset)).isClosed
      have hpC : E p ∉ E '' (bandRect \ V) := by
        rintro ⟨q, hq, hqp⟩
        exact hq.2 (hinj hq.1 hp hqp ▸ hpV)
      have hT : E '' bandRect ∩ (E '' (bandRect \ V))ᶜ ∈ 𝓝[bandRect] (E p) :=
        inter_mem (hopen p hp hpa) (nhdsWithin_le_nhds (hC.isOpen_compl.mem_nhds hpC))
      have hkey : ∀ y ∈ E '' bandRect ∩ (E '' (bandRect \ V))ᶜ,
          h y ∈ bandRect ∧ Ξ y = (E ∘ M) (h y) := by
        rintro y ⟨⟨q, hq, rfl⟩, hy⟩
        have hqV : q ∈ V := by
          by_contra hqV
          exact hy ⟨q, ⟨hq, hqV⟩, rfl⟩
        have hhq : h (E q) = q := hVsub ⟨hqV, hq⟩
        rw [hhq]
        exact ⟨hq, hΞE q hq⟩
      have hhp : h (E p) = p := hVsub ⟨hpV, hp⟩
      have hcomp : ContDiffWithinAt ℝ ∞ ((E ∘ M) ∘ h) bandRect (E p) := by
        refine ContDiffWithinAt.comp_of_preimage_mem_nhdsWithin (E p) ?_ hh'.contDiffWithinAt
          (mem_of_superset hT fun y hy => (hkey y hy).1)
        rw [hhp]
        exact (hE.comp hM hMm) p hp
      refine hcomp.congr_of_eventuallyEq (mem_of_superset hT fun y hy => (hkey y hy).2) ?_
      show Ξ (E p) = E (M (h (E p)))
      rw [hhp, hΞE p hp]
    · -- elsewhere the conjugate is the identity nearby
      have hxK : x ∉ E '' (bandRect ∩ {p | p.1 ≤ xb}) := by
        rintro ⟨q, hq, rfl⟩
        exact hcase ⟨q, hq.1, lt_of_le_of_lt hq.2 hab, rfl⟩
      refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ (hΞid x hxK)
      filter_upwards [nhdsWithin_le_nhds (hK.isOpen_compl.mem_nhds hxK)] with y hy
      exact hΞid y hy
  · intro y hy
    by_cases hyE : y ∈ E '' bandRect
    · obtain ⟨q, hq, rfl⟩ := hyE
      rw [hΞE q hq]
      exact hmaps (hMm hq)
    · rw [hΞoff y hyE]
      exact hy

/-- **Conjugation by an embedding.**  Let `E` be an embedding of the rectangle into itself whose
image is a neighbourhood in the rectangle of the images of the points with `t < xa`, and `M` a
diffeomorphism of the rectangle (inverse `N`) which is the identity where `t ≥ xb`, `xb < xa`.
Then `E ∘ M ∘ E⁻¹` on the image of `E`, the identity elsewhere, is a diffeomorphism `Ξ` of the
rectangle (inverse `Ξ'`). -/
theorem exists_rectConjugation {E : ℝ × ℝ → ℝ × ℝ} (hE : ContDiffOn ℝ ∞ E bandRect)
    (hmaps : MapsTo E bandRect bandRect) (hinj : InjOn E bandRect)
    (hder : ∀ p ∈ bandRect, Injective (fderivWithin ℝ E bandRect p)) {xa xb : ℝ}
    (hab : xb < xa)
    (hopen : ∀ p ∈ bandRect, p.1 < xa → E '' bandRect ∈ 𝓝[bandRect] (E p))
    {M N : ℝ × ℝ → ℝ × ℝ} (hM : ContDiffOn ℝ ∞ M bandRect) (hN : ContDiffOn ℝ ∞ N bandRect)
    (hMm : MapsTo M bandRect bandRect) (hNm : MapsTo N bandRect bandRect)
    (hNM : ∀ p ∈ bandRect, N (M p) = p) (hMN : ∀ p ∈ bandRect, M (N p) = p)
    (hMid : ∀ p ∈ bandRect, xb ≤ p.1 → M p = p) :
    ∃ Ξ Ξ' : ℝ × ℝ → ℝ × ℝ, ContDiffOn ℝ ∞ Ξ bandRect ∧ ContDiffOn ℝ ∞ Ξ' bandRect ∧
      MapsTo Ξ bandRect bandRect ∧ MapsTo Ξ' bandRect bandRect ∧
      (∀ p ∈ bandRect, Ξ' (Ξ p) = p) ∧ (∀ p ∈ bandRect, Ξ (Ξ' p) = p) ∧
      (∀ p ∈ bandRect, Ξ (E p) = E (M p)) ∧ ∀ p ∈ bandRect, p ∉ E '' bandRect → Ξ p = p := by
  have hNid : ∀ p ∈ bandRect, xb ≤ p.1 → N p = p := by
    intro p hp hpb
    have h := hNM p hp
    rwa [hMid p hp hpb] at h
  obtain ⟨Ξ, hΞ, hΞm, hΞE, hΞoff⟩ :=
    exists_rectConjugation_aux hE hmaps hinj hder hab hopen hM hMm hMid
  obtain ⟨Ξ', hΞ', hΞ'm, hΞ'E, hΞ'off⟩ :=
    exists_rectConjugation_aux hE hmaps hinj hder hab hopen hN hNm hNid
  refine ⟨Ξ, Ξ', hΞ, hΞ', hΞm, hΞ'm, fun p hp => ?_, fun p hp => ?_, hΞE, hΞoff⟩
  · by_cases hpE : p ∈ E '' bandRect
    · obtain ⟨q, hq, rfl⟩ := hpE
      rw [hΞE q hq, hΞ'E _ (hMm hq), hNM q hq]
    · rw [hΞoff p hp hpE, hΞ'off p hp hpE]
  · by_cases hpE : p ∈ E '' bandRect
    · obtain ⟨q, hq, rfl⟩ := hpE
      rw [hΞ'E q hq, hΞE _ (hNm hq), hMN q hq]
    · rw [hΞ'off p hp hpE, hΞoff p hp hpE]

/-- **A rescaling of the rectangle near the end `t = 0`.**  For `κ ≥ 1` and `ρ < xb < 1`
there is a diffeomorphism `M` of the rectangle (inverse `N`), acting on the first variable only,
which is the identity where `t ≥ xb` and multiplies the first variable by `κ` where
`t ≤ ρ / κ`.  Its inverse is `N (y, s) = ((1 - β y) * y / κ + β y * y, s)` for a smooth step
`β` from `0` on `[0, ρ]` to `1` on `[xb, 1]`. -/
theorem exists_rectRescaling {κ ρ xb : ℝ} (hκ : 1 ≤ κ) (hρ : ρ < xb) (hxb : xb < 1) :
    ∃ M N : ℝ × ℝ → ℝ × ℝ, ContDiffOn ℝ ∞ M bandRect ∧ ContDiffOn ℝ ∞ N bandRect ∧
      MapsTo M bandRect bandRect ∧ MapsTo N bandRect bandRect ∧
      (∀ p ∈ bandRect, N (M p) = p) ∧ (∀ p ∈ bandRect, M (N p) = p) ∧
      (∀ p ∈ bandRect, xb ≤ p.1 → M p = p) ∧
      ∀ y ∈ Icc (0 : ℝ) ρ, ∀ s ∈ Icc (-1 : ℝ) 1, M (y / κ, s) = (y, s) := by
  have hκ0 : 0 < κ := lt_of_lt_of_le one_pos hκ
  have hd : 0 < xb - ρ := sub_pos.2 hρ
  have hκ1 : 0 ≤ 1 - 1 / κ := by
    rw [sub_nonneg, div_le_one hκ0]
    exact hκ
  -- the step, the factor and the inverse rescaling of the first variable
  let β : ℝ → ℝ := fun y => Real.smoothTransition ((y - ρ) / (xb - ρ))
  let g : ℝ → ℝ := fun y => 1 / κ + β y * (1 - 1 / κ)
  let ν : ℝ → ℝ := fun y => y * g y
  have hβs : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hβm : Monotone β := fun y y' h =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hd.le)
  have hβ0 : ∀ y, y ≤ ρ → β y = 0 := fun y hy =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
  have hβ1 : ∀ y, xb ≤ y → β y = 1 := fun y hy =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hd]; linarith)
  have hβle : ∀ y, β y ≤ 1 := fun y => Real.smoothTransition.le_one _
  have hβnn : ∀ y, 0 ≤ β y := fun y => Real.smoothTransition.nonneg _
  have hgm : Monotone g := fun y y' h =>
    add_le_add_right (mul_le_mul_of_nonneg_right (hβm h) hκ1) _
  have hgpos : ∀ y, 0 < g y := fun y =>
    add_pos_of_pos_of_nonneg (one_div_pos.2 hκ0) (mul_nonneg (hβnn y) hκ1)
  have hgle : ∀ y, g y ≤ 1 := by
    intro y
    have := mul_le_mul_of_nonneg_right (hβle y) hκ1
    show 1 / κ + β y * (1 - 1 / κ) ≤ 1
    linarith
  have hgs : ContDiff ℝ ∞ g := contDiff_const.add (hβs.mul contDiff_const)
  have hνs : ContDiff ℝ ∞ ν := contDiff_id.mul hgs
  have hνmono : StrictMonoOn ν (Ici 0) := by
    intro y hy y' _ hlt
    calc y * g y ≤ y * g y' := mul_le_mul_of_nonneg_left (hgm hlt.le) hy
      _ < y' * g y' := mul_lt_mul_of_pos_right hlt (hgpos y')
  have hνmem : ∀ y ∈ Icc (0 : ℝ) 1, ν y ∈ Icc (0 : ℝ) 1 := by
    intro y hy
    refine ⟨mul_nonneg hy.1 (hgpos y).le, ?_⟩
    calc y * g y ≤ y * 1 := mul_le_mul_of_nonneg_left (hgle y) hy.1
      _ ≤ 1 := by rw [mul_one]; exact hy.2
  have hν0 : ν 0 = 0 := zero_mul _
  have hν1 : ν 1 = 1 := by
    show 1 * (1 / κ + β 1 * (1 - 1 / κ)) = 1
    rw [hβ1 1 hxb.le]
    ring
  have hνsurj : ∀ z ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, ν y = z := by
    intro z hz
    have h := intermediate_value_Icc zero_le_one hνs.continuous.continuousOn
    rw [hν0, hν1] at h
    exact h hz
  have hνder : ∀ y, 0 ≤ y → ∃ d, 0 < d ∧ HasDerivAt ν d y := by
    intro y hy
    have hβd : HasDerivAt β (deriv β y) y :=
      (hβs.differentiable (by simp) y).hasDerivAt
    have hgd : HasDerivAt g (deriv β y * (1 - 1 / κ)) y :=
      (hβd.mul_const (1 - 1 / κ)).const_add (1 / κ)
    refine ⟨1 * g y + y * (deriv β y * (1 - 1 / κ)), ?_, (hasDerivAt_id y).mul hgd⟩
    have h1 : 0 ≤ deriv β y := hβm.deriv_nonneg
    have h2 := hgpos y
    have h3 : 0 ≤ y * (deriv β y * (1 - 1 / κ)) := mul_nonneg hy (mul_nonneg h1 hκ1)
    linarith
  -- the inverse rescaling of the rectangle
  let N : ℝ × ℝ → ℝ × ℝ := fun p => (ν p.1, p.2)
  have hNs : ContDiff ℝ ∞ N := (hνs.comp contDiff_fst).prodMk contDiff_snd
  have hNm : MapsTo N bandRect bandRect := fun p hp => ⟨hνmem p.1 hp.1, hp.2⟩
  have hNbij : BijOn N bandRect bandRect := by
    refine ⟨hNm, ?_, ?_⟩
    · intro p hp q hq hpq
      have h1 : (N p).1 = (N q).1 := congrArg Prod.fst hpq
      have h2 : (N p).2 = (N q).2 := congrArg Prod.snd hpq
      exact Prod.ext (hνmono.injOn hp.1.1 hq.1.1 h1) h2
    · intro q hq
      obtain ⟨y, hy, hyq⟩ := hνsurj q.1 hq.1
      exact ⟨(y, q.2), ⟨hy, hq.2⟩, Prod.ext hyq rfl⟩
  have hNder : ∀ p ∈ bandRect, Injective (fderivWithin ℝ N bandRect p) := by
    intro p hp
    obtain ⟨d, hd0, hdν⟩ := hνder p.1 hp.1.1
    have hN' : HasFDerivAt N
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d).prodMap
          (ContinuousLinearMap.id ℝ ℝ)) p :=
      HasFDerivAt.prodMap p hdν.hasFDerivAt (hasFDerivAt_id p.2)
    rw [hN'.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_bandRect p hp)]
    intro u v huv
    have h1 : u.1 * d = v.1 * d := by simpa using congrArg Prod.fst huv
    have h2 : u.2 = v.2 := by simpa using congrArg Prod.snd huv
    exact Prod.ext (mul_right_cancel₀ hd0.ne' h1) h2
  obtain ⟨M, hMs, hMm, hMN, hNM⟩ :=
    exists_contDiffOn_rect_inverse hNs.contDiffOn hNbij hNder
  refine ⟨M, N, hMs, hNs.contDiffOn, hMm, hNm, hNM, hMN, fun p hp hpb => ?_,
    fun y hy s hs => ?_⟩
  · have hNp : N p = p := by
      show (p.1 * (1 / κ + β p.1 * (1 - 1 / κ)), p.2) = p
      rw [hβ1 p.1 hpb]
      exact Prod.ext (by ring) rfl
    have h := hMN p hp
    rwa [hNp] at h
  · have hmem : ((y, s) : ℝ × ℝ) ∈ bandRect := ⟨⟨hy.1, by linarith [hy.2]⟩, hs⟩
    have hNy : N (y, s) = (y / κ, s) := by
      show (y * (1 / κ + β y * (1 - 1 / κ)), s) = (y / κ, s)
      rw [hβ0 y hy.2]
      exact Prod.ext (by ring) rfl
    have h := hMN (y, s) hmem
    rwa [hNy] at h

/-- **Normal form of an embedded strand in a rectangle, from a normal form in a collar of the
end.**  Let `E` be an embedding of the rectangle into itself, smooth on the closed rectangle with
injective derivative, which maps the end `t = 0` into the end `t = 0` and fixes its two corners,
does not reach the end `t = 1`, and whose image is a neighbourhood in the rectangle of the
images of the points with `0 < t < 1`.  Let `Θ₀` be a diffeomorphism of the rectangle (inverse
`Θ₀'`) with `Θ₀ (t, s) = E (lam * t, s)` for `t ≤ 1/4`, where `0 < lam ≤ 1`, and `Θ₀ = id`
where `t ≥ 1/2`.  For `1/8 ≤ ρ < 1` there is a diffeomorphism `Θ` of the rectangle, preserving
the two ends, with `Θ (t, s) = E (8 ρ t, s)` for `t ≤ 1/8`, which fixes the points with
`t ≥ 1/2` outside the image of `E`: `Θ = Θ₀ ∘ Ξ`, with `Ξ` the conjugate by `Θ₀⁻¹ ∘ E` of a
rescaling of the first variable by `8 ρ / lam` near the end. -/
theorem exists_rect_normalForm_of_endCollar {E : ℝ × ℝ → ℝ × ℝ}
    (hE : ContDiffOn ℝ ∞ E bandRect) (hmaps : MapsTo E bandRect bandRect)
    (hinj : InjOn E bandRect)
    (hder : ∀ p ∈ bandRect, Injective (fderivWithin ℝ E bandRect p))
    (h0 : ∀ s ∈ Icc (-1 : ℝ) 1, (E (0, s)).1 = 0)
    (hlt : ∀ p ∈ bandRect, (E p).1 < 1)
    (hopen : ∀ p ∈ bandRect, 0 < p.1 → p.1 < 1 → E '' bandRect ∈ 𝓝[bandRect] (E p))
    {lam : ℝ} {Θ₀ Θ₀' : ℝ × ℝ → ℝ × ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hΘ₀ : ContDiffOn ℝ ∞ Θ₀ bandRect) (hΘ₀' : ContDiffOn ℝ ∞ Θ₀' bandRect)
    (hΘ₀m : MapsTo Θ₀ bandRect bandRect) (hΘ₀'m : MapsTo Θ₀' bandRect bandRect)
    (hinv : ∀ p ∈ bandRect, Θ₀' (Θ₀ p) = p) (hinv' : ∀ p ∈ bandRect, Θ₀ (Θ₀' p) = p)
    (hcollar : ∀ t ∈ Icc (0 : ℝ) (1 / 4), ∀ s ∈ Icc (-1 : ℝ) 1, Θ₀ (t, s) = E (lam * t, s))
    (hΘ₀id : ∀ p ∈ bandRect, 1 / 2 ≤ p.1 → Θ₀ p = p) (hc1 : E (0, -1) = (0, -1))
    (hc2 : E (0, 1) = (0, 1)) {ρ : ℝ} (hρ : 1 / 8 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ Θ : ℝ × ℝ → ℝ × ℝ, ContDiffOn ℝ ∞ Θ bandRect ∧ BijOn Θ bandRect bandRect ∧
      (∀ p ∈ bandRect, Injective (fderivWithin ℝ Θ bandRect p)) ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 8), ∀ s ∈ Icc (-1 : ℝ) 1, Θ (t, s) = E (8 * ρ * t, s)) ∧
      (∀ p ∈ bandRect, 1 / 2 ≤ p.1 → p ∉ E '' bandRect → Θ p = p) ∧
      ∀ p ∈ bandRect, ((Θ p).1 = 0 ↔ p.1 = 0) ∧ ((Θ p).1 = 1 ↔ p.1 = 1) := by
  -- the embedding seen through the collar: the identity up to a scaling near the end
  let E' : ℝ × ℝ → ℝ × ℝ := Θ₀' ∘ E
  have hE' : ContDiffOn ℝ ∞ E' bandRect := hΘ₀'.comp hE hmaps
  have hE'm : MapsTo E' bandRect bandRect := fun p hp => hΘ₀'m (hmaps hp)
  have hE'inj : InjOn E' bandRect := by
    intro p hp q hq hpq
    have h := congrArg Θ₀ hpq
    rw [show E' p = Θ₀' (E p) from rfl, show E' q = Θ₀' (E q) from rfl, hinv' _ (hmaps hp),
      hinv' _ (hmaps hq)] at h
    exact hinj hp hq h
  have hE'der : ∀ p ∈ bandRect, Injective (fderivWithin ℝ E' bandRect p) := by
    intro p hp
    have h1 : fderivWithin ℝ E' bandRect p =
        (fderivWithin ℝ Θ₀' bandRect (E p)).comp (fderivWithin ℝ E bandRect p) :=
      fderivWithin_comp p ((hΘ₀'.differentiableOn (by simp)) (E p) (hmaps hp))
        ((hE.differentiableOn (by simp)) p hp) hmaps (uniqueDiffOn_bandRect p hp)
    rw [h1]
    exact (injective_fderivWithin_of_leftInverse hΘ₀' hΘ₀ hΘ₀'m hinv'
      (hmaps hp)).comp (hder p hp)
  have hE'collar : ∀ x ∈ Icc (0 : ℝ) (lam / 4), ∀ s ∈ Icc (-1 : ℝ) 1,
      E' (x, s) = (x / lam, s) := by
    intro x hx s hs
    have hx' : x / lam ∈ Icc (0 : ℝ) (1 / 4) :=
      ⟨div_nonneg hx.1 hlam.le, by rw [div_le_iff₀ hlam]; linarith [hx.2]⟩
    have hmem : ((x / lam, s) : ℝ × ℝ) ∈ bandRect := ⟨⟨hx'.1, by linarith [hx'.2]⟩, hs⟩
    have h := hcollar (x / lam) hx' s hs
    rw [mul_div_cancel₀ x hlam.ne'] at h
    show Θ₀' (E (x, s)) = (x / lam, s)
    rw [← h, hinv _ hmem]
  -- the two levels between which the rescaling is cut off
  set xb : ℝ := (2 * ρ + 1) / 3 with hxb
  set xa : ℝ := (ρ + 2) / 3 with hxa
  have hρxb : ρ < xb := by rw [hxb]; linarith
  have hxbxa : xb < xa := by rw [hxb, hxa]; linarith
  have hxa1 : xa < 1 := by rw [hxa]; linarith
  have hE'open : ∀ p ∈ bandRect, p.1 < xa → E' '' bandRect ∈ 𝓝[bandRect] (E' p) := by
    intro p hp hpa
    rcases hp.1.1.eq_or_lt with hp0 | hp0
    · -- at the end the image contains the collar
      have hpe : p = (0, p.2) := Prod.ext hp0.symm rfl
      have hEp : E' p = (0, p.2) := by
        rw [hpe]
        have := hE'collar 0 ⟨le_rfl, by positivity⟩ p.2 hp.2
        rwa [zero_div] at this
      rw [hEp]
      have hnh : {q : ℝ × ℝ | q.1 < 1 / 4} ∈ 𝓝 ((0, p.2) : ℝ × ℝ) :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds (by norm_num)
      refine mem_of_superset (inter_mem_nhdsWithin _ hnh) ?_
      rintro q ⟨hq, hq4⟩
      have hq4' : q.1 < 1 / 4 := hq4
      refine ⟨(lam * q.1, q.2), ⟨⟨mul_nonneg hlam.le hq.1.1, ?_⟩, hq.2⟩, ?_⟩
      · nlinarith [hq.1.1]
      · rw [hE'collar (lam * q.1) ⟨mul_nonneg hlam.le hq.1.1, by nlinarith [hq.1.1]⟩ q.2 hq.2,
          mul_div_cancel_left₀ q.1 hlam.ne']
    · -- elsewhere the collar diffeomorphism carries the neighbourhood over
      have hEp : Θ₀ (E' p) = E p := hinv' _ (hmaps hp)
      have htend : Tendsto Θ₀ (𝓝[bandRect] (E' p)) (𝓝[bandRect] (E p)) := by
        have h := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Θ₀
          (hΘ₀.continuousOn (E' p) (hE'm hp)) (eventually_mem_nhdsWithin.mono hΘ₀m)
        rwa [hEp] at h
      have hpre := htend (hopen p hp hp0 (lt_trans hpa hxa1))
      refine mem_of_superset (inter_mem self_mem_nhdsWithin hpre) ?_
      rintro y ⟨hy, q, hq, hqy⟩
      refine ⟨q, hq, ?_⟩
      show Θ₀' (E q) = y
      rw [hqy, hinv y hy]
  -- the rescaling, and its conjugate by the embedding
  have hκ : 1 ≤ 8 * ρ / lam := by
    rw [le_div_iff₀ hlam]
    linarith
  obtain ⟨M, N, hM, hN, hMm, hNm, hNM, hMN, hMid, hMκ⟩ :=
    exists_rectRescaling hκ hρxb (lt_trans hxbxa hxa1)
  obtain ⟨Ξ, Ξ', hΞ, hΞ', hΞm, hΞ'm, hΞinv, hΞinv', hΞE, hΞoff⟩ :=
    exists_rectConjugation hE' hE'm hE'inj hE'der hxbxa hE'open hM hN hMm hNm hNM hMN hMid
  -- the normal form and its properties
  have hΘs : ContDiffOn ℝ ∞ (Θ₀ ∘ Ξ) bandRect := hΘ₀.comp hΞ hΞm
  have hΘ's : ContDiffOn ℝ ∞ (Ξ' ∘ Θ₀') bandRect := hΞ'.comp hΘ₀' hΘ₀'m
  have hΘm : MapsTo (Θ₀ ∘ Ξ) bandRect bandRect := fun p hp => hΘ₀m (hΞm hp)
  have hΘ'm : MapsTo (Ξ' ∘ Θ₀') bandRect bandRect := fun p hp => hΞ'm (hΘ₀'m hp)
  have hl : ∀ p ∈ bandRect, (Ξ' ∘ Θ₀') ((Θ₀ ∘ Ξ) p) = p := by
    intro p hp
    show Ξ' (Θ₀' (Θ₀ (Ξ p))) = p
    rw [hinv _ (hΞm hp), hΞinv p hp]
  have hr : ∀ p ∈ bandRect, (Θ₀ ∘ Ξ) ((Ξ' ∘ Θ₀') p) = p := by
    intro p hp
    show Θ₀ (Ξ (Ξ' (Θ₀' p))) = p
    rw [hΞinv' _ (hΘ₀'m hp), hinv' p hp]
  have hbij : BijOn (Θ₀ ∘ Ξ) bandRect bandRect :=
    InvOn.bijOn ⟨fun p hp => hl p hp, fun p hp => hr p hp⟩ hΘm hΘ'm
  have hformula : ∀ t ∈ Icc (0 : ℝ) (1 / 8), ∀ s ∈ Icc (-1 : ℝ) 1,
      (Θ₀ ∘ Ξ) (t, s) = E (8 * ρ * t, s) := by
    intro t ht s hs
    have hρ0 : 0 < ρ := by linarith
    have hnn : 0 ≤ 8 * ρ * t := mul_nonneg (mul_nonneg (by norm_num) hρ0.le) ht.1
    have hq : ((lam * t, s) : ℝ × ℝ) ∈ bandRect :=
      ⟨⟨mul_nonneg hlam.le ht.1, by nlinarith [ht.1, ht.2]⟩, hs⟩
    have hEq : E' (lam * t, s) = (t, s) := by
      rw [hE'collar (lam * t) ⟨mul_nonneg hlam.le ht.1, by nlinarith [ht.1, ht.2]⟩ s hs,
        mul_div_cancel_left₀ t hlam.ne']
    have hMq : M (lam * t, s) = (8 * ρ * t, s) := by
      have h := hMκ (8 * ρ * t) ⟨hnn, by nlinarith [ht.1, ht.2]⟩ s hs
      have e : 8 * ρ * t / (8 * ρ / lam) = lam * t := by
        field_simp
      rwa [e] at h
    have hmem : ((8 * ρ * t, s) : ℝ × ℝ) ∈ bandRect :=
      ⟨⟨hnn, by nlinarith [ht.1, ht.2]⟩, hs⟩
    show Θ₀ (Ξ (t, s)) = E (8 * ρ * t, s)
    rw [← hEq, hΞE _ hq, hMq]
    exact hinv' _ (hmaps hmem)
  have hfix : ∀ p ∈ bandRect, 1 / 2 ≤ p.1 → p ∉ E '' bandRect → (Θ₀ ∘ Ξ) p = p := by
    intro p hp hp2 hpE
    have hpE' : p ∉ E' '' bandRect := by
      rintro ⟨q, hq, hqp⟩
      apply hpE
      refine ⟨q, hq, ?_⟩
      have h := congrArg Θ₀ hqp
      rw [show E' q = Θ₀' (E q) from rfl, hinv' _ (hmaps hq), hΘ₀id p hp hp2] at h
      exact h
    show Θ₀ (Ξ p) = p
    rw [hΞoff p hp hpE', hΘ₀id p hp hp2]
  have hend1 : ∀ p ∈ bandRect, p.1 = 1 → (Θ₀ ∘ Ξ) p = p := by
    intro p hp hp1
    refine hfix p hp (by rw [hp1]; norm_num) ?_
    rintro ⟨q, hq, hqp⟩
    have := hlt q hq
    rw [hqp, hp1] at this
    exact lt_irrefl _ this
  refine ⟨Θ₀ ∘ Ξ, hΘs, hbij, fun p hp =>
    injective_fderivWithin_of_leftInverse hΘs hΘ's hΘm hl hp, hformula, hfix,
    fun p hp => ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩⟩
  · -- a point sent to the end `t = 0` is the parameter of a point of that end
    have hcont : ContinuousOn (fun s : ℝ => (E (0, s)).2) (Icc (-1 : ℝ) 1) := by
      have h1 : ContinuousOn (fun s : ℝ => E (0, s)) (Icc (-1 : ℝ) 1) :=
        hE.continuousOn.comp (by fun_prop) fun s hs => ⟨⟨le_rfl, zero_le_one⟩, hs⟩
      exact continuous_snd.comp_continuousOn h1
    have hivt := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hcont
    rw [hc1, hc2] at hivt
    obtain ⟨s, hs, hsE⟩ := hivt (hΘm hp).2
    have hmem : ((0, s) : ℝ × ℝ) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, hs⟩
    have h1 : (Θ₀ ∘ Ξ) (0, s) = (Θ₀ ∘ Ξ) p := by
      rw [hformula 0 ⟨le_rfl, by norm_num⟩ s hs, mul_zero]
      exact Prod.ext ((h0 s hs).trans h.symm) hsE
    rw [← hbij.injOn hmem hp h1]
  · have hpe : p = (0, p.2) := Prod.ext h rfl
    rw [hpe, hformula 0 ⟨le_rfl, by norm_num⟩ p.2 hp.2, mul_zero]
    exact h0 p.2 hp.2
  · have h1 : (Θ₀ ∘ Ξ) ((Θ₀ ∘ Ξ) p) = (Θ₀ ∘ Ξ) p := hend1 _ (hΘm hp) h
    rw [← hbij.injOn (hΘm hp) hp h1]
    exact h
  · rw [hend1 p hp h]
    exact h

/-- **Normal form of an embedded strand in a rectangle.**  Let `E` be an embedding of the
rectangle into itself, smooth on the closed rectangle with injective derivative, which maps the
end `t = 0` into the end `t = 0`, upwards, does not reach the end `t = 1`, and whose image is a
neighbourhood in the rectangle of the images of the points with `0 < t < 1`.  For
`1/8 ≤ ρ < 1` there is a diffeomorphism `Θ` of the rectangle, preserving the two ends, with
`Θ (t, s) = E (8 ρ t, s)` for `t ≤ 1/8`, which fixes the points with `t ≥ 1/2` outside the image
of `E`. -/
theorem exists_rect_normalForm {E : ℝ × ℝ → ℝ × ℝ} (hE : ContDiffOn ℝ ∞ E bandRect)
    (hmaps : MapsTo E bandRect bandRect) (hinj : InjOn E bandRect)
    (hder : ∀ p ∈ bandRect, Injective (fderivWithin ℝ E bandRect p))
    (h0 : ∀ s ∈ Icc (-1 : ℝ) 1, (E (0, s)).1 = 0)
    (hmono : StrictMonoOn (fun s => (E (0, s)).2) (Icc (-1) 1))
    (hlt : ∀ p ∈ bandRect, (E p).1 < 1)
    (hopen : ∀ p ∈ bandRect, 0 < p.1 → p.1 < 1 → E '' bandRect ∈ 𝓝[bandRect] (E p))
    {ρ : ℝ} (hρ : 1 / 8 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ Θ : ℝ × ℝ → ℝ × ℝ, ContDiffOn ℝ ∞ Θ bandRect ∧ BijOn Θ bandRect bandRect ∧
      (∀ p ∈ bandRect, Injective (fderivWithin ℝ Θ bandRect p)) ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 8), ∀ s ∈ Icc (-1 : ℝ) 1, Θ (t, s) = E (8 * ρ * t, s)) ∧
      (∀ p ∈ bandRect, 1 / 2 ≤ p.1 → p ∉ E '' bandRect → Θ p = p) ∧
      ∀ p ∈ bandRect, ((Θ p).1 = 0 ↔ p.1 = 0) ∧ ((Θ p).1 = 1 ↔ p.1 = 1) := by
  obtain ⟨lam, Θ₀, Θ₀', hlam, hlam1, hΘ₀, hΘ₀', hΘ₀m, hΘ₀'m, hinv, hinv', hcollar, hΘ₀id, hc1,
    hc2⟩ := exists_endCollar_diffeo hE hmaps hinj hder h0 hmono hopen
  exact exists_rect_normalForm_of_endCollar hE hmaps hinj hder h0 hlt hopen hlam hlam1 hΘ₀ hΘ₀'
    hΘ₀m hΘ₀'m hinv hinv' hcollar hΘ₀id hc1 hc2 hρ hρ1

end Skein
