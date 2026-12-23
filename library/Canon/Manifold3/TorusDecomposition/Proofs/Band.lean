/-
Straightening the collar of a level of a product.
-/
import Canon.Other.Proofs.Lemmas.Topology.Shrinking
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Straightening a collar in a product

A collar of a level of a product with the line is put in the place of the product coordinates near
that level by a homeomorphism that is the identity away from a band: the two parts of the product
beside the level are squeezed along the collar off a smaller collar, and the gap is filled by the
collar, turned by a family of motions of the level. No uniqueness of collars is used.

## Main results

* `NormalSurfaces.TorusIsotopy.exists_homeomorph_straighten`
-/

noncomputable section

open Set Function Topology

namespace NormalSurfaces.TorusIsotopy

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {d : Y × ℝ → Y × ℝ}

/-- The line squeezed off the lower quarter. -/
private theorem exists_squeeze_line :
    ∃ k : ℝ ≃ₜ ℝ, StrictMono k ∧ k 0 = 1 / 4 ∧ ∀ t, t ∉ Icc (-1 : ℝ) 1 → k t = t := by
  set k : ℝ → ℝ := fun t => t + 1 / 4 * max 0 (1 - |t|) with hk
  have hc : Continuous k := by fun_prop
  have hfix : ∀ t, t ∉ Icc (-1 : ℝ) 1 → k t = t := fun t ht => by
    have : 1 ≤ |t| := not_lt.1 fun h => ht ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩
    simp [hk, this]
  have hmono : StrictMono k := fun a b hab => by
    have h1 := abs_max_sub_max_le_abs (1 - |a|) (1 - |b|) 0
    rw [max_comm (1 - |a|), max_comm (1 - |b|), sub_sub_sub_cancel_left] at h1
    have h2 := (abs_le.1 (h1.trans (abs_abs_sub_abs_le_abs_sub b a))).2
    rw [abs_of_pos (sub_pos.2 hab)] at h2
    simp only [hk]
    linarith
  have hsurj : Surjective k := fun y => by
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc
      (show min y (-2) ≤ max y 2 from (min_le_left _ _).trans (le_max_left _ _)) hc.continuousOn
      (show y ∈ Icc (k (min y (-2))) (k (max y 2)) by
        rw [hfix _ fun hm => by linarith [hm.1, min_le_right y (-2 : ℝ)],
          hfix _ fun hm => by linarith [hm.2, le_max_right y (2 : ℝ)]]
        exact ⟨min_le_left _ _, le_max_left _ _⟩)
    exact ⟨x, hx⟩
  refine ⟨(hmono.orderIsoOfSurjective k hsurj).toHomeomorph, hmono, ?_, hfix⟩
  show k 0 = 1 / 4
  simp [hk]

/-- The part of a product above a level squeezed off a collar of the level. -/
private theorem exists_side (hd : IsOpenEmbedding d) (hd0 : ∀ y, d (y, 0) = (y, 0))
    (hband : ∀ p, |(d p).2| < 1) (hpos : ∀ p : Y × ℝ, 0 < p.2 → 0 < (d p).2)
    (hneg : ∀ p : Y × ℝ, p.2 < 0 → (d p).2 < 0) :
    ∃ A : Y × ℝ → Y × ℝ, Continuous A ∧ Injective A ∧ (∀ y, A (y, 1 / 4) = d (y, 1 / 4)) ∧
      (∀ y s, 1 ≤ s → A (y, s) = (y, s)) ∧
      A '' {p | 1 / 4 < p.2} = {x | 0 < x.2 ∧ ∀ p : Y × ℝ, |p.2| ≤ 1 / 4 → d p ≠ x} := by
  obtain ⟨k, hk, hk0, hkfix⟩ := exists_squeeze_line
  obtain ⟨P, hPd, hPout⟩ := Canon.exists_homeomorph_extend hd ((Homeomorph.refl Y).prodCongr k)
    (isCompact_univ.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))) fun p hp =>
      Prod.ext rfl (hkfix p.2 fun h => hp ⟨mem_univ _, h⟩)
  have hPd' : ∀ y t, P (d (y, t)) = d (y, k t) := fun y t => hPd (y, t)
  set m : ℝ → ℝ := fun s => min ((4 * s - 1) / 3) s with hm
  have hmmono : StrictMono m := fun a b hab =>
    lt_min ((min_le_left _ _).trans_lt (by linarith)) ((min_le_right _ _).trans_lt hab)
  have hm0 : m (1 / 4) = 0 := by simp [hm]
  refine ⟨fun p => P (p.1, m p.2), P.continuous.comp (continuous_fst.prodMk (by fun_prop)),
    fun p q h => ?_, fun y => ?_, fun y s hs => ?_, Subset.antisymm ?_ ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (P.injective h)
    exact Prod.ext h1 (hmmono.injective h2)
  · show P (y, m (1 / 4)) = _
    rw [hm0, ← hd0, hPd', hk0]
  · show P (y, m s) = _
    rw [show m s = s from min_eq_right (by linarith)]
    refine hPout _ fun ⟨p, _, hp⟩ => ?_
    have := (abs_lt.1 (hband p)).2
    rw [hp] at this
    exact absurd this (not_lt.2 hs)
  · rintro _ ⟨⟨y, s⟩, hs, rfl⟩
    have hms : 0 < m s := hm0 ▸ hmmono hs
    by_cases h : (y, m s) ∈ range d
    · obtain ⟨⟨w, t⟩, ht⟩ := h
      have htpos : 0 < t := by
        rcases lt_trichotomy t 0 with h | rfl | h
        · exact absurd (hneg (w, t) h) (by rw [ht]; exact hms.not_gt)
        · rw [hd0] at ht
          exact absurd (congrArg Prod.snd ht) hms.ne
        · exact h
      have hkt : 1 / 4 < k t := hk0 ▸ hk htpos
      show 0 < (P (y, m s)).2 ∧ ∀ p : Y × ℝ, |p.2| ≤ 1 / 4 → d p ≠ P (y, m s)
      rw [← ht, hPd']
      refine ⟨hpos _ (by linarith), fun p hp he => ?_⟩
      have e := congrArg Prod.snd (hd.injective he)
      have := (abs_le.1 hp).2
      rw [show p.2 = k t from e] at this
      linarith
    · show 0 < (P (y, m s)).2 ∧ ∀ p : Y × ℝ, |p.2| ≤ 1 / 4 → d p ≠ P (y, m s)
      rw [hPout _ fun ⟨p, _, hp⟩ => h ⟨p, hp⟩]
      exact ⟨hms, fun p _ hp => h ⟨p, hp⟩⟩
  · rintro ⟨y, x⟩ ⟨hx, hoff⟩
    suffices hz : ∃ z : Y × ℝ, 0 < z.2 ∧ P z = (y, x) by
      obtain ⟨⟨w, u⟩, (hu : 0 < u), hP⟩ := hz
      refine ⟨(w, max ((3 * u + 1) / 4) u),
        lt_max_of_lt_left (show 1 / 4 < (3 * u + 1) / 4 by linarith [show (0 : ℝ) < u from hu]), ?_⟩
      show P (w, m (max ((3 * u + 1) / 4) u)) = _
      rw [← hP, show m (max ((3 * u + 1) / 4) u) = u by
        rcases le_total u 1 with h | h
        · rw [max_eq_left (by linarith), hm]
          show min _ _ = u
          rw [min_eq_left (by linarith)]
          ring
        · rw [max_eq_right (by linarith), hm]
          exact min_eq_right (by linarith)]
    by_cases h : (y, x) ∈ range d
    · obtain ⟨⟨w, t⟩, ht⟩ := h
      have htpos : 1 / 4 < t := by
        by_contra hle
        rcases lt_trichotomy t 0 with h | rfl | h
        · have hn := hneg (w, t) h
          rw [ht] at hn
          exact hx.not_gt hn
        · exact hoff (w, 0) (by norm_num) ht
        · exact hoff (w, t) (by rw [abs_of_pos h]; exact not_lt.1 hle) ht
      refine ⟨d (w, k.symm t), hpos _ ?_, by rw [hPd', k.apply_symm_apply, ht]⟩
      refine hk.lt_iff_lt.1 ?_
      rw [k.apply_symm_apply, hk0]
      exact htpos
    · exact ⟨(y, x), hx, hPout _ fun ⟨p, _, hp⟩ => h ⟨p, hp⟩⟩

omit [CompactSpace Y] [T2Space Y] in
/-- A continuous bijection that is the identity away from a compact band is a homeomorphism. -/
private theorem isHomeomorph_of_eq_outside [CompactSpace Y] [T2Space Y] {G : Y × ℝ → Y × ℝ}
    (hc : Continuous G) (hb : Bijective G) (hout : ∀ p : Y × ℝ, 1 ≤ |p.2| → G p = p) :
    IsHomeomorph G := by
  refine isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨hc, fun C hC => ?_, hb⟩
  have hL : IsClosed {p : Y × ℝ | 1 ≤ |p.2|} := isClosed_le continuous_const (by fun_prop)
  have hK : IsCompact (univ ×ˢ Icc (-1 : ℝ) 1 : Set (Y × ℝ)) :=
    isCompact_univ.prod isCompact_Icc
  rw [show G '' C = G '' (C ∩ univ ×ˢ Icc (-1 : ℝ) 1) ∪ C ∩ {p | 1 ≤ |p.2|} by
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      by_cases h : |p.2| ≤ 1
      · exact .inl ⟨p, ⟨hp, trivial, abs_le.1 h⟩, rfl⟩
      · rw [hout p (not_le.1 h).le]
        exact .inr ⟨hp, (not_le.1 h).le⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨hx, hx'⟩)
      · exact ⟨p, hp.1, rfl⟩
      · exact ⟨x, hx, hout x hx'⟩]
  exact ((hK.inter_left hC).image hc).isClosed.union (hC.inter hL)

omit [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] in
/-- A map that turns the middle band by motions of the level and carries the parts beside it onto
what the middle leaves of the two sides is a bijection. -/
private theorem bijective_of_pieces (hd : Injective d) (hd0 : ∀ y, d (y, 0) = (y, 0))
    {β : ℝ → Y → Y} (hβb : ∀ s, Bijective (β s)) {G A B : Y × ℝ → Y × ℝ}
    (hGm : ∀ y s, |s| ≤ 1 / 4 → G (y, s) = d (β s y, s))
    (hGA : ∀ p : Y × ℝ, 1 / 4 < p.2 → G p = A p)
    (hGB : ∀ p : Y × ℝ, p.2 < -(1 / 4) → G p = B p) (hAi : Injective A) (hBi : Injective B)
    (hAim : A '' {p | 1 / 4 < p.2} = {x | 0 < x.2 ∧ ∀ p : Y × ℝ, |p.2| ≤ 1 / 4 → d p ≠ x})
    (hBim : B '' {p | p.2 < -(1 / 4)} = {x | x.2 < 0 ∧ ∀ p : Y × ℝ, |p.2| ≤ 1 / 4 → d p ≠ x}) :
    Bijective G := by
  have hcase : ∀ p : Y × ℝ, |p.2| ≤ 1 / 4 ∨ 1 / 4 < p.2 ∨ p.2 < -(1 / 4) := fun p => by
    rcases le_or_gt |p.2| (1 / 4) with h | h
    · exact .inl h
    · exact .inr ((lt_abs.1 h).imp id lt_neg_of_lt_neg)
  have hAset := fun p (hp : 1 / 4 < p.2) => hAim.subset ⟨p, hp, rfl⟩
  have hBset := fun p (hp : p.2 < -(1 / 4)) => hBim.subset ⟨p, hp, rfl⟩
  refine ⟨fun p q e => ?_, fun x => ?_⟩
  · rcases hcase p with hp | hp | hp <;> rcases hcase q with hq | hq | hq
    · rw [hGm _ _ hp, hGm _ _ hq] at e
      obtain ⟨e1, e2⟩ := Prod.mk.inj (hd e)
      exact Prod.ext ((hβb p.2).1 (by rwa [← e2] at e1)) e2
    · rw [hGm _ _ hp, hGA _ hq] at e
      exact absurd e ((hAset q hq).2 _ hp)
    · rw [hGm _ _ hp, hGB _ hq] at e
      exact absurd e ((hBset q hq).2 _ hp)
    · rw [hGA _ hp, hGm _ _ hq] at e
      exact absurd e.symm ((hAset p hp).2 _ hq)
    · rw [hGA _ hp, hGA _ hq] at e
      exact hAi e
    · rw [hGA _ hp, hGB _ hq] at e
      exact absurd (e ▸ (hAset p hp).1) (hBset q hq).1.not_gt
    · rw [hGB _ hp, hGm _ _ hq] at e
      exact absurd e.symm ((hBset p hp).2 _ hq)
    · rw [hGB _ hp, hGA _ hq] at e
      exact absurd (e ▸ (hBset p hp).1) (hAset q hq).1.not_gt
    · rw [hGB _ hp, hGB _ hq] at e
      exact hBi e
  · by_cases h : ∃ q : Y × ℝ, |q.2| ≤ 1 / 4 ∧ d q = x
    · obtain ⟨⟨y, s⟩, hs, rfl⟩ := h
      obtain ⟨z, rfl⟩ := (hβb s).2 y
      exact ⟨(z, s), hGm z s hs⟩
    push Not at h
    rcases lt_trichotomy x.2 0 with hx | hx | hx
    · obtain ⟨p, hp, hpx⟩ := hBim.symm.subset (show x ∈ _ from ⟨hx, h⟩)
      exact ⟨p, (hGB p hp).trans hpx⟩
    · exact absurd ((hd0 x.1).trans (show (x.1, (0 : ℝ)) = x from Prod.ext rfl hx.symm))
        (h (x.1, 0) (by norm_num))
    · obtain ⟨p, hp, hpx⟩ := hAim.symm.subset (show x ∈ _ from ⟨hx, h⟩)
      exact ⟨p, (hGA p hp).trans hpx⟩

/-- **A collar of a level takes the place of the coordinates near the level**, after a family of
motions of the level that ends at the identity. -/
theorem exists_homeomorph_straighten (hd : IsOpenEmbedding d) (hd0 : ∀ y, d (y, 0) = (y, 0))
    (hband : ∀ p, |(d p).2| < 1) (hpos : ∀ p : Y × ℝ, 0 < p.2 → 0 < (d p).2)
    (hneg : ∀ p : Y × ℝ, p.2 < 0 → (d p).2 < 0) {β : ℝ → Y → Y}
    (hβ : Continuous fun p : ℝ × Y => β p.1 p.2) (hβb : ∀ s, Bijective (β s))
    (hβ1 : ∀ s, 1 / 4 ≤ |s| → β s = id) :
    ∃ G : Y × ℝ ≃ₜ Y × ℝ, (∀ p : Y × ℝ, 1 ≤ |p.2| → G p = p) ∧
      ∀ y s, |s| ≤ 1 / 4 → G (y, s) = d (β s y, s) := by
  classical
  let r : Y × ℝ ≃ₜ Y × ℝ := (Homeomorph.refl Y).prodCongr (Homeomorph.neg ℝ)
  have hr : ∀ p, r (r p) = p := fun p => Prod.ext rfl (neg_neg p.2)
  obtain ⟨A, hAc, hAi, hAq, hA1, hAim⟩ := exists_side hd hd0 hband hpos hneg
  obtain ⟨B, hBc, hBi, hBq, hB1, hBim⟩ := exists_side (d := r ∘ d ∘ r)
    (r.isOpenEmbedding.comp (hd.comp r.isOpenEmbedding))
    (fun y => by simp [r, hd0]) (fun p => by simpa [r] using hband (r p))
    (fun p hp => by simpa [r] using hneg (r p) (by simpa [r] using hp))
    fun p hp => by simpa [r] using hpos (r p) (by simpa [r] using hp)
  let G : Y × ℝ → Y × ℝ := fun p => if 1 / 4 ≤ p.2 then A p else
    if p.2 ≤ -(1 / 4) then r (B (r p)) else d (β p.2 p.1, p.2)
  have hrq : ∀ y : Y, r (y, 1 / 4) = (y, -(1 / 4)) := fun y => rfl
  have hGm : ∀ y s, |s| ≤ 1 / 4 → G (y, s) = d (β s y, s) := fun y s hs => by
    simp only [G]
    split_ifs with h1 h2
    · obtain rfl : s = 1 / 4 := le_antisymm (abs_le.1 hs).2 h1
      rw [hAq, hβ1 _ (by norm_num)]
      rfl
    · obtain rfl : s = -(1 / 4) := le_antisymm h2 (abs_le.1 hs).1
      rw [show r (y, -(1 / 4)) = (y, 1 / 4) by simp [r], hBq, hβ1 _ (by norm_num)]
      simp only [Function.comp_apply, hr, hrq, id]
    · rfl
  have hGA : ∀ p : Y × ℝ, 1 / 4 < p.2 → G p = A p := fun p hp => if_pos hp.le
  have hGB : ∀ p : Y × ℝ, p.2 < -(1 / 4) → G p = r (B (r p)) := fun p hp => by
    simp only [G]
    rw [if_neg (by linarith), if_pos hp.le]
  have hbij : Bijective G := bijective_of_pieces hd.injective hd0 hβb hGm hGA hGB hAi
    (r.injective.comp (hBi.comp r.injective)) hAim (by
      ext x
      refine ⟨?_, fun ⟨hx, h⟩ => ?_⟩
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨h1, h2⟩ := hBim.subset ⟨r p, (show 1 / 4 < -p.2 from lt_neg_of_lt_neg hp), rfl⟩
        exact ⟨neg_lt_zero.2 h1, fun q hq he => h2 (r q) ((abs_neg q.2).trans_le hq)
          (show r (d (r (r q))) = B (r p) by rw [hr, he]; exact hr _)⟩
      · obtain ⟨p, hp, hpx⟩ := hBim.symm.subset (show r x ∈ _ from
          ⟨neg_pos.2 hx, fun q hq he => h (r q) ((abs_neg q.2).trans_le hq) (r.injective he)⟩)
        exact ⟨r p, (show -p.2 < -(1 / 4) from neg_lt_neg hp),
          show r (B (r (r p))) = x by rw [hr, hpx, hr]⟩)
  have hc : Continuous G := by
    refine Continuous.if_le hAc (Continuous.if_le (r.continuous.comp (hBc.comp r.continuous))
      (hd.continuous.comp ((hβ.comp (continuous_snd.prodMk continuous_fst)).prodMk continuous_snd))
      continuous_snd continuous_const fun p hp => ?_) continuous_const continuous_snd fun p hp => ?_
    · show r (B (r p)) = d (β p.2 p.1, p.2)
      rw [show r p = (p.1, 1 / 4) by simp [r, Prod.ext_iff, hp], hBq, hp,
        hβ1 _ (by norm_num)]
      simp only [Function.comp_apply, hr, hrq, id]
    · rw [if_neg (by linarith [hp]), hβ1 _ (by rw [← hp]; norm_num),
        show p = (p.1, 1 / 4) from Prod.ext rfl hp.symm, hAq]
      rfl
  have hout : ∀ p : Y × ℝ, 1 ≤ |p.2| → G p = p := fun p hp => by
    rcases le_abs.1 hp with h | h
    · rw [hGA p (by linarith)]
      exact hA1 p.1 p.2 h
    · rw [hGB p (by linarith), show r p = (p.1, -p.2) from rfl, hB1 _ _ h]
      exact Prod.ext rfl (neg_neg _)
  exact ⟨(isHomeomorph_of_eq_outside hc hbij hout).homeomorph G, hout, hGm⟩

end NormalSurfaces.TorusIsotopy
