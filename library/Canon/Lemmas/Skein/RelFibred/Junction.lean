/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelFibred.Collared
import Canon.Lemmas.Skein.RelFibred.Curves
import Canon.Lemmas.Skein.Relative.EndCollar
import Canon.Lemmas.Skein.Relative.IsoJunctionCollared

/-!
# Two collared parametrisations of a relative framed link

Let the framed points `ξ i` be in standard position with respect to a section `s` and half-plane
charts `χ i` of a surface, and let `(b, a)` and `(b', a')` parametrise the bands of one relative
framed link, the rectangles of both being collared at the charts.  Then `(b', a')` is joined to
`(b, a)`, up to the order of the bands, the direction and the side of the closed bands and the
direction of the rectangles, by a smooth family of parametrised relative framed links with
collared rectangles (`Skein.RelFibred.exists_collared_junction`).  In particular the end of the
family and `(b, a)` have the same germs (`Skein.RelFibred.exists_collared_junction_germs`).

A collared rectangle ends on two different framed points, and its collars are determined by
them.  So two collared rectangles which are the same set agree on their collars, or one of them
agrees there with the other run through backwards
(`Skein.RelFibred.exists_rectFlip_eq_of_isCollared`); the rectangles of a parametrisation can be
run through backwards (`Skein.IsRelLinkParam.rectFlip`), and the family is that of
`Skein.IsRelLinkParam.exists_family_of_collar`.

## Main definitions

* `Skein.KRel.rectFlip r`: the half turn of the rectangle `[0, 1] × [-1, 1]` about its centre,
  or the identity, according to the flag `r`.

## Main results

* `Skein.IsRelLinkParam.rectFlip`: some rectangles of a parametrised relative framed link run
  through backwards.
* `Skein.RelFibred.exists_rectFlip_eq_of_isCollared`: collared rectangles which are the same
  set.
* `Skein.RelFibred.exists_isGermOf_relGerm`: a system which is another one up to the order, the
  directions and the sides of its bands has its germs among those of the other.
* `Skein.RelFibred.exists_collared_junction`, `Skein.RelFibred.exists_collared_junction_germs`:
  the family between two collared parametrisations.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

namespace KRel

/-- The half turn `(s, t) ↦ (1 - s, -t)` of the rectangle `[0, 1] × [-1, 1]` about its centre if
the flag `r` is set, and the identity otherwise. -/
def rectFlip (r : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  if r then (1 - p.1, -p.2) else p

/-- Without the flag the half turn is the identity. -/
@[simp]
theorem rectFlip_false (p : ℝ × ℝ) : rectFlip false p = p := by
  simp [rectFlip]

/-- With the flag the half turn is `(s, t) ↦ (1 - s, -t)`. -/
@[simp]
theorem rectFlip_true (p : ℝ × ℝ) : rectFlip true p = (1 - p.1, -p.2) := by
  simp [rectFlip]

/-- The half turn is an involution. -/
@[simp]
theorem rectFlip_rectFlip (r : Bool) (p : ℝ × ℝ) : rectFlip r (rectFlip r p) = p := by
  cases r <;> simp

/-- The half turn maps the rectangle into itself. -/
theorem rectFlip_mem (r : Bool) {p : ℝ × ℝ} (hp : p ∈ bandRect) : rectFlip r p ∈ bandRect := by
  cases r
  · rwa [rectFlip_false]
  · rw [rectFlip_true]
    exact ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, by linarith [hp.2.2],
      by linarith [hp.2.1]⟩

/-- The half turn exchanges the two ends of the rectangle. -/
theorem rectFlip_fst_eq_iff (r : Bool) (p : ℝ × ℝ) :
    (rectFlip r p).1 = 0 ∨ (rectFlip r p).1 = 1 ↔ p.1 = 0 ∨ p.1 = 1 := by
  cases r
  · rw [rectFlip_false]
  · rw [rectFlip_true]
    constructor
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)

/-- The half turn is smooth. -/
theorem contDiff_rectFlip (r : Bool) : ContDiff ℝ ∞ (rectFlip r) := by
  cases r
  · have h : rectFlip false = id := funext rectFlip_false
    rw [h]
    exact contDiff_id
  · have h : rectFlip true = fun q : ℝ × ℝ => (1 - q.1, -q.2) := funext rectFlip_true
    rw [h]
    exact (contDiff_const.sub contDiff_fst).prodMk contDiff_snd.neg

/-- The half turn has an injective derivative. -/
theorem injective_fderiv_rectFlip (r : Bool) (p : ℝ × ℝ) :
    Injective (fderiv ℝ (rectFlip r) p) := by
  cases r
  · have h : rectFlip false = id := funext rectFlip_false
    rw [h, fderiv_id]
    exact injective_id
  · have h : rectFlip true = fun q : ℝ × ℝ => ((1 : ℝ), (0 : ℝ)) - q := by
      funext q
      rw [rectFlip_true]
      exact Prod.ext rfl (zero_sub _).symm
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => ((1 : ℝ), (0 : ℝ)) - q)
        (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) p := (hasFDerivAt_id p).const_sub _
    rw [h, h2.fderiv]
    exact fun v w hvw => neg_injective hvw

end KRel

variable [T2Space W] [IsManifold I ∞ W] {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {n m n' m' : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
  {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W}

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] in
/-- Rectangles run through backwards sweep out the same set. -/
theorem arcSet_rectFlip (a : Fin m → ℝ × ℝ → W) (r : Fin m → Bool) :
    arcSet (fun j p => a j (rectFlip (r j) p)) = arcSet a := by
  have key : ∀ (j : Fin m) (s t : ℝ), 0 ≤ s → s ≤ 1 → |t| ≤ 1 →
      0 ≤ (rectFlip (r j) (s, t)).1 ∧ (rectFlip (r j) (s, t)).1 ≤ 1 ∧
        |(rectFlip (r j) (s, t)).2| ≤ 1 := by
    intro j s t hs hs' ht
    have h := rectFlip_mem (r j) (p := (s, t)) ⟨⟨hs, hs'⟩, abs_le.1 ht⟩
    exact ⟨h.1.1, h.1.2, abs_le.2 h.2⟩
  ext x
  constructor
  · rintro ⟨j, s, t, hs, hs', ht, rfl⟩
    obtain ⟨h1, h2, h3⟩ := key j s t hs hs' ht
    exact ⟨j, _, _, h1, h2, h3, rfl⟩
  · rintro ⟨j, s, t, hs, hs', ht, rfl⟩
    obtain ⟨h1, h2, h3⟩ := key j s t hs hs' ht
    refine ⟨j, _, _, h1, h2, h3, ?_⟩
    change a j (rectFlip (r j) (rectFlip (r j) (s, t))) = a j (s, t)
    rw [rectFlip_rectFlip]

/-- **Rectangles run through backwards.**  The rectangles of a parametrised relative framed
link, some of them turned by a half turn of the parameter rectangle, parametrise a relative
framed link with the same closed bands. -/
theorem IsRelLinkParam.rectFlip (h : IsRelLinkParam I N ξ b a) (r : Fin m → Bool) :
    IsRelLinkParam I N ξ b fun j p => a j (rectFlip (r j) p) := by
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine h.of_subbands (σ := id) (τ := id) injective_id injective_id h.1.1 (fun i => ?_)
    (fun j => ?_) (fun j p hp => ?_) (fun j => ?_) (fun j p hp => ?_) (fun j p hp => ?_)
    (fun j => ?_) (fun i => ?_)
  · have h1 := h.1.isAnnulusIn_thinBand i one_pos le_rfl
    rwa [thinBand_one] at h1
  · exact (h.2.2.1 j).comp (contDiff_rectFlip (r j)).contMDiff.contMDiffOn fun p hp =>
      rectFlip_mem (r j) hp
  · exact injective_mfderivWithin_comp_of_hasFDerivWithinAt (h.2.2.1 j) uniqueDiffOn_bandRect
      (fun q hq => rectFlip_mem (r j) hq) hp
      ((contDiff_rectFlip (r j)).differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt
      (injective_fderiv_rectFlip (r j) p) (h.2.2.2.1 j _ (rectFlip_mem (r j) hp))
  · intro p hp p' hp' heq
    have h1 := (h.2.2.2.2.1 j j _ (rectFlip_mem (r j) hp) _ (rectFlip_mem (r j) hp') heq).2
    rw [← rectFlip_rectFlip (r j) p, h1, rectFlip_rectFlip]
  · exact ⟨_, rectFlip_mem (r j) hp, rfl⟩
  · rw [(h.2.2.2.2.2.2.1 j _ (rectFlip_mem (r j) hp)).2, rectFlip_fst_eq_iff]
  · obtain ⟨i, i', hii⟩ := h.2.2.2.2.2.2.2.1 j
    cases hr : r j
    · exact ⟨i, i', fun t ht => by simpa using hii t ht⟩
    · refine ⟨i', i, fun t ht => ?_⟩
      have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have h1 := hii (-t) ht'
      simp only [rectFlip_true, sub_zero, sub_self]
      rw [neg_neg] at h1
      exact ⟨h1.2, h1.1⟩
  · obtain ⟨j, hj⟩ := h.2.2.2.2.2.2.2.2 i
    refine ⟨j, ?_⟩
    cases hr : r j
    · simpa using hj
    · simp only [rectFlip_true, sub_zero, sub_self, neg_zero]
      exact hj.symm

namespace RelFibred

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {s : F → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {δ δ' : ℝ}

/-- **Collared rectangles which are the same set.**  Let the framed points be in standard
position, and let `a' j` and `a j₀` be rectangles of two parametrised relative framed links with
collared rectangles.  If the two rectangles are the same set, then on the collars `s ≤ min δ δ'`
and `1 - min δ δ' ≤ s` the rectangle `a' j` is `a j₀`, or it is `a j₀` run through backwards. -/
theorem exists_rectFlip_eq_of_isCollared (hξ : IsFramedPoints I N ξ)
    (hst : IsStandardEnds s ξ χ) (h : IsRelLinkParam I N ξ b a)
    (h' : IsRelLinkParam I N ξ b' a') (hc : IsCollared s χ δ a) (hc' : IsCollared s χ δ' a')
    {j : Fin m'} {j₀ : Fin m} (hj : a' j '' bandRect = a j₀ '' bandRect) :
    ∃ r : Bool, ∀ p ∈ bandRect, p.1 ≤ min δ δ' ∨ 1 - min δ δ' ≤ p.1 →
      a' j p = a j₀ (rectFlip r p) := by
  obtain ⟨hδ, hδ1, hca⟩ := hc
  obtain ⟨hδ', hδ1', hca'⟩ := hc'
  obtain ⟨i, i', hi⟩ := hca' j
  obtain ⟨i₀, i₀', hi₀⟩ := hca j₀
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hneg : ∀ {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 → -t ∈ Icc (-1 : ℝ) 1 := fun ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h0δ : (0 : ℝ) ∈ Icc (0 : ℝ) δ := ⟨le_rfl, hδ.le⟩
  have h0δ' : (0 : ℝ) ∈ Icc (0 : ℝ) δ' := ⟨le_rfl, hδ'.le⟩
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, hz⟩
  have h10 : ((1 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨zero_le_one, le_rfl⟩, hz⟩
  -- the ends of the two rectangles
  have e0 : a' j (0, 0) = ξ i 0 := by
    rw [(hi 0 h0δ' 0 hz).1, neg_zero, ← hst.apply_eq i 0 hz]
  have e1 : a' j (1, 0) = ξ i' 0 := by
    have h1 := (hi 0 h0δ' 0 hz).2
    rw [sub_zero] at h1
    rw [h1, ← hst.apply_eq i' 0 hz]
  have f0 : ∀ t ∈ Icc (-1 : ℝ) 1, a j₀ (0, t) = ξ i₀ (-t) := fun t ht => by
    rw [(hi₀ 0 h0δ t ht).1, ← hst.apply_eq i₀ (-t) (hneg ht)]
  have f1 : ∀ t ∈ Icc (-1 : ℝ) 1, a j₀ (1, t) = ξ i₀' t := fun t ht => by
    have h1 := (hi₀ 0 h0δ t ht).2
    rw [sub_zero] at h1
    rw [h1, ← hst.apply_eq i₀' t ht]
  -- a framed point on which `a' j` ends is one of the two on which `a j₀` ends
  have key : ∀ (i₁ : Fin k) (q : ℝ × ℝ), q ∈ bandRect → a' j q = ξ i₁ 0 →
      i₁ = i₀ ∨ i₁ = i₀' := by
    intro i₁ q hq hq'
    obtain ⟨q₀, hq₀, hq₀'⟩ : a' j q ∈ a j₀ '' bandRect := hj ▸ mem_image_of_mem _ hq
    have hB : a j₀ q₀ ∈ regionBoundary I N := by
      rw [hq₀', hq']
      exact hξ.2.2.2 i₁ 0 hz
    rcases (h.2.2.2.2.2.2.1 j₀ q₀ hq₀).2.1 hB with h0 | h1
    · have h2 : a j₀ q₀ = ξ i₀ (-q₀.2) := by
        rw [← f0 q₀.2 hq₀.2, ← h0]
      exact Or.inl (hξ.2.2.1 i₁ i₀ 0 hz _ (hneg hq₀.2) (hq'.symm.trans (hq₀'.symm.trans h2))).1
    · have h2 : a j₀ q₀ = ξ i₀' q₀.2 := by
        rw [← f1 q₀.2 hq₀.2, ← h1]
      exact Or.inr (hξ.2.2.1 i₁ i₀' 0 hz _ hq₀.2 (hq'.symm.trans (hq₀'.symm.trans h2))).1
  have hne : i ≠ i' := by
    intro hii
    have h1 := (h'.2.2.2.2.1 j j _ h00 _ h10 (e0.trans (hii ▸ e1.symm))).2
    exact zero_ne_one (Prod.mk.inj h1).1
  have hmin : min δ δ' ≤ δ := min_le_left _ _
  have hmin' : min δ δ' ≤ δ' := min_le_right _ _
  rcases key i _ h00 e0 with hi0 | hi0
  · -- the same direction
    have hi1 : i' = i₀' := (key i' _ h10 e1).resolve_left fun h2 => hne (hi0.trans h2.symm)
    subst hi0 hi1
    refine ⟨false, fun p hp hcol => ?_⟩
    rw [rectFlip_false]
    rcases hcol with hcol | hcol
    · exact ((hi p.1 ⟨hp.1.1, hcol.trans hmin'⟩ p.2 hp.2).1).trans
        ((hi₀ p.1 ⟨hp.1.1, hcol.trans hmin⟩ p.2 hp.2).1).symm
    · have h1 := (hi (1 - p.1) ⟨by linarith [hp.1.2], by linarith⟩ p.2 hp.2).2
      have h2 := (hi₀ (1 - p.1) ⟨by linarith [hp.1.2], by linarith⟩ p.2 hp.2).2
      rw [sub_sub_cancel] at h1 h2
      exact h1.trans h2.symm
  · -- opposite directions
    have hi1 : i' = i₀ := (key i' _ h10 e1).resolve_right fun h2 => hne (hi0.trans h2.symm)
    subst hi0 hi1
    refine ⟨true, fun p hp hcol => ?_⟩
    rw [rectFlip_true]
    rcases hcol with hcol | hcol
    · exact ((hi p.1 ⟨hp.1.1, hcol.trans hmin'⟩ p.2 hp.2).1).trans
        ((hi₀ p.1 ⟨hp.1.1, hcol.trans hmin⟩ (-p.2) (hneg hp.2)).2).symm
    · have h1 := (hi (1 - p.1) ⟨by linarith [hp.1.2], by linarith⟩ p.2 hp.2).2
      have h2 := (hi₀ (1 - p.1) ⟨by linarith [hp.1.2], by linarith⟩ (-p.2) (hneg hp.2)).1
      rw [sub_sub_cancel] at h1
      rw [neg_neg] at h2
      exact h1.trans h2.symm

omit [TopologicalSpace H] [TopologicalSpace W] [ChartedSpace H W] [T2Space W]
  [IsManifold I ∞ W] in
/-- **The germs of a system with its bands reordered and reflected.**  Let the closed germs
`β i` be closed germs `b (σ i)` with their two parameters multiplied by nonzero numbers, and let
the rectangles `α j` be rectangles `a (τ j)`, some of them run through backwards.  Then every
parameter of the system `(β, α)` is, as a germ, a parameter of the system `(b, a)`. -/
theorem exists_isGermOf_relGerm {β : Fin n' → ℝ × ℝ → W} {α : Fin m' → ℝ × ℝ → W}
    (σ : Fin n' → Fin n) (τ : Fin m' → Fin m) {κ e : Fin n' → ℝ} (r : Fin m' → Bool)
    (hκ : ∀ i, κ i ≠ 0) (he : ∀ i, e i ≠ 0)
    (hβ : ∀ i p, β i p = b (σ i) (κ i * p.1, e i * p.2))
    (hα : ∀ j, ∀ p ∈ bandRect, α j p = a (τ j) (rectFlip (r j) p)) (x : Fin (n' + m')) {v : ℝ}
    (hv : v ∈ window (relPer n' m') x) :
    ∃ x', ∃ v' ∈ window (relPer n m) x',
      IsGermOf (relGerm β α) (relPer n' m') x v (relGerm b a) x' v' := by
  induction x using Fin.addCases with
  | left i =>
    refine ⟨Fin.castAdd m (σ i), κ i * v, ?_, fun u => κ i * u, fun t => e i * t,
      contDiffAt_const.mul contDiffAt_id, ?_, rfl, contDiffAt_const.mul contDiffAt_id, ?_,
      mul_zero _, Eventually.of_forall fun u => Eventually.of_forall fun t => ?_⟩
    · rw [window_eq_univ (relPer_castAdd _)]
      exact mem_univ _
    · have hd : HasDerivAt (fun u : ℝ => κ i * u) (κ i * 1) v :=
        (hasDerivAt_id v).const_mul (κ i)
      rw [hd.deriv, mul_one]
      exact hκ i
    · have hd : HasDerivAt (fun t : ℝ => e i * t) (e i * 1) 0 :=
        (hasDerivAt_id (0 : ℝ)).const_mul (e i)
      rw [hd.deriv, mul_one]
      exact he i
    · rw [relGerm_castAdd, relGerm_castAdd, hβ i]
  | right j =>
    rw [window_eq_Icc (relPer_natAdd _)] at hv
    have hev : ∀ᶠ u in 𝓝[window (relPer n' m') (Fin.natAdd n' j)] v, ∀ᶠ t in 𝓝 (0 : ℝ),
        ((u, t) : ℝ × ℝ) ∈ bandRect := by
      rw [window_eq_Icc (relPer_natAdd _)]
      filter_upwards [self_mem_nhdsWithin] with u hu
      filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos] with t ht
      exact ⟨hu, ht⟩
    cases hr : r j
    · refine ⟨Fin.natAdd n (τ j), v, ?_, id, id, contDiffAt_id, ?_, rfl, contDiffAt_id, ?_, rfl,
        hev.mono fun u hu => hu.mono fun t ht => ?_⟩
      · rw [window_eq_Icc (relPer_natAdd _)]
        exact hv
      · rw [deriv_id]
        exact one_ne_zero
      · rw [deriv_id]
        exact one_ne_zero
      · rw [relGerm_natAdd, relGerm_natAdd, hα j _ ht, hr, rectFlip_false]
        rfl
    · refine ⟨Fin.natAdd n (τ j), 1 - v, ?_, fun u => 1 - u, fun t => -t,
        contDiffAt_const.sub contDiffAt_id, ?_, rfl, contDiffAt_id.neg, ?_, neg_zero,
        hev.mono fun u hu => hu.mono fun t ht => ?_⟩
      · rw [window_eq_Icc (relPer_natAdd _)]
        exact ⟨by linarith [hv.2], by linarith [hv.1]⟩
      · have hd : HasDerivAt (fun u : ℝ => 1 - u) (-1) v := (hasDerivAt_id v).const_sub 1
        rw [hd.deriv]
        norm_num
      · have hd : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
        rw [hd.deriv]
        norm_num
      · rw [relGerm_natAdd, relGerm_natAdd, hα j _ ht, hr, rectFlip_true]

/-- **The family between two collared parametrisations.**  Let the framed points `ξ i` be in
standard position with respect to the section `s` and the charts `χ i`, and let `(b, a)` and
`(b', a')` parametrise the bands of the same relative framed link, with collared rectangles.
There is a smooth family of parametrised relative framed links `(B u, A u)` with rectangles
collared of one size, from `(b', a')` to `(b, a)` with its bands in another order, each closed
band run through in one of the two directions and with one of its two sides up, and some of the
rectangles run through backwards. -/
theorem exists_collared_junction (hξ : IsFramedPoints I N ξ) (hst : IsStandardEnds s ξ χ)
    (h : IsRelLinkParam I N ξ b a) (h' : IsRelLinkParam I N ξ b' a')
    (hL : bandSet b ∪ arcSet a = bandSet b' ∪ arcSet a') (hc : IsCollared s χ δ a)
    (hc' : IsCollared s χ δ' a') :
    ∃ (δ₁ : ℝ) (σ : Fin n' ≃ Fin n) (τ : Fin m' ≃ Fin m) (κ e : Fin n' → ℝ) (r : Fin m' → Bool)
      (B : ℝ → Fin n' → ℝ × ℝ → W) (A : ℝ → Fin m' → ℝ × ℝ → W),
      (∀ i, (κ i = 1 ∨ κ i = -1) ∧ (e i = 1 ∨ e i = -1)) ∧ IsRelFamily I N ξ B A ∧
      (∀ u, IsCollared s χ δ₁ (A u)) ∧ B 0 = b' ∧ A 0 = a' ∧
      (∀ i p, B 1 i p = b (σ i) (κ i * p.1, e i * p.2)) ∧
      ∀ j, ∀ p ∈ bandRect, A 1 j p = a (τ j) (rectFlip (r j) p) := by
  obtain ⟨-, τ₀, -, hτ₀⟩ := h.exists_equiv_of_set_eq h' hL
  have hδ₀ : 0 < min δ δ' := lt_min hc.1 hc'.1
  have hδ₀1 : min δ δ' < 1 / 2 := (min_le_left _ _).trans_lt hc.2.1
  choose r₀ hr₀ using fun j => exists_rectFlip_eq_of_isCollared hξ hst h h' hc hc' (hτ₀ j)
  -- the first parametrisation with some of its rectangles run through backwards
  have hflip := h.rectFlip fun j₀ => r₀ (τ₀.symm j₀)
  have hLflip : bandSet b ∪ arcSet (fun j₀ p => a j₀ (rectFlip (r₀ (τ₀.symm j₀)) p)) =
      bandSet b' ∪ arcSet a' := by
    rw [arcSet_rectFlip, hL]
  obtain ⟨σ, τ, κ, e, B, A, hsign, hB, hA, hlink, hfix, hB0, hA0, hB1, hA1⟩ :=
    hflip.exists_family_of_collar h' hLflip hδ₀ hδ₀1 fun j => ⟨τ₀ j, fun p hp hcol => by
      rw [hr₀ j p hp hcol, Equiv.symm_apply_apply]⟩
  refine ⟨min δ δ' / 3, σ, τ, κ, e, fun j => r₀ (τ₀.symm (τ j)), B, A, hsign, ⟨hB, hA, hlink⟩,
    fun u => ?_, hB0, hA0, hB1, hA1⟩
  -- the collars do not move
  obtain ⟨hδ', -, hca'⟩ := hc'
  have hmin' : min δ δ' ≤ δ' := min_le_right _ _
  refine ⟨by positivity, by linarith, fun j => ?_⟩
  obtain ⟨i, i', hi⟩ := hca' j
  refine ⟨i, i', fun v hv t ht => ?_⟩
  have hm1 : ((v, t) : ℝ × ℝ) ∈ bandRect := ⟨⟨hv.1, by linarith [hv.2]⟩, ht⟩
  have hm2 : ((1 - v, t) : ℝ × ℝ) ∈ bandRect := ⟨⟨by linarith [hv.2], by linarith [hv.1]⟩, ht⟩
  rw [hfix u j _ hm1 (Or.inl hv.2), hfix u j _ hm2 (Or.inr (by linarith [hv.2]))]
  exact hi v ⟨hv.1, by linarith [hv.2]⟩ t ht

/-- **The family between two collared parametrisations, in terms of germs.**  In the situation
of `Skein.RelFibred.exists_collared_junction` the family `(B u, A u)` of parametrised relative
framed links with collared rectangles starts at `(b', a')`, and its end and `(b, a)` have the
same germs: every parameter of each of the two systems is, as a germ, a parameter of the
other. -/
theorem exists_collared_junction_germs (hξ : IsFramedPoints I N ξ) (hst : IsStandardEnds s ξ χ)
    (h : IsRelLinkParam I N ξ b a) (h' : IsRelLinkParam I N ξ b' a')
    (hL : bandSet b ∪ arcSet a = bandSet b' ∪ arcSet a') (hc : IsCollared s χ δ a)
    (hc' : IsCollared s χ δ' a') :
    ∃ (δ₁ : ℝ) (B : ℝ → Fin n' → ℝ × ℝ → W) (A : ℝ → Fin m' → ℝ × ℝ → W),
      IsRelFamily I N ξ B A ∧ (∀ u, IsCollared s χ δ₁ (A u)) ∧ B 0 = b' ∧ A 0 = a' ∧
      (∀ x, ∀ v ∈ window (relPer n' m') x, ∃ x', ∃ v' ∈ window (relPer n m) x',
        IsGermOf (relGerm (B 1) (A 1)) (relPer n' m') x v (relGerm b a) x' v') ∧
      ∀ x, ∀ v ∈ window (relPer n m) x, ∃ x', ∃ v' ∈ window (relPer n' m') x',
        IsGermOf (relGerm b a) (relPer n m) x v (relGerm (B 1) (A 1)) x' v' := by
  obtain ⟨δ₁, σ, τ, κ, e, r, B, A, hsign, hfam, hcol, hB0, hA0, hB1, hA1⟩ :=
    exists_collared_junction hξ hst h h' hL hc hc'
  have hκ : ∀ i, κ i ≠ 0 := fun i => by rcases (hsign i).1 with h1 | h1 <;> rw [h1] <;> norm_num
  have he : ∀ i, e i ≠ 0 := fun i => by rcases (hsign i).2 with h1 | h1 <;> rw [h1] <;> norm_num
  have hκκ : ∀ i, κ i * κ i = 1 := fun i => by
    rcases (hsign i).1 with h1 | h1 <;> rw [h1] <;> norm_num
  have hee : ∀ i, e i * e i = 1 := fun i => by
    rcases (hsign i).2 with h1 | h1 <;> rw [h1] <;> norm_num
  refine ⟨δ₁, B, A, hfam, hcol, hB0, hA0,
    fun x v hv => exists_isGermOf_relGerm σ τ r hκ he hB1 hA1 x hv,
    fun x v hv => exists_isGermOf_relGerm σ.symm τ.symm (fun j₀ => r (τ.symm j₀))
      (fun i₀ => hκ (σ.symm i₀)) (fun i₀ => he (σ.symm i₀)) (fun i₀ p => ?_)
      (fun j₀ p hp => ?_) x hv⟩
  · rw [hB1, Equiv.apply_symm_apply, ← mul_assoc, hκκ, one_mul, ← mul_assoc, hee, one_mul]
  · rw [hA1 _ _ (rectFlip_mem _ hp), Equiv.apply_symm_apply, rectFlip_rectFlip]

end RelFibred

end Skein
