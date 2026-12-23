/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Relative.IsoComponents
import Canon.Lemmas.Skein.Relative.IsoJunctionAnnulus
import Canon.Lemmas.Skein.Relative.IsoJunctionRect

/-!
# The junction of two parametrisations of a relative framed link

Let `(b, a)` and `(b', a')` be two parametrisations of the bands of one relative framed link `L`.
A narrowing of `L` in the first parametrisation and a narrowing of `L` in the second are two
different links.  This file joins them: there is one smooth family of relative framed links from
the narrowing in the second parametrisation to a set which is a narrowing, in a suitable
parametrisation, of the narrowing in the first one
(`Skein.IsRelLinkParam.exists_relBandIsotopic_junction`).

The closed bands and the rectangles of the two parametrisations correspond to each other
(`Skein.IsRelLinkParam.exists_equiv_of_set_eq`).  Each closed band is moved by the family of
annuli of `Skein.IsBandFamily.exists_annulus_junction`, each rectangle by the rectangles of
`Skein.KRel.junctionMap`; all of them stay inside the bands of `L`, so they stay pairwise
disjoint, inside the region, and keep the ends of the rectangles.

## Main results

* `Skein.IsRelLinkParam.exists_relBandIsotopic_junction`: the junction.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

omit [TopologicalSpace W] in
/-- The set swept out by a family of rectangles is the union of the rectangles. -/
theorem arcSet_eq_iUnion {m : ℕ} (a : Fin m → ℝ × ℝ → W) : arcSet a = ⋃ j, a j '' bandRect := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
    exact ⟨j, (s, t), ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩, rfl⟩
  · rintro ⟨j, p, hp, rfl⟩
    exact ⟨j, p.1, p.2, hp.1.1, hp.1.2, abs_le.2 hp.2, rfl⟩

variable [T2Space W] [IsManifold I ∞ W] {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {n m n' m' : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
  {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W}

/-- Two rectangles of two parametrisations of a relative framed link which are the same set form
a pair of parametrisations of one rectangle which meets the boundary of the region in its two
ends. -/
theorem IsRelLinkParam.isRectPair (h : IsRelLinkParam I N ξ b a)
    (h' : IsRelLinkParam I N ξ b' a') {j : Fin m} {j' : Fin m'}
    (hj : a' j' '' bandRect = a j '' bandRect) :
    IsRectPair I (regionBoundary I N) (a' j') (a j) :=
  ⟨h'.2.2.1 j', h.2.2.1 j, h'.2.2.2.1 j', h.2.2.2.1 j,
    fun p hp p' hp' heq => (h'.2.2.2.2.1 j' j' p hp p' hp' heq).2,
    fun p hp p' hp' heq => (h.2.2.2.2.1 j j p hp p' hp' heq).2, hj,
    fun p hp => (h'.2.2.2.2.2.2.1 j' p hp).2, fun p hp => (h.2.2.2.2.2.2.1 j p hp).2⟩

/-- **The links of the junction.**  Let the rectangles of the parametrisation `(b', a')` of a
relative framed link be, as sets, rectangles of the parametrisation `(b, a)`.  Embedded annuli
inside different closed bands of the link, together with the rectangles of the junction of the
two parametrisations, parametrise a relative framed link. -/
theorem IsRelLinkParam.of_junction (h : IsRelLinkParam I N ξ b a)
    (h' : IsRelLinkParam I N ξ b' a') {σ : Fin n' → Fin n} {τ : Fin m' → Fin m}
    (hσ : Injective σ) (hτ : Injective τ) (hτa : ∀ j, a' j '' bandRect = a (τ j) '' bandRect)
    {β : Fin n' → ℝ × ℝ → W} (hβsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (β i))
    (hβ : ∀ i, IsAnnulusIn I (band b (σ i)) (β i)) {c c' : ℝ} {w w' : ℝ → ℝ} (ht : IsTaper c w)
    (ht' : IsTaper c' w') {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    IsRelLinkParam I N ξ β fun j p =>
      a (τ j) (junctionMap (rectTransition (a (τ j)) (a' j)) w w' x p) := by
  have hP : ∀ j, IsRectPair I (regionBoundary I N) (a' j) (a (τ j)) := fun j =>
    h.isRectPair h' (hτa j)
  refine h.of_subbands hσ hτ hβsm hβ
    (fun j => (hP j).contMDiffOn_comp_junctionMap_of_mem ht ht' hx)
    (fun j p hp => (hP j).injective_mfderivWithin_comp_junctionMap ht ht' hx hp)
    (fun j => (hP j).injOn_comp_junctionMap ht ht' hx)
    (fun j p hp => ⟨_, (hP j).junctionMap_mem ht ht' hx hp, rfl⟩)
    (fun j p hp => (hP j).comp_junctionMap_mem_iff ht ht' hx hp) (fun j => ?_) (fun i => ?_)
  · obtain ⟨i, i', hii⟩ := h'.2.2.2.2.2.2.2.1 j
    refine ⟨i, i', fun t htt => ?_⟩
    show a (τ j) (junctionMap (rectTransition (a (τ j)) (a' j)) w w' x (0, t)) = ξ i (-t) ∧
      a (τ j) (junctionMap (rectTransition (a (τ j)) (a' j)) w w' x (1, t)) = ξ i' t
    rw [(hP j).comp_junctionMap_of_end ht ht' (p := (0, t)) ⟨⟨le_rfl, zero_le_one⟩, htt⟩
        (Or.inl rfl),
      (hP j).comp_junctionMap_of_end ht ht' (p := (1, t)) ⟨⟨zero_le_one, le_rfl⟩, htt⟩
        (Or.inr rfl)]
    exact hii t htt
  · obtain ⟨j, hj⟩ := h'.2.2.2.2.2.2.2.2 i
    refine ⟨j, ?_⟩
    show a (τ j) (junctionMap (rectTransition (a (τ j)) (a' j)) w w' x (0, 0)) = ξ i 0 ∨
      a (τ j) (junctionMap (rectTransition (a (τ j)) (a' j)) w w' x (1, 0)) = ξ i 0
    rw [(hP j).comp_junctionMap_of_end ht ht' (p := (0, 0))
        ⟨⟨le_rfl, zero_le_one⟩, by norm_num⟩ (Or.inl rfl),
      (hP j).comp_junctionMap_of_end ht ht' (p := (1, 0))
        ⟨⟨zero_le_one, le_rfl⟩, by norm_num⟩ (Or.inr rfl)]
    exact hj

/-- **The junction of two parametrisations of a relative framed link.**  Let `(b, a)` and
`(b', a')` parametrise the same relative framed link, and take a taper for each.  There is a
parametrisation `(b₁, a₁)` of the narrowing of `(b, a)` and a taper for it such that the
narrowing of `(b', a')` is joined to the narrowing of `(b₁, a₁)` by an isotopy of bands. -/
theorem IsRelLinkParam.exists_relBandIsotopic_junction (h : IsRelLinkParam I N ξ b a)
    (h' : IsRelLinkParam I N ξ b' a') (hL : bandSet b ∪ arcSet a = bandSet b' ∪ arcSet a')
    {c c' : ℝ} {w w' : ℝ → ℝ} (ht : IsTaper c w) (ht' : IsTaper c' w') :
    ∃ (n₁ m₁ : ℕ) (b₁ : Fin n₁ → ℝ × ℝ → W) (a₁ : Fin m₁ → ℝ × ℝ → W) (c₁ : ℝ) (w₁ : ℝ → ℝ),
      IsRelLinkParam I N ξ b₁ a₁ ∧ bandSet b₁ ∪ arcSet a₁ = narrowSet c w b a ∧ IsTaper c₁ w₁ ∧
      Directed.RelBandIsotopic I N ξ (narrowSet c' w' b' a') (narrowSet c₁ w₁ b₁ a₁) := by
  obtain ⟨σ, τ, hσ, hτ⟩ := h.exists_equiv_of_set_eq h' hL
  have hσ' : ∀ i, band b' i = band b (σ i) := hσ
  have hτ' : ∀ j, a' j '' bandRect = a (τ j) '' bandRect := hτ
  have hP : ∀ j, IsRectPair I (regionBoundary I N) (a' j) (a (τ j)) := fun j =>
    h.isRectPair h' (hτ' j)
  have hφ : ∀ x : ℝ, Real.smoothTransition x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have hφsm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := ⊤)
  -- the annuli of the junction
  have hcc : 0 < c * c' := mul_pos ht.pos ht'.pos
  have hcc1 : c * c' ≤ 1 := mul_le_one₀ ht.le_one ht'.pos.le ht'.le_one
  choose κ e β hκ he hβsm hβann hβ0 hβ1 using fun i =>
    h.1.exists_annulus_junction h'.1 (hσ' i) hcc hcc1 ht'.pos ht'.le_one
  -- the parametrisation of the narrowing of the first parametrisation
  have hpar₁ : IsRelLinkParam I N ξ (fun i => thinBand c b (σ i)) fun j p =>
      a (τ j) (junctionMap (rectTransition (a (τ j)) (a' j)) w (fun _ => 1) 1 p) :=
    h.of_junction h' σ.injective τ.injective hτ'
      (fun i => (h.1.thinBand ht.pos ht.le_one).1 (σ i))
      (fun i => h.1.isAnnulusIn_thinBand (σ i) ht.pos ht.le_one) ht isTaper_one
      ⟨zero_le_one, le_rfl⟩
  have himg : ∀ j, rectTransition (a (τ j)) (a' j) '' bandRect = bandRect := fun j =>
    Subset.antisymm (image_subset_iff.2 fun p hp => (hP j).transition_mem hp)
      (hP j).surjOn_transition
  refine ⟨n', m', fun i => thinBand c b (σ i), fun j p =>
      a (τ j) (junctionMap (rectTransition (a (τ j)) (a' j)) w (fun _ => 1) 1 p), c', w', hpar₁,
    ?_, ht', n', m', fun u i => β i u, fun u j p =>
      a (τ j) (junctionMap (rectTransition (a (τ j)) (a' j)) w w' (Real.smoothTransition u) p),
    hβsm, fun j => (hP j).contMDiffOn_comp_junctionMap ht ht' hφsm hφ, fun u hu => ?_, ?_, ?_⟩
  · -- the set of the new parametrisation
    rw [narrowSet]
    congr 1
    · rw [bandSet_eq_iUnion, bandSet_eq_iUnion]
      exact σ.surjective.iUnion_comp (band (thinBand c b))
    · rw [arcSet_eq_iUnion, arcSet_eq_iUnion]
      have key : ∀ j, (fun p =>
          a (τ j) (junctionMap (rectTransition (a (τ j)) (a' j)) w (fun _ => 1) 1 p)) '' bandRect =
          narrowArc (fun _ => w) a (τ j) '' bandRect := by
        intro j
        have h1 : (fun p =>
            a (τ j) (junctionMap (rectTransition (a (τ j)) (a' j)) w (fun _ => 1) 1 p)) =
            narrowArc (fun _ => w) a (τ j) ∘ rectTransition (a (τ j)) (a' j) := by
          funext p
          rw [junctionMap_one, narrowMap_eq_self (r := fun _ => 1) (p := p) rfl]
          rfl
        rw [h1, image_comp, himg j]
      rw [iUnion_congr key]
      exact τ.surjective.iUnion_comp fun j => narrowArc (fun _ => w) a j '' bandRect
  · -- the links of the family
    exact h.of_junction h' σ.injective τ.injective hτ'
      (fun i => (hβsm i).comp
        (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun p : ℝ × ℝ => (u, p)).contMDiff)
      (fun i => hβann i u hu) ht ht' (hφ u)
  · -- the start
    rw [narrowSet]
    congr 1
    · exact congrArg bandSet (funext fun i => (hβ0 i).symm)
    · rw [arcSet_eq_iUnion, arcSet_eq_iUnion]
      refine iUnion_congr fun j => image_congr fun p hp => ?_
      change a' j (narrowMap w' p) = a (τ j) (junctionMap (rectTransition (a (τ j)) (a' j)) w w'
        (Real.smoothTransition 0) p)
      rw [Real.smoothTransition.zero, junctionMap_zero,
        (hP j).apply_transition (narrowMap_mem ht'.width_pos ht'.width_le_one hp)]
  · -- the end
    rw [narrowSet]
    congr 1
    · rw [bandSet_eq_iUnion, bandSet_eq_iUnion]
      refine iUnion_congr fun i => ?_
      have h1 : thinBand c' (fun i => thinBand c b (σ i)) i = thinBand (c * c') b (σ i) := by
        funext p
        simp [thinBand, widthAffine, mul_assoc]
      change thinBand c' (fun i => thinBand c b (σ i)) i '' (univ ×ˢ Icc (-1 : ℝ) 1) =
        β i 1 '' (univ ×ˢ Icc (-1 : ℝ) 1)
      rw [h1, ← image_strip_comp_sign b (σ i) (c * c') (hκ i) (he i)]
      exact image_congr fun p _ => (hβ1 i p).symm
    · refine congrArg arcSet (funext fun j => funext fun p => ?_)
      change a (τ j) (junctionMap (rectTransition (a (τ j)) (a' j)) w (fun _ => 1) 1
          (narrowMap w' p)) =
        a (τ j) (junctionMap (rectTransition (a (τ j)) (a' j)) w w' (Real.smoothTransition 1) p)
      rw [Real.smoothTransition.one, junctionMap_one, junctionMap_one,
        narrowMap_eq_self (r := fun _ => 1) (p := narrowMap w' p) rfl]

end Skein
