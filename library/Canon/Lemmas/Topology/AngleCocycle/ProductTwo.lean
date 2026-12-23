/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Topology.AngleCocycle.Product

/-!
# Cocycles in degree two on a product

Let `Y` be compact, simply connected and locally path connected with trivial line bundles, and
`V` compact.  A cocycle in degree two on `Y × V` whose slices over all points of `V` are
coboundaries after refinements, and whose restriction to the line through a point of `Y` is a
coboundary, is a coboundary after a refinement.

## Main results

* `AngleCocycle.exists_lineAdapted`: a coboundary near a slice, adapted to the line.
* `AngleCocycle.isTrivialRefined₂_product`: coboundaries from slices and a line.
-/

open Set Filter Topology

noncomputable section

namespace AngleCocycle

variable {Y V : Type} [TopologicalSpace Y] [TopologicalSpace V] [CompactSpace Y] [T2Space Y]
  [CompactSpace V] [T2Space V] {ι : Type} {W : ι → Set (Y × V)} (hW : ∀ a, IsOpen (W a))
  (hcov : ∀ q, ∃ a, q ∈ W a) {c : ι → ι → ι → Y × V → UnitAddCircle} (hc : IsCocycle₂ W c)
  (hs : ∀ v, IsTrivialRefined₂ (fun a => (fun y => (y, v)) ⁻¹' W a)
    fun a b d y => c a b d (y, v))

include hW hcov hc hs in
/-- Near each slice the cocycle is a coboundary on a refinement in which only one member meets
the line through `y₀`. -/
theorem exists_lineAdapted (y₀ : Y) (v₀ : V) :
    ∃ L ∈ 𝓝 v₀, IsClosed L ∧ ∃ (κ : Type) (_ : Fintype κ) (A : κ → Set (Y × V)) (π : κ → ι)
      (k₀ : κ) (f : κ → κ → Y × V → UnitAddCircle), (∀ k, IsOpen (A k)) ∧
      (∀ k, A k ⊆ W (π k)) ∧ (∀ q : Y × V, q.2 ∈ L → ∃ k, q ∈ A k) ∧
      (∀ v ∈ L, (y₀, v) ∈ A k₀) ∧ (∀ k v, v ∈ L → (y₀, v) ∈ A k → k = k₀) ∧
      (∀ a b, ContinuousOn (f a b) (A a ∩ A b ∩ Prod.snd ⁻¹' L)) ∧
      ∀ a b d, ∀ q ∈ A a ∩ A b ∩ A d, q.2 ∈ L →
        c (π a) (π b) (π d) q = f b d q - f a d q + f a b q := by
  classical
  obtain ⟨L₀, hL₀, hL₀c, h⟩ := exists_nhds_isTrivialRefined₂ hW hcov hc v₀
  obtain ⟨κ, hκ, A₀, π, hA₀, hA₀cov, hA₀W, f₀, hf₀, hf₀c⟩ := h v₀ (mem_of_mem_nhds hL₀) (hs v₀)
  let j : Y × L₀ → Y × V := Prod.map id Subtype.val
  have hi : IsInducing j := IsInducing.id.prodMap IsInducing.subtypeVal
  choose O hO hOA using fun k => hi.isOpen_iff.1 (hA₀ k)
  have hmem : ∀ (k : κ) (q : Y × V) (hq : q.2 ∈ L₀),
      q ∈ O k ∩ W (π k) ↔ (q.1, (⟨q.2, hq⟩ : L₀)) ∈ A₀ k := by
    intro k q hq
    rw [← hOA k]
    exact ⟨fun h => h.1, fun h => ⟨h, hA₀W k (by rw [← hOA k]; exact h)⟩⟩
  obtain ⟨k₀, hk₀⟩ := hA₀cov (y₀, ⟨v₀, mem_of_mem_nhds hL₀⟩)
  have hk₀' := (hmem k₀ (y₀, v₀) (mem_of_mem_nhds hL₀)).2 hk₀
  have hline : (fun v => (y₀, v)) ⁻¹' (O k₀ ∩ W (π k₀)) ∈ 𝓝 v₀ :=
    (((hO k₀).inter (hW _)).preimage (continuous_const.prodMk continuous_id)).mem_nhds hk₀'
  obtain ⟨L, hL, hLc, hLs⟩ := exists_mem_nhds_isClosed_subset (inter_mem hL₀ hline)
  let A : κ → Set (Y × V) := fun k =>
    if k = k₀ then O k ∩ W (π k) else O k ∩ (W (π k) \ ({y₀} ×ˢ L))
  have hAsub : ∀ k, A k ⊆ O k ∩ W (π k) := fun k q hq => by
    simp only [A] at hq
    split_ifs at hq
    · exact hq
    · exact ⟨hq.1, hq.2.1⟩
  choose f hf hfc using fun a b => exists_continuousOn_extension (f₀ a b)
  refine ⟨L, hL, hLc, κ, hκ, A, π, k₀, f, fun k => ?_, fun k q hq => (hAsub k hq).2,
    fun q hq => ?_, fun v hv => ?_, fun k v hv hk => ?_, fun a b => ?_, fun a b d q hq hqL => ?_⟩
  · simp only [A]
    split_ifs
    · exact (hO k).inter (hW _)
    · exact (hO k).inter ((hW _).sdiff (isClosed_singleton.prod hLc))
  · rcases em (q.1 = y₀) with h1 | h1
    · refine ⟨k₀, ?_⟩
      simp only [A, if_pos]
      have h : (y₀, q.2) ∈ O k₀ ∩ W (π k₀) := (hLs hq).2
      rwa [← h1] at h
    · obtain ⟨k, hk⟩ := hA₀cov (q.1, ⟨q.2, (hLs hq).1⟩)
      have hk' := (hmem k q (hLs hq).1).2 hk
      refine ⟨k, ?_⟩
      simp only [A]
      split_ifs
      · exact hk'
      · exact ⟨hk'.1, hk'.2, fun h => h1 h.1⟩
  · simp only [A, if_pos]
    exact (hLs hv).2
  · by_contra hne
    simp only [A, if_neg hne] at hk
    exact hk.2.2 ⟨rfl, hv⟩
  · refine (hfc a b ((O a ∩ W (π a)) ∩ (O b ∩ W (π b))) ((hf₀ a b).mono fun q hq => ⟨?_, ?_⟩)).mono
      fun q hq => ⟨⟨hAsub a hq.1.1, hAsub b hq.1.2⟩, (hLs hq.2).1⟩
    · exact (hmem a (j q) q.2.2).1 hq.1
    · exact (hmem b (j q) q.2.2).1 hq.2
  · have hq₀ : q.2 ∈ L₀ := (hLs hqL).1
    rw [hf b d q hq₀, hf a d q hq₀, hf a b q hq₀]
    exact hf₀c a b d (q.1, ⟨q.2, hq₀⟩) ⟨⟨(hmem a q hq₀).1 (hAsub a hq.1.1),
      (hmem b q hq₀).1 (hAsub b hq.1.2)⟩, (hmem d q hq₀).1 (hAsub d hq.2)⟩

variable [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]

include hW hcov hc hs in
/-- **Coboundaries from slices and a line.** A cocycle in degree two on `Y × V` with all slices
coboundaries after refinements and with a coboundary on the line is one after a refinement. -/
theorem isTrivialRefined₂_product (hY : HasTrivialLineBundles Y) (y₀ : Y)
    (hline : IsTrivial₂ (fun a => (fun v => (y₀, v)) ⁻¹' W a)
      fun a b d v => c a b d (y₀, v)) : IsTrivialRefined₂ W c := by
  classical
  obtain ⟨β, hβ, hβc⟩ := hline
  choose L hL hLc κ hκ A π k₀ f hA hAW hAcov hk₀ hline' hf hfc using
    exists_lineAdapted hW hcov hc hs y₀
  have hF : ∀ k l, ∃ F : κ k → κ l → Y × V → UnitAddCircle,
      (∀ a b, ContinuousOn (F a b) (A k a ∩ A l b ∩ Prod.snd ⁻¹' (L k ∩ L l))) ∧
      (∀ a a' b, ∀ q ∈ A k a ∩ A k a' ∩ A l b, q.2 ∈ L k ∩ L l →
        c (π k a) (π k a') (π l b) q = F a' b q - F a b q + f k a a' q) ∧
      (∀ a b b', ∀ q ∈ A k a ∩ A l b ∩ A l b', q.2 ∈ L k ∩ L l →
        c (π k a) (π l b) (π l b') q = f l b b' q - F a b' q + F a b q) ∧
      ∀ v ∈ L k ∩ L l, F (k₀ k) (k₀ l) (y₀, v) = β (π k (k₀ k)) (π l (k₀ l)) v := by
    intro k l
    let M : Set V := L k ∩ L l
    have : CompactSpace M := isCompact_iff_compactSpace.1 ((hLc k).inter (hLc l)).isCompact
    let j : Y × M → Y × V := Prod.map id Subtype.val
    have hj : Continuous j := continuous_id.prodMap continuous_subtype_val
    let U : κ k × κ l → Set (Y × M) := fun p => j ⁻¹' (A k p.1 ∩ A l p.2)
    have hU : ∀ p, IsOpen (U p) := fun p => ((hA k _).inter (hA l _)).preimage hj
    have hUcov : ∀ q, ∃ p, q ∈ U p := fun q => by
      obtain ⟨a, ha⟩ := hAcov k (j q) q.2.2.1
      obtain ⟨b, hb⟩ := hAcov l (j q) q.2.2.2
      exact ⟨(a, b), ha, hb⟩
    let z : κ k × κ l → κ k × κ l → Y × M → UnitAddCircle := fun p p' q =>
      (c (π k p.1) (π k p'.1) (π l p'.2) (j q) - f k p.1 p'.1 (j q)) +
        (f l p.2 p'.2 (j q) - c (π k p.1) (π l p.2) (π l p'.2) (j q))
    have hz : IsCocycle₁ U z := by
      refine ⟨fun p p' => ?_, fun p p' p'' q hq => ?_⟩
      · exact (((hc.1 _ _ _).comp hj.continuousOn fun q hq =>
            ⟨⟨hAW k _ hq.1.1, hAW k _ hq.2.1⟩, hAW l _ hq.2.2⟩).sub
          ((hf k _ _).comp hj.continuousOn fun q hq => ⟨⟨hq.1.1, hq.2.1⟩, q.2.2.1⟩)).add
          (((hf l _ _).comp hj.continuousOn fun q hq => ⟨⟨hq.1.2, hq.2.2⟩, q.2.2.2⟩).sub
            ((hc.1 _ _ _).comp hj.continuousOn fun q hq =>
              ⟨⟨hAW k _ hq.1.1, hAW l _ hq.1.2⟩, hAW l _ hq.2.2⟩))
      · obtain ⟨⟨⟨ha, hb⟩, ha', hb'⟩, ha'', hb''⟩ := hq
        have wa := hAW k _ ha; have wa' := hAW k _ ha'; have wa'' := hAW k _ ha''
        have wb := hAW l _ hb; have wb' := hAW l _ hb'; have wb'' := hAW l _ hb''
        have ek := hfc k p.1 p'.1 p''.1 (j q) ⟨⟨ha, ha'⟩, ha''⟩ q.2.2.1
        have el := hfc l p.2 p'.2 p''.2 (j q) ⟨⟨hb, hb'⟩, hb''⟩ q.2.2.2
        have eA := hc.2 _ _ _ _ _ ⟨⟨⟨wa, wa'⟩, wa''⟩, wb''⟩
        have eB := hc.2 _ _ _ _ _ ⟨⟨⟨wa, wa'⟩, wb'⟩, wb''⟩
        have eC := hc.2 _ _ _ _ _ ⟨⟨⟨wa, wb⟩, wb'⟩, wb''⟩
        linear_combination (norm := (simp only [z]; abel)) ek - el + eA - eB + eC
    obtain ⟨F, hFc, hFz, hF₀⟩ := exists_isTrivial₁_extends hU hUcov hz
      (fun v => hY _ _ (fun p => (hU p).preimage (by fun_prop)) (fun y => hUcov (y, v)) _
        (hz.restrict (j := fun y : Y => (y, v)) (π := id) (by fun_prop) fun p => subset_rfl))
      y₀ (g := fun p v => β (π k p.1) (π l p.2) v.1)
      (fun p => (hβ _ _).comp continuous_subtype_val.continuousOn fun v hv =>
        ⟨hAW k _ hv.1, hAW l _ hv.2⟩)
      (fun p p' v hv => by
        have hp : p = p' := Prod.ext
          ((hline' k _ _ v.2.1 hv.1.1).trans (hline' k _ _ v.2.1 hv.2.1).symm)
          ((hline' l _ _ v.2.2 hv.1.2).trans (hline' l _ _ v.2.2 hv.2.2).symm)
        subst hp
        simpa using hz.2 p p p (y₀, v) ⟨⟨hv.1, hv.1⟩, hv.1⟩)
    choose G hG hGc using fun p => exists_continuousOn_extension (F p)
    refine ⟨fun a b => G (a, b), fun a b => hGc (a, b) _ (hFc (a, b)),
      fun a a' b q hq hqM => ?_, fun a b b' q hq hqM => ?_, fun v hv => ?_⟩
    · have e := hFz (a, b) (a', b) (q.1, ⟨q.2, hqM⟩) ⟨⟨hq.1.1, hq.2⟩, ⟨hq.1.2, hq.2⟩⟩
      have wa := hAW k _ hq.1.1; have wb := hAW l _ hq.2
      have el := hfc l b b b q ⟨⟨hq.2, hq.2⟩, hq.2⟩ hqM.2
      have e3 := hc.2 _ _ _ _ q ⟨⟨⟨wa, wb⟩, wb⟩, wb⟩
      rw [← hG (a, b) q hqM, ← hG (a', b) q hqM] at e
      linear_combination (norm := (simp only [z, j, Prod.map_apply, id_eq, Prod.mk.eta]; abel)) e + el - e3
    · have e := hFz (a, b) (a, b') (q.1, ⟨q.2, hqM⟩) ⟨⟨hq.1.1, hq.1.2⟩, ⟨hq.1.1, hq.2⟩⟩
      have wa := hAW k _ hq.1.1; have wb := hAW l _ hq.2
      have ek := hfc k a a a q ⟨⟨hq.1.1, hq.1.1⟩, hq.1.1⟩ hqM.1
      have e3 := hc.2 _ _ _ _ q ⟨⟨⟨wa, wa⟩, wa⟩, wb⟩
      rw [← hG (a, b) q hqM, ← hG (a, b') q hqM] at e
      linear_combination (norm := (simp only [z, j, Prod.map_apply, id_eq, Prod.mk.eta]; abel)) -e + ek + e3
    · change G (k₀ k, k₀ l) (y₀, v) = _
      rw [hG _ (y₀, v) hv]
      exact hF₀ (k₀ k, k₀ l) ⟨v, hv⟩ ⟨hk₀ k v hv.1, hk₀ l v hv.2⟩
  choose F hFc hR₁ hR₂ hF₀ using hF
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun k => interior (L k))
    (fun _ => isOpen_interior) fun v _ => mem_iUnion.2 ⟨v, mem_interior_iff_mem_nhds.2 (hL v)⟩
  let O : t → Set (Y × V) := fun k => Prod.snd ⁻¹' interior (L k)
  have hO : ∀ k, IsOpen (O k) := fun k => isOpen_interior.preimage continuous_snd
  have hOcov : ∀ q : Y × V, ∃ k, q ∈ O k := fun q => by
    obtain ⟨k, hk, hq⟩ := mem_iUnion₂.1 (ht (mem_univ q.2))
    exact ⟨⟨k, hk⟩, hq⟩
  have hOL : ∀ k : t, O k ⊆ Prod.snd ⁻¹' L k := fun k => preimage_mono interior_subset
  let idx : ∀ k : V, Y × V → κ k := fun k q =>
    if h : q.2 ∈ L k then (hAcov k q h).choose else k₀ k
  have hidx : ∀ k q, q.2 ∈ L k → q ∈ A k (idx k q) := fun k q h => by
    simp only [idx, dif_pos h]
    exact (hAcov k q h).choose_spec
  let D : ∀ k l m : V, κ k → κ l → κ m → Y × V → UnitAddCircle := fun k l m a b d q =>
    c (π k a) (π l b) (π m d) q - (F l m b d q - F k m a d q + F k l a b q)
  have hD : ∀ k l m a a' b b' d d', ∀ q ∈ A k a ∩ A k a' ∩ (A l b ∩ A l b') ∩ (A m d ∩ A m d'),
      q.2 ∈ L k ∩ L l ∩ L m → D k l m a b d q = D k l m a' b' d' q := by
    intro k l m a a' b b' d d' q ⟨⟨⟨ha, ha'⟩, hb, hb'⟩, hd, hd'⟩ ⟨⟨hk, hl⟩, hm⟩
    have wa := hAW k _ ha; have wa' := hAW k _ ha'
    have wb := hAW l _ hb; have wb' := hAW l _ hb'
    have wd := hAW m _ hd; have wd' := hAW m _ hd'
    have e₁ := hc.2 _ _ _ _ _ ⟨⟨⟨wa, wa'⟩, wb⟩, wd⟩
    have e₂ := hc.2 _ _ _ _ _ ⟨⟨⟨wa', wb⟩, wb'⟩, wd⟩
    have e₃ := hc.2 _ _ _ _ _ ⟨⟨⟨wa', wb'⟩, wd⟩, wd'⟩
    have r₁ := hR₁ k m a a' d q ⟨⟨ha, ha'⟩, hd⟩ ⟨hk, hm⟩
    have r₂ := hR₁ k l a a' b q ⟨⟨ha, ha'⟩, hb⟩ ⟨hk, hl⟩
    have r₃ := hR₁ l m b b' d q ⟨⟨hb, hb'⟩, hd⟩ ⟨hl, hm⟩
    have r₄ := hR₂ k l a' b b' q ⟨⟨ha', hb⟩, hb'⟩ ⟨hk, hl⟩
    have r₅ := hR₂ l m b' d d' q ⟨⟨hb', hd⟩, hd'⟩ ⟨hl, hm⟩
    have r₆ := hR₂ k m a' d d' q ⟨⟨ha', hd⟩, hd'⟩ ⟨hk, hm⟩
    linear_combination (norm := (simp only [D]; abel))
      -e₁ + e₂ - e₃ + r₁ - r₂ - r₃ + r₄ + r₅ - r₆
  let d₃ : V → V → V → Y × V → UnitAddCircle := fun k l m q =>
    D k l m (idx k q) (idx l q) (idx m q) q
  have hd₃ : ∀ k l m a b d, ∀ q ∈ A k a ∩ A l b ∩ A m d, q.2 ∈ L k ∩ L l ∩ L m →
      d₃ k l m q = D k l m a b d q := fun k l m a b d q hq hL' =>
    hD k l m _ a _ b _ d q ⟨⟨⟨hidx k q hL'.1.1, hq.1.1⟩, hidx l q hL'.1.2, hq.1.2⟩,
      hidx m q hL'.2, hq.2⟩ hL'
  have hd₃c : ∀ k l m, ContinuousOn (d₃ k l m) (Prod.snd ⁻¹' (L k ∩ L l ∩ L m)) := by
    intro k l m q hq
    have ho : IsOpen (A k (idx k q) ∩ A l (idx l q) ∩ A m (idx m q)) :=
      ((hA k _).inter (hA l _)).inter (hA m _)
    have hq' : q ∈ A k (idx k q) ∩ A l (idx l q) ∩ A m (idx m q) :=
      ⟨⟨hidx k q hq.1.1, hidx l q hq.1.2⟩, hidx m q hq.2⟩
    refine (continuousWithinAt_inter (ho.mem_nhds hq')).1 ?_
    have hcD : ContinuousOn (D k l m (idx k q) (idx l q) (idx m q))
        (Prod.snd ⁻¹' (L k ∩ L l ∩ L m) ∩
          (A k (idx k q) ∩ A l (idx l q) ∩ A m (idx m q))) :=
      ((hc.1 _ _ _).mono fun p hp => ⟨⟨hAW k _ hp.2.1.1, hAW l _ hp.2.1.2⟩, hAW m _ hp.2.2⟩).sub
        ((((hFc l m _ _).mono fun p hp => ⟨⟨hp.2.1.2, hp.2.2⟩, hp.1.1.2, hp.1.2⟩).sub
          ((hFc k m _ _).mono fun p hp => ⟨⟨hp.2.1.1, hp.2.2⟩, hp.1.1.1, hp.1.2⟩)).add
          ((hFc k l _ _).mono fun p hp => ⟨hp.2.1, hp.1.1⟩))
    exact (hcD q ⟨hq, hq'⟩).congr (fun p hp => hd₃ k l m _ _ _ p hp.2 hp.1) rfl
  have hd₃₀ : ∀ k l m, ∀ v ∈ L k ∩ L l ∩ L m, d₃ k l m (y₀, v) = 0 := by
    intro k l m v ⟨⟨hk, hl⟩, hm⟩
    rw [hd₃ k l m _ _ _ (y₀, v) ⟨⟨hk₀ k v hk, hk₀ l v hl⟩, hk₀ m v hm⟩ ⟨⟨hk, hl⟩, hm⟩]
    simp only [D, hF₀ l m v ⟨hl, hm⟩, hF₀ k m v ⟨hk, hm⟩, hF₀ k l v ⟨hk, hl⟩]
    rw [sub_eq_zero]
    exact hβc _ _ _ v ⟨⟨hAW k _ (hk₀ k v hk), hAW l _ (hk₀ l v hl)⟩, hAW m _ (hk₀ m v hm)⟩
  choose r hr hrd hr₀ using fun k l m => exists_lift_on (hd₃c k l m) (hd₃₀ k l m)
  obtain ⟨h, hh, hhd⟩ := isTrivial₂_of_lift hO hOcov (c := fun k l m : t => d₃ k l m)
    (fun k l m => r k l m) (fun k l m => (hr _ _ _).mono fun q hq =>
      ⟨⟨hOL k hq.1.1, hOL l hq.1.2⟩, hOL m hq.2⟩)
    (fun k l m q hq => hrd k l m q ⟨⟨hOL k hq.1.1, hOL l hq.1.2⟩, hOL m hq.2⟩)
    fun k l m n q hq => by
      have hS : q.2 ∈ L (k : V) ∩ L l ∩ L m ∩ L n :=
        ⟨⟨⟨hOL k hq.1.1.1, hOL l hq.1.1.2⟩, hOL m hq.1.2⟩, hOL n hq.2⟩
      refine eq_zero_on_slice
        (r := fun p => r l m n p - r k m n p + r k l n p - r k l m p)
        (S := L k ∩ L l ∩ L m ∩ L n) (y₀ := y₀)
        ((((hr _ _ _).mono fun p hp => ⟨⟨hp.1.1.2, hp.1.2⟩, hp.2⟩).sub
          ((hr _ _ _).mono fun p hp => ⟨⟨hp.1.1.1, hp.1.2⟩, hp.2⟩)).add
          ((hr _ _ _).mono fun p hp => ⟨hp.1.1, hp.2⟩) |>.sub
          ((hr _ _ _).mono fun p hp => hp.1))
        (fun p hp => ?_) (fun v _ => by simp [hr₀]) hS
      obtain ⟨⟨⟨hk, hl⟩, hm⟩, hn⟩ := hp
      have ak := hidx k p hk; have al := hidx l p hl; have am := hidx m p hm; have an := hidx n p hn
      have e := hc.2 _ _ _ _ _ ⟨⟨⟨hAW _ _ ak, hAW _ _ al⟩, hAW _ _ am⟩, hAW _ _ an⟩
      rw [AddCircle.coe_sub, AddCircle.coe_add, AddCircle.coe_sub,
        hrd l m n p ⟨⟨hl, hm⟩, hn⟩, hrd k m n p ⟨⟨hk, hm⟩, hn⟩, hrd k l n p ⟨⟨hk, hl⟩, hn⟩,
        hrd k l m p ⟨⟨hk, hl⟩, hm⟩]
      linear_combination (norm := (simp only [d₃, D]; abel)) e
  have := hκ
  refine ⟨Σ k : t, κ k, inferInstance, fun p => A p.1 p.2 ∩ O p.1, fun p => π p.1 p.2,
    fun p => (hA _ _).inter (hO _), fun q => ?_, fun p q hq => hAW _ _ hq.1,
    fun p p' q => F p.1 p'.1 p.2 p'.2 q + h p.1 p'.1 q, fun p p' => ?_, fun p p' p'' q hq => ?_⟩
  · obtain ⟨k, hk⟩ := hOcov q
    exact ⟨⟨k, idx k q⟩, hidx k q (hOL k hk), hk⟩
  · exact ((hFc _ _ _ _).mono fun q hq =>
        ⟨⟨hq.1.1, hq.2.1⟩, hOL _ hq.1.2, hOL _ hq.2.2⟩).add
      ((hh _ _).mono fun q hq => ⟨hq.1.2, hq.2.2⟩)
  · obtain ⟨⟨⟨ha, hk⟩, hb, hl⟩, hd, hm⟩ := hq
    have e₁ := hd₃ p.1 p'.1 p''.1 p.2 p'.2 p''.2 q ⟨⟨ha, hb⟩, hd⟩
      ⟨⟨hOL _ hk, hOL _ hl⟩, hOL _ hm⟩
    have e₂ := hhd p.1 p'.1 p''.1 q ⟨⟨hk, hl⟩, hm⟩
    linear_combination (norm := (simp only [D]; abel)) e₂ - e₁

end AngleCocycle
