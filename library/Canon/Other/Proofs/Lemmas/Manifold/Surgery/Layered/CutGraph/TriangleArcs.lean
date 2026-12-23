import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Sides
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.StraightSurgery

/-!
# Arcs of one of three curves which cross each other once

Three curves `a`, `b`, `c` cross each other once and `d` misses `a` and `b`. An arc of a parallel
of `c`, closed along an arc of `d` between consecutive crossings, crosses `a` and `b` once or not
at all, as the arc holds their crossings, and crosses `c` at the far end or not at all, as the
two senses agree or not. When they agree at three crossings in a row, two such curves are
disjoint, and the triple is coned off from them.

## Main definitions

* `IsShortPairIn U a b`: non-separating curves of `U` crossing at most once;
* `IsConingClosed U G`: a property of triples of these which is true when two are disjoint and is
  passed on by coning;
* `IsCrossingTriple U a b c`: three curves crossing each other once, in three points.

## Main results

* `exists_arcCurve`: the curve of an arc;
* `rel_of_two_arcs`: the coning from two disjoint ones.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- Two curves of `U` which do not separate it, transverse with at most one common point. -/
structure IsShortPairIn (U : Set F) (a b : SimpleClosedCurve (𝓡 2) F) : Prop where
  subset_left : a.range ⊆ U
  subset_right : b.range ⊆ U
  nonsep_left : IsPreconnected (U \ a.range)
  nonsep_right : IsPreconnected (U \ b.range)
  transverse : a.IsTransverse b
  ncard_le : (a.range ∩ b.range).ncard ≤ 1

/-- A property of triples of curves which does not see their order, holds of short triples with
two disjoint curves, and passes to a triple from the three got by coning it from a curve. -/
structure IsConingClosed (U : Set F)
    (G : SimpleClosedCurve (𝓡 2) F → SimpleClosedCurve (𝓡 2) F → SimpleClosedCurve (𝓡 2) F → Prop) :
    Prop where
  swap : ∀ {a b c}, G a b c → G b a c
  rotate : ∀ {a b c}, G a b c → G b c a
  of_disjoint : ∀ {a b c}, IsShortPairIn U a b → IsShortPairIn U b c → IsShortPairIn U a c →
    Disjoint a.range b.range → G a b c
  cone : ∀ {a b c z}, IsShortPairIn U a b → IsShortPairIn U b c → IsShortPairIn U a c →
    IsShortPairIn U a z → IsShortPairIn U b z → IsShortPairIn U c z →
    G a b z → G b c z → G a z c → G a b c

/-- Three curves of `U`, each two crossing once, with no common point. -/
structure IsCrossingTriple (U : Set F) (a b c : SimpleClosedCurve (𝓡 2) F) : Prop where
  subset₁ : a.range ⊆ U
  subset₂ : b.range ⊆ U
  subset₃ : c.range ⊆ U
  transverse₁₂ : a.IsTransverse b
  transverse₂₃ : b.IsTransverse c
  transverse₁₃ : a.IsTransverse c
  ncard₁₂ : (a.range ∩ b.range).ncard = 1
  ncard₂₃ : (b.range ∩ c.range).ncard = 1
  ncard₁₃ : (a.range ∩ c.range).ncard = 1
  notMem : ∀ z ∈ a.range, z ∈ b.range → z ∉ c.range

variable [T2Space F] [IsManifold (𝓡 2) ∞ F] {U : Set F} {a b c z : SimpleClosedCurve (𝓡 2) F}
  {G : SimpleClosedCurve (𝓡 2) F → SimpleClosedCurve (𝓡 2) F → SimpleClosedCurve (𝓡 2) F → Prop}

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
theorem IsShortPairIn.symm (h : IsShortPairIn U a b) : IsShortPairIn U b a :=
  ⟨h.subset_right, h.subset_left, h.nonsep_right, h.nonsep_left, h.transverse.symm,
    inter_comm b.range a.range ▸ h.ncard_le⟩

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A curve short to all three and disjoint from two of them cones the triple off. -/
theorem IsConingClosed.of_witness (hG : IsConingClosed U G) (hab : IsShortPairIn U a b)
    (hbc : IsShortPairIn U b c) (hac : IsShortPairIn U a c) (haz : IsShortPairIn U a z)
    (hbz : IsShortPairIn U b z) (hcz : IsShortPairIn U c z) (hb : Disjoint b.range z.range)
    (hc : Disjoint c.range z.range) : G a b c :=
  hG.cone hab hbc hac haz hbz hcz
    (hG.rotate (hG.rotate (hG.of_disjoint hbz haz.symm hab.symm hb)))
    (hG.rotate (hG.rotate (hG.of_disjoint hcz hbz.symm hbc.symm hc)))
    (hG.rotate (hG.rotate (hG.of_disjoint hcz.symm hac.symm haz.symm hc.symm)))

namespace IsCrossingTriple

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
theorem swap (hT : IsCrossingTriple U a b c) : IsCrossingTriple U b a c :=
  ⟨hT.subset₂, hT.subset₁, hT.subset₃, hT.transverse₁₂.symm, hT.transverse₁₃, hT.transverse₂₃,
    inter_comm a.range b.range ▸ hT.ncard₁₂, hT.ncard₁₃, hT.ncard₂₃,
    fun z h₁ h₂ => hT.notMem z h₂ h₁⟩

/-- The pairs of a crossing triple are short. -/
theorem shortPairs (o : ManifoldOrientation (𝓡 2) F) (hU : IsOpen U) (hUc : IsPreconnected U)
    (hT : IsCrossingTriple U a b c) :
    IsShortPairIn U a b ∧ IsShortPairIn U b c ∧ IsShortPairIn U a c := by
  have ha := isPreconnected_diff_of_odd o hU hUc hT.subset₁ hT.subset₂ hT.transverse₁₂
    (by simp [hT.ncard₁₂])
  have hb := isPreconnected_diff_of_odd o hU hUc hT.subset₂ hT.subset₃ hT.transverse₂₃
    (by simp [hT.ncard₂₃])
  have hc := isPreconnected_diff_of_odd o hU hUc hT.subset₃ hT.subset₁ hT.transverse₁₃.symm
    (by simp [inter_comm c.range, hT.ncard₁₃])
  exact ⟨⟨hT.subset₁, hT.subset₂, ha, hb, hT.transverse₁₂, hT.ncard₁₂.le⟩,
    ⟨hT.subset₂, hT.subset₃, hb, hc, hT.transverse₂₃, hT.ncard₂₃.le⟩,
    ⟨hT.subset₁, hT.subset₃, ha, hc, hT.transverse₁₃, hT.ncard₁₃.le⟩⟩

end IsCrossingTriple

variable {e : ℝ × ℝ → F} {w r : ℝ} {g : SimpleClosedCurve (𝓡 2) F} {σ : ℝ → ℝ}

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- An arc of a parallel of `c` meets a straightened curve which crosses `c` once at most once. -/
theorem IsStraightIn.ncard_image_inter {τ : ℝ → ℝ} (h : IsStraightIn e w c a τ) (hr : |r| < w)
    (h1 : (a.range ∩ c.range).ncard = 1) {x₀ x₁ : ℝ}
    (ht : ∃ t ∈ Ioo x₀ x₁, c t ∈ a.range) :
    (((fun t => e (t, r)) '' Ioo x₀ x₁) ∩ a.range).ncard = 1 := by
  obtain ⟨p, hp⟩ := ncard_eq_one.1 h1
  obtain ⟨t, ht, hta⟩ := ht
  refine ncard_eq_one.2 ⟨e (t, r), subset_antisymm ?_
    (singleton_subset_iff.2 ⟨⟨t, ht, rfl⟩, (h.mem_iff t r hr).2 hta⟩)⟩
  rintro _ ⟨⟨u, -, rfl⟩, hu⟩
  have hua := (h.mem_iff u r hr).1 hu
  have e₁ : c u = p := mem_singleton_iff.1 (hp.subset ⟨hua, u, rfl⟩)
  have e₂ : c t = p := mem_singleton_iff.1 (hp.subset ⟨hta, t, rfl⟩)
  obtain ⟨n, rfl⟩ := c.injective_mod t u (e₂.trans e₁.symm)
  exact mem_singleton_iff.2 (h.band.apply_add_int _ _ _)

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The shifted interval between consecutive crossings holds the far one or none. -/
theorem IsStraightIn.image_Ioo_inter (h : IsStraightIn e w c g σ) {m : ℝ} (hrm : 2 * |r| < m)
    (hm : ∀ φ φ' : ℝ, g φ ∈ c.range → g φ' ∈ c.range → φ ≠ φ' → m ≤ |φ - φ'|) {φ₀ φ₁ : ℝ}
    (h₀ : g φ₀ ∈ c.range) (h₁ : g φ₁ ∈ c.range) (hφ : φ₀ < φ₁)
    (hfree : ∀ u ∈ Ioo φ₀ φ₁, g u ∉ c.range) (hpos : 0 < σ φ₀ * r) :
    g.toFun '' Ioo (φ₀ + σ φ₀ * r) (φ₁ + σ φ₁ * r) ∩ c.range =
      if σ φ₁ = σ φ₀ then {g φ₁} else ∅ := by
  obtain ⟨t₀, ht₀⟩ := h₀
  obtain ⟨t₁, ht₁⟩ := h₁
  have hgap := hm φ₀ φ₁ ⟨t₀, ht₀⟩ ⟨t₁, ht₁⟩ hφ.ne
  rw [abs_of_neg (sub_neg.2 hφ)] at hgap
  have hr0 : |r| = σ φ₀ * r := by
    rcases h.sign φ₀ t₀ ht₀.symm with e | e <;> rw [e] at hpos ⊢
    · rw [one_mul] at hpos ⊢; exact abs_of_pos hpos
    · rw [neg_one_mul] at hpos ⊢; exact abs_of_neg (neg_pos.1 hpos)
  have key : ∀ u ∈ Ioo (φ₀ + σ φ₀ * r) (φ₁ + σ φ₁ * r), g u ∈ c.range → u = φ₁ := by
    intro u hu hc
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hfree u ⟨by linarith [hu.1], hlt⟩ hc
    · have := hm u φ₁ hc ⟨t₁, ht₁⟩ hne
      rw [abs_of_pos (sub_pos.2 hgt)] at this
      rcases h.sign φ₁ t₁ ht₁.symm with e | e <;> rw [e] at hu <;>
        linarith [hu.2, abs_nonneg r, le_abs_self r, neg_le_abs r]
  split_ifs with hσ
  · refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨⟨φ₁, ⟨?_, ?_⟩, rfl⟩, ⟨t₁, ht₁⟩⟩)
    · rintro _ ⟨⟨u, hu, rfl⟩, hc⟩
      rw [key u hu hc]
      rfl
    · linarith
    · rw [hσ]; linarith
  · refine eq_empty_iff_forall_notMem.2 ?_
    rintro _ ⟨⟨u, hu, rfl⟩, hc⟩
    rw [key u hu hc] at hu
    have : σ φ₁ = -σ φ₀ := by
      rcases h.sign φ₁ t₁ ht₁.symm with e | e <;> rcases h.sign φ₀ t₀ ht₀.symm with e' | e' <;>
        rw [e, e'] at hσ ⊢ <;> first | exact absurd rfl hσ | norm_num
    rw [this, neg_mul] at hu
    linarith [hu.2]

/-- The curve of an arc `(x₀, x₁)` of a parallel of `c` closed along `g`. -/
theorem exists_arcCurve (o : ManifoldOrientation (𝓡 2) F) (hU : IsOpen U)
    (hT : IsCrossingTriple U a b c) {τa τb : ℝ → ℝ} (ha : IsStraightIn e w c a τa)
    (hb : IsStraightIn e w c b τb) (h : IsStraightIn e w c g σ) (heU : e '' strip w ⊆ U)
    (hgU : g.range ⊆ U) (hga : Disjoint g.range a.range) (hgb : Disjoint g.range b.range)
    (hgc : g.IsTransverse c) {m : ℝ} (hr0 : r ≠ 0) (hr : |r| < w) (hrm : 2 * |r| < m)
    (hm : ∀ φ φ' : ℝ, g φ ∈ c.range → g φ' ∈ c.range → φ ≠ φ' → m ≤ |φ - φ'|)
    {C : SimpleClosedCurve (𝓡 2) F} (hC : C.toFun = fun t => e (t, r)) {φ₀ φ₁ x₀ x₁ : ℝ}
    (hφ : φ₀ < φ₁) (hφ' : φ₁ < φ₀ + 1) (hfree : ∀ u ∈ Ioo φ₀ φ₁, g u ∉ c.range)
    (hpos : 0 < σ φ₀ * r) (hx : x₀ < x₁) (hx' : x₁ < x₀ + 1)
    (hends : g φ₀ = c x₀ ∧ g φ₁ = c x₁ ∨ g φ₀ = c x₁ ∧ g φ₁ = c x₀) {L : Set F} (hL : IsClosed L)
    (hL₀ : e (x₀, r) ∉ L) (hL₁ : e (x₁, r) ∉ L) :
    ∃ γ : SimpleClosedCurve (𝓡 2) F, γ.range ⊆ U ∧
      γ.range ∩ L = (C.toFun '' Ioo x₀ x₁ ∪
        g.toFun '' Ioo (φ₀ + σ φ₀ * r) (φ₁ + σ φ₁ * r)) ∩ L ∧
      (∀ k : SimpleClosedCurve (𝓡 2) F, k.range ⊆ L → C.IsTransverse k → g.IsTransverse k →
        γ.IsTransverse k) ∧
      γ.IsTransverse a ∧ γ.IsTransverse b ∧ γ.IsTransverse c ∧
      ((∃ t ∈ Ioo x₀ x₁, c t ∈ a.range) → (γ.range ∩ a.range).ncard = 1) ∧
      ((∀ t ∈ Ioo x₀ x₁, c t ∉ a.range) → Disjoint γ.range a.range) ∧
      ((∃ t ∈ Ioo x₀ x₁, c t ∈ b.range) → (γ.range ∩ b.range).ncard = 1) ∧
      ((∀ t ∈ Ioo x₀ x₁, c t ∉ b.range) → Disjoint γ.range b.range) ∧
      (σ φ₁ = σ φ₀ → (γ.range ∩ c.range).ncard = 1) ∧
      (σ φ₁ ≠ σ φ₀ → Disjoint γ.range c.range) ∧ (∀ z ∈ a.range, z ∈ b.range → z ∉ γ.range) := by
  have hCU : C.range ⊆ U := by
    rw [SimpleClosedCurve.range, hC]
    exact range_subset_iff.2 fun t => heU ⟨(t, r), hr, rfl⟩
  have hgc' : g φ₀ ∈ c.range ∧ g φ₁ ∈ c.range := by
    rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;> exact ⟨⟨_, e₀.symm⟩, ⟨_, e₁.symm⟩⟩
  have hcg : c x₀ ∈ g.range ∧ c x₁ ∈ g.range := by
    rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
    exacts [⟨⟨_, e₀⟩, ⟨_, e₁⟩⟩, ⟨⟨_, e₁⟩, ⟨_, e₀⟩⟩]
  have hm1 : 2 * |r| < φ₀ + 1 - φ₁ := by
    have := hm (φ₀ + 1) φ₁ (by rw [g.periodic φ₀]; exact hgc'.1) hgc'.2 (by linarith)
    rw [abs_of_pos (by linarith)] at this
    linarith
  have hne : ∀ t, e (t, r) ∉ c.range := fun t ⟨u, hu⟩ => hr0
    (h.band.injective_mod (t, r) hr (u, 0) (mk_zero_mem_strip h.band.pos u)
      ((h.core u).trans hu).symm).1
  have hK : ∀ x, c x ∈ g.range → e (x, r) ∉ L → e (x, r) ∉ a.range ∪ b.range ∪ c.range ∪ L :=
    fun x hx hxL => by
      rintro (((h' | h') | h') | h')
      exacts [disjoint_left.1 hga hx ((ha.mem_iff x r hr).1 h'),
        disjoint_left.1 hgb hx ((hb.mem_iff x r hr).1 h'), hne x h', hxL h']
  obtain ⟨γ, hγU, hγK, hγt⟩ := h.exists_surgery_parallel o hU hgU hr hrm hm hC hCU hφ hm1 hfree
    hx hx' hends
    (((a.isCompact_range.isClosed.union b.isCompact_range.isClosed).union
      c.isCompact_range.isClosed).union hL) (hK x₀ hcg.1 hL₀) (hK x₁ hcg.2 hL₁)
  have hres : ∀ S ⊆ a.range ∪ b.range ∪ c.range ∪ L, γ.range ∩ S = (C.toFun '' Ioo x₀ x₁ ∪
      g.toFun '' Ioo (φ₀ + σ φ₀ * r) (φ₁ + σ φ₁ * r)) ∩ S := fun S hS => by
    have hk := congrArg (· ∩ S) hγK
    simpa only [inter_assoc, inter_eq_right.2 hS] using hk
  have hka : γ.range ∩ a.range = C.toFun '' Ioo x₀ x₁ ∩ a.range := by
    rw [hres _ (subset_union_left.trans (subset_union_left.trans subset_union_left)),
      union_inter_distrib_right, (hga.mono_left (image_subset_range _ _)).inter_eq, union_empty]
  have hkb : γ.range ∩ b.range = C.toFun '' Ioo x₀ x₁ ∩ b.range := by
    rw [hres _ (subset_union_right.trans (subset_union_left.trans subset_union_left)),
      union_inter_distrib_right, (hgb.mono_left (image_subset_range _ _)).inter_eq, union_empty]
  have hkc : γ.range ∩ c.range =
      g.toFun '' Ioo (φ₀ + σ φ₀ * r) (φ₁ + σ φ₁ * r) ∩ c.range := by
    rw [hres _ (subset_union_right.trans subset_union_left), union_inter_distrib_right,
      show C.toFun '' Ioo x₀ x₁ ∩ c.range = ∅ from eq_empty_iff_forall_notMem.2
        (by rw [hC]; rintro _ ⟨⟨t, -, rfl⟩, h'⟩; exact hne t h'), empty_union]
  rw [h.image_Ioo_inter hrm hm hgc'.1 hgc'.2 hφ hfree hpos] at hkc
  have hCc : Disjoint C.range c.range := disjoint_left.2 fun z ⟨t, ht⟩ hz => by
    rw [hC] at ht
    subst ht
    exact hne t hz
  refine ⟨γ, hγU, hres L subset_union_right, fun k hk => hγt k (hk.trans subset_union_right),
    hγt a (subset_union_left.trans (subset_union_left.trans subset_union_left))
      (ha.isTransverse hr hC) (SimpleClosedCurve.isTransverse_of_disjoint hga),
    hγt b (subset_union_right.trans (subset_union_left.trans subset_union_left))
      (hb.isTransverse hr hC) (SimpleClosedCurve.isTransverse_of_disjoint hgb),
    hγt c (subset_union_right.trans subset_union_left)
      (SimpleClosedCurve.isTransverse_of_disjoint hCc) hgc,
    fun ht => ?_, fun ht => ?_, fun ht => ?_, fun ht => ?_, fun hσ => ?_, fun hσ => ?_, ?_⟩
  · rw [hka, hC]; exact ha.ncard_image_inter hr hT.ncard₁₃ ht
  · rw [disjoint_iff_inter_eq_empty, hka, hC, eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨t, htI, rfl⟩, h'⟩
    exact ht t htI ((ha.mem_iff t r hr).1 h')
  · rw [hkb, hC]; exact hb.ncard_image_inter hr hT.ncard₂₃ ht
  · rw [disjoint_iff_inter_eq_empty, hkb, hC, eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨t, htI, rfl⟩, h'⟩
    exact ht t htI ((hb.mem_iff t r hr).1 h')
  · rw [hkc, if_pos hσ, ncard_singleton]
  · rw [disjoint_iff_inter_eq_empty, hkc, if_neg hσ]
  · intro z hza hzb hzγ
    obtain ⟨t, -, rfl⟩ := (hka.subset ⟨hzγ, hza⟩).1
    rw [hC] at hza hzb
    exact hT.notMem _ ((ha.mem_iff t r hr).1 hza) ((hb.mem_iff t r hr).1 hzb) ⟨t, rfl⟩

/-- With equal senses at the ends of two intervals of `d` and of a parallel `D` of it, the arcs on
two parallels of `c` give disjoint curves, which cone the triple off. -/
theorem rel_of_two_arcs (o : ManifoldOrientation (𝓡 2) F) (hU : IsOpen U) (hUc : IsPreconnected U)
    (hG : IsConingClosed U G) (hT : IsCrossingTriple U a b c) {τa τb : ℝ → ℝ}
    (ha : IsStraightIn e w c a τa) (hb : IsStraightIn e w c b τb) (heU : e '' strip w ⊆ U)
    {d D : SimpleClosedCurve (𝓡 2) F} {σd σD : ℝ → ℝ} (hd : IsStraightIn e w c d σd)
    (hD : IsStraightIn e w c D σD) (hdU : d.range ⊆ U) (hDU : D.range ⊆ U)
    (hda : Disjoint d.range a.range) (hdb : Disjoint d.range b.range)
    (hDa : Disjoint D.range a.range) (hDb : Disjoint D.range b.range)
    (hdD : Disjoint d.range D.range) (hdc : d.IsTransverse c) (hDc : D.IsTransverse c) {m ρ s : ℝ}
    (hρ : 0 < ρ) (hρw : 2 * ρ < w) (hρm : 4 * ρ < m) (hs : s = 1 ∨ s = -1)
    (hm : ∀ φ φ' : ℝ, d φ ∈ c.range → d φ' ∈ c.range → φ ≠ φ' → m ≤ |φ - φ'|)
    (hmD : ∀ φ φ' : ℝ, D φ ∈ c.range → D φ' ∈ c.range → φ ≠ φ' → m ≤ |φ - φ'|)
    {p₀ p₁ q₀ q₁ y₀ y₁ z₀ z₁ : ℝ} (hp : p₀ < p₁) (hp' : p₁ < p₀ + 1)
    (hpfree : ∀ u ∈ Ioo p₀ p₁, d u ∉ c.range) (hq : q₀ < q₁) (hq' : q₁ < q₀ + 1)
    (hqfree : ∀ u ∈ Ioo q₀ q₁, D u ∉ c.range) (hsp₀ : σd p₀ = s) (hsp₁ : σd p₁ = s)
    (hsq₀ : σD q₀ = s) (hsq₁ : σD q₁ = s) (hy : y₀ < y₁) (hy' : y₁ < y₀ + 1)
    (hyends : d p₀ = c y₀ ∧ d p₁ = c y₁ ∨ d p₀ = c y₁ ∧ d p₁ = c y₀) (hz : z₀ < z₁)
    (hz' : z₁ < z₀ + 1)
    (hzends : D q₀ = c z₀ ∧ D q₁ = c z₁ ∨ D q₀ = c z₁ ∧ D q₁ = c z₀)
    (hya : ∃ t ∈ Ioo y₀ y₁, c t ∈ a.range) (hyb : ∀ t ∈ Ioo y₀ y₁, c t ∉ b.range)
    (hzb : ∃ t ∈ Ioo z₀ z₁, c t ∈ b.range) (hza : ∀ t ∈ Ioo z₀ z₁, c t ∉ a.range)
    (hp₀ : ∀ t ∈ Ioo z₀ z₁, c t ≠ d p₀) (hq₁ : ∀ t ∈ Ioo y₀ y₁, c t ≠ D q₁) : G a b c := by
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have habs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hs0 : s ≠ 0 := fun h0 => by simp [h0] at habs
  have hr1 : |s * ρ| = ρ := by rw [abs_mul, habs, one_mul, abs_of_pos hρ]
  have hr2 : |s * (2 * ρ)| = 2 * ρ := by rw [abs_mul, habs, one_mul, abs_of_pos (by positivity)]
  have hw1 : |s * ρ| < w := by rw [hr1]; linarith
  have hw2 : |s * (2 * ρ)| < w := by rw [hr2]; exact hρw
  obtain ⟨C₁, hC₁⟩ := hd.band.exists_parallel hw1
  obtain ⟨C₂, hC₂⟩ := hd.band.exists_parallel hw2
  have hC : Disjoint C₁.range C₂.range := disjoint_left.2 fun x ⟨t, ht⟩ ⟨u, hu⟩ => by
    rw [hC₁] at ht
    rw [hC₂] at hu
    have := (hd.band.injective_mod (t, s * ρ) hw1 (u, s * (2 * ρ)) hw2 (ht.trans hu.symm)).1
    have := mul_left_cancel₀ hs0 this
    linarith
  have hL : IsClosed (C₂.range ∪ D.range) :=
    C₂.isCompact_range.isClosed.union D.isCompact_range.isClosed
  have hcorner : ∀ y, c y ∈ d.range → e (y, s * ρ) ∉ C₂.range ∪ D.range := by
    rintro y hy (h' | h')
    · exact disjoint_left.1 hC ⟨y, by rw [hC₁]⟩ h'
    · exact disjoint_left.1 hdD ((hd.mem_iff y _ hw1).2 hy) h'
  have hyd : c y₀ ∈ d.range ∧ c y₁ ∈ d.range := by
    rcases hyends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
    exacts [⟨⟨_, e₀⟩, ⟨_, e₁⟩⟩, ⟨⟨_, e₁⟩, ⟨_, e₀⟩⟩]
  obtain ⟨p, hpU, hpL, hpt, hpa', hpb', hpc', hpa, -, -, hpb, hpc, -, -⟩ := exists_arcCurve o hU hT
    ha hb hd heU hdU hda hdb hdc (mul_ne_zero hs0 hρ.ne') hw1 (by rw [hr1]; linarith) hm hC₁ hp hp'
    hpfree (by rw [hsp₀, ← mul_assoc, hss, one_mul]; exact hρ) hy hy' hyends hL
    (hcorner _ hyd.1) (hcorner _ hyd.2)
  have hqcorner : ∀ z, c z ∈ D.range → e (z, s * (2 * ρ)) ∉ p.range := by
    intro z hz h'
    rcases (hpL.subset ⟨h', .inl ⟨z, by rw [hC₂]⟩⟩).1 with ⟨t, -, ht⟩ | ⟨u, -, hu⟩
    · exact disjoint_left.1 hC ⟨t, ht⟩ ⟨z, by rw [hC₂]⟩
    · exact disjoint_left.1 hdD ⟨u, hu⟩ ((hD.mem_iff z _ hw2).2 hz)
  have hzD : c z₀ ∈ D.range ∧ c z₁ ∈ D.range := by
    rcases hzends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
    exacts [⟨⟨_, e₀⟩, ⟨_, e₁⟩⟩, ⟨⟨_, e₁⟩, ⟨_, e₀⟩⟩]
  obtain ⟨q, hqU, hqL, hqt, hqa', hqb', hqc', -, hqa, hqb, -, hqc, -, -⟩ := exists_arcCurve o hU hT
    ha hb hD heU hDU hDa hDb hDc (mul_ne_zero hs0 (by positivity)) hw2 (by rw [hr2]; linarith) hmD
    hC₂ hq hq' hqfree (by rw [hsq₀, ← mul_assoc, hss, one_mul]; positivity) hz hz' hzends
    p.isCompact_range.isClosed (hqcorner _ hzD.1) (hqcorner _ hzD.2)
  have hpq : Disjoint p.range q.range := by
    rw [disjoint_iff_inter_eq_empty, inter_comm, hqL, eq_empty_iff_forall_notMem]
    rintro x ⟨⟨t, htI, rfl⟩ | ⟨u, huI, rfl⟩, hxp⟩
    · rcases (hpL.subset ⟨hxp, .inl ⟨t, rfl⟩⟩).1 with ⟨t', -, ht'⟩ | ⟨u', hu'I, hu'⟩
      · exact disjoint_left.1 hC ⟨t', ht'⟩ ⟨t, rfl⟩
      rw [hC₂] at hu'
      obtain ⟨φ, hφ, rfl⟩ := (hd.exists_mem_iff hw2).1 hu'
      have hne : φ ≠ p₀ := fun h' => hp₀ t htI (h' ▸ hφ.symm)
      have hb₁ := abs_le.1 (show |σd φ * (s * (2 * ρ))| ≤ 2 * ρ by
        rw [abs_mul, hr2]; rcases hd.sign φ t hφ with e | e <;> simp [e])
      rw [hsp₀, hsp₁, ← mul_assoc, hss, one_mul] at hu'I
      by_cases h₁ : φ = p₁
      · subst h₁
        rw [hsp₁, ← mul_assoc, hss, one_mul] at hu'I
        linarith [hu'I.2]
      have hc₀ : d p₀ ∈ c.range ∧ d p₁ ∈ c.range := by
        rcases hyends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;> exact ⟨⟨_, e₀.symm⟩, ⟨_, e₁.symm⟩⟩
      refine hpfree φ ⟨?_, ?_⟩ ⟨t, hφ.symm⟩
      · rcases le_abs.1 (hm φ p₀ ⟨t, hφ.symm⟩ hc₀.1 hne) with k | k <;> linarith [hu'I.1]
      · rcases le_abs.1 (hm φ p₁ ⟨t, hφ.symm⟩ hc₀.2 h₁) with k | k <;> linarith [hu'I.2]
    · rcases (hpL.subset ⟨hxp, .inr ⟨u, rfl⟩⟩).1 with ⟨t, htI, ht⟩ | ⟨u', -, hu'⟩
      swap
      · exact disjoint_left.1 hdD ⟨u', hu'⟩ ⟨u, rfl⟩
      rw [hC₁] at ht
      obtain ⟨φ, hφ, rfl⟩ := (hD.exists_mem_iff hw1).1 ht.symm
      have hne : φ ≠ q₁ := fun h' => hq₁ t htI (h' ▸ hφ.symm)
      have hb₁ := abs_le.1 (show |σD φ * (s * ρ)| ≤ ρ by
        rw [abs_mul, hr1]; rcases hD.sign φ t hφ with e | e <;> simp [e])
      rw [hsq₀, hsq₁, ← mul_assoc, hss, one_mul] at huI
      by_cases h₀ : φ = q₀
      · subst h₀
        rw [hsq₀, ← mul_assoc, hss, one_mul] at huI
        linarith [huI.1]
      have hc₀ : D q₀ ∈ c.range ∧ D q₁ ∈ c.range := by
        rcases hzends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;> exact ⟨⟨_, e₀.symm⟩, ⟨_, e₁.symm⟩⟩
      refine hqfree φ ⟨?_, ?_⟩ ⟨t, hφ.symm⟩
      · rcases le_abs.1 (hmD φ q₀ ⟨t, hφ.symm⟩ hc₀.1 h₀) with k | k <;> linarith [huI.1]
      · rcases le_abs.1 (hmD φ q₁ ⟨t, hφ.symm⟩ hc₀.2 hne) with k | k <;> linarith [huI.2]
  obtain ⟨hab, hbc, hac⟩ := hT.shortPairs o hU hUc
  have h₁ := hpa hya
  have h₂ := hpb hyb
  have h₃ := hpc (by rw [hsp₀, hsp₁])
  have k₁ := hqa hza
  have k₂ := hqb hzb
  have k₃ := hqc (by rw [hsq₀, hsq₁])
  have hnp := isPreconnected_diff_of_odd o hU hUc hpU hT.subset₁ hpa' (by simp [h₁])
  have hnq := isPreconnected_diff_of_odd o hU hUc hqU hT.subset₂ hqb' (by simp [k₂])
  have hap : IsShortPairIn U a p :=
    ⟨hT.subset₁, hpU, hac.nonsep_left, hnp, hpa'.symm, by rw [inter_comm, h₁]⟩
  have hbp : IsShortPairIn U b p :=
    ⟨hT.subset₂, hpU, hbc.nonsep_left, hnp, hpb'.symm, by simp [h₂.symm.inter_eq]⟩
  have hcp : IsShortPairIn U c p :=
    ⟨hT.subset₃, hpU, hbc.nonsep_right, hnp, hpc'.symm, by rw [inter_comm, h₃]⟩
  have haq : IsShortPairIn U a q :=
    ⟨hT.subset₁, hqU, hac.nonsep_left, hnq, hqa'.symm, by simp [k₁.symm.inter_eq]⟩
  have hcq : IsShortPairIn U c q :=
    ⟨hT.subset₃, hqU, hbc.nonsep_right, hnq, hqc'.symm, by rw [inter_comm, k₃]⟩
  have hpq' : IsShortPairIn U p q :=
    ⟨hpU, hqU, hnp, hnq, SimpleClosedCurve.isTransverse_of_disjoint hpq, by simp [hpq.inter_eq]⟩
  refine hG.cone hab hbc hac hap hbp hcp (hG.rotate (hG.rotate (hG.of_disjoint hbp hap.symm
    hab.symm h₂.symm))) (hG.rotate (hG.swap (hG.of_disjoint hbp hcp.symm hbc h₂.symm))) ?_
  exact hG.cone hap hcp.symm hac haq hpq' hcq
    (hG.rotate (hG.rotate (hG.of_disjoint hpq' haq.symm hap.symm hpq)))
    (hG.rotate (hG.swap (hG.of_disjoint hpq' hcq.symm hcp.symm hpq)))
    (hG.of_disjoint haq hcq.symm hac k₁.symm)

end Canon
