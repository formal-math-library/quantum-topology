import Canon.Other.Proofs.Lemmas.Topology.OneManifoldBoundary
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Regular levels on a compact domain of the plane

A surface with boundary cut by a level is pulled back to a compact domain `Ω` of the plane with a
function `G` whose zeros form the level. At a regular level the zeros inside are locally lines and
each zero on the frontier is the end of one of them, through which the function is strictly
monotone along the frontier.
So the level consists of finitely many arcs, from frontier to frontier, and of circles.

## Main definitions

* `Canon.IsRegularLevel`: zero is a regular level of the function on the domain.

## Main results

* `Canon.exists_arc_of_charts`: the arc from a frontier point of a closed set which in charts is a
  line crossing the domain.
* `Canon.IsRegularLevel.exists_arc`: the arc from a zero on the frontier.
* `Canon.IsRegularLevel.finite_frontier_zero`: finitely many zeros on the frontier.
-/

noncomputable section

open Set Filter Topology Metric

namespace Canon

/-- Zero is a regular level of `G` on the compact plane domain `Ω`. -/
structure IsRegularLevel (Ω : Set ℂ) (G : ℂ → ℝ) : Prop where
  isCompact : IsCompact Ω
  continuousOn : ContinuousOn G Ω
  exists_interior_chart : ∀ z ∈ interior Ω, G z = 0 → ∃ ψ : ℂ → ℂ, IsOpenEmbedding ψ ∧ ψ 0 = z ∧
    range ψ ⊆ Ω ∧ ∀ w, G (ψ w) = 0 ↔ w.re = 0
  exists_frontier_chart : ∀ z ∈ frontier Ω, G z = 0 → ∃ ψ : ℂ → ℂ, IsOpenEmbedding ψ ∧ ψ 0 = z ∧
    (∀ w, ψ w ∈ Ω ↔ 0 ≤ w.im) ∧ (∀ w, 0 ≤ w.im → (G (ψ w) = 0 ↔ w.re = 0)) ∧
      (∀ w, 0 ≤ w.im → (0 < G (ψ w) ↔ 0 < w.re)) ∧ StrictMono fun s : ℝ => G (ψ s)

/-- In a chart in which the domain is the half plane, the frontier is the line and the inside the
open half plane. -/
theorem mem_interior_iff_of_chart {Ω : Set ℂ} {ψ : ℂ → ℂ} (hψ : IsOpenEmbedding ψ)
    (hΩ : ∀ w, ψ w ∈ Ω ↔ 0 ≤ w.im) (w : ℂ) : ψ w ∈ interior Ω ↔ 0 < w.im := by
  have e : ψ ⁻¹' interior Ω = interior {z : ℂ | 0 ≤ z.im} := by
    rw [hψ.isOpenMap.preimage_interior_eq_interior_preimage hψ.continuous]
    exact congrArg interior (Set.ext hΩ)
  exact Set.ext_iff.1 (e.trans (Complex.interior_setOfPred_le_im 0)) w

/-- In such a chart a point of the line is on the frontier. -/
theorem mem_frontier_iff_of_chart {Ω : Set ℂ} {ψ : ℂ → ℂ} (hψ : IsOpenEmbedding ψ)
    (hΩ : ∀ w, ψ w ∈ Ω ↔ 0 ≤ w.im) (hc : IsClosed Ω) (w : ℂ) :
    ψ w ∈ frontier Ω ↔ w.im = 0 := by
  rw [hc.frontier_eq, Set.mem_sdiff, hΩ, mem_interior_iff_of_chart hψ hΩ, not_lt]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

/-- A closed subset of a compact domain which inside is locally a line and at the frontier the end
of one: from each of its points on the frontier an arc of it runs inside to another one, and it
absorbs every connected part inside that meets it. -/
theorem exists_arc_of_charts {Ω Z : Set ℂ} (hΩ : IsCompact Ω) (hZ : IsClosed Z) (hZΩ : Z ⊆ Ω)
    (hin : ∀ z ∈ Z, z ∈ interior Ω → ∃ ψ : ℂ → ℂ, IsOpenEmbedding ψ ∧ ψ 0 = z ∧ range ψ ⊆ Ω ∧
      ∀ w, ψ w ∈ Z ↔ w.re = 0)
    (hfr : ∀ z ∈ Z, z ∈ frontier Ω → ∃ ψ : ℂ → ℂ, IsOpenEmbedding ψ ∧ ψ 0 = z ∧
      (∀ w, ψ w ∈ Ω ↔ 0 ≤ w.im) ∧ ∀ w, 0 ≤ w.im → (ψ w ∈ Z ↔ w.re = 0))
    {x : ℂ} (hx : x ∈ frontier Ω) (hxZ : x ∈ Z) :
    ∃ e : ℝ → ℂ, ContinuousOn e (Icc 0 1) ∧ InjOn e (Icc 0 1) ∧ e 0 = x ∧
      e 1 ∈ frontier Ω ∧ e 1 ∈ Z ∧ e '' Ioo 0 1 ⊆ interior Ω ∩ Z ∧
      ∀ S, IsPreconnected S → S ⊆ interior Ω ∩ Z →
        (S ∩ e '' Ioo 0 1).Nonempty → S ⊆ e '' Ioo 0 1 := by
  have : CompactSpace Z := isCompact_iff_compactSpace.1 (hΩ.of_isClosed_subset hZ hZΩ)
  let φ : Z → ℝ := fun z => infDist (z : ℂ) (frontier Ω)
  have hφ : ∀ z : Z, φ z = 0 ↔ (z : ℂ) ∈ frontier Ω := fun z =>
    (isClosed_frontier.mem_iff_infDist_zero ⟨x, hx⟩).symm
  have hpos : ∀ z : Z, 0 < φ z ↔ (z : ℂ) ∈ interior Ω := fun z => by
    rw [infDist_nonneg.lt_iff_ne, ne_comm, Ne, hφ, hΩ.isClosed.frontier_eq, Set.mem_sdiff, not_and,
      not_not]
    exact ⟨fun hh => hh (hZΩ z.2), fun hh _ => hh⟩
  have hM : OneManifoldBoundary φ := by
    have hI : Continuous fun t : ℝ => (t : ℂ) * Complex.I := by fun_prop
    refine ⟨(continuous_infDist_pt _).comp continuous_subtype_val, fun _ => infDist_nonneg,
      fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨ψ, hψ, h0, hr, hs⟩ := hin z z.2 ((hpos z).1 hz)
      let g : ℝ → Z := fun t => ⟨ψ (t * Complex.I), (hs _).2 (by simp)⟩
      refine ⟨g, ((hψ.continuous.comp hI).subtype_mk _).continuousOn, fun s _ t _ e => ?_,
        Subtype.ext (by simp [g, h0]), ?_, fun t _ => (hpos _).2 ?_⟩
      · simpa using congrArg Complex.im (hψ.injective (congrArg Subtype.val e))
      · rw [show g '' Ioo (-1) 1 = Subtype.val ⁻¹' (ψ '' {w : ℂ | |w.im| < 1}) from ?_]
        · exact (hψ.isOpenMap _ (isOpen_lt Complex.continuous_im.abs continuous_const)).preimage
            continuous_subtype_val
        ext y
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨t * Complex.I, by simpa [abs_lt] using ht, rfl⟩
        · rintro ⟨w, hw, he⟩
          refine ⟨w.im, abs_lt.1 hw, Subtype.ext ?_⟩
          rw [← he]
          exact congrArg ψ (Complex.ext (by simp [(hs w).1 (he ▸ y.2)]) (by simp))
      · exact interior_maximal hr hψ.isOpen_range (mem_range_self _)
    · obtain ⟨ψ, hψ, h0, hΩ', hs⟩ := hfr z z.2 ((hφ z).1 hz)
      let g : ℝ → Z := fun t => ⟨ψ ((max t 0 : ℝ) * Complex.I),
        (hs _ (by simp)).2 (by simp)⟩
      refine ⟨g, ((hψ.continuous.comp (hI.comp (continuous_id.max continuous_const))).subtype_mk
        _).continuousOn, fun s hs' t ht e => ?_, Subtype.ext (by simp [g, h0]), ?_,
        fun t ht => (hpos _).2 ?_⟩
      · simpa [hs'.1, ht.1] using congrArg Complex.im (hψ.injective (congrArg Subtype.val e))
      · rw [show g '' Ico 0 1 = Subtype.val ⁻¹' (ψ '' {w : ℂ | |w.im| < 1}) from ?_]
        · exact (hψ.isOpenMap _ (isOpen_lt Complex.continuous_im.abs continuous_const)).preimage
            continuous_subtype_val
        ext y
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨((max t 0 : ℝ) : ℂ) * Complex.I, by simpa [abs_of_nonneg, ht.1] using ht.2, rfl⟩
        · rintro ⟨w, hw, he⟩
          have him : 0 ≤ w.im := (hΩ' w).1 (hZΩ (he ▸ y.2))
          refine ⟨w.im, ⟨him, (abs_lt.1 hw).2⟩, Subtype.ext ?_⟩
          rw [← he]
          exact congrArg ψ (Complex.ext (by simp [(hs w him).1 (he ▸ y.2)]) (by simp [him]))
      · exact (mem_interior_iff_of_chart hψ hΩ' _).2 (by simp [ht.1])
  let x' : Z := ⟨x, hxZ⟩
  have hx' : φ x' = 0 := (hφ x').2 hx
  rcases hM.arc_or_circle x' with ⟨e, he⟩ | ⟨-, hc⟩
  swap
  · exact absurd (hc x' mem_connectedComponent) hx'.not_gt
  -- the arc, run from `x`
  obtain ⟨e, he, he0⟩ : ∃ e : Icc (0 : ℝ) 1 ≃ₜ connectedComponent x',
      (∀ t, φ (e t).1 = 0 ↔ t.1 = 0 ∨ t.1 = 1) ∧ ((e 0).1 : ℂ) = x := by
    have hpre : (e.symm ⟨x', mem_connectedComponent⟩).1 = 0 ∨
        (e.symm ⟨x', mem_connectedComponent⟩).1 = 1 := (he _).1 (by simpa using hx')
    rcases hpre with h0 | h1
    · refine ⟨e, he, ?_⟩
      rw [show (0 : Icc (0 : ℝ) 1) = e.symm ⟨x', mem_connectedComponent⟩ from Subtype.ext h0.symm]
      simp [x']
    · refine ⟨unitInterval.symmHomeomorph.trans e, fun t => ?_, ?_⟩
      · show φ (e (unitInterval.symm t)).1 = 0 ↔ _
        rw [he, unitInterval.coe_symm_eq]
        constructor <;> rintro (h | h) <;> first | (left; linarith) | (right; linarith)
      · show ((e (unitInterval.symm 0)).1 : ℂ) = x
        rw [unitInterval.symm_zero,
          show (1 : Icc (0 : ℝ) 1) = e.symm ⟨x', mem_connectedComponent⟩ from Subtype.ext h1.symm]
        simp [x']
  let γ : ℝ → ℂ := fun t => ((e (projIcc 0 1 zero_le_one t)).1 : ℂ)
  have hγ : ∀ t : Icc (0 : ℝ) 1, γ t = ((e t).1 : ℂ) := fun t => by simp [γ, projIcc_val]
  have hI : ∀ t : Icc (0 : ℝ) 1, t.1 ∈ Ioo (0 : ℝ) 1 → ((e t).1 : ℂ) ∈ interior Ω := by
    intro t ht
    refine (hpos _).1 (infDist_nonneg.lt_of_ne fun e0 => ?_)
    rcases (he t).1 e0.symm with h | h
    exacts [ht.1.ne' h, ht.2.ne h]
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨γ, Continuous.continuousOn (by fun_prop), fun s hs t ht hst => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hγ ⟨s, hs⟩, hγ ⟨t, ht⟩] at hst
    exact congrArg Subtype.val (e.injective (Subtype.ext (Subtype.ext hst)))
  · simpa using (hγ 0).trans he0
  · rw [hγ ⟨1, h1⟩]
    exact (hφ _).1 ((he _).2 (Or.inr rfl))
  · rw [hγ ⟨1, h1⟩]
    exact (e _).1.2
  · rintro _ ⟨t, ht, rfl⟩
    rw [hγ ⟨t, Ioo_subset_Icc_self ht⟩]
    exact ⟨hI _ ht, (e _).1.2⟩
  · rintro S hS hSZ ⟨_, hzS, t, ht, rfl⟩ y hy
    rw [hγ ⟨t, Ioo_subset_Icc_self ht⟩] at hzS
    have hS' : IsPreconnected (Subtype.val ⁻¹' S : Set Z) := by
      refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rwa [Subtype.image_preimage_coe, inter_eq_right.2 fun z hz => (hSZ hz).2]
    have hsub := hS'.subset_connectedComponent (x := (e ⟨t, Ioo_subset_Icc_self ht⟩).1) hzS
    rw [← connectedComponent_eq (e ⟨t, Ioo_subset_Icc_self ht⟩).2] at hsub
    obtain ⟨hyi, hyG⟩ := hSZ hy
    obtain ⟨s, hs⟩ := e.surjective ⟨⟨y, hyG⟩, hsub hy⟩
    refine ⟨s, ?_, by rw [hγ, hs]⟩
    have hne : φ (e s).1 ≠ 0 := by rw [hs]; exact ((hpos _).2 hyi).ne'
    rw [Ne, he, not_or] at hne
    exact ⟨s.2.1.lt_of_ne (Ne.symm hne.1), s.2.2.lt_of_ne hne.2⟩

namespace IsRegularLevel

variable {Ω : Set ℂ} {G : ℂ → ℝ}

theorem isClosed (h : IsRegularLevel Ω G) : IsClosed Ω := h.isCompact.isClosed

theorem neg (h : IsRegularLevel Ω G) : IsRegularLevel Ω fun z => -G z := by
  refine ⟨h.isCompact, h.continuousOn.neg, fun z hz hG => ?_, fun z hz hG => ?_⟩
  · obtain ⟨ψ, hψ, h0, hr, hs⟩ := h.exists_interior_chart z hz (neg_eq_zero.1 hG)
    exact ⟨ψ, hψ, h0, hr, fun w => neg_eq_zero.trans (hs w)⟩
  · obtain ⟨ψ, hψ, h0, hΩ, hz', hp, hmono⟩ := h.exists_frontier_chart z hz (neg_eq_zero.1 hG)
    -- the chart is mirrored in the vertical line
    let R : ℂ ≃ₜ ℂ :=
      { toFun := fun w => -(starRingEnd ℂ w)
        invFun := fun w => -(starRingEnd ℂ w)
        left_inv := fun w => by simp
        right_inv := fun w => by simp
        continuous_toFun := Complex.continuous_conj.neg
        continuous_invFun := Complex.continuous_conj.neg }
    refine ⟨ψ ∘ R, hψ.comp R.isOpenEmbedding, by simp [R, h0], fun w => by simp [R, hΩ],
      fun w hw => by simpa [R] using hz' (R w) (by simpa [R] using hw), fun w hw => ?_,
        fun a b hab => ?_⟩
    case' refine_2 => simpa [R] using hmono (neg_lt_neg hab)
    have h₁ := hz' (R w) (by simpa [R] using hw)
    have h₂ := hp (R w) (by simpa [R] using hw)
    simp only [Function.comp_apply, neg_pos]
    simp only [R, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, Complex.neg_re, Complex.conj_re,
      neg_eq_zero, neg_pos] at h₁ h₂ ⊢
    rcases lt_trichotomy (G (ψ (-(starRingEnd ℂ w)))) 0 with e | e | e
    · refine ⟨fun _ => ?_, fun _ => e⟩
      exact lt_of_le_of_ne (not_lt.1 (mt h₂.2 e.not_gt)) (Ne.symm (mt h₁.2 e.ne))
    · exact ⟨fun h => absurd e h.ne, fun h => absurd (h₁.1 e) h.ne'⟩
    · exact ⟨fun h => absurd h e.not_gt, fun h => absurd (h₂.1 e) h.not_gt⟩

/-- The zeros on the frontier are finitely many. -/
theorem finite_frontier_zero (h : IsRegularLevel Ω G) :
    {z | z ∈ frontier Ω ∧ G z = 0}.Finite := by
  have hS : IsCompact {z | z ∈ frontier Ω ∧ G z = 0} :=
    (h.isCompact.of_isClosed_subset isClosed_frontier h.isClosed.frontier_subset).of_isClosed_subset
      ((h.continuousOn.mono h.isClosed.frontier_subset).preimage_isClosed_of_isClosed
        isClosed_frontier isClosed_singleton) fun z hz => hz.1
  refine hS.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun z hz => ?_)
  obtain ⟨ψ, hψ, h0, hΩ, hz', -, -⟩ := h.exists_frontier_chart z hz.1 hz.2
  refine ⟨range ψ, hψ.isOpen_range, eq_singleton_iff_unique_mem.2
    ⟨⟨⟨0, h0⟩, hz⟩, ?_⟩⟩
  rintro _ ⟨⟨w, rfl⟩, hwf, hw0⟩
  have him := (mem_frontier_iff_of_chart hψ hΩ h.isClosed w).1 hwf
  rw [← h0, Complex.ext (show w.re = (0 : ℂ).re from (hz' w him.ge).1 hw0) (by simpa using him)]

/-- From every zero on the frontier an arc of zeros runs inside to another one, and it absorbs
every connected set of inner zeros that meets it. -/
theorem exists_arc (h : IsRegularLevel Ω G) {x : ℂ} (hx : x ∈ frontier Ω) (hx0 : G x = 0) :
    ∃ e : ℝ → ℂ, ContinuousOn e (Icc 0 1) ∧ InjOn e (Icc 0 1) ∧ e 0 = x ∧
      e 1 ∈ frontier Ω ∧ G (e 1) = 0 ∧ e '' Ioo 0 1 ⊆ {z | z ∈ interior Ω ∧ G z = 0} ∧
      ∀ S, IsPreconnected S → S ⊆ {z | z ∈ interior Ω ∧ G z = 0} →
        (S ∩ e '' Ioo 0 1).Nonempty → S ⊆ e '' Ioo 0 1 := by
  set Z : Set ℂ := {z | z ∈ Ω ∧ G z = 0}
  have hZ : IsClosed Z := h.continuousOn.preimage_isClosed_of_isClosed h.isClosed isClosed_singleton
  obtain ⟨e, hec, hei, he0, he1, he1Z, heZ, heS⟩ := exists_arc_of_charts h.isCompact hZ
    (fun z hz => hz.1)
    (fun z hz hzi => by
      obtain ⟨ψ, hψ, h0, hr, hs⟩ := h.exists_interior_chart z hzi hz.2
      exact ⟨ψ, hψ, h0, hr, fun w => (and_iff_right (hr (mem_range_self w))).trans (hs w)⟩)
    (fun z hz hzf => by
      obtain ⟨ψ, hψ, h0, hΩ, hs, -, -⟩ := h.exists_frontier_chart z hzf hz.2
      exact ⟨ψ, hψ, h0, hΩ, fun w hw => (and_iff_right ((hΩ w).2 hw)).trans (hs w hw)⟩)
    hx ⟨h.isClosed.frontier_subset hx, hx0⟩
  exact ⟨e, hec, hei, he0, he1, he1Z.2, heZ.trans fun z hz => ⟨hz.1, hz.2.2⟩,
    fun S hS hSZ => heS S hS fun z hz => ⟨(hSZ hz).1, interior_subset (hSZ hz).1, (hSZ hz).2⟩⟩

end IsRegularLevel

end Canon

end
