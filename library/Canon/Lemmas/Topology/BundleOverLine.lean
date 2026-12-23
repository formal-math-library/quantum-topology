/-
A locally trivial map to the real line is a trivial bundle.
-/
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Locally trivial maps to the line

A map `proj : Z → ℝ` that has a local trivialisation with fibre `F` around every point of the
line is a trivial bundle: `Z` is homeomorphic to `ℝ × F` over the line.  Trivialisations over
overlapping intervals are glued at a point of the overlap, after the fibre coordinate of one
of them is changed by a homeomorphism of the fibre (`Bundle.Trivialization.piecewiseLe`).  This
gives a trivialisation over every closed interval, then trivialisations over the intervals
`[-(k + 1), k + 1]` that agree where they are all defined, and these fit together to a
homeomorphism.

## Main results

* `Bundle.Trivialization.exists_Icc_subset_baseSet`: a map that is locally trivial over a
  densely ordered conditionally complete linear order is trivial over every closed interval.
* `Bundle.Trivialization.exists_homeomorph_of_forall_exists_mem_baseSet`: a map that is locally
  trivial over the real line is a trivial bundle.
-/

open Set Bundle Topology

namespace Bundle.Trivialization

variable {B F Z : Type*} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace Z]

/-- A map to a densely ordered, conditionally complete linear order that has a local
trivialisation with fibre `F` around every point of the base has a trivialisation over every
closed interval.  For a fibre bundle given by a family of fibres this is
`FiberBundle.exists_trivialization_Icc_subset`. -/
theorem exists_Icc_subset_baseSet {proj : Z → B} [ConditionallyCompleteLinearOrder B]
    [OrderTopology B] [DenselyOrdered B]
    (h : ∀ b : B, ∃ e : Trivialization F proj, b ∈ e.baseSet) (a b : B) :
    ∃ e : Trivialization F proj, Icc a b ⊆ e.baseSet := by
  rcases lt_or_ge b a with hba | hab
  · obtain ⟨e, -⟩ := h a
    exact ⟨e, by simp [Icc_eq_empty_of_lt hba]⟩
  let s : Set B := {x | ∃ e : Trivialization F proj, Icc a x ⊆ e.baseSet}
  have ha : a ∈ s := by
    obtain ⟨e, he⟩ := h a
    exact ⟨e, by simpa using he⟩
  suffices hs : Icc a b ⊆ s from hs (right_mem_Icc.2 hab)
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ha ?_
  · -- the set of good end points is closed in the interval
    refine isClosed_of_closure_subset fun c hc => ?_
    have hcab : c ∈ Icc a b :=
      (closure_minimal inter_subset_right isClosed_Icc) hc
    refine ⟨?_, hcab⟩
    rcases hcab.1.eq_or_lt with rfl | hlt
    · exact ha
    obtain ⟨ec, hec⟩ := h c
    obtain ⟨c', hc', hc'e⟩ : ∃ c' ∈ Ico a c, Ioc c' c ⊆ ec.baseSet :=
      (mem_nhdsLE_iff_exists_mem_Ico_Ioc_subset hlt).1
        (mem_nhdsWithin_of_mem_nhds <| IsOpen.mem_nhds ec.open_baseSet hec)
    obtain ⟨d, hdc', ⟨ed, hed⟩, hdab⟩ : ∃ d, c' < d ∧ d ∈ s ∧ d ∈ Icc a b := by
      obtain ⟨d, hd, hd'⟩ := mem_closure_iff.1 hc (Ioi c') isOpen_Ioi hc'.2
      exact ⟨d, hd, hd'.1, hd'.2⟩
    rcases le_or_gt c d with hcd | hdc
    · exact ⟨ed, (Icc_subset_Icc_right hcd).trans hed⟩
    · refine ⟨ed.piecewiseLe ec d (hed ⟨hdab.1, le_rfl⟩) (hc'e ⟨hdc', hdc.le⟩), subset_ite.2 ?_⟩
      exact ⟨fun x hx => hed ⟨hx.1.1, hx.2⟩,
        fun x hx => hc'e ⟨hdc'.trans (not_le.1 hx.2), hx.1.2⟩⟩
  · -- a good end point has good end points just above it
    rintro x ⟨⟨e, he⟩, hx⟩
    obtain ⟨u, hu, hue⟩ : ∃ u ∈ Ioc x b, Ico x u ⊆ e.baseSet :=
      (mem_nhdsGE_iff_exists_mem_Ioc_Ico_subset hx.2).1
        (mem_nhdsWithin_of_mem_nhds <| IsOpen.mem_nhds e.open_baseSet (he ⟨hx.1, le_rfl⟩))
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT hu.1) fun y hy => ⟨e, fun t ht => ?_⟩
    rcases le_or_gt t x with htx | hxt
    · exact he ⟨ht.1, htx⟩
    · exact hue ⟨hxt.le, ht.2.trans_lt hy.2⟩

variable {proj : Z → ℝ}

/-- A trivialisation over a neighbourhood of `[-r, r]` extends to one over a neighbourhood of a
larger interval `[-s, s]` over which there is some trivialisation: the new one agrees with the
old one over `[-r, r]`. -/
theorem exists_forall_eq_of_Icc_subset (e g : Trivialization F proj) {r s : ℝ} (hr : 0 ≤ r)
    (hrs : r ≤ s) (he : Icc (-r) r ⊆ e.baseSet) (hg : Icc (-s) s ⊆ g.baseSet) :
    ∃ e' : Trivialization F proj, Icc (-s) s ⊆ e'.baseSet ∧
      ∀ z, proj z ∈ Icc (-r) r → e' z = e z := by
  have hr1 : r ∈ e.baseSet := he ⟨by linarith, le_rfl⟩
  have hr2 : r ∈ g.baseSet := hg ⟨by linarith, hrs⟩
  let e₁ := e.piecewiseLe g r hr1 hr2
  have he₁ : ∀ z, proj z ≤ r → e₁ z = e z := fun z hz => by
    simp [e₁, piecewiseLe, piecewiseLeOfEq, piecewise, hz]
  have hb₁ : Icc (-r) s ⊆ e₁.baseSet :=
    subset_ite.2 ⟨fun x hx => he ⟨hx.1.1, hx.2⟩,
      fun x hx => hg ⟨by linarith [hx.1.1], hx.1.2⟩⟩
  have hm1 : -r ∈ g.baseSet := hg ⟨by linarith, by linarith⟩
  have hm2 : -r ∈ e₁.baseSet := hb₁ ⟨le_rfl, by linarith⟩
  let g' := g.transFiberHomeomorph (g.coordChangeHomeomorph e₁ hm1 hm2)
  have Heq : ∀ p, proj p = -r → g' p = e₁ p := by
    intro p hp
    have h1 : proj p ∈ g.baseSet := hp ▸ hm1
    have h2 : proj p ∈ e₁.baseSet := hp ▸ hm2
    ext1
    · simp [g', h1, h2]
    · change g.coordChange e₁ (-r) (g p).2 = (e₁ p).2
      rw [← hp]
      exact g.coordChange_apply_snd e₁ h1
  let e₂ := g'.piecewiseLeOfEq e₁ (-r) hm1 hm2 Heq
  refine ⟨e₂, subset_ite.2 ⟨fun x hx => hg ⟨hx.1.1, ?_⟩,
    fun x hx => hb₁ ⟨(not_le.1 hx.2).le, hx.1.2⟩⟩, fun z hz => ?_⟩
  · have := hx.2
    simp only [mem_Iic] at this
    linarith
  · rcases hz.1.eq_or_lt with h | h
    · have h3 : e₂ z = g' z := by
        simp [e₂, piecewiseLeOfEq, piecewise, h.symm.le]
      rw [h3, Heq z h.symm, he₁ z hz.2]
    · have h3 : e₂ z = e₁ z := by
        simp [e₂, piecewiseLeOfEq, piecewise, not_le.2 h]
      rw [h3, he₁ z hz.2]

/-- A map to the real line that has a local trivialisation with fibre `F` around every point
has trivialisations over neighbourhoods of the intervals `[-(k + 1), k + 1]` that agree, each
with the next one, over the smaller of the two intervals. -/
theorem exists_seq_of_forall_exists_mem_baseSet
    (h : ∀ b : ℝ, ∃ e : Trivialization F proj, b ∈ e.baseSet) :
    ∃ E : ℕ → Trivialization F proj, (∀ k : ℕ, Icc (-(k + 1 : ℝ)) (k + 1) ⊆ (E k).baseSet) ∧
      ∀ (k : ℕ) (z : Z), proj z ∈ Icc (-(k + 1 : ℝ)) (k + 1) → E (k + 1) z = E k z := by
  have step : ∀ (k : ℕ)
      (e : {e : Trivialization F proj // Icc (-(k + 1 : ℝ)) (k + 1) ⊆ e.baseSet}),
      ∃ e' : {e : Trivialization F proj //
          Icc (-((k + 1 : ℕ) + 1 : ℝ)) ((k + 1 : ℕ) + 1) ⊆ e.baseSet},
        ∀ z, proj z ∈ Icc (-(k + 1 : ℝ)) (k + 1) → e'.1 z = e.1 z := by
    intro k e
    obtain ⟨g, hg⟩ := exists_Icc_subset_baseSet h (-((k + 1 : ℕ) + 1 : ℝ)) ((k + 1 : ℕ) + 1)
    obtain ⟨e', he', hee'⟩ := exists_forall_eq_of_Icc_subset e.1 g (by positivity)
      (by push_cast; linarith) e.2 hg
    exact ⟨⟨e', he'⟩, hee'⟩
  choose next hnext using step
  obtain ⟨e₀, he₀⟩ := exists_Icc_subset_baseSet h (-((0 : ℕ) + 1 : ℝ)) ((0 : ℕ) + 1)
  let E : (k : ℕ) → {e : Trivialization F proj // Icc (-(k + 1 : ℝ)) (k + 1) ⊆ e.baseSet} :=
    fun k => Nat.rec ⟨e₀, he₀⟩ next k
  exact ⟨fun k => (E k).1, fun k => (E k).2, fun k z hz => hnext k (E k) z hz⟩

/-- A map to the real line that has a local trivialisation with fibre `F` around every point is
a trivial bundle: its source is homeomorphic to the product of the line with `F`, and the map
is the first projection. -/
theorem exists_homeomorph_of_forall_exists_mem_baseSet
    (h : ∀ b : ℝ, ∃ e : Trivialization F proj, b ∈ e.baseSet) :
    ∃ φ : Z ≃ₜ ℝ × F, ∀ z, (φ z).1 = proj z := by
  obtain ⟨E, hE, hEc⟩ := exists_seq_of_forall_exists_mem_baseSet h
  have hIcc : ∀ {k j : ℕ}, k ≤ j → Icc (-(k + 1 : ℝ)) (k + 1) ⊆ Icc (-(j + 1 : ℝ)) (j + 1) :=
    fun {k j} hkj => by
      have hkj' : (k : ℝ) ≤ j := by exact_mod_cast hkj
      exact Icc_subset_Icc (by linarith) (by linarith)
  -- the trivialisations agree over the smaller interval
  have mono : ∀ k j : ℕ, k ≤ j → ∀ z, proj z ∈ Icc (-(k + 1 : ℝ)) (k + 1) → E j z = E k z := by
    intro k j hkj
    induction j, hkj using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m hkm ih => exact fun z hz => (hEc m z (hIcc hkm hz)).trans (ih z hz)
  have monoSymm : ∀ k j : ℕ, k ≤ j → ∀ p : ℝ × F, p.1 ∈ Icc (-(k + 1 : ℝ)) (k + 1) →
      (E j).toOpenPartialHomeomorph.symm p = (E k).toOpenPartialHomeomorph.symm p := by
    rintro k j hkj ⟨x, v⟩ hx
    have hz : proj ((E k).toOpenPartialHomeomorph.symm (x, v)) = x :=
      (E k).proj_symm_apply' (hE k hx)
    have hx' : proj ((E k).toOpenPartialHomeomorph.symm (x, v)) ∈
        Icc (-(k + 1 : ℝ)) (k + 1) := by
      rw [hz]
      exact hx
    have hzs : (E k).toOpenPartialHomeomorph.symm (x, v) ∈ (E j).source :=
      (E j).mem_source.2 (hE j (hIcc hkj hx'))
    have h1 : E j ((E k).toOpenPartialHomeomorph.symm (x, v)) = (x, v) := by
      rw [mono k j hkj _ hx']
      exact (E k).apply_symm_apply' (hE k hx)
    have h2 := (E j).toOpenPartialHomeomorph.left_inv hzs
    rw [← h2]
    exact congrArg _ h1.symm
  -- the index of the interval that is used at a point of the line
  let N : ℝ → ℕ := fun x => ⌈|x|⌉₊
  have hN : ∀ x : ℝ, x ∈ Ioo (-(N x + 1 : ℝ)) (N x + 1) := fun x => by
    have := Nat.le_ceil |x|
    have h2 := abs_le.1 this
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hΦ : ∀ (k : ℕ) (z : Z), proj z ∈ Icc (-(k + 1 : ℝ)) (k + 1) →
      E (N (proj z)) z = E k z := fun k z hz =>
    (mono _ _ (le_max_left _ k) z (Ioo_subset_Icc_self (hN _))).symm.trans
      (mono _ _ (le_max_right _ k) z hz)
  have hΨ : ∀ (k : ℕ) (p : ℝ × F), p.1 ∈ Icc (-(k + 1 : ℝ)) (k + 1) →
      (E (N p.1)).toOpenPartialHomeomorph.symm p = (E k).toOpenPartialHomeomorph.symm p :=
    fun k p hp =>
      (monoSymm _ _ (le_max_left _ k) p (Ioo_subset_Icc_self (hN _))).symm.trans
        (monoSymm _ _ (le_max_right _ k) p hp)
  have hmem : ∀ x : ℝ, x ∈ (E (N x)).baseSet := fun x => hE _ (Ioo_subset_Icc_self (hN x))
  refine ⟨
    { toFun := fun z => E (N (proj z)) z
      invFun := fun p => (E (N p.1)).toOpenPartialHomeomorph.symm p
      left_inv := fun z => ?_
      right_inv := fun p => ?_
      continuous_toFun := continuous_iff_continuousAt.2 fun z => ?_
      continuous_invFun := continuous_iff_continuousAt.2 fun p => ?_ }, fun z => ?_⟩
  · have h1 : (E (N (proj z)) z).1 = proj z := (E _).coe_fst' (hmem _)
    change (E (N (E (N (proj z)) z).1)).toOpenPartialHomeomorph.symm (E (N (proj z)) z) = z
    rw [h1]
    exact (E _).toOpenPartialHomeomorph.left_inv ((E _).mem_source.2 (hmem _))
  · obtain ⟨x, v⟩ := p
    have h1 : proj ((E (N x)).toOpenPartialHomeomorph.symm (x, v)) = x :=
      (E _).proj_symm_apply' (hmem x)
    change E (N (proj ((E (N x)).toOpenPartialHomeomorph.symm (x, v))))
      ((E (N x)).toOpenPartialHomeomorph.symm (x, v)) = (x, v)
    rw [h1]
    exact (E _).apply_symm_apply' (hmem x)
  · have hzs : z ∈ (E (N (proj z))).source := (E _).mem_source.2 (hmem _)
    have hU : proj ⁻¹' Ioo (-(N (proj z) + 1 : ℝ)) (N (proj z) + 1) ∈ 𝓝 z :=
      ((E _).continuousAt_proj hzs).preimage_mem_nhds (Ioo_mem_nhds (hN _).1 (hN _).2)
    refine ((E (N (proj z))).toOpenPartialHomeomorph.continuousAt hzs).congr ?_
    exact Filter.eventuallyEq_of_mem hU fun z' hz' => (hΦ _ z' (Ioo_subset_Icc_self hz')).symm
  · have hps : p ∈ (E (N p.1)).target := (E _).mem_target.2 (hmem _)
    have hV : Ioo (-(N p.1 + 1 : ℝ)) (N p.1 + 1) ×ˢ (univ : Set F) ∈ 𝓝 p :=
      prod_mem_nhds (Ioo_mem_nhds (hN _).1 (hN _).2) Filter.univ_mem
    refine ((E (N p.1)).toOpenPartialHomeomorph.continuousAt_symm hps).congr ?_
    exact Filter.eventuallyEq_of_mem hV fun p' hp' =>
      (hΨ _ p' (Ioo_subset_Icc_self hp'.1)).symm
  · exact (E _).coe_fst' (hmem _)

end Bundle.Trivialization
