/-
Nested sublevel sets of two functions with the same zero set.
-/
import Canon.Lemmas.RegularNeighbourhood.Between
import Canon.Lemmas.RegularNeighbourhood.ProductIsotopy
import Canon.Manifold3.WaldhausenSphere
import Canon.FurtherTheorems.SmoothNeighbourhood

/-!
# Nested sublevel sets of two functions

Two smooth functions which define regular neighbourhoods of one set have sublevel sets that lie in
each other in turn.  The region `W` between a level of the first and the next level of the second
one deforms onto both levels.  If each of its components is a product from the one level to the
other, then the two neighbourhoods are isotopic.

## Main definitions

* `ComparisonTheorems.RegularNeighbourhood.NestedLevels`: the levels.

## Main results

* `ComparisonTheorems.RegularNeighbourhood.isSmoothRegularNeighbourhood_three`: the regular neighbourhoods
  of tame sets in three-space are regular neighbourhoods in the manifold.
* `ComparisonTheorems.RegularNeighbourhood.exists_nestedLevels`: the levels exist.
* `ComparisonTheorems.RegularNeighbourhood.NestedLevels.left_component`,
  `ComparisonTheorems.RegularNeighbourhood.NestedLevels.right_component`: the components of the region.
* `ComparisonTheorems.RegularNeighbourhood.NestedLevels.isotopic`: the isotopy, from the products.
-/

open Set Function Filter Topology
open scoped ContDiff unitInterval

noncomputable section

namespace ComparisonTheorems.RegularNeighbourhood

variable {E : Type*} [NormedAddCommGroup E]

/-- The sublevel sets of the smooth functions `ρ` and `τ` at the levels `b' < b < b₁` of `τ` and
`a < c < c₁` of `ρ` are nested, `{τ ≤ b'} ⊂ {ρ ≤ a} ⊂ {τ ≤ b} ⊂ {ρ ≤ c} ⊂ {τ ≤ b₁} ⊂ {ρ ≤ c₁}`, each
in the interior of the next one, they are compact, and the functions have no critical points between
these levels. -/
structure NestedLevels [NormedSpace ℝ E] (ρ τ : E → ℝ) (b' a b c b₁ c₁ : ℝ) : Prop where
  contDiff_left : ContDiff ℝ ∞ ρ
  contDiff_right : ContDiff ℝ ∞ τ
  isCompact_left : IsCompact {x | ρ x ≤ c₁}
  isCompact_right : IsCompact {x | τ x ≤ b₁}
  regular_left : ∀ x, ρ x ∈ Icc a c₁ → fderiv ℝ ρ x ≠ 0
  regular_right : ∀ x, τ x ∈ Icc b' b₁ → fderiv ℝ τ x ≠ 0
  lt_left : a < c
  lt_left' : c < c₁
  lt_right : b' < b
  lt_right' : b < b₁
  sub_one : ∀ x, τ x ≤ b' → ρ x < a
  sub_two : ∀ x, ρ x ≤ a → τ x < b
  sub_three : ∀ x, τ x ≤ b → ρ x < c
  sub_four : ∀ x, ρ x ≤ c → τ x < b₁
  sub_five : ∀ x, τ x ≤ b₁ → ρ x < c₁

/-- The sublevel sets of a function shrink to its zero set. -/
theorem exists_sublevel_subset {X : Type*} [TopologicalSpace X] {ρ : X → ℝ} (hρ : Continuous ρ)
    (h0 : ∀ x, 0 ≤ ρ x) {ε : ℝ} (hε : 0 < ε) (hK : IsCompact {x | ρ x ≤ ε}) {U : Set X}
    (hU : IsOpen U) (hXU : ∀ x, ρ x = 0 → x ∈ U) :
    ∃ δ, 0 < δ ∧ δ < ε ∧ ∀ x, ρ x ≤ δ → x ∈ U := by
  rcases ({x | ρ x ≤ ε} \ U).eq_empty_or_nonempty with h | h
  · exact ⟨ε / 2, half_pos hε, half_lt_self hε, fun x hx => by
      by_contra hxU
      exact h.subset ⟨hx.trans (half_le_self hε.le), hxU⟩⟩
  · obtain ⟨y, hy, hmin⟩ := (hK.diff hU).exists_isMinOn h hρ.continuousOn
    have hy0 : 0 < ρ y := (h0 y).lt_of_ne fun h => hy.2 (hXU y h.symm)
    refine ⟨min (ε / 2) (ρ y / 2), lt_min (half_pos hε) (half_pos hy0),
      (min_le_left _ _).trans_lt (half_lt_self hε), fun x hx => ?_⟩
    by_contra hxU
    have h1 : ρ y ≤ ρ x := hmin ⟨hx.trans ((min_le_left _ _).trans (half_le_self hε.le)), hxU⟩
    linarith [hx.trans (min_le_right _ _)]

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The regular neighbourhoods of tame sets in three-space are regular neighbourhoods in the
manifold. -/
theorem isSmoothRegularNeighbourhood_three {X N : Set (EuclideanSpace ℝ (Fin 3))}
    (h : Manifold3.IsSmoothRegularNeighbourhood X N) :
    Supplements.IsSmoothRegularNeighbourhood 3 X N := by
  obtain ⟨-, hN, ρ, ε, hε, hρ, h0, hX, hs, hc⟩ := h
  refine ⟨hN, ρ, ε, hε, hρ.contMDiff, h0, hX, hs, fun x hx hxX => ?_⟩
  rw [mfderiv_eq_fderiv]
  exact hc x hx hxX

/-- **Two smooth regular neighbourhoods of one set have nested sublevel sets.** -/
theorem exists_nestedLevels {X N N' : Set (EuclideanSpace ℝ (Fin 3))}
    (h : Supplements.IsSmoothRegularNeighbourhood 3 X N)
    (h' : Supplements.IsSmoothRegularNeighbourhood 3 X N') :
    ∃ (ρ τ : EuclideanSpace ℝ (Fin 3) → ℝ) (b' a b c b₁ c₁ : ℝ), NestedLevels ρ τ b' a b c b₁ c₁ ∧
      Surface.IsotopicWithCompactSupport {x | ρ x ≤ c} N ∧
      Surface.IsotopicWithCompactSupport {x | τ x ≤ b} N' := by
  obtain ⟨hN, ρ, c₁, hc₁, hρ, hρ0, hρX, rfl, hρr⟩ := h
  obtain ⟨hN', τ, ε, hε, hτ, hτ0, hτX, rfl, hτr⟩ := h'
  rw [contMDiff_iff_contDiff] at hρ hτ
  simp only [mfderiv_eq_fderiv] at hρr hτr
  have hzero : ∀ x, ρ x = 0 ↔ τ x = 0 := fun x => (hρX x).trans (hτX x).symm
  have hKρ : ∀ c ≤ c₁, IsCompact {x | ρ x ≤ c} := fun c hc =>
    hN.of_isClosed_subset (isClosed_le hρ.continuous continuous_const) fun x hx => le_trans hx hc
  have hKτ : ∀ b ≤ ε, IsCompact {x | τ x ≤ b} := fun b hb =>
    hN'.of_isClosed_subset (isClosed_le hτ.continuous continuous_const) fun x hx => le_trans hx hb
  have hρo : ∀ c, IsOpen {x | ρ x < c} := fun c => isOpen_lt hρ.continuous continuous_const
  have hτo : ∀ b, IsOpen {x | τ x < b} := fun b => isOpen_lt hτ.continuous continuous_const
  have hρr' : ∀ a, 0 < a → ∀ x, ρ x ∈ Icc a c₁ → fderiv ℝ ρ x ≠ 0 := fun a ha x hx =>
    hρr x hx.2 fun h => (ha.trans_le hx.1).ne' ((hρX x).2 h)
  have hτr' : ∀ a, 0 < a → ∀ x, τ x ∈ Icc a ε → fderiv ℝ τ x ≠ 0 := fun a ha x hx =>
    hτr x hx.2 fun h => (ha.trans_le hx.1).ne' ((hτX x).2 h)
  obtain ⟨b₁, hb₁, hb₁ε, h5⟩ := exists_sublevel_subset hτ.continuous hτ0 hε hN' (hρo c₁)
    fun x hx => ((hzero x).2 hx).trans_lt hc₁
  obtain ⟨c, hc, hcc₁, h4⟩ := exists_sublevel_subset hρ.continuous hρ0 hc₁ hN (hτo b₁)
    fun x hx => ((hzero x).1 hx).trans_lt hb₁
  obtain ⟨b, hb, hbb₁, h3⟩ := exists_sublevel_subset hτ.continuous hτ0 hb₁ (hKτ b₁ hb₁ε.le) (hρo c)
    fun x hx => ((hzero x).2 hx).trans_lt hc
  obtain ⟨a, ha, hac, h2⟩ := exists_sublevel_subset hρ.continuous hρ0 hc (hKρ c hcc₁.le) (hτo b)
    fun x hx => ((hzero x).1 hx).trans_lt hb
  obtain ⟨b', hb', hbb', h1⟩ := exists_sublevel_subset hτ.continuous hτ0 hb
    (hKτ b (hbb₁.trans hb₁ε).le) (hρo a) fun x hx => ((hzero x).2 hx).trans_lt ha
  refine ⟨ρ, τ, b', a, b, c, b₁, c₁, ⟨hρ, hτ, hN, hKτ b₁ hb₁ε.le, hρr' a ha,
    fun x hx => hτr' b' hb' x ⟨hx.1, hx.2.trans hb₁ε.le⟩, hac, hcc₁, hbb', hbb₁, h1, h2, h3, h4,
    h5⟩, isotopic_sublevel hρ hcc₁.le ?_ (hρr' c hc), isotopic_sublevel hτ (hbb₁.trans hb₁ε).le ?_
    (hτr' b hb)⟩
  · exact hN.of_isClosed_subset (isClosed_Icc.preimage hρ.continuous) fun x hx => hx.2
  · exact hN'.of_isClosed_subset (isClosed_Icc.preimage hτ.continuous) fun x hx => hx.2

namespace NestedLevels

variable {ρ τ : E → ℝ} {b' a b c b₁ c₁ : ℝ} (h : NestedLevels ρ τ b' a b c b₁ c₁) {x₀ : E}
  (hx₀ : ρ x₀ ≤ c ∧ b ≤ τ x₀)

include h hx₀

/-- Every component of the region between the levels meets the upper level in a connected set, which
carries its fundamental group. -/
theorem left_component :
    IsConnected (connectedComponentIn {x | ρ x ≤ c ∧ b ≤ τ x} x₀ ∩ ρ ⁻¹' {c}) ∧
      ∀ p, Bijective (FundamentalGroup.map (ContinuousMap.inclusion
        (inter_subset_left : connectedComponentIn {x | ρ x ≤ c ∧ b ≤ τ x} x₀ ∩ ρ ⁻¹' {c} ⊆
          connectedComponentIn {x | ρ x ≤ c ∧ b ≤ τ x} x₀)) p) := by
  obtain ⟨D, hD, hD1, hD2⟩ := exists_deformation h.contDiff_left h.contDiff_right (a := a) (c := c)
    (b' := b') (b := b) (h.isCompact_left.of_isClosed_subset
      (isClosed_Icc.preimage h.contDiff_left.continuous) fun x hx => hx.2.trans h.lt_left'.le)
    (fun x hx => h.regular_left x ⟨hx.1, hx.2.trans h.lt_left'.le⟩)
    (h.isCompact_right.of_isClosed_subset
      (isClosed_Icc.preimage h.contDiff_right.continuous) fun x hx => hx.2.trans h.lt_right'.le)
    (fun x hx => h.regular_right x ⟨hx.1, hx.2.trans h.lt_right'.le⟩)
    (fun x hx => (not_le.1 fun h' => not_lt.2 hx (h.sub_two x h')).le)
    (fun x hx => (not_le.1 fun h' => not_lt.2 hx (h.sub_one x h')).le)
    (fun x hx => (h.sub_three x hx.le).le)
    fun x hx => (not_le.1 fun h' => (h.sub_three x h').ne hx).le
  exact isConnected_component_inter_and_bijective_map hD (fun x hx => (hD2 x hx.1 hx.2).1)
    (fun t x hx => (hD2 x hx.1 hx.2).2.2 t) (fun x hx => (hD2 x hx.1 hx.2).2.1) hD1 hx₀

/-- Every component of the region between the levels meets the lower level in a connected set, which
carries its fundamental group. -/
theorem right_component :
    IsConnected (connectedComponentIn {x | ρ x ≤ c ∧ b ≤ τ x} x₀ ∩ τ ⁻¹' {b}) ∧
      ∀ p, Bijective (FundamentalGroup.map (ContinuousMap.inclusion
        (inter_subset_left : connectedComponentIn {x | ρ x ≤ c ∧ b ≤ τ x} x₀ ∩ τ ⁻¹' {b} ⊆
          connectedComponentIn {x | ρ x ≤ c ∧ b ≤ τ x} x₀)) p) := by
  have hneg : ∀ (f : E → ℝ) x, fderiv ℝ f x ≠ 0 → fderiv ℝ (fun x => -f x) x ≠ 0 := fun f x hx => by
    rwa [fderiv_fun_neg, neg_ne_zero]
  obtain ⟨D, hD, hD1, hD2⟩ := exists_deformation (f := fun x => -τ x) (g := fun x => -ρ x)
    h.contDiff_right.neg h.contDiff_left.neg (a := -b₁) (c := -b) (b' := -c₁) (b := -c)
    (h.isCompact_right.of_isClosed_subset
      (isClosed_Icc.preimage h.contDiff_right.continuous.neg) fun x hx => neg_le_neg_iff.1 hx.1)
    (fun x hx => hneg τ x (h.regular_right x
      ⟨h.lt_right.le.trans (neg_le_neg_iff.1 hx.2), neg_le_neg_iff.1 hx.1⟩))
    (h.isCompact_left.of_isClosed_subset
      (isClosed_Icc.preimage h.contDiff_left.continuous.neg) fun x hx => neg_le_neg_iff.1 hx.1)
    (fun x hx => hneg ρ x (h.regular_left x
      ⟨h.lt_left.le.trans (neg_le_neg_iff.1 hx.2), neg_le_neg_iff.1 hx.1⟩))
    (fun x hx => neg_le_neg (h.sub_four x (neg_le_neg_iff.1 hx)).le)
    (fun x hx => neg_le_neg (h.sub_five x (neg_le_neg_iff.1 hx)).le)
    (fun x hx => neg_le_neg (not_lt.1 fun h' => (h.sub_three x h'.le).ne (neg_inj.1 hx)))
    fun x hx => neg_le_neg (h.sub_three x (neg_inj.1 hx).le).le
  refine isConnected_component_inter_and_bijective_map hD
    (fun x hx => (hD2 x (neg_le_neg hx.2) (neg_le_neg hx.1)).1)
    (fun t x hx => ?_) (fun x hx => ?_) (fun t x hx => hD1 t x (congrArg Neg.neg hx)) hx₀
  · have := (hD2 x (neg_le_neg hx.2) (neg_le_neg hx.1)).2.2 t
    exact ⟨neg_le_neg_iff.1 this.2, neg_le_neg_iff.1 this.1⟩
  · exact neg_inj.1 (hD2 x (neg_le_neg hx.2) (neg_le_neg hx.1)).2.1

end NestedLevels

/-- **Product structures on all components form one.**  Let `S` and `S'` be subsets of `W`, `S`
locally connected, and let every component `C` of `W` be a product from `C ∩ S` to `C ∩ S'`.  Then
`W` is a product from `S` to `S'`. -/
theorem exists_product_of_components {X : Type*} [TopologicalSpace X] {W S S' : Set X} (hS : S ⊆ W)
    (hS' : S' ⊆ W) [LocallyConnectedSpace S]
    (h : ∀ x ∈ W, ∃ G : ↥(connectedComponentIn W x ∩ S) × I → X, Continuous G ∧ Injective G ∧
      (∀ y, G (y, 0) = y) ∧ range G = connectedComponentIn W x ∧
      range (fun y => G (y, 1)) = connectedComponentIn W x ∩ S') :
    ∃ G : ↥S × I → X, Continuous G ∧ Injective G ∧ (∀ y, G (y, 0) = y) ∧ range G = W ∧
      range (fun y => G (y, 1)) = S' := by
  have h' : ∀ C : {C : Set X // ∃ x ∈ W, connectedComponentIn W x = C}, ∃ G : ↥(C.1 ∩ S) × I → X,
      Continuous G ∧ Injective G ∧ (∀ y, G (y, 0) = y) ∧ range G = C.1 ∧
      range (fun y => G (y, 1)) = C.1 ∩ S' := by
    rintro ⟨_, x, hx, rfl⟩
    exact h x hx
  choose G hG hGi hG0 hGr hG1 using h'
  let K : S → {C : Set X // ∃ x ∈ W, connectedComponentIn W x = C} := fun x =>
    ⟨connectedComponentIn W x, x, hS x.2, rfl⟩
  have hK : ∀ x : S, (x : X) ∈ (K x).1 := fun x => mem_connectedComponentIn (hS x.2)
  have hKeq : ∀ C (x : S), (x : X) ∈ C.1 → K x = C := by
    rintro ⟨_, z, hz, rfl⟩ x hx
    exact Subtype.ext (connectedComponentIn_eq hx).symm
  let F : ↥S × I → X := fun p => G (K p.1) (⟨p.1, hK p.1, p.1.2⟩, p.2)
  have hF : ∀ C (x : S) (hx : (x : X) ∈ C.1) t, F (x, t) = G C (⟨x, hx, x.2⟩, t) := by
    intro C x hx t
    obtain rfl := hKeq C x hx
    rfl
  have hW : ∀ w ∈ W, ∃ C : {C : Set X // ∃ x ∈ W, connectedComponentIn W x = C}, w ∈ C.1 :=
    fun w hw => ⟨⟨_, w, hw, rfl⟩, mem_connectedComponentIn hw⟩
  have hFK : ∀ p, F p ∈ (K p.1).1 := fun p => (hGr _).subset ⟨_, rfl⟩
  refine ⟨F, continuous_iff_continuousAt.2 ?_, fun p q hpq => ?_, fun x => hG0 _ _, ?_, ?_⟩
  · rintro ⟨x, t⟩
    -- the points of `S` in one component form an open set
    have hU : IsOpen {y : S | (y : X) ∈ (K x).1} := isOpen_iff_mem_nhds.2 fun y hy => by
      refine Filter.mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
        fun z hz => ?_
      have h1 : IsPreconnected ((↑) '' connectedComponent y : Set X) :=
        isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
      have h2 : ((↑) '' connectedComponent y : Set X) ⊆ connectedComponentIn W y :=
        h1.subset_connectedComponentIn ⟨y, mem_connectedComponent, rfl⟩
          (by rintro _ ⟨u, -, rfl⟩; exact hS u.2)
      have h3 : connectedComponentIn W y = (K x).1 := congrArg Subtype.val (hKeq _ y hy)
      exact h3 ▸ h2 ⟨z, hz, rfl⟩
    have hc : ContinuousOn F ({y : S | (y : X) ∈ (K x).1} ×ˢ univ) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine ((hG (K x)).comp (f := fun p : ↥({y : S | (y : X) ∈ (K x).1} ×ˢ (univ : Set I)) =>
        ((⟨(p.1.1 : X), p.2.1, p.1.1.2⟩ : ↥((K x).1 ∩ S)), p.1.2)) (by fun_prop)).congr fun p => ?_
      exact (hF _ _ p.2.1 _).symm
    exact hc.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hK x, mem_univ t⟩)
  · have h1 := connectedComponentIn_eq (hFK p)
    have h2 := connectedComponentIn_eq (hFK q)
    have h3 : (q.1 : X) ∈ (K p.1).1 := by
      show (q.1 : X) ∈ connectedComponentIn W (p.1 : X)
      rw [h1, hpq, ← h2]
      exact hK q.1
    rw [hF (K p.1) p.1 (hK p.1), hF (K p.1) q.1 h3] at hpq
    have h4 := Prod.ext_iff.1 (hGi _ hpq)
    exact Prod.ext (Subtype.ext (congrArg (fun y : ↥((K p.1).1 ∩ S) => (y : X)) h4.1)) h4.2
  · refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨p, rfl⟩
      exact connectedComponentIn_subset _ _ (hFK p)
    · obtain ⟨C, hC⟩ := hW w hw
      obtain ⟨⟨x, t⟩, rfl⟩ := (hGr C).superset hC
      exact ⟨(⟨x, x.2.2⟩, t), hF C _ x.2.1 t⟩
  · refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨x, rfl⟩
      exact ((hG1 _).subset ⟨_, rfl⟩).2
    · obtain ⟨C, hC⟩ := hW w (hS' hw)
      obtain ⟨x, rfl⟩ := (hG1 C).superset ⟨hC, hw⟩
      exact ⟨⟨x, x.2.2⟩, hF C _ x.2.1 1⟩

/-- A level between two others without critical points is locally connected. -/
theorem locallyConnectedSpace_level {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) {a c d : ℝ} (hac : a < c)
    (hcd : c < d) (hK : IsCompact (ρ ⁻¹' Icc a d)) (hreg : ∀ x, ρ x ∈ Icc a d → fderiv ℝ ρ x ≠ 0) :
    LocallyConnectedSpace ↥(ρ ⁻¹' {c}) := by
  obtain ⟨Θ, hΘ, -, -, hΘρ⟩ := exists_levelFlow hρ hK isOpen_univ (subset_univ _) hreg
  have hU : IsOpen (ρ ⁻¹' Ioo a d) := isOpen_Ioo.preimage hρ.continuous
  have := hU.locallyConnectedSpace
  have hρc := hρ.continuous
  let r : ↥(ρ ⁻¹' Ioo a d) → ↥(ρ ⁻¹' {c}) := fun x => ⟨Θ (c - ρ x) x, by
    have hx : ρ x ∈ Icc a d := Ioo_subset_Icc_self x.2
    rw [mem_preimage, hΘρ x _ hx (by rw [add_sub_cancel]; exact ⟨hac.le, hcd.le⟩), add_sub_cancel]
    rfl⟩
  let i : ↥(ρ ⁻¹' {c}) → ↥(ρ ⁻¹' Ioo a d) := fun x => ⟨x, by
    have hx : ρ x = c := x.2
    rw [mem_preimage, hx]
    exact ⟨hac, hcd⟩⟩
  have hr : Continuous r := (hΘ.1.continuous.comp (by fun_prop :
    Continuous fun x : ↥(ρ ⁻¹' Ioo a d) => (c - ρ x, (x : E)))).subtype_mk _
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  refine (IsQuotientMap.of_inverse hi hr fun x => Subtype.ext ?_).isCoinducing.locallyConnectedSpace
  have hx : ρ x = c := x.2
  show Θ (c - ρ x) x = x
  rw [hx, sub_self, hΘ.2.1]

/-- **Neighbourhoods with products between them are isotopic.**  If every component of the region
between the levels is a product from the upper to the lower level, then the two sublevel sets are
isotopic. -/
theorem NestedLevels.isotopic {ρ τ : E → ℝ} {b' a b c b₁ c₁ : ℝ}
    (h : NestedLevels ρ τ b' a b c b₁ c₁) (hprod : ∀ x ∈ {x | ρ x ≤ c ∧ b ≤ τ x},
      ∃ G : ↥(connectedComponentIn {x | ρ x ≤ c ∧ b ≤ τ x} x ∩ ρ ⁻¹' {c}) × I → E,
        Continuous G ∧ Injective G ∧ (∀ y, G (y, 0) = y) ∧
          range G = connectedComponentIn {x | ρ x ≤ c ∧ b ≤ τ x} x ∧
          range (fun y => G (y, 1)) =
            connectedComponentIn {x | ρ x ≤ c ∧ b ≤ τ x} x ∩ τ ⁻¹' {b}) :
    Surface.IsotopicWithCompactSupport {x | ρ x ≤ c} {x | τ x ≤ b} := by
  have := locallyConnectedSpace_level h.contDiff_left h.lt_left h.lt_left'
    (h.isCompact_left.of_isClosed_subset (isClosed_Icc.preimage h.contDiff_left.continuous)
      fun x hx => hx.2) h.regular_left
  obtain ⟨G, hG, hGi, hG0, hGr, hG1⟩ := exists_product_of_components (S := ρ ⁻¹' {c})
    (W := {x | ρ x ≤ c ∧ b ≤ τ x}) (S' := τ ⁻¹' {b})
    (fun x hx => ⟨le_of_eq hx, (not_le.1 fun h' => (h.sub_three x h').ne hx).le⟩)
    (fun x hx => ⟨(h.sub_three x (le_of_eq hx)).le, ge_of_eq hx⟩) hprod
  exact isotopic_of_product_between h.contDiff_left h.contDiff_right h.lt_left' h.lt_right
    (h.isCompact_left.of_isClosed_subset (isClosed_Icc.preimage h.contDiff_left.continuous)
      fun x hx => hx.2)
    (h.isCompact_right.of_isClosed_subset (isClosed_Icc.preimage h.contDiff_right.continuous)
      fun x hx => hx.2.trans h.lt_right'.le)
    (fun x hx => h.regular_left x ⟨h.lt_left.le.trans hx.1, hx.2⟩)
    (fun x hx => h.regular_right x ⟨hx.1, hx.2.trans h.lt_right'.le⟩)
    h.sub_three hG hGi hG0 hGr hG1

end ComparisonTheorems.RegularNeighbourhood
