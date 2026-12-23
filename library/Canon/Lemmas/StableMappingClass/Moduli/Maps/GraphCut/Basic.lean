/-
Genera and special points of parts of a stable curve.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.BoundaryPoints

/-!
# Parts of a stable curve

For a locally constant map on the normalisation the fibres are unions of components.  To a fibre
belong the sum of `g - 1` over its components and, with twice that, the number of its special
points; the latter sum is `2g - 2 + n` for the curve that the fibre becomes after cutting.  On a
whole curve no component has larger genus than the curve, and the dimension of the moduli space
of a component with the number of nodes is at most that of the curve.

## Main definitions

* `genusDefect`, `fibreEuler`, `cutPairs`, `innerPairs`, `fibreOpen`.

## Main results

* `genusDefect_eq_of_partition`, `fibreEuler_eq_sum`, `ncard_branches_of_subset`,
  `ncard_special_fibre`, `constant_on_fibre`, `genusDefect_add_ncard_nonneg`.
* `genus_component_le`, `dim_component_add_nodes_le`.
-/

open Function Set Topology
open scoped Manifold

noncomputable section

namespace StableMappingClass.Moduli

section Defect

variable {Y : Type} [TopologicalSpace Y] {ι : Type}

/-- The sum of `g - 1` over the components in a fibre. -/
def genusDefect (V : Y → ι) (v : ι) : ℤ :=
  ∑ᶠ K ∈ ConnectedComponents.mk '' (V ⁻¹' {v}),
    ((Surface.genus {y // ConnectedComponents.mk y = K} : ℤ) - 1)

variable {X : ι → Type} [∀ v, TopologicalSpace (X v)] {i : ∀ v, X v → Y}

/-- For a partition the components in a fibre are those of its summand. -/
theorem genusDefect_eq_of_partition [∀ v, Finite (ConnectedComponents (X v))]
    (he : ∀ v, IsOpenEmbedding (i v)) (hb : Bijective fun p : Σ v, X v => i p.1 p.2)
    {V : Y → ι} (hV : ∀ v x, V (i v x) = v) (v : ι) :
    genusDefect V v = ((∑ᶠ K : ConnectedComponents (X v),
        Surface.genus {x // ConnectedComponents.mk x = K} : ℕ) : ℤ) -
      Nat.card (ConnectedComponents (X v)) := by
  classical
  have : Fintype (ConnectedComponents (X v)) := Fintype.ofFinite _
  have hrange : ConnectedComponents.mk '' (V ⁻¹' {v}) =
      range ((he v).continuous.connectedComponentsMap) := by
    ext K
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨⟨w, x⟩, rfl⟩ := hb.2 y
      obtain rfl : w = v := (hV w x).symm.trans hy
      exact ⟨ConnectedComponents.mk x, rfl⟩
    · rintro ⟨L, rfl⟩
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe L
      exact ⟨i v x, hV v x, rfl⟩
  have hinj : Injective ((he v).continuous.connectedComponentsMap) := fun a b h =>
    eq_of_heq (Sigma.mk.inj_iff.1
      ((bijective_connectedComponentsMap he hb).1 (a₁ := ⟨v, a⟩) (a₂ := ⟨v, b⟩) h)).2
  rw [genusDefect, hrange, finsum_mem_range hinj, finsum_eq_sum_of_fintype,
    Finset.sum_sub_distrib, finsum_eq_sum_of_fintype, Nat.cast_sum, Finset.sum_const,
    Finset.card_univ, nsmul_one, Nat.card_eq_fintype_card]
  congr 1
  refine Finset.sum_congr rfl fun K _ => congrArg Nat.cast ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
  refine ((genus_eq_of_homeomorph ?_).trans (genus_connectedComponent_apply he hb v x)).trans
    (genus_eq_of_homeomorph ?_)
  · exact Homeomorph.setCongr (s := {y | ConnectedComponents.mk y = _})
      (ext fun y => ConnectedComponents.coe_eq_coe')
  · exact Homeomorph.setCongr (t := {z | ConnectedComponents.mk z = _})
      (ext fun z => ConnectedComponents.coe_eq_coe'.symm)

end Defect

variable {g n : ℕ} (C : StableNodalCurve g n) {ι : Type}

/-- Twice the genus defect of a fibre plus the number of its special points. -/
def fibreEuler (V : C.carrier → ι) (v : ι) : ℤ :=
  2 * genusDefect V v + ((range C.mark ∪ C.branchSet) ∩ V ⁻¹' {v}).ncard

/-- A normalisation has finitely many components. -/
theorem finite_connectedComponents_carrier : Finite (ConnectedComponents C.carrier) :=
  haveI := C.compactSpace
  haveI := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  haveI : DiscreteTopology (ConnectedComponents C.carrier) :=
    ConnectedComponents.discreteTopology_iff.2 fun _ => isOpen_connectedComponent
  finite_of_compact_of_discrete

/-- The special points are the marks and two branches for each node. -/
theorem ncard_special : (range C.mark ∪ C.branchSet).ncard = n + 2 * C.nodes := by
  have h := ncard_special_inter C.injective_mark C.injective_branch C.mark_ne_branch univ
  rw [range_branch_eq C, inter_univ] at h
  simp [h]
  ring

/-- The special points of a component add up to those of the fibre. -/
theorem fibreEuler_eq_sum [TopologicalSpace ι] [DiscreteTopology ι] {V : C.carrier → ι}
    (hV : Continuous V) (v : ι) (h : ConnectedComponents C.carrier → ℤ)
    (hh : ∀ x, 2 * (Surface.genus (connectedComponent x) : ℤ) - 2 +
      ((range C.mark ∪ C.branchSet) ∩ connectedComponent x).ncard = h (ConnectedComponents.mk x)) :
    fibreEuler C V v = ∑ᶠ K ∈ ConnectedComponents.mk '' (V ⁻¹' {v}), h K := by
  classical
  have := finite_connectedComponents_carrier C
  have := Fintype.ofFinite (ConnectedComponents C.carrier)
  set S := range C.mark ∪ C.branchSet
  have hfin : S.Finite := (finite_range _).union (finite_branchSet C)
  have hconst : ∀ x y : C.carrier, ConnectedComponents.mk x = ConnectedComponents.mk y →
      V x = V y := fun x y hxy => isPreconnected_connectedComponent.constant hV.continuousOn
    (ConnectedComponents.coe_eq_coe'.1 hxy) mem_connectedComponent
  set T : Finset (ConnectedComponents C.carrier) :=
    (ConnectedComponents.mk '' (V ⁻¹' {v})).toFinset
  have hcard : ((S ∩ V ⁻¹' {v}).ncard : ℤ) =
      ∑ K ∈ T, ((S ∩ ConnectedComponents.mk ⁻¹' {K}).ncard : ℤ) := by
    rw [← Nat.cast_sum, ncard_eq_toFinset_card _ (hfin.inter_of_left _),
      Finset.card_eq_sum_card_fiberwise (f := ConnectedComponents.mk) (t := T) fun x hx => by
        simp only [Finite.coe_toFinset, mem_inter_iff] at hx
        simp only [T, coe_toFinset]
        exact mem_image_of_mem _ hx.2]
    congr 1
    refine Finset.sum_congr rfl fun K hK => ?_
    rw [ncard_eq_toFinset_card _ (hfin.inter_of_left _)]
    refine congrArg Finset.card (Finset.ext fun x => ?_)
    simp only [T, mem_toFinset, mem_image] at hK
    obtain ⟨y, hy, rfl⟩ := hK
    simp only [Finset.mem_filter, Finite.mem_toFinset, mem_inter_iff, mem_preimage,
      mem_singleton_iff]
    exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, (hconst x y hx.2).trans hy⟩, hx.2⟩⟩
  rw [fibreEuler, hcard, genusDefect, finsum_mem_eq_toFinset_sum, finsum_mem_eq_toFinset_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun K _ => ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
  rw [← hh x, connectedComponents_preimage_singleton,
    genus_component]
  ring

/-- The branches of some of the nodes are twice as many. -/
theorem ncard_branches_of_subset {P : Set (Sym2 C.carrier)} (hP : P ⊆ C.nodePairs) :
    {y | ∃ z ∈ P, y ∈ z}.ncard = 2 * P.ncard := by
  set I : Set (Fin C.nodes) := (fun k => s((C.node k).1, (C.node k).2)) ⁻¹' P
  have hPI : P = (fun k => s((C.node k).1, (C.node k).2)) '' I :=
    (image_preimage_eq_of_subset hP).symm
  set br : Fin C.nodes × Bool → C.carrier :=
    fun p => if p.2 then (C.node p.1).2 else (C.node p.1).1
  have hbr : {y | ∃ z ∈ P, y ∈ z} = br '' I ×ˢ (univ : Set Bool) := by
    ext y
    constructor
    · rintro ⟨z, hz, hy⟩
      obtain ⟨k, hk, rfl⟩ := hPI.le hz
      rcases Sym2.mem_iff.1 hy with rfl | rfl
      exacts [⟨(k, false), ⟨hk, mem_univ _⟩, rfl⟩, ⟨(k, true), ⟨hk, mem_univ _⟩, rfl⟩]
    · rintro ⟨⟨k, b⟩, ⟨hk, -⟩, rfl⟩
      refine ⟨_, hk, ?_⟩
      cases b <;> simp [br]
  rw [hbr, ncard_image_of_injective _ C.injective_branch, ncard_prod, hPI,
    ncard_image_of_injective _ (nodePair_injective C), ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_bool, mul_comm]

/-- The pairs of points at the two ends of the edges. -/
def cutPairs {X α κ : Type*} (p : α ⊕ κ × Bool → X) : Set (Sym2 X) :=
  range fun k => s(p (Sum.inr (k, false)), p (Sum.inr (k, true)))

/-- A point at an end of an edge lies in its pair. -/
theorem exists_mem_cutPairs {X α κ : Type*} (p : α ⊕ κ × Bool → X) (k : κ) (b : Bool) :
    ∃ z ∈ cutPairs p, p (Sum.inr (k, b)) ∈ z :=
  ⟨_, mem_range_self k, by cases b <;> simp⟩

/-- The nodes outside `P` with both branches in a fibre. -/
def innerPairs (P : Set (Sym2 C.carrier)) (V : C.carrier → ι) (v : ι) : Set (Sym2 C.carrier) :=
  {z ∈ C.nodePairs \ P | ∀ x ∈ z, V x = v}

/-- **The special points of a fibre**: the marks and cut branches in it and two branches for
each inner node. -/
theorem ncard_special_fibre {κ : Type} [Finite κ] {p : Fin n ⊕ κ × Bool → C.carrier}
    (hp : Injective p) (hleg : ∀ j, p (Sum.inl j) = C.mark j)
    (hsub : cutPairs p ⊆ C.nodePairs) {V : C.carrier → ι}
    (hV : ∀ z ∈ C.nodePairs \ cutPairs p, ∀ x ∈ z, ∀ y ∈ z, V x = V y) (v : ι) :
    ((range C.mark ∪ C.branchSet) ∩ V ⁻¹' {v}).ncard =
      Nat.card {s // V (p s) = v} + 2 * (innerPairs C (cutPairs p) V v).ncard := by
  set B := {y | ∃ z ∈ innerPairs C (cutPairs p) V v, y ∈ z}
  have hS : (range C.mark ∪ C.branchSet) ∩ V ⁻¹' {v} = p '' {s | V (p s) = v} ∪ B := by
    ext y
    constructor
    · rintro ⟨⟨j, rfl⟩ | hy, hv⟩
      · exact Or.inl ⟨Sum.inl j, (congrArg V (hleg j)).trans hv, hleg j⟩
      · obtain ⟨z, hz, hyz⟩ := mem_branchSet_iff.1 hy
        by_cases hzP : z ∈ cutPairs p
        · obtain ⟨k, rfl⟩ := hzP
          rcases Sym2.mem_iff.1 hyz with rfl | rfl
          exacts [Or.inl ⟨_, hv, rfl⟩, Or.inl ⟨_, hv, rfl⟩]
        · exact Or.inr ⟨z, ⟨⟨hz, hzP⟩, fun x hx => (hV z ⟨hz, hzP⟩ x hx y hyz).trans hv⟩, hyz⟩
    · rintro (⟨s, hs, rfl⟩ | ⟨z, hz, hyz⟩)
      · refine ⟨?_, hs⟩
        rcases s with j | ⟨k, b⟩
        · exact Or.inl ⟨j, (hleg j).symm⟩
        · obtain ⟨z, hz, hzm⟩ := exists_mem_cutPairs p k b
          exact Or.inr (mem_branchSet_iff.2 ⟨z, hsub hz, hzm⟩)
      · exact ⟨Or.inr (mem_branchSet_iff.2 ⟨z, hz.1.1, hyz⟩), hz.2 y hyz⟩
  have hdisj : Disjoint (p '' {s | V (p s) = v}) B := by
    refine disjoint_left.2 ?_
    rintro _ ⟨s, -, rfl⟩ ⟨z, hz, hyz⟩
    rcases s with j | ⟨k, b⟩
    · exact mark_notMem_branchSet C j (hleg j ▸ mem_branchSet_iff.2 ⟨z, hz.1.1, hyz⟩)
    · obtain ⟨z', hz', hzm⟩ := exists_mem_cutPairs p k b
      exact hz.1.2 (eq_of_mem_nodePairs hz.1.1 (hsub hz') hyz hzm ▸ hz')
  rw [hS, ncard_union_eq hdisj ((toFinite _).image _)
    ((finite_branchSet C).subset fun y ⟨z, hz, hy⟩ => mem_branchSet_iff.2 ⟨z, hz.1.1, hy⟩),
    ncard_image_of_injective _ hp, ncard_branches_of_subset C fun z hz => hz.1.1,
    ← Nat.card_coe_set_eq]
  rfl

section Fibre

variable [TopologicalSpace ι] [DiscreteTopology ι] {V : C.carrier → ι}

/-- A fibre as an open part of the curve. -/
abbrev fibreOpen (hV : Continuous V) (v : ι) : TopologicalSpace.Opens C.carrier :=
  ⟨V ⁻¹' {v}, (isOpen_discrete _).preimage hV⟩

/-- The fibres cover the curve disjointly. -/
theorem bijective_fibreOpen (hV : Continuous V) :
    Bijective fun p : Σ v, fibreOpen C hV v => (p.2 : C.carrier) := by
  refine ⟨?_, fun x => ⟨⟨V x, x, rfl⟩, rfl⟩⟩
  rintro ⟨v, x, hx⟩ ⟨w, y, hy⟩ (rfl : x = y)
  obtain rfl : v = w := hx.symm.trans hy
  rfl

/-- A fibre is compact. -/
theorem compactSpace_fibreOpen (hV : Continuous V) (v : ι) : CompactSpace (fibreOpen C hV v) :=
  haveI := C.compactSpace
  isCompact_iff_compactSpace.1 ((isClosed_discrete ({v} : Set ι)).preimage hV).isCompact

/-- A fibre has finitely many components. -/
theorem finite_connectedComponents_fibreOpen (hV : Continuous V) (v : ι) :
    Finite (ConnectedComponents (fibreOpen C hV v)) :=
  haveI := compactSpace_fibreOpen C hV v
  haveI := ChartedSpace.locallyConnectedSpace ℂ (fibreOpen C hV v)
  haveI : DiscreteTopology (ConnectedComponents (fibreOpen C hV v)) :=
    ConnectedComponents.discreteTopology_iff.2 fun _ => isOpen_connectedComponent
  finite_of_compact_of_discrete

/-- The inner pairs of a fibre, read in it, are as many. -/
theorem image_innerPairs (hV : Continuous V) (P : Set (Sym2 C.carrier)) (v : ι) :
    Sym2.map (Subtype.val : fibreOpen C hV v → C.carrier) ''
        (Sym2.map Subtype.val ⁻¹' innerPairs C P V v) = innerPairs C P V v := by
  refine image_preimage_eq_of_subset fun z hz => ?_
  induction z using Sym2.ind with
  | h x y =>
    exact ⟨s(⟨x, hz.2 x (Sym2.mem_mk_left x y)⟩, ⟨y, hz.2 y (Sym2.mem_mk_right x y)⟩), rfl⟩

/-- What connects a fibre through the inner pairs connects it as a surface by itself. -/
theorem constant_on_fibre (hV : Continuous V) {P : Set (Sym2 C.carrier)}
    (hVP : ∀ z ∈ C.nodePairs \ P, ∀ x ∈ z, ∀ y ∈ z, V x = V y)
    (hconn : ∀ F : C.carrier → Bool, Continuous F →
      (∀ z ∈ C.nodePairs \ P, ∀ x ∈ z, ∀ y ∈ z, F x = F y) → ∀ x y, V x = V y → F x = F y)
    (v : ι) {F : fibreOpen C hV v → Bool} (hF : Continuous F)
    (hFP : ∀ z ∈ Sym2.map Subtype.val ⁻¹' innerPairs C P V v, ∀ x ∈ z, ∀ y ∈ z, F x = F y)
    (x y : fibreOpen C hV v) : F x = F y := by
  set A : Set C.carrier := Subtype.val '' (F ⁻¹' {true})
  have hA : IsClopen A :=
    ⟨(((isClosed_discrete ({v} : Set ι)).preimage hV).isClosedEmbedding_subtypeVal).isClosedMap _
      ((isClosed_discrete _).preimage hF),
    (fibreOpen C hV v).isOpen.isOpenEmbedding_subtypeVal.isOpenMap _
      ((isOpen_discrete _).preimage hF)⟩
  have hval : ∀ u : fibreOpen C hV v, A.boolIndicator u = F u := fun u => by
    cases hu : F u
    · refine (notMem_iff_boolIndicator _ _).1 ?_
      rintro ⟨w, hw, hwu⟩
      rw [Subtype.val_injective hwu, mem_preimage, hu] at hw
      exact Bool.false_ne_true hw
    · exact (mem_iff_boolIndicator _ _).1 ⟨u, hu, rfl⟩
  have hout : ∀ u, V u ≠ v → A.boolIndicator u = false := fun u hu =>
    (notMem_iff_boolIndicator _ _).1 fun ⟨w, _, hwu⟩ => hu (hwu ▸ w.2)
  rw [← hval x, ← hval y]
  refine hconn _ ((continuous_boolIndicator_iff_isClopen A).2 hA)
    (fun z hz a ha b hb => ?_) x y (x.2.trans y.2.symm)
  by_cases hzv : V a = v
  · have hzi : z ∈ innerPairs C P V v := ⟨hz, fun c hc => (hVP z hz c hc a ha).trans hzv⟩
    obtain ⟨w, hw, rfl⟩ := (image_innerPairs C hV P v).ge hzi
    obtain ⟨a', ha', rfl⟩ := Sym2.mem_map.1 ha
    obtain ⟨b', hb', rfl⟩ := Sym2.mem_map.1 hb
    rw [hval, hval]
    exact hFP w hw a' ha' b' hb'
  · rw [hout a hzv, hout b fun h => hzv ((hVP z hz a ha b hb).trans h)]

/-- A connected fibre has a genus. -/
theorem genusDefect_add_ncard_nonneg (hV : Continuous V) {P : Set (Sym2 C.carrier)}
    (hVP : ∀ z ∈ C.nodePairs \ P, ∀ x ∈ z, ∀ y ∈ z, V x = V y)
    (hconn : ∀ F : C.carrier → Bool, Continuous F →
      (∀ z ∈ C.nodePairs \ P, ∀ x ∈ z, ∀ y ∈ z, F x = F y) → ∀ x y, V x = V y → F x = F y)
    (x : C.carrier) : 0 ≤ genusDefect V (V x) + (innerPairs C P V (V x)).ncard + 1 := by
  have := fun v => finite_connectedComponents_fibreOpen C hV v
  have := compactSpace_fibreOpen C hV (V x)
  have : Nonempty (fibreOpen C hV (V x)) := ⟨⟨x, rfl⟩⟩
  set j : ∀ v, fibreOpen C hV v → C.carrier := fun v => Subtype.val
  have hinj : Injective (Sym2.map (j (V x))) := Sym2.map.injective Subtype.val_injective
  have hfin : (Sym2.map (j (V x)) ⁻¹' innerPairs C P V (V x)).Finite :=
    ((finite_range _).subset fun z hz => hz.1.1).preimage hinj.injOn
  have hle := card_connectedComponents_le_ncard_add_one hfin fun F hF hFP =>
    constant_on_fibre C hV hVP hconn _ hF hFP
  rw [← ncard_image_of_injective _ hinj, image_innerPairs] at hle
  rw [genusDefect_eq_of_partition (i := j)
    (fun v => (fibreOpen C hV v).isOpen.isOpenEmbedding_subtypeVal)
    (bijective_fibreOpen C hV) fun v u => u.2]
  omega

end Fibre

/-- A curve has at most one component more than nodes. -/
theorem card_connectedComponents_le : Nat.card (ConnectedComponents C.carrier) ≤ C.nodes + 1 := by
  have := C.compactSpace
  obtain ⟨p⟩ := C.connected.toNonempty
  have : Nonempty C.carrier := ⟨p.out⟩
  have h := card_connectedComponents_le_ncard_add_one (X := C.carrier) (P := C.nodePairs)
    (finite_range _) fun F hF hFP => constant_of_eq_on_nodePairs C hF hFP
  rwa [ncard_nodePairs] at h

/-- **No component has larger genus than the curve.** -/
theorem genus_component_le (x : C.carrier) : Surface.genus (connectedComponent x) ≤ g := by
  classical
  have := finite_connectedComponents_carrier C
  have := Fintype.ofFinite (ConnectedComponents C.carrier)
  have h := C.genus_eq
  have hle := card_connectedComponents_le C
  rw [finsum_eq_sum_of_fintype] at h
  have hx := Finset.single_le_sum (f := fun K : ConnectedComponents C.carrier =>
    Surface.genus {y // ConnectedComponents.mk y = K}) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ (ConnectedComponents.mk x))
  rw [← genus_component]
  omega

/-- **The dimension at a component and the nodes make at most the dimension of the curve.** -/
theorem dim_component_add_nodes_le (x : C.carrier) :
    3 * Surface.genus (connectedComponent x) +
      ((range C.mark ∪ C.branchSet) ∩ connectedComponent x).ncard + C.nodes ≤ 3 * g + n := by
  classical
  have := finite_connectedComponents_carrier C
  have := Fintype.ofFinite (ConnectedComponents C.carrier)
  set S := range C.mark ∪ C.branchSet
  have hfin : S.Finite := (finite_range _).union (finite_branchSet C)
  set a : ConnectedComponents C.carrier → ℤ := fun K =>
    3 * (Surface.genus {y // ConnectedComponents.mk y = K} : ℤ) - 3 +
      (S ∩ ConnectedComponents.mk ⁻¹' {K}).ncard
  have ha : ∀ K, 0 ≤ a K := fun K => by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe K
    have h : 3 ≤ 2 * Surface.genus (connectedComponent y) + (S ∩ connectedComponent y).ncard :=
      three_le_genus_add_ncard C y
    simp only [a, genus_component, connectedComponents_preimage_singleton]
    omega
  have hsum : (∑ K : ConnectedComponents C.carrier,
      (S ∩ ConnectedComponents.mk ⁻¹' {K}).ncard) = n + 2 * C.nodes := by
    rw [← ncard_special, ncard_eq_toFinset_card _ hfin, Finset.card_eq_sum_card_fiberwise
      (f := ConnectedComponents.mk) (t := Finset.univ) fun _ _ => Finset.mem_univ _]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [ncard_eq_toFinset_card _ (hfin.inter_of_left _)]
    exact congrArg Finset.card (Finset.ext fun y => by simp [S])
  have htot : ∑ K, a K = 3 * (g : ℤ) + n - 3 - C.nodes := by
    have h := C.genus_eq
    rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] at h
    simp only [a, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Nat.cast_sum, Finset.sum_const, Finset.card_univ, hsum]
    simp only [nsmul_eq_mul]
    zify at h
    push_cast at h ⊢
    omega
  have hx := Finset.single_le_sum (f := a) (fun K _ => ha K)
    (Finset.mem_univ (ConnectedComponents.mk x))
  rw [htot] at hx
  simp only [a, genus_component, connectedComponents_preimage_singleton] at hx
  omega

end StableMappingClass.Moduli
