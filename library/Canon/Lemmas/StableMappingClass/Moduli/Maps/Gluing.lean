/-
Gluing of stable curves exists and is unique up to isomorphism.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.Gluing
import Mathlib.Data.Set.Card.Arithmetic
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Construct

/-!
# Gluing stable curves

Labels to be joined and labels to be kept form a gluing pattern when they partition the marked
points, join the curves into a connected one and count to the genus.  Along a pattern every family
of stable curves has a gluing.  A gluing is determined up to isomorphism by the classes of the
curves glued.

## Main definitions

* `IsGluingPattern`: the combinatorial conditions.

## Main results

* `exists_isGluing`, `exists_isNodalIso_of_gluingMaps`, `isomorphic_of_isGluing`,
  `mk_eq_of_isGluing`.
-/

open Function Set Topology Filter
open scoped Manifold

noncomputable section

namespace StableMappingClass.Moduli

attribute [local instance] sigmaChartedSpace riemannSurface_sigma

variable {g n : ℕ} {ι : Type} {gs ns : ι → ℕ}

/-- **The labels `joins` and `leg` are a gluing pattern** from curves of types `(gs v, ns v)` to
curves of type `(g, n)`: they partition the marked points into pairs and single labels, the pairs
connect the curves, and the genera count. -/
structure IsGluingPattern [Fintype ι] (gs ns : ι → ℕ) (g n : ℕ)
    (joins : Set (Sym2 (Σ v, Fin (ns v)))) (leg : Fin n → Σ v, Fin (ns v)) : Prop where
  /-- There is a curve to glue. -/
  nonempty : Nonempty ι
  /-- Different labels keep different points. -/
  injective_leg : Injective leg
  /-- A point is not joined to itself. -/
  not_isDiag : ∀ z ∈ joins, ¬ z.IsDiag
  /-- A point is joined once. -/
  disjoint : ∀ z ∈ joins, ∀ z' ∈ joins, ∀ p, p ∈ z → p ∈ z' → z = z'
  /-- A point that keeps a label is not joined. -/
  leg_notMem : ∀ j, ∀ z ∈ joins, leg j ∉ z
  /-- Every point keeps a label or is joined. -/
  covers : ∀ p, p ∈ range leg ∨ ∃ z ∈ joins, p ∈ z
  /-- The joins connect the curves. -/
  connected : ∀ v w, Relation.EqvGen
    (fun a b => ∃ z ∈ joins, ∃ p ∈ z, ∃ q ∈ z, p.1 = a ∧ q.1 = b) v w
  /-- The genera and the cycles of the joins add up. -/
  genus_eq : (∑ v, gs v) + joins.ncard + 1 = g + Fintype.card ι

variable {Cs : ∀ v, StableNodalCurve (gs v) (ns v)} {joins : Set (Sym2 (Σ v, Fin (ns v)))}
  {leg : Fin n → Σ v, Fin (ns v)}

/-- The marked point of a family of curves with a given label. -/
abbrev markOf (Cs : ∀ v, StableNodalCurve (gs v) (ns v)) (p : Σ v, Fin (ns v)) :
    Σ v, (Cs v).carrier :=
  ⟨p.1, (Cs p.1).mark p.2⟩

/-- Different labels mark different points. -/
theorem injective_markOf (Cs : ∀ v, StableNodalCurve (gs v) (ns v)) : Injective (markOf Cs) := by
  rintro ⟨v, a⟩ ⟨w, b⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  exact Sigma.ext rfl (heq_of_eq ((Cs v).injective_mark (eq_of_heq h)))

/-- The branches after gluing: the old ones and the joined marked points. -/
theorem branches_eq_of_partition {Y : Type*} (i : ∀ v, (Cs v).carrier → Y) :
    {y | ∃ z ∈ (⋃ v, Sym2.map (i v) '' (Cs v).nodePairs) ∪
        Sym2.map (fun p : Σ v, Fin (ns v) => i p.1 ((Cs p.1).mark p.2)) '' joins, y ∈ z} =
      (⋃ v, i v '' (Cs v).branchSet) ∪
        (fun p : Σ v, Fin (ns v) => i p.1 ((Cs p.1).mark p.2)) '' {p | ∃ z ∈ joins, p ∈ z} := by
  ext y
  simp only [mem_ofPred_eq, mem_union, mem_iUnion, mem_image, or_and_right, exists_or]
  refine or_congr ?_ ?_
  · constructor
    · rintro ⟨_, ⟨v, z, hz, rfl⟩, hy⟩
      obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.1 hy
      exact ⟨v, x, mem_branchSet_iff.2 ⟨z, hz, hx⟩, rfl⟩
    · rintro ⟨v, x, hx, rfl⟩
      obtain ⟨z, hz, hxz⟩ := mem_branchSet_iff.1 hx
      exact ⟨_, ⟨v, z, hz, rfl⟩, Sym2.mem_map.2 ⟨x, hxz, rfl⟩⟩
  · constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hy⟩
      obtain ⟨p, hp, rfl⟩ := Sym2.mem_map.1 hy
      exact ⟨p, ⟨z, hz, hp⟩, rfl⟩
    · rintro ⟨p, ⟨z, hz, hp⟩, rfl⟩
      exact ⟨_, ⟨z, hz, rfl⟩, Sym2.mem_map.2 ⟨p, hp, rfl⟩⟩

/-- A point of a summand goes onto the marked point with the given label only from it. -/
theorem eq_markOf_of_apply_eq {Y : Type*} {i : ∀ v, (Cs v).carrier → Y}
    (hb : Injective fun p : Σ v, (Cs v).carrier => i p.1 p.2) {v : ι} {x : (Cs v).carrier}
    {p : Σ v, Fin (ns v)} (h : i p.1 ((Cs p.1).mark p.2) = i v x) :
    ∃ a, p = ⟨v, a⟩ ∧ (Cs v).mark a = x := by
  obtain ⟨w, a⟩ := p
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 (hb (a₁ := ⟨w, (Cs w).mark a⟩) (a₂ := ⟨v, x⟩) h)
  exact ⟨a, rfl, eq_of_heq h'⟩

/-- The special points of a glued curve are those of the curves glued. -/
theorem special_eq_of_partition {Y : Type*} (i : ∀ v, (Cs v).carrier → Y)
    (hcov : ∀ p, p ∈ range leg ∨ ∃ z ∈ joins, p ∈ z) :
    (range fun j => i (leg j).1 ((Cs (leg j).1).mark (leg j).2)) ∪
      ((⋃ v, i v '' (Cs v).branchSet) ∪
        (fun p : Σ v, Fin (ns v) => i p.1 ((Cs p.1).mark p.2)) '' {p | ∃ z ∈ joins, p ∈ z}) =
      ⋃ v, i v '' (range (Cs v).mark ∪ (Cs v).branchSet) := by
  ext y
  simp only [mem_union, mem_range, mem_iUnion, mem_image, mem_ofPred_eq]
  constructor
  · rintro (⟨j, rfl⟩ | ⟨v, x, hx, rfl⟩ | ⟨p, -, rfl⟩)
    exacts [⟨_, _, Or.inl ⟨_, rfl⟩, rfl⟩, ⟨v, x, Or.inr hx, rfl⟩, ⟨_, _, Or.inl ⟨_, rfl⟩, rfl⟩]
  · rintro ⟨v, x, ⟨a, rfl⟩ | hx, rfl⟩
    · rcases hcov ⟨v, a⟩ with ⟨j, hj⟩ | hz
      exacts [Or.inl ⟨j, by rw [hj]⟩, Or.inr (Or.inr ⟨⟨v, a⟩, hz, rfl⟩)]
    · exact Or.inr (Or.inl ⟨v, x, hx, rfl⟩)

/-- The joint inclusion of the curves glued is a holomorphic bijective open embedding. -/
theorem isOpenEmbedding_of_partition {X : ι → Type*} [∀ v, TopologicalSpace (X v)] {Y : Type*}
    [TopologicalSpace Y] {i : ∀ v, X v → Y} (he : ∀ v, IsOpenEmbedding (i v))
    (hb : Injective fun p : Σ v, X v => i p.1 p.2) :
    IsOpenEmbedding fun p : Σ v, X v => i p.1 p.2 :=
  .of_continuous_injective_isOpenMap (continuous_sigma fun v => (he v).continuous) hb
    (isOpenMap_sigma.2 fun v => (he v).isOpenMap)

variable [Fintype ι]

/-- **Along a pattern every family of stable curves has a gluing.** -/
theorem exists_isGluing (h : IsGluingPattern gs ns g n joins leg)
    (Cs : ∀ v, StableNodalCurve (gs v) (ns v)) :
    ∃ C : StableNodalCurve g n, C.IsGluing Cs joins leg := by
  classical
  have : ∀ v, CompactSpace (Cs v).carrier := fun v => (Cs v).compactSpace
  have hne : ∀ v, Nonempty (Cs v).carrier := fun v =>
    let ⟨q⟩ := (Cs v).connected.toNonempty
    ⟨q.out⟩
  have := h.nonempty
  have : Nonempty (Σ v, (Cs v).carrier) :=
    ⟨⟨Classical.arbitrary ι, (hne _).some⟩⟩
  set i : ∀ v, (Cs v).carrier → Σ w, (Cs w).carrier := fun v x => ⟨v, x⟩ with hi
  have hbij : Bijective fun p : Σ v, (Cs v).carrier => i p.1 p.2 := bijective_id
  have he : ∀ v, IsOpenEmbedding (i v) := fun v =>
    IsOpenEmbedding.sigmaMk (σ := fun w => (Cs w).carrier) (i := v)
  set old := ⋃ v, Sym2.map (i v) '' (Cs v).nodePairs with hold
  set new := Sym2.map (markOf Cs) '' joins with hnew
  have hfin : old.Finite := finite_iUnion fun v => (finite_range _).image _
  have hfinJ : joins.Finite := toFinite joins
  have holdv : ∀ v, ∀ z ∈ Sym2.map (i v) '' (Cs v).nodePairs, ∀ p ∈ z,
      p.1 = v ∧ ∀ a : (Cs v).carrier, p = ⟨v, a⟩ → a ∈ (Cs v).branchSet := by
    rintro v _ ⟨z, hz, rfl⟩ p hp
    obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.1 hp
    exact ⟨rfl, fun a ha => mem_branchSet_iff.2 ⟨z, hz, sigma_mk_injective ha ▸ hx⟩⟩
  have hon : ∀ z ∈ old, ∀ z' ∈ new, ∀ p, p ∈ z → p ∉ z' := by
    intro z hz z' hz' p hp hp'
    obtain ⟨v, hzv⟩ := mem_iUnion.1 hz
    obtain ⟨w, hw, rfl⟩ := hz'
    obtain ⟨q, -, rfl⟩ := Sym2.mem_map.1 hp'
    obtain ⟨hv, hbr⟩ := holdv v z hzv _ hp
    obtain rfl : q.1 = v := hv
    exact mark_notMem_branchSet _ _ (hbr _ rfl)
  have hdisj : ∀ z ∈ old ∪ new, ∀ z' ∈ old ∪ new, ∀ p, p ∈ z → p ∈ z' → z = z' := by
    rintro z (hz | hz) z' (hz' | hz') p hp hp'
    · obtain ⟨v, w, hw, rfl⟩ := mem_iUnion.1 hz
      obtain ⟨v', w', hw', rfl⟩ := mem_iUnion.1 hz'
      obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.1 hp
      obtain ⟨x', hx', he'⟩ := Sym2.mem_map.1 hp'
      obtain ⟨rfl, he''⟩ := Sigma.mk.inj_iff.1 he'
      obtain rfl := eq_of_heq he''
      rw [eq_of_mem_nodePairs hw hw' hx hx']
    · exact absurd hp' (hon z hz z' hz' p hp)
    · exact absurd hp (hon z' hz' z hz p hp')
    · obtain ⟨w, hw, rfl⟩ := hz
      obtain ⟨w', hw', rfl⟩ := hz'
      obtain ⟨q, hq, rfl⟩ := Sym2.mem_map.1 hp
      obtain ⟨q', hq', hqq⟩ := Sym2.mem_map.1 hp'
      obtain rfl := injective_markOf Cs hqq
      rw [h.disjoint w hw w' hw' _ hq hq']
  have hdiag : ∀ z ∈ old ∪ new, ¬ z.IsDiag := by
    rintro z (hz | ⟨w, hw, rfl⟩)
    · obtain ⟨v, w, hw, rfl⟩ := mem_iUnion.1 hz
      rw [Sym2.isDiag_map (he v).injective]
      exact not_isDiag_of_mem_nodePairs hw
    · rw [Sym2.isDiag_map (injective_markOf Cs)]
      exact h.not_isDiag w hw
  have hcard : (old ∪ new).ncard = (∑ v, (Cs v).nodes) + joins.ncard := by
    rw [ncard_union_eq (disjoint_left.2 fun z hz hz' => ?_) hfin (hfinJ.image _),
      ncard_image_of_injective _ (Sym2.map.injective (injective_markOf Cs)), hold,
      ncard_iUnion_of_finite, finsum_eq_sum_of_fintype]
    · congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [ncard_image_of_injective _ (Sym2.map.injective (he v).injective), ncard_nodePairs]
    · exact fun v => (finite_range _).image _
    · intro v w hvw
      refine disjoint_left.2 fun z hz hz' => ?_
      induction z using Sym2.ind with
      | h a b =>
        exact hvw ((holdv v _ hz a (Sym2.mem_mk_left a b)).1.symm.trans
          (holdv w _ hz' a (Sym2.mem_mk_left a b)).1)
    · induction z using Sym2.ind with
      | h a b => exact hon _ hz _ hz' a (Sym2.mem_mk_left a b) (Sym2.mem_mk_left a b)
  have : ∀ v, LocallyConnectedSpace (Cs v).carrier := fun v =>
    ChartedSpace.locallyConnectedSpace ℂ (Cs v).carrier
  obtain ⟨hsum, hcc⟩ := sum_genus_and_card_of_partition he hbij
  have hgen : (∑ v, ∑ᶠ K : ConnectedComponents (Cs v).carrier,
      Surface.genus {x // ConnectedComponents.mk x = K}) + (∑ v, (Cs v).nodes) + Fintype.card ι =
      (∑ v, gs v) + ∑ v, Nat.card (ConnectedComponents (Cs v).carrier) := by
    rw [Fintype.card_eq_sum_ones, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => (Cs v).genus_eq
  have hconn : ∀ F : (Σ v, (Cs v).carrier) → Bool, Continuous F →
      (∀ z ∈ old ∪ new, ∀ x ∈ z, ∀ y ∈ z, F x = F y) → ∀ x y, F x = F y := by
    intro F hF hFP
    have hconst : ∀ v, ∀ x y : (Cs v).carrier, F ⟨v, x⟩ = F ⟨v, y⟩ := fun v x y => by
      have := (Cs v).connected
      exact PreconnectedSpace.constant (α := (Cs v).Glued) inferInstance
        (f := liftGlued (Cs v) ⟨fun x => F ⟨v, x⟩, hF.comp continuous_sigmaMk⟩ fun k =>
          hFP _ (Or.inl (mem_iUnion.2 ⟨v, _, ⟨k, rfl⟩, rfl⟩)) _
            (Sym2.mem_map.2 ⟨_, Sym2.mem_mk_left _ _, rfl⟩) _
            (Sym2.mem_map.2 ⟨_, Sym2.mem_mk_right _ _, rfl⟩))
        (ContinuousMap.continuous _) (x := (Cs v).toGlued x) (y := (Cs v).toGlued y)
    rintro ⟨v, x⟩ ⟨w, y⟩
    suffices hvw : ∀ (x : (Cs v).carrier) (y : (Cs w).carrier), F ⟨v, x⟩ = F ⟨w, y⟩ from hvw x y
    have hrel := h.connected v w
    clear x y
    induction hrel with
    | rel a b hab =>
      obtain ⟨z, hz, p, hp, q, hq, rfl, rfl⟩ := hab
      intro x y
      rw [hconst _ x ((Cs p.1).mark p.2), hconst _ y ((Cs q.1).mark q.2)]
      exact hFP _ (Or.inr ⟨z, hz, rfl⟩) _ (Sym2.mem_map.2 ⟨p, hp, rfl⟩) _
        (Sym2.mem_map.2 ⟨q, hq, rfl⟩)
    | refl a => exact hconst a
    | symm a b _ ih => exact fun x y => (ih y x).symm
    | trans a b c _ _ ih ih' => exact fun x y => (ih x (hne b).some).trans (ih' _ y)
  have hstab : ∀ p : Σ v, (Cs v).carrier, 3 ≤ 2 * Surface.genus (connectedComponent p) +
      ((range (fun j => markOf Cs (leg j)) ∪ {y | ∃ z ∈ old ∪ new, y ∈ z}) ∩
        connectedComponent p).ncard := by
    intro p
    obtain ⟨v, x⟩ := p
    rw [hold, hnew, branches_eq_of_partition i, special_eq_of_partition i h.covers,
      show (⟨v, x⟩ : Σ w, (Cs w).carrier) = i v x from rfl, connectedComponent_apply he hbij,
      genus_eq_of_homeomorph ((he v).isEmbedding.homeomorphImage _).symm]
    refine (three_le_genus_add_ncard (Cs v) x).trans (Nat.add_le_add_left ?_ _)
    rw [← ncard_image_of_injective _ (he v).injective, image_inter (he v).injective]
    exact ncard_le_ncard (inter_subset_inter_left _
      (subset_iUnion (fun w => i w '' (range (Cs w).mark ∪ (Cs w).branchSet)) v))
      ((finite_iUnion fun w => ((finite_range _).union (finite_branchSet _)).image _).inter_of_left
        _)
  obtain ⟨C, e, hPe, hme⟩ := exists_stableNodalCurve g (old ∪ new) (hfin.union (hfinJ.image _))
    hdiag hdisj (fun j => markOf Cs (leg j)) ((injective_markOf Cs).comp h.injective_leg)
    (fun j z hz hj => by
      rcases hz with hz | ⟨w, hw, rfl⟩
      · obtain ⟨v, hzv⟩ := mem_iUnion.1 hz
        obtain ⟨hv, hbr⟩ := holdv v z hzv _ hj
        change (leg j).1 = v at hv
        subst hv
        exact mark_notMem_branchSet _ _ (hbr _ rfl)
      · obtain ⟨q, hq, hqe⟩ := Sym2.mem_map.1 hj
        exact h.leg_notMem j w hw (injective_markOf Cs hqe ▸ hq))
    hconn (by rw [hsum, hcc, hcard]; linarith [h.genus_eq]) hstab
  refine ⟨C, h.covers, fun v => e.toEquiv ∘ i v, fun v => ⟨e.mdifferentiable_toFun.comp
    (mdifferentiable_sigmaMk (X := fun w => (Cs w).carrier) v),
    (biholHomeomorph e).isOpenEmbedding.comp (he v)⟩,
    e.toEquiv.bijective, ?_, hme⟩
  rw [← hPe, image_union, hold, hnew, image_iUnion]
  simp only [← image_comp, comp_def, Sym2.map_map]
  rfl

omit [Fintype ι] in
/-- **Isomorphisms of the curves glued glue**: they give an isomorphism of the gluings which is
them on the curves glued. -/
theorem exists_isNodalIso_of_gluingMaps {κ : Type} {ms ls : κ → ℕ} {C D : StableNodalCurve g n}
    {Ds : ∀ w, StableNodalCurve (ms w) (ls w)} {joins' : Set (Sym2 (Σ w, Fin (ls w)))}
    {leg' : Fin n → Σ w, Fin (ls w)} {i : ∀ v, (Cs v).carrier → C.carrier}
    (hi : ∀ v, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (i v) ∧ IsOpenEmbedding (i v))
    (hbi : Bijective fun p : Σ v, (Cs v).carrier => i p.1 p.2)
    (hni : C.nodePairs = (⋃ v, Sym2.map (i v) '' (Cs v).nodePairs) ∪
      Sym2.map (fun p : Σ v, Fin (ns v) => i p.1 ((Cs p.1).mark p.2)) '' joins)
    (hmi : ∀ j, C.mark j = i (leg j).1 ((Cs (leg j).1).mark (leg j).2))
    {k : ∀ w, (Ds w).carrier → D.carrier}
    (hk : ∀ w, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (k w) ∧ IsOpenEmbedding (k w))
    (hbk : Bijective fun p : Σ w, (Ds w).carrier => k p.1 p.2)
    (hnk : D.nodePairs = (⋃ w, Sym2.map (k w) '' (Ds w).nodePairs) ∪
      Sym2.map (fun p : Σ w, Fin (ls w) => k p.1 ((Ds p.1).mark p.2)) '' joins')
    (hmk : ∀ j, D.mark j = k (leg' j).1 ((Ds (leg' j).1).mark (leg' j).2)) (e : ι ≃ κ)
    (φ : ∀ v, RiemannSurface.Biholomorph (Cs v).carrier (Ds (e v)).carrier)
    (θ : (Σ v, Fin (ns v)) → Σ w, Fin (ls w))
    (hnode : ∀ v, Sym2.map (φ v).toEquiv '' (Cs v).nodePairs = (Ds (e v)).nodePairs)
    (hmark : ∀ p, markOf Ds (θ p) = ⟨e p.1, (φ p.1).toEquiv ((Cs p.1).mark p.2)⟩)
    (hjoins : Sym2.map θ '' joins = joins') (hleg : ∀ j, θ (leg j) = leg' j) :
    ∃ H, IsNodalIso C D H ∧ ∀ v x, H.toEquiv (i v x) = k (e v) ((φ v).toEquiv x) := by
  obtain ⟨E, hE⟩ := exists_biholomorph_of_bijective
    (mdifferentiable_of_comp_sigmaMk fun v => (hi v).1)
    (isOpenEmbedding_of_partition (fun v => (hi v).2) hbi.1) hbi
  obtain ⟨H, hH⟩ := exists_biholomorph_of_bijective
    (f := fun p : Σ v, (Cs v).carrier => k (e p.1) ((φ p.1).toEquiv p.2))
    (mdifferentiable_of_comp_sigmaMk fun v => (hk (e v)).1.comp (φ v).mdifferentiable_toFun)
    (isOpenEmbedding_of_partition
      (fun v => (hk (e v)).2.comp (biholHomeomorph (φ v)).isOpenEmbedding)
      (hbk.1.comp (Injective.sigma_map e.injective fun v => (φ v).toEquiv.injective)))
    (hbk.comp (Equiv.bijective ((Equiv.sigmaCongrRight fun v => (φ v).toEquiv).trans
      (Equiv.sigmaCongrLeft (β := fun w => (Ds w).carrier) e))))
  have key : ∀ v x, (biholTrans (biholSymm E) H).toEquiv (i v x) = k (e v) ((φ v).toEquiv x) :=
    fun v x => by
      have hs : E.toEquiv.symm (i v x) = ⟨v, x⟩ :=
        E.toEquiv.symm_apply_eq.2 (congrFun hE ⟨v, x⟩).symm
      change H.toEquiv (E.toEquiv.symm (i v x)) = _
      rw [hs, hH]
  have hθ : ∀ p, k (θ p).1 ((Ds (θ p).1).mark (θ p).2) =
      k (e p.1) ((φ p.1).toEquiv ((Cs p.1).mark p.2)) := fun p =>
    congrArg (fun s : Σ w, (Ds w).carrier => k s.1 s.2) (hmark p)
  refine ⟨biholTrans (biholSymm E) H, ⟨?_, fun j => ?_⟩, key⟩
  · rw [hni, hnk, image_union, image_iUnion, ← hjoins,
      ← e.surjective.iUnion_comp fun w => Sym2.map (k w) '' (Ds w).nodePairs]
    simp only [← hnode, ← image_comp, comp_def, Sym2.map_map, key, hθ]
  · rw [hmk, hmi, key, ← hleg, hθ]

omit [Fintype ι] in
/-- **A gluing is determined by the curves glued**, up to renaming them and their labels. -/
theorem isomorphic_of_isGluing {κ : Type} {ms ls : κ → ℕ} {C D : StableNodalCurve g n}
    {Ds : ∀ w, StableNodalCurve (ms w) (ls w)} {joins' : Set (Sym2 (Σ w, Fin (ls w)))}
    {leg' : Fin n → Σ w, Fin (ls w)} (hC : C.IsGluing Cs joins leg)
    (hD : D.IsGluing Ds joins' leg') (e : ι ≃ κ)
    (φ : ∀ v, RiemannSurface.Biholomorph (Cs v).carrier (Ds (e v)).carrier)
    (θ : (Σ v, Fin (ns v)) → Σ w, Fin (ls w))
    (hnode : ∀ v, Sym2.map (φ v).toEquiv '' (Cs v).nodePairs = (Ds (e v)).nodePairs)
    (hmark : ∀ p, markOf Ds (θ p) = ⟨e p.1, (φ p.1).toEquiv ((Cs p.1).mark p.2)⟩)
    (hjoins : Sym2.map θ '' joins = joins') (hleg : ∀ j, θ (leg j) = leg' j) :
    Isomorphic C D := by
  obtain ⟨-, i, hi, hbi, hni, hmi⟩ := hC
  obtain ⟨-, k, hk, hbk, hnk, hmk⟩ := hD
  obtain ⟨H, hH, -⟩ := exists_isNodalIso_of_gluingMaps hi hbi hni hmi hk hbk hnk hmk e φ θ hnode
    hmark hjoins hleg
  exact ⟨H, hH⟩

omit [Fintype ι] in
/-- **The class of a gluing depends only on the classes of the curves glued.** -/
theorem mk_eq_of_isGluing {C D : StableNodalCurve g n} {Ds : ∀ v, StableNodalCurve (gs v) (ns v)}
    (hC : C.IsGluing Cs joins leg) (hD : D.IsGluing Ds joins leg)
    (h : ∀ v, StableNodalCurve.Moduli.mk (Cs v) = StableNodalCurve.Moduli.mk (Ds v)) :
    StableNodalCurve.Moduli.mk C = StableNodalCurve.Moduli.mk D := by
  choose φ hφ using fun v => mk_eq_mk_iff.1 (h v)
  refine mk_eq_mk_iff.2 (isomorphic_of_isGluing hC hD (Equiv.refl _) φ id (fun v => (hφ v).1)
    (fun p => Sigma.ext rfl (heq_of_eq ((hφ p.1).2 p.2))) ?_ fun _ => rfl)
  rw [Sym2.map_id, image_id]

end StableMappingClass.Moduli
