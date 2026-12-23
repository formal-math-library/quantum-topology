/-
The least filling system of a simply connected surface.
-/
import Canon.Lemmas.Manifold.HalfSpaceBoundaryPaths
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Polygon

/-!
# The least filling system

Every filling system contains the constant arcs and the arcs that cut off the open boundaries. In a
simply connected surface these form a filling system.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.leastArcs`: the constant arcs and the arcs of the open
  boundaries.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.isFilling_leastArcs`
* `StatementNotions.OpenModuli.SurfaceFamily.IsGluedAt.leastArcs_eq`: gluing along an open boundary.
-/

open ChainFactorization Set Function Topology Manifold
open scoped ContDiff unitInterval

universe u

noncomputable section

namespace StatementNotions.OpenModuli

section Arcs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- The boundary of a surface is locally path-connected. -/
theorem locallyPathConnectedSpace_boundary : LocallyPathConnectedSpace ((𝓡∂ 2).boundary S) := by
  refine locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.2 fun x u hu hx => ?_
  obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.1 hu
  have h := Manifold.HalfSpace.eventually_joinedIn_boundary x.2 (hU.mem_nhds hx)
  filter_upwards [continuous_subtype_val.continuousAt.eventually h] with w hw
  obtain ⟨p, hp⟩ := hw w.2
  exact ⟨⟨⟨fun t => ⟨p t, (hp t).2⟩, by fun_prop⟩, Subtype.ext p.source, Subtype.ext p.target⟩,
    fun t => (hp t).1⟩

/-- In a simply connected surface the class of an arc depends on the parts of the boundary to which
its ends belong. -/
theorem ArcClass.mk_eq_mk_of_parts [SimplyConnectedSpace S] {γ γ' : Arcs ((𝓡∂ 2).boundary S)}
    (h0 : ConnectedComponents.mk (⟨γ.1 0, γ.2.1⟩ : (𝓡∂ 2).boundary S) = .mk ⟨γ'.1 0, γ'.2.1⟩)
    (h1 : ConnectedComponents.mk (⟨γ.1 1, γ.2.2⟩ : (𝓡∂ 2).boundary S) = .mk ⟨γ'.1 1, γ'.2.2⟩) :
    (.mk γ : ArcClass ((𝓡∂ 2).boundary S)) = .mk γ' := by
  have := locallyPathConnectedSpace_boundary (S := S)
  have key : ∀ x y : (𝓡∂ 2).boundary S, ConnectedComponents.mk x = .mk y →
      JoinedIn ((𝓡∂ 2).boundary S) x y := fun x y h => by
    obtain ⟨p⟩ : Joined x y := by
      rw [← mem_pathComponent_iff, pathComponent_eq_connectedComponent]
      exact ConnectedComponents.coe_eq_coe'.1 h.symm
    exact ⟨p.map continuous_subtype_val, fun t => (p t).2⟩
  exact mk_eq_mk_of_joinedIn (key _ _ h0) (key _ _ h1)

end Arcs

namespace SurfaceFamily

variable {L : Type u} {α α' α'' β β' β'' : OpenClosedBoundary L} {m n : ℕ}
  {X : SurfaceFamily α β n} {Y : SurfaceFamily α' β' n} {Z : SurfaceFamily α'' β'' n}

variable (X) in
/-- The classes of the constant arcs and of the arcs that cut off the open boundaries. -/
def leastArcs : Set (ArcClass ((𝓡∂ 2).boundary X.carrier)) :=
  constantArcs _ ∪ arcClasses (X.collarStrip ((ExtendedSimplex.chart n).symm 0))

/-- The classes of the arcs of the open boundaries do not depend on the parameter. -/
theorem mk_arc_collarStrip (b b' : ExtendedSimplex n) (e : Fin α.numOpen ⊕ Fin β.numOpen) :
    (.mk (X.collarStrip b e).arc : ArcClass ((𝓡∂ 2).boundary X.carrier)) =
      .mk (X.collarStrip b' e).arc :=
  (isEmbeddingFamily_collarStrip e).mk_arc_strip b b'

/-- The least filling system can be read off at every parameter. -/
theorem leastArcs_eq (b : ExtendedSimplex n) :
    X.leastArcs = constantArcs _ ∪ arcClasses (X.collarStrip b) :=
  congrArg _ (iUnion_congr fun e => by rw [mk_arc_collarStrip _ b])

/-- The least filling system contains the reverse of its arcs. -/
theorem reverse_mem_leastArcs {c : ArcClass ((𝓡∂ 2).boundary X.carrier)} (hc : c ∈ X.leastArcs) :
    c.reverse ∈ X.leastArcs := by
  obtain ⟨x, rfl⟩ | hc := hc
  · exact .inl ⟨x, rfl⟩
  · obtain ⟨e, rfl | rfl⟩ := mem_iUnion.1 hc
    · exact .inr (mem_iUnion.2 ⟨e, .inr rfl⟩)
    · exact .inr (mem_iUnion.2 ⟨e, .inl (ArcClass.reverse_reverse _)⟩)

/-- Every filling system contains the least one. -/
theorem IsFilling.leastArcs_subset {A : Set (ArcClass ((𝓡∂ 2).boundary X.carrier))}
    (hA : X.IsFilling A) : X.leastArcs ⊆ A := by
  obtain ⟨k, κ, -, rfl⟩ := hA ((ExtendedSimplex.chart n).symm 0)
  exact subset_union_left

/-- In simply connected surfaces the least filling system is one. -/
theorem isFilling_leastArcs [SimplyConnectedSpace X.carrier] : X.IsFilling X.leastArcs := by
  intro b
  refine ⟨0, Fin.elim0, ⟨fun i => i.elim0, fun x _ => ?_⟩, ?_⟩
  · rw [iUnion_of_empty, compl_empty, connectedComponentIn_univ,
      PreconnectedSpace.connectedComponent_eq_univ]
    exact (Homeomorph.Set.univ X.carrier).toHomotopyEquiv.simplyConnectedSpace
  · rw [leastArcs_eq b]
    simp [arcClasses]

/-- The arcs between the two sides of an open boundary of a simply connected surface belong to the
least filling system. -/
theorem mk_mem_leastArcs [SimplyConnectedSpace X.carrier] {γ : Arcs ((𝓡∂ 2).boundary X.carrier)}
    {e : Fin α.numOpen ⊕ Fin β.numOpen} {s : Bool}
    (h0 : ConnectedComponents.mk (⟨γ.1 0, γ.2.1⟩ : (𝓡∂ 2).boundary X.carrier) = X.side e s)
    (h1 : ConnectedComponents.mk (⟨γ.1 1, γ.2.2⟩ : (𝓡∂ 2).boundary X.carrier) = X.side e !s) :
    .mk γ ∈ X.leastArcs := by
  let a := (X.collarStrip ((ExtendedSimplex.chart n).symm 0) e).arc
  have h : .mk a ∈ X.leastArcs := .inr (mem_iUnion.2 ⟨e, .inl rfl⟩)
  cases s
  · have h2 : ∀ t, (ArcClass.reversePath a).1 t = a.1 (σ t) := fun _ => rfl
    rw [ArcClass.mk_eq_mk_of_parts (γ' := ArcClass.reversePath a)]
    · exact reverse_mem_leastArcs h
    · simp only [h2, unitInterval.symm_zero]
      exact h0
    · simp only [h2, unitInterval.symm_one]
      exact h1
  · rwa [ArcClass.mk_eq_mk_of_parts (γ' := a) h0 h1]

/-- Pulling back a family does not change the least filling system. -/
theorem leastArcs_comap (θ : Fin (m + 1) → Fin (n + 1)) : (X.comap θ).leastArcs = X.leastArcs :=
  (leastArcs_eq (ExtendedSimplex.map θ ((ExtendedSimplex.chart m).symm 0))).symm

/-- Identifications of surfaces respect the least filling system. -/
theorem image_leastArcs {i : ExtendedSimplex n → X.carrier → Z.carrier} (hi : IsEmbeddingFamily i)
    (hs : ∀ b, Surjective (i b))
    {f : Fin α''.numOpen ⊕ Fin β''.numOpen → Fin α.numOpen ⊕ Fin β.numOpen} (hfs : Surjective f)
    (hf : ∀ e b z, (Z.collarStrip b e).toFun z = i b ((X.collarStrip b (f e)).toFun z)) :
    hi.arcs '' X.leastArcs = Z.leastArcs := by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  have h := constantArcs_union (hi.isLocalDiffeomorph_apply b) (hi.isLocalDiffeomorph_apply b)
    (by rw [(hs b).range_eq, union_self])
  rw [union_self] at h
  rw [leastArcs, leastArcs, image_union, h]
  refine congrArg _ ((mapArcs_arcClasses (hi.isLocalDiffeomorph_apply b) (hi.injective b) _).trans
    ?_)
  rw [show Z.collarStrip b = (Strip.map (hi.isLocalDiffeomorph_apply b) (hi.injective b) ∘
    X.collarStrip b) ∘ f from funext fun e => Strip.ext (funext (hf e b))]
  exact (hfs.iUnion_comp _).symm

namespace IsGluedAt

variable {i : ExtendedSimplex n → X.carrier → Z.carrier}
  {j : ExtendedSimplex n → Y.carrier → Z.carrier} {p : Fin α.numOpen ⊕ Fin β.numOpen}
  {q : Fin α'.numOpen ⊕ Fin β'.numOpen} {f : Fin α''.numOpen ⊕ Fin β''.numOpen →
    (Fin α.numOpen ⊕ Fin β.numOpen) ⊕ (Fin α'.numOpen ⊕ Fin β'.numOpen)}

/-- The least filling system of a simply connected surface glued from two others consists of those
of the pieces, if the arc along which they are glued is constant or parallel to an open boundary. -/
theorem leastArcs_eq [SimplyConnectedSpace Z.carrier] (h : IsGluedAt X Y Z i j p q f)
    (hp : h.side (.inl p) false = h.side (.inl p) true ∨ ∃ e,
      (∀ s, Z.side e s = h.side (.inl p) s) ∨ ∀ s, Z.side e s = h.side (.inl p) !s) :
    Z.leastArcs = h.left.arcs '' X.leastArcs ∪ h.right.arcs '' Y.leastArcs := by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  have hi := h.left.isLocalDiffeomorph_apply b
  have hj := h.right.isLocalDiffeomorph_apply b
  let K : (Fin α.numOpen ⊕ Fin β.numOpen) ⊕ (Fin α'.numOpen ⊕ Fin β'.numOpen) → Strip Z.carrier :=
    Sum.elim (Strip.map hi (h.left.injective b) ∘ X.collarStrip b)
      (Strip.map hj (h.right.injective b) ∘ Y.collarStrip b)
  have hK : ∀ e, Z.collarStrip b e = K (f e) := fun e => Strip.ext (funext fun z => by
    rw [h.collarStrip]
    cases f e <;> rfl)
  have hpq : K (.inl p) = K (.inr q) :=
    Strip.ext (funext fun z => (h.eq_iff b _ _).2 ⟨z, rfl, rfl⟩)
  have h1 : h.left.arcs '' X.leastArcs ∪ h.right.arcs '' Y.leastArcs =
      constantArcs _ ∪ arcClasses K := by
    rw [constantArcs_union hi hj (eq_univ_of_forall (h.mem_range b)), arcClasses_sum,
      ← mapArcs_arcClasses, ← mapArcs_arcClasses, leastArcs, leastArcs, image_union, image_union]
    exact union_union_union_comm _ _ _ _
  have h2 : arcClasses (Z.collarStrip b) = ⋃ e, {.mk (K (f e)).arc, .reverse (.mk (K (f e)).arc)} :=
    iUnion_congr fun e => by rw [hK]
  have h0 : ∀ k, ConnectedComponents.mk (⟨(K k).arc.1 0, (K k).arc.2.1⟩ :
      (𝓡∂ 2).boundary Z.carrier) = h.side k true := fun k => by cases k <;> rfl
  have h0' : ∀ k, ConnectedComponents.mk (⟨(K k).arc.1 1, (K k).arc.2.2⟩ :
      (𝓡∂ 2).boundary Z.carrier) = h.side k false := fun k => by cases k <;> rfl
  have h3 : ∀ e, .mk (K (f e)).arc ∈ Z.leastArcs := fun e =>
    .inr (h2.ge (mem_iUnion.2 ⟨e, .inl rfl⟩))
  have h4 : .mk (K (.inl p)).arc ∈ Z.leastArcs := by
    obtain hp | ⟨e, he | he⟩ := hp
    · refine .inl ⟨⟨_, (K (.inl p)).arc.2.1⟩, ArcClass.mk_eq_mk_of_parts rfl ?_⟩
      exact (h0 _).trans (hp.symm.trans (h0' _).symm)
    · exact mk_mem_leastArcs ((h0 _).trans (he true).symm) ((h0' _).trans (he false).symm)
    · exact mk_mem_leastArcs ((h0 _).trans (he false).symm) ((h0' _).trans (he true).symm)
  have h5 : ∀ k, .mk (K k).arc ∈ Z.leastArcs := fun k => by
    by_cases hk : k = .inl p
    · exact hk ▸ h4
    by_cases hk' : k = .inr q
    · exact hk' ▸ hpq ▸ h4
    obtain ⟨e, rfl⟩ := h.exists_eq k hk hk'
    exact h3 e
  rw [h1]
  refine Subset.antisymm (union_subset_union_right _ ?_) (union_subset subset_union_left
    (iUnion_subset fun k => pair_subset (h5 k) (reverse_mem_leastArcs (h5 k))))
  rw [h2]
  exact iUnion_subset fun e => subset_iUnion_of_subset (f e) subset_rfl

end IsGluedAt

end SurfaceFamily

end StatementNotions.OpenModuli
