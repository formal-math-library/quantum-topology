/-
Components of surfaces with open boundaries under smooth isomorphisms.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.ComponentSides
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Seams
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Fillings

/-!
# Components under smooth isomorphisms

Smooth isomorphisms of surfaces respect the components and their open boundaries. If all components
of a surface are discs, a smooth isomorphism of the surface with itself keeps the class of an arc,
unless it moves the arc to another component. So the mapping class group keeps all filling systems.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.mk_eq_mk_of_endsAt_eq_empty`: the boundary of a disc
  without open boundaries is connected.
* `StatementNotions.OpenModuli.SurfaceFamily.smul_fillings_eq_self`: the action on filling systems.
-/

open Set TopologicalSpace Manifold OpenClosedTFT

universe u

namespace StatementNotions.OpenModuli.SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ}

section Iso

variable {X Y : SurfaceFamily α β n} {φ : ExtendedSimplex n → X.carrier → Y.carrier}

/-- Smooth isomorphisms carry components to components. -/
theorem IsSmoothIso.mem_connectedComponent_iff (h : IsSmoothIso X Y φ) (b : ExtendedSimplex n)
    {x y : X.carrier} : φ b y ∈ connectedComponent (φ b x) ↔ y ∈ connectedComponent x := by
  let e := (h.isEmbeddingFamily.isOpenEmbedding b).toHomeomorphOfSurjective (h.surjective b)
  refine ⟨fun hy => ?_, fun hy => e.continuous.image_connectedComponent_subset x ⟨y, hy, rfl⟩⟩
  have := e.symm.continuous.image_connectedComponent_subset (e x) ⟨e y, hy, rfl⟩
  rwa [e.symm_apply_apply, e.symm_apply_apply] at this

/-- Smooth isomorphisms carry the ends along. -/
theorem IsSmoothIso.ends (h : IsSmoothIso X Y φ) (b : ExtendedSimplex n)
    (e : Fin α.numOpen ⊕ Fin β.numOpen) (z : EuclideanHalfSpace 2) :
    φ b (X.ends b e z) = Y.ends b e z := by
  rcases e with k | k
  exacts [h.incoming k b _, h.outgoing k b _]

/-- The images of a point under a family of smooth isomorphisms lie in one component. -/
theorem IsSmoothIso.apply_mem (h : IsSmoothIso X Y φ) (b b' : ExtendedSimplex n) (x : X.carrier) :
    φ b' x ∈ connectedComponent (φ b x) :=
  (isPreconnected_range (h.isEmbeddingFamily.contMDiff_uncurry.continuous.comp
    (continuous_id.prodMk continuous_const))).subset_connectedComponent
      (mem_range_self b) (mem_range_self b')

/-- Smooth isomorphisms respect the open boundaries of components. -/
theorem IsSmoothIso.endsAt_apply (h : IsSmoothIso X Y φ) (b : ExtendedSimplex n) (x : X.carrier) :
    Y.endsAt (φ b x) = X.endsAt x := by
  ext e
  refine exists_congr fun b' => exists_congr fun z => and_congr_right fun _ => ?_
  rw [← h.ends, ← h.mem_connectedComponent_iff b', connectedComponent_eq (h.apply_mem b b' x)]

/-- The boundary of a disc without open boundaries is connected. -/
theorem mk_eq_mk_of_endsAt_eq_empty {x y : (𝓡∂ 2).boundary X.carrier}
    (hx : SimplyConnectedSpace (connectedComponent x.1)) (h0 : X.endsAt x = ∅)
    (hy : y.1 ∈ connectedComponent x.1) : ConnectedComponents.mk x = .mk y := by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  obtain ⟨o, ho⟩ := X.exists_isComplexOrientation b
  have : LocallyConnectedSpace X.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) X.carrier
  let V : Opens X.carrier := ⟨connectedComponent x.1, isOpen_connectedComponent⟩
  have h1 : ‖(edgePoint (3 / 2)).1‖ = 3 / 2 := (norm_edgePoint _).trans (by norm_num)
  obtain ⟨f, hf, -⟩ := (isEnds ho).exists_restrict (V := V) isClosed_connectedComponent
    (w := edgePoint (3 / 2)) (by rw [h1]; norm_num) (by rw [h1]; norm_num) fun _ => Iff.rfl
  have : IsEmpty {i // X.ends b i (edgePoint (3 / 2)) ∈ V} := ⟨fun i =>
    eq_empty_iff_forall_notMem.1 h0 i.1
      ⟨b, _, ⟨by rw [h1]; norm_num, by rw [h1]; norm_num⟩, i.2⟩⟩
  have : SimplyConnectedSpace V := hx
  have := locallyPathConnectedSpace_boundary (S := X.carrier)
  have hb : Subtype.val ⁻¹' (𝓡∂ 2).boundary X.carrier = (𝓡∂ 2).boundary V :=
    ModelWithCorners.boundary_open.symm
  exact hf.eq_of_isEmpty (by norm_num) (v := fun v : (𝓡∂ 2).boundary V =>
    ConnectedComponents.mk (⟨v.1.1, hb.ge v.2⟩ : (𝓡∂ 2).boundary X.carrier))
    ((IsLocallyConstant.iff_continuous _).2 (ConnectedComponents.continuous_coe.comp (by fun_prop)))
    ⟨⟨x.1, mem_connectedComponent⟩, hb.le x.2⟩ ⟨⟨y.1, hy⟩, hb.le y.2⟩

end Iso

variable {Y : SurfaceFamily α β n} {φ : ExtendedSimplex n → Y.carrier → Y.carrier}

/-- A smooth isomorphism of a surface with itself keeps the components with open boundaries. -/
theorem IsSmoothIso.apply_mem_of_nonempty (h : IsSmoothIso Y Y φ) (b : ExtendedSimplex n)
    {x : Y.carrier} (hx : (Y.endsAt x).Nonempty) : φ b x ∈ connectedComponent x := by
  obtain ⟨e, b', z, -, hz⟩ := hx
  have h1 := (h.mem_connectedComponent_iff b').2 hz
  rw [h.ends] at h1
  rw [connectedComponent_eq hz, ← connectedComponent_eq h1]
  exact h.apply_mem b' b x

/-- A smooth isomorphism of a surface with itself keeps the parts of the boundary of a disc, unless
it moves the disc to another component. -/
theorem IsSmoothIso.joinedIn_apply (h : IsSmoothIso Y Y φ) {b : ExtendedSimplex n} {x : Y.carrier}
    (hx : x ∈ (𝓡∂ 2).boundary Y.carrier) (hS : SimplyConnectedSpace (connectedComponent x))
    (h' : φ b x ∈ connectedComponent x) : JoinedIn ((𝓡∂ 2).boundary Y.carrier) (φ b x) x := by
  let y : (𝓡∂ 2).boundary Y.carrier := ⟨φ b x, (h.isEmbeddingFamily.mem_boundary_iff b).2 hx⟩
  refine mk_eq_mk_iff_joinedIn (x := y) (y := ⟨x, hx⟩).1 ?_
  rcases (Y.endsAt x).eq_empty_or_nonempty with h0 | ⟨e, b', z, hz, he⟩
  · exact (mk_eq_mk_of_endsAt_eq_empty (x := ⟨x, hx⟩) (y := y) hS h0 h').symm
  · obtain ⟨w, hw⟩ : ∃ w, (Y.collarStrip b' e).toFun w = Y.ends b' e z := by
      rcases e with k | k
      exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
    obtain ⟨k, -, hk⟩ := exists_side_eq_mk (x := ⟨x, hx⟩) hS (hw ▸ he)
    rw [← hk, ← h.mapParts_side, hk]
    exact (h.isEmbeddingFamily.mapParts_mk b rfl).symm

section Action

attribute [local instance] inhabitedExtendedSimplex

variable {Y : SurfaceFamily α β 0}
  (hS : ∀ x : Y.carrier, SimplyConnectedSpace (connectedComponent x))

include hS

/-- In a union of discs, a diffeomorphism keeps the class of an arc, unless it moves the arc to
another disc. -/
theorem smul_mk_eq_self (γ : Y.diffeomorphisms) {δ : Arcs ((𝓡∂ 2).boundary Y.carrier)}
    (h : γ.1 (δ.1 0) ∈ connectedComponent (δ.1 0)) :
    γ • (.mk δ : ArcClass ((𝓡∂ 2).boundary Y.carrier)) = .mk δ := by
  have hγ : IsSmoothIso Y Y fun _ => γ.1 := γ.2
  have h1 : δ.1 1 ∈ connectedComponent (δ.1 0) :=
    (isPreconnected_range δ.1.continuous).subset_connectedComponent (mem_range_self 0)
      (mem_range_self 1)
  have h2 := (hγ.mem_connectedComponent_iff default).2 h1
  refine ArcClass.mk_eq_mk_of_components (γ' := δ) hS
    (hγ.joinedIn_apply (b := default) δ.2.1 (hS _) h)
    (hγ.joinedIn_apply (b := default) δ.2.2 (hS _) ?_)
  rwa [← connectedComponent_eq h1, connectedComponent_eq h]

/-- **The mapping class group of a union of discs** keeps all filling systems. -/
theorem smul_fillings_eq_self (g : Y.MappingClassGroup) (A : Y.Fillings) : g • A = A := by
  have key : ∀ (g : Y.MappingClassGroup) (A : Y.Fillings), g • A ≤ A := by
    intro g A
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
    have hγ : IsSmoothIso Y Y fun _ => γ.1 := γ.2
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨δ, rfl⟩ := ZerothHomotopy.mk_surjective a
    show γ • (.mk δ : ArcClass ((𝓡∂ 2).boundary Y.carrier)) ∈ A.1
    rcases (Y.endsAt (δ.1 0)).eq_empty_or_nonempty with h0 | h0
    · have h1 : γ.1 (δ.1 1) ∈ connectedComponent (γ.1 (δ.1 0)) :=
        (hγ.mem_connectedComponent_iff default).2
          ((isPreconnected_range δ.1.continuous).subset_connectedComponent (mem_range_self 0)
            (mem_range_self 1))
      have hb := fun x => (hγ.isEmbeddingFamily.mem_boundary_iff default (x := x)).2
      refine A.2.leastArcs_subset (.inl ⟨⟨_, hb _ δ.2.1⟩, ?_⟩)
      refine ArcClass.mk_eq_mk_of_components hS (.refl (hb _ δ.2.1)) ?_
      exact mk_eq_mk_iff_joinedIn.1 (mk_eq_mk_of_endsAt_eq_empty (x := ⟨_, hb _ δ.2.1⟩)
        (y := ⟨_, hb _ δ.2.2⟩) (hS _) ((hγ.endsAt_apply default _).trans h0) h1)
    · rwa [smul_mk_eq_self hS γ (hγ.apply_mem_of_nonempty default h0)]
  exact (key g A).antisymm ((smul_inv_smul g A).ge.trans (monotone_smul g (key g⁻¹ A)))

end Action

end StatementNotions.OpenModuli.SurfaceFamily
