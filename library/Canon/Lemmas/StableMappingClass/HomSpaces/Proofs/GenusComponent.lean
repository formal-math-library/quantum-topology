/-
Members of one genus lie in one component of the morphisms.
-/
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.Surface.BoundaryCompact
import Canon.Lemmas.Surface.StandardGenerators.BoundaryCircles
import Canon.Lemmas.StableMappingClass.HomSpaces.Proofs.MemberSurface
import Canon.Lemmas.StableMappingClass.HomSpaces.RelativeClassification
import Canon.Lemmas.Topology.FinitePieces

/-!
# Members of one genus lie in one component

Two members between the same vertices agree near both ends, so their surfaces are identified near
the boundaries, orientation preservingly for the orientations of the structures.  If the genera are
equal this identification extends to a diffeomorphism, so the second member is parametrised by the
first surface, agreeing with the first parametrisation near the boundary.

## Main results

* `StableMappingClass.HomSpaces.exists_transition_of_images`
* `StableMappingClass.HomSpaces.preservesAt_of_markings`
* `StableMappingClass.HomSpaces.mem_component_of_isOfType`
-/

open Bundle Set Filter Topology Function Module HigherBord CobordismProgram CategoryTheory
  Opposite
open StableMappingClass.PositiveBoundary (slice mem_slice_iff)
open StableMappingClass.Classifying (toInfinity toInfinity_injective padTo padTo_injective
  toInfinity_padTo ReferenceEmbedding Marking IsHomGraph constObj exists_bordism_graph_eq)
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace StableMappingClass.HomSpaces

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {S' : Type} [TopologicalSpace S']
  [ChartedSpace (EuclideanHalfSpace 2) S'] [IsManifold (𝓡∂ 2) ∞ S']

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The boundary of a surface of type `(g, n, p)` has `n` components. -/
theorem card_connectedComponents_boundary [T2Space S] {g n p : ℕ} (h : Surface.IsOfType S g n p) :
    Nat.card (ConnectedComponents ↥((𝓡∂ 2).boundary S)) = n := by
  obtain ⟨b, -, hd, hu⟩ := h.exists_boundary_curves_cover
  rw [Surface.boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin, ← hu,
    FinitePieces.card_connectedComponents (fun i => isConnected_range (b i).continuous)
      (fun i => (isCompact_range (b i).continuous).isClosed) hd, Nat.card_fin]

/-- Embeddings of two compact surfaces whose images agree in an open set differ there by a local
diffeomorphism. -/
theorem exists_transition_of_images [Nonempty S] [Nonempty S'] [CompactSpace S] [CompactSpace S']
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {g : S → V} {g' : S' → V}
    (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ g) (hgi : Injective g)
    (hgd : ∀ p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, V) g p))
    (hg' : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ g') (hgi' : Injective g')
    (hgd' : ∀ p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, V) g' p))
    {O : Set V} (hO : IsOpen O) (h : range g ∩ O = range g' ∩ O) :
    ∃ φ : S → S', (∀ x ∈ g ⁻¹' O, g' (φ x) = g x) ∧
      ∀ x ∈ g ⁻¹' O, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ φ x := by
  -- a one-sided form, used in both directions
  have key : ∀ {P Q : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
      [IsManifold (𝓡∂ 2) ∞ P] [TopologicalSpace Q] [ChartedSpace (EuclideanHalfSpace 2) Q]
      [IsManifold (𝓡∂ 2) ∞ Q] [CompactSpace Q] [Nonempty Q] (u : P → V) (v : Q → V),
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ u → ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ v → Injective v →
      (∀ q, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, V) v q)) → range u ∩ O ⊆ range v →
      (∀ x ∈ u ⁻¹' O, v (invFun v (u x)) = u x) ∧
        ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (fun x => invFun v (u x)) (u ⁻¹' O) := by
    intro P Q _ _ _ _ _ _ _ _ u v hu hv hvi hvd hsub
    have heq : ∀ x ∈ u ⁻¹' O, v (invFun v (u x)) = u x := fun x hx =>
      invFun_eq (hsub ⟨mem_range_self x, hx⟩)
    refine ⟨heq, fun x hx => ?_⟩
    let U : TopologicalSpace.Opens P := ⟨u ⁻¹' O, hO.preimage hu.continuous⟩
    have hemb := hv.continuous.isClosedEmbedding hvi
    have hΦc : Continuous fun y : U => invFun v (u y) := hemb.isEmbedding.continuous_iff.2 <|
      (hu.continuous.comp continuous_subtype_val).congr fun y => (heq y y.2).symm
    have hsm := Manifold.contMDiffAt_of_comp_eq_of_injective_mfderiv (I := 𝓡∂ 2) hv
      (g := fun y : U => u y) (hu.comp contMDiff_subtype_val) hΦc (fun y => heq y y.2)
      (m := ⟨x, hx⟩) (hvd _)
    exact ((contMDiffAt_subtype_iff (U := U) (f := fun y => invFun v (u y))
      (x := ⟨x, hx⟩)).1 hsm).contMDiffWithinAt
  obtain ⟨hφ, hφs⟩ := key g g' hg hg' hgi' hgd' (h.le.trans inter_subset_left)
  obtain ⟨hψ, hψs⟩ := key g' g hg' hg hgi hgd (h.ge.trans inter_subset_left)
  refine ⟨fun x => invFun g' (g x), hφ, fun x hx => ⟨
    { toFun := fun x => invFun g' (g x)
      invFun := fun y => invFun g (g' y)
      source := g ⁻¹' O
      target := g' ⁻¹' O
      map_source' := fun x hx => by rw [mem_preimage, hφ x hx]; exact hx
      map_target' := fun y hy => by rw [mem_preimage, hψ y hy]; exact hy
      left_inv' := fun x hx => by rw [hφ x hx]; exact leftInverse_invFun hgi x
      right_inv' := fun y hy => by rw [hψ y hy]; exact leftInverse_invFun hgi' y
      open_source := hO.preimage hg.continuous
      open_target := hO.preimage hg'.continuous
      contMDiffOn_toFun := hφs
      contMDiffOn_invFun := hψs }, hx, fun _ _ => rfl⟩⟩

variable {A B : CobObj ComplexModel ComplexFibre 2 0}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The points of a member at the two times are its boundary. -/
theorem boundary_eq_of_marking (K : Marking A B S) :
    (𝓡∂ 2).boundary S = {x | (K.emb.toFun x).2 = K.emb.lower ∨ (K.emb.toFun x).2 = K.emb.upper} :=
  Set.ext fun x => ⟨K.boundary_time x, fun h => by_contra fun hx => by
    have := K.emb.mem_Ioo x hx
    rcases h with h | h <;> simp [h] at this⟩

/-- The constant family over a point is the vertex. -/
theorem constObj_zero (A : CobObj ComplexModel ComplexFibre 2 0) : constObj A 0 = A :=
  CobObj.ext (funext fun _ => congrArg A.time (Subsingleton.elim _ _))
    (Set.ext fun _ => Iff.of_eq (congrArg (· ∈ A.cylinder)
      (Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))) rfl) rfl)))

/-- **Markings compare orientations.**  A map between the surfaces of two markings, possibly
between different vertices, which respects the embeddings near a point preserves the orientations
of the structures there if the points of the first member at the time of that point lie in the
second member. -/
theorem preservesAt_of_markings {A' B' : CobObj ComplexModel ComplexFibre 2 0}
    {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) S'}
    (K : Marking A B S) (K' : Marking A' B' S') (ho : IsStructureOriented K.base.graph K.emb o)
    (ho' : IsStructureOriented K'.base.graph K'.emb o') {φ : S → S'} {x : S}
    (hd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) φ x)
    (hb : Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x))
    (hφ : ∀ᶠ p in 𝓝 x, toInfinity (K'.emb.toFun (φ p)) = toInfinity (K.emb.toFun p))
    (hgr : ∀ z ∈ K.base.graph, graphTime z = (K.emb.toFun x).2 → z ∈ K'.base.graph) :
    o.PreservesAt o' φ x := by
  obtain ⟨P, hP, hJ, hPG, hPo⟩ := ho x
  obtain ⟨P', -, -, hPG', hPo'⟩ := ho' (φ x)
  set N := K.emb.dim + K'.emb.dim
  have hN : K.emb.dim ≤ N := Nat.le_add_right _ _
  have hN' : K'.emb.dim ≤ N := Nat.le_add_left _ _
  have hcomp : (fun p => padTo K'.emb.dim N (K'.emb.toFun (φ p))) =ᶠ[𝓝 x]
      fun p => padTo K.emb.dim N (K.emb.toFun p) :=
    hφ.mono fun p hp => toInfinity_injective
      ((toInfinity_padTo hN' _).trans (hp.trans (toInfinity_padTo hN _).symm))
  have hD := hasMFDerivAt_unique
    (((padTo K'.emb.dim N).hasMFDerivAt.comp (φ x)
      ((K'.emb.contMDiff (φ x)).mdifferentiableAt (by simp)).hasMFDerivAt).comp x hd.hasMFDerivAt)
    (((padTo K.emb.dim N).hasMFDerivAt.comp x
      ((K.emb.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq hcomp)
  refine preservesAt_of_complexLines φ x P P' hPo hPo' hP hJ hb fun w => ?_
  obtain ⟨q, hq, hqP⟩ := hPG w
  obtain ⟨q', hq', hqP'⟩ := hPG' (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x w)
  have epair : graphPair (K'.emb.toFun (φ x))
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin K'.emb.dim → ℝ) × ℝ) K'.emb.toFun (φ x)
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x w)) =
      graphPair (K.emb.toFun x)
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin K.emb.dim → ℝ) × ℝ) K.emb.toFun x w) := by
    have e2 := (toInfinity_padTo hN' _).symm.trans
      ((congrArg toInfinity (DFunLike.congr_fun hD w)).trans (toInfinity_padTo hN _))
    obtain ⟨e11, e12⟩ := Prod.ext_iff.1 hφ.self_of_nhds
    obtain ⟨e21, e22⟩ := Prod.ext_iff.1 e2
    exact Prod.ext (Prod.ext e11 (Prod.ext (funext fun _ => e12) rfl))
      (Prod.ext e21 (funext fun _ => e22))
  rw [epair] at hq'
  have hmem : ∀ z ∈ K'.base.graph, z ∈ LongManifold.longGraph
      (CobHom.bordism K'.base : A' ⟶ B') := fun z hz => Or.inl (Or.inr hz)
  rw [← hqP, ← hqP', eq_of_mem_family (LongManifold.isStructuredFamily_longGraph _)
    (hmem _ hq') (hmem _ (hgr _ hq rfl))]

/-- Two bordisms between the same vertices agree with the cylinders near the two times. -/
theorem exists_collar_pair (W W' : Bordism A B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : GraphInf ComplexModel ComplexFibre 1 0,
      graphTime z < A.time (ExtSimplex.vertex 0) + ε ∨
        B.time (ExtSimplex.vertex 0) - ε < graphTime z → (z ∈ W.graph ↔ z ∈ W'.graph) := by
  obtain ⟨ε₁, -, h₁, c₁⟩ := W.collar_left
  obtain ⟨ε₂, -, h₂, c₂⟩ := W'.collar_left
  obtain ⟨δ₁, -, k₁, d₁⟩ := W.collar_right
  obtain ⟨δ₂, -, k₂, d₂⟩ := W'.collar_right
  set s := ExtSimplex.vertex (0 : Fin 1)
  refine ⟨min (min (ε₁ s) (ε₂ s)) (min (δ₁ s) (δ₂ s)),
    lt_min (lt_min (h₁ s) (h₂ s)) (lt_min (k₁ s) (k₂ s)), fun z hz => ?_⟩
  have hs : graphParam z = s := ExtSimplex.eq_vertex_zero _
  have b₁ : ∀ V : Bordism A B, z ∈ V.graph →
      A.time (graphParam z) ≤ graphTime z ∧ graphTime z ≤ B.time (graphParam z) := fun V hV =>
    ⟨V.time_le_graphTime z hV, V.graphTime_le_time z hV⟩
  have m1 := min_le_left (min (ε₁ s) (ε₂ s)) (min (δ₁ s) (δ₂ s))
  have m2 := min_le_right (min (ε₁ s) (ε₂ s)) (min (δ₁ s) (δ₂ s))
  have m3 := min_le_left (ε₁ s) (ε₂ s)
  have m4 := min_le_right (ε₁ s) (ε₂ s)
  have m5 := min_le_left (δ₁ s) (δ₂ s)
  have m6 := min_le_right (δ₁ s) (δ₂ s)
  constructor <;> intro h
  · obtain ⟨ha, hb⟩ := b₁ W h
    rcases hz with hz | hz
    · exact (c₂ z ha (by rw [hs]; linarith)).2 ((c₁ z ha (by rw [hs]; linarith)).1 h)
    · exact (d₂ z hb (by rw [hs]; linarith)).2 ((d₁ z hb (by rw [hs]; linarith)).1 h)
  · obtain ⟨ha, hb⟩ := b₁ W' h
    rcases hz with hz | hz
    · exact (c₁ z ha (by rw [hs]; linarith)).2 ((c₂ z ha (by rw [hs]; linarith)).1 h)
    · exact (d₁ z hb (by rw [hs]; linarith)).2 ((d₂ z hb (by rw [hs]; linarith)).1 h)

/-- The surfaces of two markings are identified near their boundaries where the members agree. -/
theorem exists_transition_of_markings [Nonempty S] [Nonempty S'] [CompactSpace S] [CompactSpace S']
    (K : Marking A B S) (K' : Marking A B S') {ε : ℝ} (hε : 0 < ε)
    (hcol : ∀ z : GraphInf ComplexModel ComplexFibre 1 0,
      graphTime z < A.time (ExtSimplex.vertex 0) + ε ∨
        B.time (ExtSimplex.vertex 0) - ε < graphTime z → (z ∈ K.base.graph ↔ z ∈ K'.base.graph)) :
    ∃ (U : Set S) (φ : S → S'), IsOpen U ∧ (𝓡∂ 2).boundary S ⊆ U ∧
      (∀ x ∈ U, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ φ x) ∧ InjOn φ U ∧
      φ '' (𝓡∂ 2).boundary S = (𝓡∂ 2).boundary S' ∧
      ∀ x ∈ U, ((K.emb.toFun x).2 < A.time (ExtSimplex.vertex 0) + ε ∨
          B.time (ExtSimplex.vertex 0) - ε < (K.emb.toFun x).2) ∧
        toInfinity (K'.emb.toFun (φ x)) = toInfinity (K.emb.toFun x) := by
  -- a common space
  set N := K.emb.dim + K'.emb.dim
  have hN : K.emb.dim ≤ N := Nat.le_add_right _ _
  have hN' : K'.emb.dim ≤ N := Nat.le_add_left _ _
  set u : S → (Fin N → ℝ) × ℝ := fun p => padTo K.emb.dim N (K.emb.toFun p)
  set v : S' → (Fin N → ℝ) × ℝ := fun p => padTo K'.emb.dim N (K'.emb.toFun p)
  have hu : ∀ p, toInfinity (u p) = toInfinity (K.emb.toFun p) := fun p => toInfinity_padTo hN _
  have hv : ∀ p, toInfinity (v p) = toInfinity (K'.emb.toFun p) := fun p => toInfinity_padTo hN' _
  have hud : ∀ p, HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, (Fin N → ℝ) × ℝ) u p
      ((padTo K.emb.dim N).comp
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin K.emb.dim → ℝ) × ℝ) K.emb.toFun p)) := fun p =>
    (padTo K.emb.dim N).hasMFDerivAt.comp p
      ((K.emb.contMDiff p).mdifferentiableAt (by simp)).hasMFDerivAt
  have hvd : ∀ p, HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, (Fin N → ℝ) × ℝ) v p
      ((padTo K'.emb.dim N).comp
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin K'.emb.dim → ℝ) × ℝ) K'.emb.toFun p)) := fun p =>
    (padTo K'.emb.dim N).hasMFDerivAt.comp p
      ((K'.emb.contMDiff p).mdifferentiableAt (by simp)).hasMFDerivAt
  set a := A.time (ExtSimplex.vertex 0)
  set b := B.time (ExtSimplex.vertex 0)
  let O : Set ((Fin N → ℝ) × ℝ) := {q | q.2 < a + ε ∨ b - ε < q.2}
  have hO : IsOpen O := (isOpen_lt continuous_snd continuous_const).union
    (isOpen_lt continuous_const continuous_snd)
  have himage : range u ∩ O = range v ∩ O := by
    ext q
    refine and_congr_left fun (hq : q ∈ O) => ?_
    have hiff : toInfinity q ∈ slice K.base.graph (ExtSimplex.vertex 0) ↔
        toInfinity q ∈ slice K'.base.graph (ExtSimplex.vertex 0) := by
      simp only [mem_slice_iff]
      constructor <;> rintro ⟨z, hz, h1, h2, h3⟩
      · exact ⟨z, (hcol z (by rw [h2]; exact hq)).1 hz, h1, h2, h3⟩
      · exact ⟨z, (hcol z (by rw [h2]; exact hq)).2 hz, h1, h2, h3⟩
    rw [K.slice_base, K'.slice_base] at hiff
    simp only [mem_range, ← hu, ← hv, toInfinity_injective.eq_iff] at hiff
    exact hiff
  obtain ⟨φ, hφ, hφd⟩ := exists_transition_of_images (g := u) (g' := v)
    ((padTo K.emb.dim N).contMDiff.comp K.emb.contMDiff)
    ((padTo_injective hN).comp K.emb.injective)
    (fun p => by rw [(hud p).mfderiv]; exact (padTo_injective hN).comp (K.emb.immersion p))
    ((padTo K'.emb.dim N).contMDiff.comp K'.emb.contMDiff)
    ((padTo_injective hN').comp K'.emb.injective)
    (fun p => by rw [(hvd p).mfderiv]; exact (padTo_injective hN').comp (K'.emb.immersion p))
    hO himage
  have ht : ∀ p, (u p).2 = (K.emb.toFun p).2 := fun p => congrArg Prod.snd (hu p)
  have ht' : ∀ p, (v p).2 = (K'.emb.toFun p).2 := fun p => congrArg Prod.snd (hv p)
  -- the boundary
  have hbd : (𝓡∂ 2).boundary S ⊆ u ⁻¹' O := fun x hx => by
    show (u x).2 < a + ε ∨ b - ε < (u x).2
    rw [ht]
    rcases K.boundary_time x hx with hx | hx <;> rw [hx]
    · exact Or.inl (by rw [K.lower_eq]; linarith)
    · exact Or.inr (by rw [K.upper_eq]; linarith)
  have himb : φ '' (𝓡∂ 2).boundary S = (𝓡∂ 2).boundary S' := by
    rw [boundary_eq_of_marking K, boundary_eq_of_marking K', K.lower_eq, K.upper_eq, K'.lower_eq,
      K'.upper_eq]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxO := hbd (by
        rw [boundary_eq_of_marking K, K.lower_eq, K.upper_eq]; exact hx)
      show (K'.emb.toFun (φ x)).2 = _ ∨ (K'.emb.toFun (φ x)).2 = _
      rw [← ht', show v (φ x) = u x from hφ x hxO, ht]
      exact hx
    · intro (hy : (K'.emb.toFun y).2 = a ∨ (K'.emb.toFun y).2 = b)
      have hyO : v y ∈ range v ∩ O := ⟨mem_range_self y, by
        show (v y).2 < a + ε ∨ b - ε < (v y).2
        rw [ht']
        rcases hy with hy | hy <;> rw [hy]
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)⟩
      rw [← himage] at hyO
      obtain ⟨⟨x, hx⟩, hxO⟩ := hyO
      refine ⟨x, ?_, ((padTo_injective hN').comp K'.emb.injective) ?_⟩
      · show (K.emb.toFun x).2 = _ ∨ (K.emb.toFun x).2 = _
        rw [← ht, hx, ht']
        exact hy
      · rw [← hx] at hxO
        exact (hφ x hxO).trans hx
  have hinj : InjOn φ (u ⁻¹' O) := fun x hx y hy hxy =>
    (padTo_injective hN).comp K.emb.injective
      ((hφ x hx).symm.trans ((congrArg v hxy).trans (hφ y hy)))
  refine ⟨u ⁻¹' O, φ, hO.preimage ((padTo K.emb.dim N).continuous.comp K.emb.contMDiff.continuous),
    hbd, hφd, hinj, himb, fun x hx => ⟨ht x ▸ hx, ?_⟩⟩
  rw [← hv, show v (φ x) = u x from hφ x hx, hu]

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 2) ∞ S'] in
/-- Surfaces with homeomorphic boundaries have the same number of boundary curves. -/
theorem eq_of_image_boundary [T2Space S] [T2Space S'] {g g' n n' p p' : ℕ}
    (h : Surface.IsOfType S g n p) (h' : Surface.IsOfType S' g' n' p') {φ : S → S'}
    (hcont : ContinuousOn φ ((𝓡∂ 2).boundary S)) (hinj : InjOn φ ((𝓡∂ 2).boundary S))
    (himb : φ '' (𝓡∂ 2).boundary S = (𝓡∂ 2).boundary S') : n' = n := by
  let e := hinj.bijOn_image.equiv φ
  have hc : IsCompact ((𝓡∂ 2).boundary S) :=
    h.isCompact_boundary (𝓡∂ 2) finrank_euclideanSpace_fin
  have := isCompact_iff_compactSpace.1 hc
  have he : Continuous e :=
    ((continuousOn_iff_continuous_domRestrict.1 hcont).subtype_mk fun x =>
      mem_image_of_mem φ x.2).congr fun x => Subtype.ext rfl
  rw [← card_connectedComponents_boundary h', ← card_connectedComponents_boundary h, ← himb,
    Nat.card_congr (FinitePieces.connectedComponentsEquiv he.homeoOfEquivCompactToT2)]

/-- **Members of one genus are in one component.** -/
theorem mem_component_of_isOfType [T2Space S] [CompactSpace S] [T2Space S'] [CompactSpace S']
    {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) S'}
    (K : Marking A B S) (K' : Marking A B S') (ho : IsStructureOriented K.base.graph K.emb o)
    (ho' : IsStructureOriented K'.base.graph K'.emb o') {g n n' : ℕ}
    (h : Surface.IsOfType S g n 0) (h' : Surface.IsOfType S' g n' 0) :
    ∃ hG : IsHomGraph A B 0 K'.base.graph,
      (⟨K'.base.graph, hG⟩ : (Classifying.homSSet A B).obj (op ⦋0⦌)) ∈
        K.component.obj (op ⦋0⦌) := by
  have hG : IsHomGraph A B 0 K'.base.graph :=
    exists_bordism_graph_eq (constObj_zero A).symm (constObj_zero B).symm K'.base
  refine ⟨hG, K.paramComponent_le_component _ ((K.mem_paramComponent_iff _).2 ?_)⟩
  have := h.connectedSpace
  have := h'.connectedSpace
  obtain ⟨ε, hε, hcol⟩ := exists_collar_pair K.base K'.base
  obtain ⟨U, φ, hU, hbd, hφd, hinj, himb, hUφ⟩ := exists_transition_of_markings K K' hε hcol
  -- orientations
  have hpres : ∀ x ∈ U, o.PreservesAt o' φ x := fun x hx =>
    preservesAt_of_markings K K' ho ho' ((hφd x hx).mdifferentiableAt (by simp))
      ((hφd x hx).mfderivToContinuousLinearEquiv (by simp)).bijective
      (eventually_of_mem (hU.mem_nhds hx) fun p hp => (hUφ p hp).2)
      fun z hz ht => (hcol z (by rw [ht]; exact (hUφ x hx).1)).1 hz
  -- the types
  have hn : n' = n := eq_of_image_boundary h h'
    (fun x hx => (hφd x (hbd hx)).contMDiffAt.continuousAt.continuousWithinAt) (hinj.mono hbd) himb
  subst hn
  obtain ⟨Φ, -, hΦ⟩ := exists_diffeomorph_eq_near_boundary o o' h h'
    hU hbd hφd hinj himb hpres
  have hΦb : ∀ p, Φ p ∈ (𝓡∂ 2).boundary S' ↔ p ∈ (𝓡∂ 2).boundary S := fun p => by
    rw [← Φ.isLocalDiffeomorph.preimage_boundary (by simp)]
    rfl
  refine ⟨fun p _ => toInfinity (K'.emb.toFun (Φ p)),
    ⟨⟨K'.emb.dim, fun p _ => K'.emb.toFun (Φ p), Classifying.IsSmoothFamily.of_map
      (K'.emb.contMDiff.comp Φ.contMDiff), fun _ _ => rfl, fun _ p => ?_⟩,
      fun _ => toInfinity_injective.comp (K'.emb.injective.comp Φ.injective), fun x hx s => ?_,
      fun p hp _ => ?_⟩, hG, fun s => ?_⟩
  · have hc := mfderiv_comp p ((K'.emb.contMDiff (Φ p)).mdifferentiableAt (by simp))
      ((Φ.contMDiff p).mdifferentiableAt (by simp))
    exact fun w₁ w₂ hw => (Φ.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv (by simp)
      |>.injective (K'.emb.immersion (Φ p) (by
        have := DFunLike.congr_fun hc
        exact ((this w₁).symm.trans hw).trans (this w₂)))
  · have h1 : ∀ᶠ p in 𝓝 x, toInfinity (K'.emb.toFun (Φ p)) = toInfinity (K.emb.toFun p) := by
      filter_upwards [hΦ.filter_mono (nhds_le_nhdsSet hx), hU.mem_nhds (hbd hx)] with p hp hpU
      rw [hp, (hUφ p hpU).2]
    exact (continuous_fst.tendsto (x, s)).eventually h1
  · rw [K.lower_eq, K.upper_eq, ← K'.lower_eq, ← K'.upper_eq]
    exact K'.emb.mem_Ioo (Φ p) fun hb => hp ((hΦb p).1 hb)
  · rw [K'.slice_base s]
    exact (Φ.surjective.range_comp fun p => toInfinity (K'.emb.toFun p)).symm

end StableMappingClass.HomSpaces
