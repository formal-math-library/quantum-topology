/-
An edge gluing minus finitely many interior points, and two embeddings of marked surfaces.
-/
import Canon.Lemmas.Skein.MullerEmbedding
import Canon.Lemmas.Surface.EdgeGluingRestrict
import Canon.Lemmas.Surface.PuncturedBorderedCompl
import Canon.Lemmas.Surface.PuncturedBorderedTransfer

/-!
# An edge gluing minus finitely many interior points

Let `pr : S₀ → S` glue two boundary edges of a punctured bordered surface `S₀`, and let `Q` be a
finite set of interior points of `S₀`.  Then `pr` maps the complement of `Q` onto the complement
of the image of `Q`, and this restriction glues the same two edges of the surface `S₀` minus `Q`
(`Surface.IsEdgeGluing.restrict_compl_finite`), a case of `Surface.IsEdgeGluing.restrictOpens`.

Beside it stand two embeddings of marked surfaces, the marked sets being the boundaries: the
inclusion of an open subset that contains the boundary
(`Skein.isMarkedEmbedding_subtype_val_boundary`), and an embedding with values in an open
subset, read as a map into that open subset (`Skein.IsMarkedEmbedding.codRestrict_opens`).
-/

open scoped Manifold ContDiff
open Set TopologicalSpace

universe u

section Boundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A point of an open subset of a manifold is a boundary point of the open subset exactly when
it is a boundary point of the manifold. -/
theorem Manifold.mem_boundary_opens_iff (V : Opens M) (z : V) :
    z ∈ I.boundary V ↔ (z : M) ∈ I.boundary M := by
  change I.IsBoundaryPoint z ↔ I.IsBoundaryPoint (z : M)
  rw [ModelWithCorners.isBoundaryPoint_iff, ModelWithCorners.isBoundaryPoint_iff]
  rfl

/-- The boundary of an open subset of a manifold is the part of the boundary of the manifold
that lies in it. -/
theorem Manifold.boundary_opens (V : Opens M) :
    I.boundary V = Subtype.val ⁻¹' I.boundary M :=
  Set.ext fun z => Manifold.mem_boundary_opens_iff V z

end Boundary

namespace Surface.IsEdgeGluing

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {a b : Set S₀} {pr : S₀ → S}

/-- **An edge gluing minus finitely many interior points.**  If `pr : S₀ → S` glues the boundary
edges `a` and `b` of `S₀` and `Q` is a finite set of interior points of `S₀`, then the
restriction of `pr` to the complement of `Q`, with values in the complement of the image of
`Q`, glues the edges `a` and `b` of `S₀` minus `Q`. -/
theorem restrict_compl_finite (hpr : Surface.IsEdgeGluing o₀ o a b pr) {Q : Set S₀}
    (hQ : Q.Finite) (hQint : Q ⊆ (𝓡∂ 2).interior S₀) {V₀ : Opens S₀} {V : Opens S}
    {prV : V₀ → V} (hV₀ : (V₀ : Set S₀) = Qᶜ) (hV : (V : Set S) = (pr '' Q)ᶜ)
    (hprV : ∀ x, (prV x : S) = pr x) :
    Surface.IsEdgeGluing (o₀.restrictOpens V₀) (o.restrictOpens V) (Subtype.val ⁻¹' a)
      (Subtype.val ⁻¹' b) prV := by
  have hQb : ∀ z ∈ Q, z ∉ (𝓡∂ 2).boundary S₀ := fun z hz hzb =>
    (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 2) (M := S₀)).le_bot ⟨hQint hz, hzb⟩
  have haB : a ⊆ (𝓡∂ 2).boundary S₀ := by
    obtain ⟨x, -, ha⟩ := hpr.1
    exact ha ▸ connectedComponentIn_subset _ _
  have hbB : b ⊆ (𝓡∂ 2).boundary S₀ := by
    obtain ⟨y, -, hb⟩ := hpr.2.1
    exact hb ▸ connectedComponentIn_subset _ _
  have hfibre : ∀ z, pr z ∈ pr '' Q → z ∈ Q := by
    rintro z ⟨q, hq, hqz⟩
    rcases hpr.2.2.2.2.2.2.2.2.2.1 z q hqz.symm with h | h | h
    · exact h ▸ hq
    · exact absurd (hbB h.2) (hQb q hq)
    · exact absurd (haB h.2) (hQb q hq)
  have hpb : IsPuncturedBordered o₀ := by
    obtain ⟨S', tS', cS', mS', o', e, hPB, hoe⟩ := hpr.2.2.2.2.2.2.2.2.2.2
    exact hPB.of_diffeomorph e.symm hoe.diffeomorph_symm
  refine hpr.restrictOpens hprV ?_ ?_ (hpb.restrictOpens hQ V₀ hV₀)
  · rw [hV, hV₀]
    ext z
    exact ⟨fun h hz => h (mem_image_of_mem pr hz), fun h hz => h (hfibre z hz)⟩
  · rw [hV₀]
    rintro z (hz | hz) hzQ
    · exact hQb z hzQ (haB hz)
    · exact hQb z hzQ (hbB hz)

end Surface.IsEdgeGluing

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S']
  [IsManifold I' ∞ S']

/-- The inclusion of an open subset that contains the boundary of a surface is an embedding of
marked surfaces, the marked sets being the boundaries. -/
theorem isMarkedEmbedding_subtype_val_boundary (o : Manifold.Orientation I S) {V : Opens S}
    (hV : I.boundary S ⊆ V) :
    IsMarkedEmbedding (o.restrictOpens V) o (I.boundary V) (I.boundary S)
      (Subtype.val : V → S) where
  contMDiff := contMDiff_subtype_val
  injective := Subtype.val_injective
  preserves := o.restrictOpens_preserves V
  boundary := fun x hx => (Manifold.mem_boundary_opens_iff V x).1 hx
  mapsTo := fun x hx => (Manifold.mem_boundary_opens_iff V x).1 hx
  component := fun x hx y hy h => by
    have hx' := Surface.connectedComponentIn_preimage_val (s := (V : Set S))
      (B := I.boundary S) x ((connectedComponentIn_subset _ _).trans hV)
    have hy' := Surface.connectedComponentIn_preimage_val (s := (V : Set S))
      (B := I.boundary S) y ((connectedComponentIn_subset _ _).trans hV)
    rw [Manifold.boundary_opens]
    exact hx'.trans ((congrArg (fun t : Set S => (Subtype.val ⁻¹' t : Set V)) h).trans hy'.symm)

/-- An embedding of marked surfaces with values in an open subset `V`, the marked set of the
target being its boundary, is an embedding of marked surfaces into `V` with the boundary of `V`
as marked set. -/
theorem IsMarkedEmbedding.codRestrict_opens {o : Manifold.Orientation I S}
    {o' : Manifold.Orientation I' S'} {P : Set S} {j : S → S'}
    (h : IsMarkedEmbedding o o' P (I'.boundary S') j) {V : Opens S'} (hV : ∀ x, j x ∈ V) :
    IsMarkedEmbedding o (o'.restrictOpens V) P (I'.boundary V)
      fun x => (⟨j x, hV x⟩ : V) := by
  have hsm : ContMDiff I I' ∞ fun x => (⟨j x, hV x⟩ : V) :=
    (ContMDiff.subtypeVal_comp_iff V _).1 h.contMDiff
  refine ⟨hsm, fun x y hxy => h.injective (congrArg Subtype.val hxy), fun x => ?_,
    fun x hx => (Manifold.mem_boundary_opens_iff V _).2 (h.boundary x hx),
    fun x hx => (Manifold.mem_boundary_opens_iff V _).2 (h.mapsTo x hx),
    fun x hx y hy hxy => h.component x hx y hy ?_⟩
  · exact Manifold.Orientation.PreservesAt.of_comp_left (o'.restrictOpens_preserves V _)
      (h.preserves x) ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)
      (hsm.mdifferentiable (by simp) x)
  · have hx' : (⟨j x, hV x⟩ : V) ∈ I'.boundary V :=
      (Manifold.mem_boundary_opens_iff V _).2 (h.mapsTo x hx)
    have hy' : (⟨j y, hV y⟩ : V) ∈ I'.boundary V :=
      (Manifold.mem_boundary_opens_iff V _).2 (h.mapsTo y hy)
    have h1 : (⟨j y, hV y⟩ : V) ∈ connectedComponentIn (I'.boundary V) ⟨j x, hV x⟩ := by
      rw [hxy]
      exact mem_connectedComponentIn hy'
    have h2 : (Subtype.val : V → S') '' connectedComponentIn (I'.boundary V) ⟨j x, hV x⟩ ⊆
        connectedComponentIn ((Subtype.val : V → S') '' I'.boundary V) (j x) :=
      ContinuousOn.image_connectedComponentIn_subset (f := (Subtype.val : V → S'))
        continuous_subtype_val.continuousOn hx'
    have h3 : (Subtype.val : V → S') '' I'.boundary V ⊆ I'.boundary S' := by
      rintro _ ⟨z, hz, rfl⟩
      exact (Manifold.mem_boundary_opens_iff V z).1 hz
    have h4 : j y ∈ connectedComponentIn (I'.boundary S') (j x) :=
      connectedComponentIn_mono _ h3 (h2 ⟨_, h1, rfl⟩)
    exact connectedComponentIn_eq h4

end Skein
