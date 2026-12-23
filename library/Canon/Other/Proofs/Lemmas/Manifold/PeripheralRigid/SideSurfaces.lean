import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceIso
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceMarkings
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.SurfacePolygon
import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.BoundaryMatch
import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.RimTransfer

/-!
# The homeomorphism of labelled surfaces of sides

Let labelled π₁-injective surfaces of two compact sides in oriented 3-manifolds, every component
meeting the boundary, be labelled equally along an isomorphism of the boundary path structures of
the sides. Their components are surfaces of one polygon, so they carry boundary relations and
markings, and surfaces of one polygon are rigid rel free rim; so a homeomorphism of the surfaces
extends the boundary map and induces the isomorphism.

## Main results

* `Canon.Chartwise.exists_surfaceHomeomorph_of_sides`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff
open Path.Homotopic (Quotient)

namespace Canon.Chartwise

open PolygonScheme

variable {M N : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {h : M → ℝ} {h' : N → ℝ}
  [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x}] [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x}]
  [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h' x}] [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h' x}]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The component of a trace point of a smooth two-sided surface of a side is one
polygon, the free rim being the trace, with the starts of glued sides off a finite set. -/
private theorem exists_polygon {S : Set {x // 0 ≤ h x}} (hS : IsSmoothTwoSidedSurface S)
    [CompactSpace S] [LocallyPathConnectedSpace S]
    (o : ManifoldOrientation (𝓡∂ 3) {x // 0 ≤ h x})
    (x : S) (hx : (x : {x // 0 ≤ h x}) ∈ manifoldBoundary 3 {x // 0 ≤ h x}) {Y : Set S}
    (hY : Y.Finite) :
    ∃ (α : Type) (_ : Finite α) (P : PolygonScheme Unit α PUnit.{1})
      (f : (P.unshift : PolygonScheme Unit α PUnit.{1}).Realisation ≃ₜ pathComponent x),
      P.IsSeparated ∧
        (∀ z, ((f z : S) : {x // 0 ≤ h x}) ∈ manifoldBoundary 3 {x // 0 ≤ h x} ↔ z ∈ P.freeRim) ∧
        ∀ a, a ∈ P.word () → flipSide a ∈ P.word () → (f (P.unshift.sidePt 1 a 0) : S) ∉ Y := by
  classical
  obtain ⟨α, hα, P, Φ, hP, hsep⟩ :=
    hS.exists_polygon (isCompact_iff_compactSpace.2 inferInstance) o
      (x := x) ⟨x, mem_connectedComponentIn x.2, hx⟩ (hY.image Subtype.val)
  let c : connectedComponentIn S x ≃ₜ pathComponent x :=
    ((Homeomorph.setCongr (pathComponent_eq_connectedComponent (x := x))).trans
      ((IsEmbedding.subtypeVal.homeomorphImage _).trans
        (Homeomorph.setCongr (connectedComponentIn_eq_image x.2).symm))).symm
  have hc : ∀ y, (((c y : S) : {x // 0 ≤ h x})) = y := fun y => by
    conv_rhs => rw [← c.symm_apply_apply y]
    rfl
  refine ⟨α, hα, P, Φ.trans c, hsep, fun z => ?_, fun a ha ha' hy => ?_⟩
  · show ((c (Φ z) : S) : {x // 0 ≤ h x}) ∈ manifoldBoundary 3 {x // 0 ≤ h x} ↔ _
    rw [hc]
    exact (hP.boundary z).trans (hsep.isFreePoint_iff z)
  · refine hP.avoid a 0 (P.unshift.sidePt 1 a 0) ⟨⟨(), ha⟩, (), ha'⟩ (Or.inl rfl)
      ⟨(), (P.word ()).idxOf a, List.getElem?_idxOf ha, rfl⟩ ?_
    exact ⟨_, hy, hc _⟩

/-- The inclusion of the trace into the surface is an embedding. -/
private theorem isEmbedding_traceIncl {A M : Type*} [TopologicalSpace A] [TopologicalSpace M]
    {i : C(A, M)} (hi : IsEmbedding i) (S : Set M) : IsEmbedding (traceIncl i S) :=
  IsEmbedding.of_comp (traceIncl i S).continuous continuous_subtype_val
    (hi.comp IsEmbedding.subtypeVal : IsEmbedding (Subtype.val ∘ traceIncl i S))

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x}] [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x}] in
/-- The trace on the boundary of the surface, as points of it. -/
private theorem mem_range_traceIncl {S : Set {x // 0 ≤ h x}} (y : S) :
    y ∈ range (traceIncl (⟨Subtype.val, continuous_subtype_val⟩ :
        C(manifoldBoundary 3 {x // 0 ≤ h x}, {x // 0 ≤ h x})) S) ↔
      (y : {x // 0 ≤ h x}) ∈ manifoldBoundary 3 {x // 0 ≤ h x} :=
  ⟨fun ⟨a, ha⟩ => ha ▸ a.1.2, fun hy => ⟨⟨⟨y.1, hy⟩, y.2⟩, rfl⟩⟩

/-- **The surface homeomorphism for sides.** Labelled π₁-injective surfaces of two compact sides
in oriented 3-manifolds, every component meeting the boundary, that are labelled equally along
the boundary path structures have a homeomorphism extending the boundary map and inducing the
correspondence, and classes with one edge of the first differ by a path in it. -/
theorem exists_surfaceHomeomorph_of_sides [PathConnectedSpace {x // 0 ≤ h x}]
    (oM : ManifoldOrientation (𝓡 3) M) (oN : ManifoldOrientation (𝓡 3) N)
    (hh : IsCompactSide h) (hh' : IsCompactSide h')
    (hval : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ h x} → M))
    (hinv : ∀ r : M → {x // 0 ≤ h x}, (∀ x : {x // 0 ≤ h x}, r x = x) →
      ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ h x})
    (hval' : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ h' x} → N))
    (hinv' : ∀ r : N → {x // 0 ≤ h' x},
      (∀ x : {x // 0 ≤ h' x}, r x = x) → ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ h' x})
    {S : Set {x // 0 ≤ h x}} (hS : IsSmoothTwoSidedSurface S) (hinj : IsPi1Injective S)
    (hmeet : ∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 {x // 0 ≤ h x}).Nonempty)
    {S' : Set {x // 0 ≤ h' x}} (hS' : IsSmoothTwoSidedSurface S') (hinj' : IsPi1Injective S')
    (hmeet' : ∀ x ∈ S', (connectedComponentIn S' x ∩ manifoldBoundary 3 {x // 0 ≤ h' x}).Nonempty)
    {b : (manifoldBoundary 3 {x // 0 ≤ h x}) ≃ₜ (manifoldBoundary 3 {x // 0 ≤ h' x})}
    (Θ : BoundaryPathIso
      (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 {x // 0 ≤ h x}, {x // 0 ≤ h x}))
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(manifoldBoundary 3 {x // 0 ≤ h' x}, {x // 0 ≤ h' x})) (b : C(_, _)))
    {a₀ : manifoldBoundary 3 {x // 0 ≤ h x}} {V : Type*}
    {act : FundamentalGroup {x // 0 ≤ h x} (a₀ : {x // 0 ≤ h x}) → V × V → V × V}
    {act' : FundamentalGroup {x // 0 ≤ h' x} (b a₀ : {x // 0 ≤ h' x}) → V × V → V × V}
    (Ls : Labelling act S) (Ls' : Labelling act' S')
    (htrace : ∀ a : manifoldBoundary 3 {x // 0 ≤ h x},
      (a : {x // 0 ≤ h x}) ∈ S ↔ (b a : {x // 0 ≤ h' x}) ∈ S')
    (hlab : ∀ (a : manifoldBoundary 3 {x // 0 ≤ h x}) (ha : (a : {x // 0 ≤ h x}) ∈ S)
      (ha' : (b a : {x // 0 ≤ h' x}) ∈ S')
      (p : Quotient (a₀ : {x // 0 ≤ h x}) a),
      s((Ls.toFun a ha p).1, (Ls.toFun a ha p).2) =
        s((Ls'.toFun (b a) ha' (Θ.toEquiv a₀ a p)).1,
          (Ls'.toFun (b a) ha' (Θ.toEquiv a₀ a p)).2))
    (hfibre' : ∀ x (hx : x ∈ S') q y (hy : y ∈ S') q',
      s((Ls'.toFun y hy q').1, (Ls'.toFun y hy q').2) =
          s((Ls'.toFun x hx q).1, (Ls'.toFun x hx q).2) →
        ∃ η : Path x y, (∀ t, η t ∈ S') ∧ q' = q.trans (.mk η)) :
    ∃ g : S ≃ₜ S', (∀ (a : manifoldBoundary 3 {x // 0 ≤ h x}) (ha : (a : {x // 0 ≤ h x}) ∈ S),
        (g ⟨a, ha⟩ : {x // 0 ≤ h' x}) = b a) ∧
      (∀ x : S, (g x : {x // 0 ≤ h' x}) ∈ manifoldBoundary 3 {x // 0 ≤ h' x} ↔
        (x : {x // 0 ≤ h x}) ∈ manifoldBoundary 3 {x // 0 ≤ h x}) ∧
      (∀ (a c : manifoldBoundary 3 {x // 0 ≤ h x}) (η : Path (a : {x // 0 ≤ h x}) c)
        (η' : Path (b a : {x // 0 ≤ h' x}) (b c)),
        (∀ t, ∃ h : η t ∈ S, η' t = g ⟨η t, h⟩) →
          Θ.toEquiv a c (Path.Homotopic.Quotient.mk η) = Path.Homotopic.Quotient.mk η') ∧
      ∀ x (hx : x ∈ S) q y (hy : y ∈ S) q',
        s((Ls.toFun y hy q').1, (Ls.toFun y hy q').2) =
            s((Ls.toFun x hx q).1, (Ls.toFun x hx q).2) →
          ∃ η : Path x y, (∀ t, η t ∈ S) ∧ q' = q.trans (.mk η) := by
  obtain ⟨o⟩ := nonempty_orientation_side oM hval hinv
  obtain ⟨o'⟩ := nonempty_orientation_side oN hval' hinv'
  let i : C(manifoldBoundary 3 {x // 0 ≤ h x}, {x // 0 ≤ h x}) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let i' : C(manifoldBoundary 3 {x // 0 ≤ h' x}, {x // 0 ≤ h' x}) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  have : CompactSpace {x // 0 ≤ h x} := isCompact_iff_compactSpace.1 hh.isCompact
  have : CompactSpace {x // 0 ≤ h' x} := isCompact_iff_compactSpace.1 hh'.isCompact
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.1.isCompact
  have : CompactSpace S' := isCompact_iff_compactSpace.1 hS'.1.isCompact
  obtain ⟨_, hSA⟩ := hS.exists_joinedIn_boundary hmeet
  obtain ⟨_, hS'A⟩ := hS'.exists_joinedIn_boundary hmeet'
  have hie : IsEmbedding (traceIncl i S) := isEmbedding_traceIncl IsEmbedding.subtypeVal S
  have hie' : IsEmbedding (traceIncl i' S') := isEmbedding_traceIncl IsEmbedding.subtypeVal S'
  have hclS : ∀ x : S, IsClopen (pathComponent x) := fun x => IsClopen.pathComponent x
  have hclS' : ∀ x : S', IsClopen (pathComponent x) := fun x => IsClopen.pathComponent x
  refine exists_surfaceHomeomorph Θ hinj hinj' Ls Ls' htrace hlab hfibre'
    (fun x hx => ?_) (fun x hx => ?_) (fun a => ?_) (fun a => ?_) ?_ |>.imp ?_
  · obtain ⟨y, hy, hxy⟩ := hSA x hx
    exact ⟨⟨y, hy⟩, hxy⟩
  · obtain ⟨y, hy, hxy⟩ := hS'A x hx
    exact ⟨⟨y, hy⟩, hxy⟩
  · obtain ⟨α, _, P, f, hP, hf, -⟩ :=
      exists_polygon hS o (traceIncl i S a) a.1.2 finite_empty
    exact (boundaryData_of_polygon hie hP (hclS _) f
      (fun z => (mem_range_traceIncl _).trans (hf z)) (mem_pathComponent_self _)).1
  · obtain ⟨α, _, P, f, hP, hf, -⟩ :=
      exists_polygon hS' o' (traceIncl i' S' a) a.1.2 finite_empty
    exact (boundaryData_of_polygon hie' hP (hclS' _) f
      (fun z => (mem_range_traceIncl _).trans (hf z)) (mem_pathComponent_self _)).2
  · intro a b₀ hb₀ Θ₀
    have hxa := (mem_range_traceIncl (traceIncl i S a)).1 ⟨a, rfl⟩
    have key := exists_polygon hS o (traceIncl i S a) hxa (finite_empty (α := S))
    obtain ⟨α, _, P, f, hP, hf, -⟩ := key
    let e₀ : α × Bool → S := fun c => f (P.unshift.sidePt 1 c 0)
    let sel : Set S' := (fun x => (traceIncl i' S' (b.subtype htrace x))) ''
      (traceIncl i S ⁻¹' range e₀)
    have hsel : sel.Finite := ((finite_range e₀).preimage hie.injective.injOn).image _
    have hxa' := (mem_range_traceIncl (traceIncl i' S' (b.subtype htrace a))).1 ⟨_, rfl⟩
    have key' := exists_polygon hS' o' (traceIncl i' S' (b.subtype htrace a)) hxa' hsel
    obtain ⟨α', _, T, f', hT, hf', havoid⟩ := key'
    have hres : IsEmbedding ((traceIncl i S).restrictPreimage (pathComponent (traceIncl i S a))) :=
      IsEmbedding.of_comp (by fun_prop) continuous_subtype_val (hie.comp IsEmbedding.subtypeVal)
    have hres' : IsEmbedding ((traceIncl i' S').restrictPreimage
        (pathComponent (traceIncl i' S' (b.subtype htrace a)))) :=
      IsEmbedding.of_comp (by fun_prop) continuous_subtype_val (hie'.comp IsEmbedding.subtypeVal)
    refine exists_homeomorph_of_polygons hP hT hres hres' f f' (fun z => Iff.trans ?_ (hf z))
      (fun z => Iff.trans ?_ (hf' z)) (fun x c d hc hc' hd hd' hxc hxd => ?_)
      Θ₀
    · exact ⟨fun ⟨w, hw⟩ => hw ▸ w.1.1.2, fun hz => ⟨⟨⟨⟨_, hz⟩, (f z).1.2⟩, (f z).2⟩, rfl⟩⟩
    · exact ⟨fun ⟨w, hw⟩ => hw ▸ w.1.1.2, fun hz => ⟨⟨⟨⟨_, hz⟩, (f' z).1.2⟩, (f' z).2⟩, rfl⟩⟩
    · have hmem : (f' (T.unshift.sidePt 1 d 0) : S') ∈ sel := by
        refine ⟨x.1, ⟨c, (congrArg Subtype.val hxc).symm⟩, ?_⟩
        exact (congrArg (traceIncl i' S') (hb₀ x).symm).trans (congrArg Subtype.val hxd)
      exact havoid d hd hd' hmem
  · rintro g ⟨hg₁, hg₂, hg₃, hg₄⟩
    refine ⟨hg₁, fun x => ?_, hg₃, hg₄⟩
    have := hg₂ x
    simpa [i, i'] using this

end Canon.Chartwise

end
