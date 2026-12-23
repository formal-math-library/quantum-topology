import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceIndex
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceMatch
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelTopology

/-!
# The homeomorphism of two labelled surfaces

Two π₁-injective surfaces labelled equally along a correspondence of boundary path classes, the
second with classes of one edge joined in it, have corresponding classes between their boundary
points; when the first has boundary relations, the second is marked and pairs of components are
rigid, a homeomorphism of the surfaces extends the boundary map and induces the correspondence.

## Main results

* `Canon.exists_surfaceHomeomorph`
* `Canon.IsSmoothTwoSidedSurface.exists_joinedIn_boundary`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff
open Path.Homotopic (Quotient)

namespace Canon

variable {A A' M M' V : Type*} [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace M]
  [TopologicalSpace M'] {i : C(A, M)} {i' : C(A', M')} {b : A ≃ₜ A'} {S : Set M} {S' : Set M'}
  {a₀ : A} {act : FundamentalGroup M (i a₀) → V × V → V × V}
  {act' : FundamentalGroup M' (i' (b a₀)) → V × V → V × V}

/-- A point of a set joined in it to a boundary point, as a point of the set. -/
private theorem exists_joined {A X : Type*} [TopologicalSpace A] [TopologicalSpace X] {i : C(A, X)}
    {S : Set X} (h : ∀ x ∈ S, ∃ a, JoinedIn S x (i a)) (z : S) :
    ∃ a, Joined z (traceIncl i S a) := by
  obtain ⟨a, ha⟩ := h z z.2
  exact ⟨⟨a, ha.target_mem⟩, ha.joined_subtype⟩

/-- Labelled surfaces with corresponding edges have a homeomorphism that extends the boundary map
and induces the correspondence, and classes with one edge of the first differ by a path in it. -/
theorem exists_surfaceHomeomorph [PathConnectedSpace M] [CompactSpace S] [T2Space S']
    [LocallyPathConnectedSpace S] [LocallyPathConnectedSpace S']
    (Θ : BoundaryPathIso i i' (b : C(A, A'))) (hS : IsPi1Injective S) (hS' : IsPi1Injective S')
    (Ls : Labelling act S) (Ls' : Labelling act' S') (htrace : ∀ a, i a ∈ S ↔ i' (b a) ∈ S')
    (hlab : ∀ a (ha : i a ∈ S) (ha' : i' (b a) ∈ S') p,
      s((Ls.toFun (i a) ha p).1, (Ls.toFun (i a) ha p).2) =
        s((Ls'.toFun (i' (b a)) ha' (Θ.toEquiv a₀ a p)).1,
          (Ls'.toFun (i' (b a)) ha' (Θ.toEquiv a₀ a p)).2))
    (hfibre' : ∀ x (hx : x ∈ S') q y (hy : y ∈ S') q',
      s((Ls'.toFun y hy q').1, (Ls'.toFun y hy q').2) =
          s((Ls'.toFun x hx q).1, (Ls'.toFun x hx q).2) →
        ∃ η : Path x y, (∀ t, η t ∈ S') ∧ q' = q.trans (.mk η))
    (hSA : ∀ x ∈ S, ∃ a, JoinedIn S x (i a)) (hS'A : ∀ x ∈ S', ∃ a, JoinedIn S' x (i' a))
    (hR : ∀ a, Nonempty (BoundaryRelation (traceIncl i S) a))
    (hM' : ∀ a', Nonempty (BoundaryMarking (traceIncl i' S') a') ∨
      Subsingleton (FundamentalGroup S' (traceIncl i' S' a')) ∧
        ∀ y, Joined (traceIncl i' S' a') (traceIncl i' S' y) → Joined a' y)
    (hrig : ∀ (a : {a // i a ∈ S})
      (b₀ : traceIncl i S ⁻¹' pathComponent (traceIncl i S a) ≃ₜ
        traceIncl i' S' ⁻¹' pathComponent (traceIncl i' S' (b.subtype htrace a))),
      (∀ x, (b₀ x : {a // i' a ∈ S'}) = b.subtype htrace x) →
      ∀ Θ₀ : BoundaryPathIso ((traceIncl i S).restrictPreimage (pathComponent (traceIncl i S a)))
          ((traceIncl i' S').restrictPreimage
            (pathComponent (traceIncl i' S' (b.subtype htrace a)))) (b₀ : C(_, _)),
        ∃ (g : pathComponent (traceIncl i S a) ≃ₜ
            pathComponent (traceIncl i' S' (b.subtype htrace a)))
          (hg : ∀ x, g ((traceIncl i S).restrictPreimage _ x) =
            (traceIncl i' S').restrictPreimage _ (b₀ x)),
          ∀ x y γ, Θ₀.toEquiv x y γ = quotientHomeomorphEquiv g (hg x) (hg y) γ) :
    ∃ g : S ≃ₜ S', (∀ a (h : i a ∈ S), (g ⟨i a, h⟩ : M') = i' (b a)) ∧
      (∀ x : S, (g x : M') ∈ range i' ↔ (x : M) ∈ range i) ∧
      (∀ a c (η : Path (i a) (i c)) (η' : Path (i' (b a)) (i' (b c))),
        (∀ t, ∃ h : η t ∈ S, η' t = g ⟨η t, h⟩) → Θ.toEquiv a c (.mk η) = .mk η') ∧
      ∀ x (hx : x ∈ S) q y (hy : y ∈ S) q',
        s((Ls.toFun y hy q').1, (Ls.toFun y hy q').2) =
            s((Ls.toFun x hx q).1, (Ls.toFun x hx q).2) →
          ∃ η : Path x y, (∀ t, η t ∈ S) ∧ q' = q.trans (.mk η) := by
  obtain ⟨φ, htrans, hbdry, hinj, hφ⟩ :=
    exists_surfaceClassMap Θ hS hS' Ls Ls' htrace hlab hfibre'
  obtain ⟨ΘS, hΘS⟩ := exists_boundaryPathIso_of_injective (b := b.subtype htrace) hR hM' φ htrans
    hbdry hinj
  obtain ⟨g, hg, hgΘ⟩ :=
    ΘS.exists_homeomorph_of_pathComponents (exists_joined hSA) (exists_joined hS'A) hrig
  have hgb : ∀ a (h : i a ∈ S), (g ⟨i a, h⟩ : M') = i' (b a) := fun a h =>
    congrArg Subtype.val (hg ⟨a, h⟩)
  have hpath : ∀ a c (η : Path (i a) (i c)) (η' : Path (i' (b a)) (i' (b c))),
      (∀ t, ∃ h : η t ∈ S, η' t = g ⟨η t, h⟩) → Θ.toEquiv a c (.mk η) = .mk η' := by
    intro a c η η' h
    choose hη he using h
    have ha : i a ∈ S := η.source ▸ hη 0
    have hc : i c ∈ S := η.target ▸ hη 1
    let ηS : Path (traceIncl i S ⟨a, ha⟩) (traceIncl i S ⟨c, hc⟩) :=
      ⟨⟨fun t => ⟨η t, hη t⟩, by fun_prop⟩, Subtype.ext η.source, Subtype.ext η.target⟩
    have h' := hφ ⟨a, ha⟩ ⟨c, hc⟩ (.mk ηS)
    rw [← hΘS, hgΘ] at h'
    exact (congrArg (Θ.toEquiv a c) (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl))).trans
      (h'.trans (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => (he t).symm))))
  refine ⟨g, hgb, fun x => ⟨?_, ?_⟩, hpath, ?_⟩
  · rintro ⟨a', ha'⟩
    have ha : i (b.symm a') ∈ S := (htrace _).2 (by rw [b.apply_symm_apply, ha']; exact (g x).2)
    refine ⟨b.symm a', congrArg Subtype.val (g.injective (Subtype.ext ?_) : (⟨_, ha⟩ : S) = x)⟩
    rw [hgb, b.apply_symm_apply, ha']
  · rintro ⟨a, ha⟩
    have h : i a ∈ S := ha ▸ x.2
    exact ⟨b a, (hgb a h).symm.trans (congrArg (fun z => (g z : M')) (Subtype.ext ha))⟩
  · refine Ls.exists_path_of_edge_eq_of_surjective Θ Ls' htrace hlab hfibre'
      (fun x hx => ?_) fun a c ha hc η hη => ?_
    · obtain ⟨a, γ, hγ⟩ := hSA x hx
      exact ⟨a, γ, hγ⟩
    · let ζ : Path (i a) (i c) :=
        ⟨⟨fun t => (g.symm ⟨η t, hη t⟩ : M), by fun_prop⟩,
          (congrArg (fun z => (g.symm z : M)) (Subtype.ext
            (η.source.trans (hgb a ha).symm))).trans
              (congrArg Subtype.val (g.symm_apply_apply ⟨i a, ha⟩)),
          (congrArg (fun z => (g.symm z : M)) (Subtype.ext
            (η.target.trans (hgb c hc).symm))).trans
              (congrArg Subtype.val (g.symm_apply_apply ⟨i c, hc⟩))⟩
      exact ⟨ζ, fun t => (g.symm _).2, hpath a c ζ η fun t =>
        ⟨(g.symm _).2, (congrArg Subtype.val (g.apply_symm_apply ⟨η t, hη t⟩)).symm⟩⟩

/-- In a smooth two-sided surface, every component of which meets the boundary, each point is
joined to one on the boundary, and the surface is locally path connected. -/
theorem IsSmoothTwoSidedSurface.exists_joinedIn_boundary {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {S : Set M}
    (hS : IsSmoothTwoSidedSurface S)
    (hmeet : ∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 M).Nonempty) :
    LocallyPathConnectedSpace S ∧ ∀ x ∈ S, ∃ y ∈ manifoldBoundary 3 M, JoinedIn S x y := by
  choose c hc _ using fun x : S => hS.exists_surfaceChart x
  let _ : ChartedSpace (EuclideanHalfSpace 2) S :=
    { atlas := range c
      chartAt := c
      mem_chart_source := hc
      chart_mem_atlas := fun x => ⟨x, rfl⟩ }
  have : LocallyPathConnectedSpace S := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2)
  refine ⟨this, fun x hx => ?_⟩
  obtain ⟨y, hy, hyb⟩ := hmeet x hx
  rw [connectedComponentIn_eq_image hx] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  rw [← pathComponent_eq_connectedComponent] at hz
  exact ⟨z, hyb, (joinedIn_iff_joined hx z.2).2 hz⟩

end Canon

end
