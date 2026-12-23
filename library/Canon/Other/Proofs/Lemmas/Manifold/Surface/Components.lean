import Canon.Other.Proofs.Lemmas.Manifold.ClosedBall
import Canon.Other.Proofs.Lemmas.Manifold.Pi1Injective
import Canon.Other.Proofs.Lemmas.Manifold.Surface.ComponentShapes
import Canon.Other.Proofs.Manifold.ThreeManifold.BoundaryPi1Injective
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Lifting

/-!
# Components of a surface

Discs and closed surfaces are boundary incompressible,
as is a surface onto which the manifold retracts boundary to boundary; injectivity on fundamental
groups can be checked on components, and the components of a union of
two disjoint closed connected pieces are the pieces.
-/

noncomputable section

open Set Metric Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M] {S A B : Set M}

/-- A connected subset is the component of each of its points. -/
theorem connectedComponentIn_eq_self_of_homeomorph {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] (e : S ≃ₜ X) {x : M} (hx : x ∈ S) : connectedComponentIn S x = S :=
  (isPreconnected_iff_preconnectedSpace.2
    (e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous)).connectedComponentIn hx

/-- A properly embedded boundary π₁-injective surface is boundary incompressible. -/
theorem IsBoundaryPi1Injective.isBoundaryIncompressible (h : IsBoundaryPi1Injective S)
    (hS : IsProperlyEmbeddedSurface S) : IsBoundaryIncompressible S :=
  ⟨hS, fun a b ha hb α _ hβ => h a b ha hb α hβ⟩

/-- A surface without boundary is boundary incompressible. -/
theorem IsBoundaryIncompressible.of_manifoldBoundary_eq_empty (hS : IsProperlyEmbeddedSurface S)
    (h : manifoldBoundary 2 S = ∅) : IsBoundaryIncompressible S :=
  ⟨hS, fun _ _ ha => (h.subset ha).elim⟩

/-- A disc is boundary π₁-injective, being simply connected with connected boundary. -/
theorem IsBoundaryPi1Injective.of_homeomorph_closedBall
    (e : S ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) : IsBoundaryPi1Injective S := by
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace S := e.contractibleSpace
  have hbd : ∀ x : S, x ∈ manifoldBoundary 2 S ↔ ‖(e x : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    fun x => (OpenPartialHomeomorph.mem_manifoldBoundary_iff e.toOpenPartialHomeomorph
      (mem_univ x)).trans mem_manifoldBoundary_closedBall_iff
  intro a b ha hb α _
  let f : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, S) :=
    ⟨fun u => e.symm ⟨u, sphere_subset_closedBall u.2⟩,
      e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one)
  let u : ∀ p : S, p ∈ manifoldBoundary 2 S → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun p hp => ⟨(e p).1, mem_sphere_zero_iff_norm.2 ((hbd p).1 hp)⟩
  have hu : ∀ p hp, f (u p hp) = p := fun p hp => e.symm_apply_apply p
  let β : Path a b := ((PathConnectedSpace.somePath (u a ha) (u b hb)).map f.continuous).cast
    (hu a ha).symm (hu b hb).symm
  refine ⟨β, fun t => (hbd _).2 ?_, SimplyConnectedSpace.paths_homotopic α β⟩
  show ‖((e (f _)) : EuclideanSpace ℝ (Fin 2))‖ = 1
  simp only [f, ContinuousMap.coe_mk, e.apply_symm_apply]
  exact mem_sphere_zero_iff_norm.1 (Subtype.prop _)

/-- A properly embedded disc is boundary incompressible. -/
theorem IsBoundaryIncompressible.of_homeomorph_closedBall (hS : IsProperlyEmbeddedSurface S)
    (e : S ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) : IsBoundaryIncompressible S :=
  (IsBoundaryPi1Injective.of_homeomorph_closedBall e).isBoundaryIncompressible hS

/-- A surface is boundary π₁-injective when the manifold retracts onto it and takes its boundary
to that of the surface. -/
theorem IsBoundaryPi1Injective.of_retraction (r : C(M, S)) (hr : ∀ x : S, r x = x)
    (hb : ∀ p ∈ manifoldBoundary 3 M, r p ∈ manifoldBoundary 2 S) :
    IsBoundaryPi1Injective S := by
  intro a b _ _ α hβ
  obtain ⟨β, hβ, hαβ⟩ := hβ
  refine ⟨(β.map r.continuous).cast (hr a).symm (hr b).symm, fun t => hb _ (hβ t), ?_⟩
  have h := (hαβ.map r).pathCast (hr a).symm (hr b).symm
  convert h using 1
  ext t
  exact congrArg Subtype.val (hr (α t)).symm

/-- A surface is boundary incompressible when the manifold retracts onto it and takes its boundary
to that of the surface. -/
theorem IsBoundaryIncompressible.of_retraction (hS : IsProperlyEmbeddedSurface S) (r : C(M, S))
    (hr : ∀ x : S, r x = x) (hb : ∀ p ∈ manifoldBoundary 3 M, r p ∈ manifoldBoundary 2 S) :
    IsBoundaryIncompressible S :=
  (IsBoundaryPi1Injective.of_retraction r hr hb).isBoundaryIncompressible hS

/-- A subset with simply connected components is π₁-injective. -/
theorem IsPi1Injective.of_components
    (h : ∀ x ∈ S, SimplyConnectedSpace (connectedComponentIn S x)) : IsPi1Injective S := by
  intro x p q _
  induction p using Path.Homotopic.Quotient.ind with
  | mk γ =>
  induction q using Path.Homotopic.Quotient.ind with
  | mk δ =>
  have := h x x.2
  have hsub : ∀ γ : Path x x, ∀ t, (γ t : M) ∈ connectedComponentIn S x := fun γ t =>
    (isPreconnected_range (continuous_subtype_val.comp γ.continuous)).subset_connectedComponentIn
      ⟨0, congrArg Subtype.val γ.source⟩ (range_subset_iff.2 fun t => (γ t).2) ⟨t, rfl⟩
  let x' : connectedComponentIn S x := ⟨x, mem_connectedComponentIn x.2⟩
  let lift : Path x x → Path x' x' := fun γ =>
    ⟨⟨fun t => ⟨γ t, hsub γ t⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩,
      Subtype.ext (congrArg Subtype.val γ.source :), Subtype.ext (congrArg Subtype.val γ.target :)⟩
  let i : C(connectedComponentIn S x, S) :=
    ⟨Set.inclusion (connectedComponentIn_subset S x), continuous_inclusion _⟩
  exact Path.Homotopic.Quotient.eq.2
    (((SimplyConnectedSpace.paths_homotopic (lift γ) (lift δ)).map i).pathCast rfl rfl)

/-- In a union of two disjoint closed sets, a connected one is a component. -/
theorem connectedComponentIn_union_left (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B)
    (hc : IsPreconnected A) {x : M} (hx : x ∈ A) : connectedComponentIn (A ∪ B) x = A := by
  refine subset_antisymm (fun y hy => ?_) (hc.subset_connectedComponentIn hx subset_union_left)
  by_contra hyA
  obtain ⟨z, -, hzA, hzB⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn A B
    hA hB (connectedComponentIn_subset _ _) ⟨x, mem_connectedComponentIn (Or.inl hx), hx⟩
    ⟨y, hy, (connectedComponentIn_subset _ _ hy).resolve_left hyA⟩
  exact disjoint_left.1 hd hzA hzB

/-- Two disjoint closed pieces without boundary form a space without boundary. -/
theorem manifoldInterior_union {n : ℕ} (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B)
    (hA' : manifoldInterior n A = univ) (hB' : manifoldInterior n B = univ) :
    manifoldInterior n (A ∪ B : Set M) = univ := by
  have key : ∀ {C D : Set M}, IsClosed D → Disjoint C D → C ⊆ A ∪ B → A ∪ B ⊆ C ∪ D →
      manifoldInterior n C = univ → ∀ x : (A ∪ B : Set M), (x : M) ∈ C →
      x ∈ manifoldInterior n (A ∪ B : Set M) := by
    intro C D hD hCD hsub hcov hC x hx
    have hr : range (Set.inclusion hsub) = {y : (A ∪ B : Set M) | (y : M) ∉ D} := by
      rw [range_inclusion]
      ext y
      exact ⟨fun hy => disjoint_left.1 hCD hy, fun hy => (hcov y.2).resolve_right hy⟩
    have ho : IsOpenEmbedding (Set.inclusion hsub) :=
      ⟨IsEmbedding.inclusion hsub, hr ▸ (hD.preimage continuous_subtype_val).isOpen_compl⟩
    have : Nonempty C := ⟨⟨x, hx⟩⟩
    exact (OpenPartialHomeomorph.mem_manifoldInterior_iff
      (ho.toOpenPartialHomeomorph _) (x := ⟨x, hx⟩) (mem_univ _)).1 (hC ▸ mem_univ _)
  refine eq_univ_of_forall fun x => ?_
  rcases x.2 with hx | hx
  · exact key hB hd subset_union_left subset_rfl hA' x hx
  · exact key hA hd.symm subset_union_right (union_comm A B).subset hB' x hx

end Canon
