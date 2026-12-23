/-
Surfaces each component of which has an outgoing open boundary.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.Decompose
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Theory

/-!
# Surfaces with outgoing open boundaries

Each component of a surface that is glued from surfaces with this property has an outgoing open
boundary.  So surfaces that are glued from discs with outgoing boundaries and have only one outgoing
boundary are connected.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.IsReached`: every component has an outgoing boundary.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.IsComposite.isReached`: gluing two surfaces.
* `StatementNotions.OpenModuli.SurfaceFamily.IsReached.connectedSpace`: one outgoing boundary.
-/

open ChainFactorization Set Function Topology

universe u

noncomputable section

namespace StatementNotions.OpenModuli.SurfaceFamily

variable {L : Type u} {α α' β β' γ : OpenClosedBoundary L} {m n : ℕ}

/-- Every component of the surfaces has an outgoing open boundary. -/
def IsReached (X : SurfaceFamily α β n) : Prop := ∀ x, ∃ k, .inr k ∈ X.endsAt x

/-- The open boundaries of a component do not depend on the point. -/
theorem endsAt_eq_of_mem {X : SurfaceFamily α β n} {x y : X.carrier}
    (h : y ∈ connectedComponent x) : X.endsAt y = X.endsAt x := by
  rw [endsAt, endsAt, connectedComponent_eq h]

theorem isReached_comap_iff (X : SurfaceFamily α β n) (θ : Fin (m + 1) → Fin (n + 1)) :
    (X.comap θ).IsReached ↔ X.IsReached :=
  forall_congr' fun x => by rw [endsAt_comap X θ x]

theorem IsSmoothIso.isReached {X Y : SurfaceFamily α β n}
    {φ : ExtendedSimplex n → X.carrier → Y.carrier} (h : IsSmoothIso X Y φ) (hY : Y.IsReached) :
    X.IsReached := fun x => by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  exact h.endsAt_apply b x ▸ hY (φ b x)

/-- Connected surfaces with outgoing boundaries. -/
theorem isReached_of_preconnectedSpace {X : SurfaceFamily α β n} [PreconnectedSpace X.carrier]
    (k : Fin β.numOpen) : X.IsReached := fun x => by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  refine ⟨k, (mem_endsAt_iff b (middlePoint 0)).2 ?_⟩
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  exact mem_univ _

theorem IsStrip.isReached {e : BoundaryIso α β} {X : SurfaceFamily α β n} (h : IsStrip e X) :
    X.IsReached := fun x => by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  obtain ⟨k, z, rfl⟩ := h.2 b x
  refine ⟨e.intervals k, (mem_endsAt_iff b z).2 ?_⟩
  exact (h.1 k b z).symm ▸ mem_connectedComponent

/-- Continuous maps that respect an outgoing collar respect the component it belongs to. -/
theorem inr_mem_endsAt_apply {X : SurfaceFamily α β n} {Z : SurfaceFamily α' β' n}
    {f : X.carrier → Z.carrier} (hf : Continuous f) {b : ExtendedSimplex n} {k : Fin β.numOpen}
    {k' : Fin β'.numOpen} {z : halfAnnulus} (h : Z.outgoing k' b z = f (X.outgoing k b z))
    {x : X.carrier} (hx : .inr k ∈ X.endsAt x) : .inr k' ∈ Z.endsAt (f x) :=
  (mem_endsAt_iff b z).2 ((congrArg (· ∈ connectedComponent (f x)) h).mpr
    (hf.image_connectedComponent_subset x ⟨_, (mem_endsAt_iff b z).1 hx, rfl⟩))

/-- **Gluing two surfaces.** -/
theorem IsComposite.isReached {X : SurfaceFamily α β n} {Y : SurfaceFamily β γ n}
    {Z : SurfaceFamily α γ n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier} (h : IsComposite X Y Z i j) (hX : X.IsReached)
    (hY : Y.IsReached) : Z.IsReached := by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  have hi := (h.left.isEmbeddingFamily.isOpenEmbedding b).continuous
  have hj := (h.right.isEmbeddingFamily.isOpenEmbedding b).continuous
  have key : ∀ y, ∃ k, .inr k ∈ Z.endsAt (j b y) := fun y =>
    (hY y).imp fun k => inr_mem_endsAt_apply hj (h.outgoing k b (middlePoint 0))
  intro z
  obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := h.mem_range b z
  · obtain ⟨k, hk⟩ := hX x
    have h1 : i b (X.outgoing k b (middlePoint 0)) ∈ connectedComponent (i b x) :=
      hi.image_connectedComponent_subset x ⟨_, (mem_endsAt_iff b (middlePoint 0)).1 hk, rfl⟩
    obtain ⟨k', hk'⟩ := key (Y.incoming k b (middlePoint 0))
    rw [← h.glue, endsAt_eq_of_mem h1] at hk'
    exact ⟨k', hk'⟩
  · exact key y

theorem IsUnion.isReached {X : SurfaceFamily α α' n} {Y : SurfaceFamily β β' n}
    {Z : SurfaceFamily (α.union β) (α'.union β') n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier} (h : IsUnion X Y Z i j) (hX : X.IsReached)
    (hY : Y.IsReached) : Z.IsReached := fun z => by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := h.mem_range b z
  · obtain ⟨k, hk⟩ := hX x
    exact ⟨_, inr_mem_endsAt_apply (h.left.isEmbeddingFamily.isOpenEmbedding b).continuous
      (h.outgoing_left k b (middlePoint 0)) hk⟩
  · obtain ⟨k, hk⟩ := hY y
    exact ⟨_, inr_mem_endsAt_apply (h.right.isEmbeddingFamily.isOpenEmbedding b).continuous
      (h.outgoing_right k b (middlePoint 0)) hk⟩

/-- **Surfaces with one outgoing boundary** are connected if each component has an outgoing
boundary. -/
theorem IsReached.connectedSpace {X : SurfaceFamily α β n} (h : X.IsReached)
    (hβ : β.numOpen = 1) : ConnectedSpace X.carrier := by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  let k : Fin β.numOpen := ⟨0, hβ.ge⟩
  let p := (X.collarStrip b (.inr k)).toFun (middlePoint 0)
  have h1 : ∀ x, p ∈ connectedComponent x := fun x => by
    obtain ⟨k', hk'⟩ := h x
    obtain rfl : k' = k := Fin.ext (by omega)
    exact (mem_endsAt_iff b (middlePoint 0)).1 hk'
  refine connectedSpace_iff_connectedComponent.2 ⟨p, eq_univ_of_forall fun x => ?_⟩
  rw [← connectedComponent_eq (h1 x)]
  exact mem_connectedComponent

end StatementNotions.OpenModuli.SurfaceFamily

end
