/-
Families of surfaces without closed boundaries.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Pullback
import Canon.StatementNotions.OpenModuli.OpenClosedFamily

/-!
# Families of surfaces without closed boundaries

A family of surfaces whose boundary types have no closed boundaries has collars at its open
boundaries only.

## Main definitions

* `StatementNotions.OpenModuli.OpenClosedFamily.comap`: pullback along maps of vertices.
* `StatementNotions.OpenModuli.OpenClosedFamily.toOpen`,
  `StatementNotions.OpenModuli.SurfaceFamily.toOpenClosed`: the two descriptions of families without
  closed boundaries.
-/

open ChainFactorization Set Filter Topology Function Manifold
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

namespace OpenClosedFamily

section Comap

variable {L : Type u} {α β : OpenClosedBoundary L} {m n : ℕ}

/-- The family pulled back along a map of extended simplices. -/
def comap (θ : Fin (m + 1) → Fin (n + 1)) (X : OpenClosedFamily α β n) :
    OpenClosedFamily α β m where
  carrier := X.carrier
  J b := X.J (ExtendedSimplex.map θ b)
  isComplexFamily := X.isComplexFamily.comap θ
  incoming i b := X.incoming i (ExtendedSimplex.map θ b)
  isCollar_incoming i := ⟨(X.isCollar_incoming i).1.comap θ, fun _ => (X.isCollar_incoming i).2.1 _,
    fun _ _ => (X.isCollar_incoming i).2.2 _ _⟩
  tendsto_incoming i _ := X.tendsto_incoming i _
  incoming_ne i i' h _ := X.incoming_ne i i' h _
  outgoing j b := X.outgoing j (ExtendedSimplex.map θ b)
  isCollar_outgoing j := ⟨(X.isCollar_outgoing j).1.comap θ, fun _ => (X.isCollar_outgoing j).2.1 _,
    fun _ _ => (X.isCollar_outgoing j).2.2 _ _⟩
  tendsto_outgoing j _ := X.tendsto_outgoing j _
  outgoing_ne j j' h _ := X.outgoing_ne j j' h _
  radius_le_radius i j _ := X.radius_le_radius i j _
  isCompact_core _ := X.isCompact_core _
  nonempty_boundary _ := X.nonempty_boundary _
  label := X.label
  isLocallyConstant_label := X.isLocallyConstant_label
  label_incoming i _ := X.label_incoming i _
  label_outgoing j _ := X.label_outgoing j _

theorem comap_id (X : OpenClosedFamily α β n) : X.comap id = X := by
  simp only [comap, simplexMap_id]

theorem comap_comp {l : ℕ} (η : Fin (m + 1) → Fin (n + 1)) (θ : Fin (l + 1) → Fin (m + 1))
    (X : OpenClosedFamily α β n) : X.comap (η ∘ θ) = (X.comap η).comap θ := by
  simp only [comap, simplexMap_comp]

end Comap

variable {L : Type u} {α α' β β' γ : OpenBoundary L} {m n : ℕ}

theorem isEmpty_closed (α : OpenBoundary L) : IsEmpty (Fin α.1.numClosed) := by
  rw [α.2]
  infer_instance

/-- The boundaries without closed ones. -/
theorem iUnion_boundaries {X : Type*} (α : OpenBoundary L)
    (s : Fin α.1.numClosed ⊕ Fin α.1.numOpen → Set X) : ⋃ i, s i = ⋃ i, s (.inr i) := by
  have := isEmpty_closed α
  rw [iUnion_sum, iUnion_of_empty, empty_union]

theorem exists_boundary (α : OpenBoundary L) {p : Fin α.1.numClosed ⊕ Fin α.1.numOpen → Prop} :
    (∃ i, p i) ↔ ∃ i, p (.inr i) := by
  have := isEmpty_closed α
  exact ⟨fun ⟨i, h⟩ => i.rec (fun i => isEmptyElim i) (fun i h => ⟨i, h⟩) h, fun ⟨i, h⟩ => ⟨_, h⟩⟩

theorem forall_boundary (α : OpenBoundary L) {p : Fin α.1.numClosed ⊕ Fin α.1.numOpen → Prop} :
    (∀ i, p i) ↔ ∀ i, p (.inr i) := by
  have := isEmpty_closed α
  exact ⟨fun h i => h _, fun h => Sum.rec (fun i => isEmptyElim i) h⟩

/-- A family without closed boundaries, with its collars at open boundaries. -/
abbrev toOpen (X : OpenClosedFamily α.1 β.1 n) : SurfaceFamily α.1 β.1 n where
  numClosed_in := α.2
  numClosed_out := β.2
  carrier := X.carrier
  J := X.J
  isComplexFamily := X.isComplexFamily
  incoming i := X.incoming (.inr i)
  isCollar_incoming i := X.isCollar_incoming (.inr i)
  tendsto_incoming i := X.tendsto_incoming (.inr i)
  incoming_ne i i' h := X.incoming_ne _ _ (Sum.inr_injective.ne h)
  outgoing j := X.outgoing (.inr j)
  isCollar_outgoing j := X.isCollar_outgoing (.inr j)
  tendsto_outgoing j := X.tendsto_outgoing (.inr j)
  outgoing_ne j j' h := X.outgoing_ne _ _ (Sum.inr_injective.ne h)
  radius_le_radius i j := X.radius_le_radius (.inr i) (.inr j)
  isCompact_core b := by
    have h := X.isCompact_core b
    rw [iUnion_boundaries α, iUnion_boundaries β] at h
    exact h
  nonempty_freeBoundary x :=
    (X.nonempty_boundary ((ExtendedSimplex.chart n).symm 0) x).resolve_right fun ⟨i, _⟩ =>
      (isEmpty_closed α).elim i
  label := X.label
  isLocallyConstant_label := X.isLocallyConstant_label
  label_incoming := X.label_incoming
  label_outgoing := X.label_outgoing

variable {X : OpenClosedFamily α.1 β.1 n}

theorem isIso_toOpen_iff {Y : OpenClosedFamily α.1 β.1 n}
    {φ : ExtendedSimplex n → X.carrier → Y.carrier} :
    SurfaceFamily.IsIso X.toOpen Y.toOpen φ ↔ IsIso X Y φ :=
  ⟨fun h => ⟨h.1, h.2, h.3, (forall_boundary α).2 h.4, (forall_boundary β).2 h.5⟩,
    fun h => ⟨h.1, h.2, h.3, fun i => h.4 (.inr i), fun j => h.5 (.inr j)⟩⟩

theorem isComposite_toOpen_iff {Y : OpenClosedFamily β.1 γ.1 n} {Z : OpenClosedFamily α.1 γ.1 n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier} :
    SurfaceFamily.IsComposite X.toOpen Y.toOpen Z.toOpen i j ↔ IsComposite X Y Z i j :=
  have h0 (b x y) : (∃ k z, X.outgoing k b z = x ∧ Y.incoming k b z = y) ↔
      ∃ k z, X.outgoing (.inr k) b z = x ∧ Y.incoming (.inr k) b z = y := exists_boundary β
  ⟨fun h => ⟨h.1, h.2, h.3, fun b x y => (h.4 b x y).trans (h0 b x y).symm,
      (forall_boundary α).2 h.5, (forall_boundary γ).2 h.6⟩,
    fun h => ⟨h.1, h.2, h.3, fun b x y => (h.4 b x y).trans (h0 b x y), fun k => h.5 (.inr k),
      fun k => h.6 (.inr k)⟩⟩

theorem isUnion_toOpen_iff {X : OpenClosedFamily α.1 α'.1 n} {Y : OpenClosedFamily β.1 β'.1 n}
    {Z : OpenClosedFamily (α.union β).1 (α'.union β').1 n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier} :
    SurfaceFamily.IsUnion X.toOpen Y.toOpen Z.toOpen i j ↔ IsUnion X Y Z i j := by
  refine ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4,
      (forall_boundary α).2 fun k b z w e => ?_, (forall_boundary β).2 fun k b z w e => ?_,
      (forall_boundary α').2 fun k b z w e => ?_, (forall_boundary β').2 fun k b z w e => ?_⟩,
    fun h => ⟨h.1, h.2, h.3, h.4, fun b z => funext fun k => ?_, fun b z => funext fun k => ?_⟩⟩
  · obtain rfl : w = z := Subtype.ext e
    exact (congrFun (h5 b w) (Fin.castAdd _ k)).trans (Fin.append_left _ _ k)
  · obtain rfl : w = z := Subtype.ext e
    exact (congrFun (h5 b w) (Fin.natAdd _ k)).trans (Fin.append_right _ _ k)
  · obtain rfl : w = z := Subtype.ext e
    exact (congrFun (h6 b w) (Fin.castAdd _ k)).trans (Fin.append_left _ _ k)
  · obtain rfl : w = z := Subtype.ext e
    exact (congrFun (h6 b w) (Fin.natAdd _ k)).trans (Fin.append_right _ _ k)
  · induction k using Fin.addCases with
    | left k =>
      refine (h.incoming_left (.inr k) b z z rfl).trans (Eq.symm ?_)
      exact Fin.append_left _ _ k
    | right k =>
      refine (h.incoming_right (.inr k) b z z rfl).trans (Eq.symm ?_)
      exact Fin.append_right _ _ k
  · induction k using Fin.addCases with
    | left k =>
      refine (h.outgoing_left (.inr k) b z z rfl).trans (Eq.symm ?_)
      exact Fin.append_left _ _ k
    | right k =>
      refine (h.outgoing_right (.inr k) b z z rfl).trans (Eq.symm ?_)
      exact Fin.append_right _ _ k

theorem isStrip_toOpen_iff {e : BoundaryIso α.1 β.1} :
    SurfaceFamily.IsStrip e X.toOpen ↔ IsStrip e X := Iff.rfl

end OpenClosedFamily

/-- A family of surfaces with open boundaries is one with open and closed boundaries. -/
def SurfaceFamily.toOpenClosed {L : Type u} {α β : OpenBoundary L} {n : ℕ}
    (X : SurfaceFamily α.1 β.1 n) : OpenClosedFamily α.1 β.1 n where
  carrier := X.carrier
  J := X.J
  isComplexFamily := X.isComplexFamily
  incoming
    | .inl i => ((OpenClosedFamily.isEmpty_closed α).false i).elim
    | .inr i => X.incoming i
  isCollar_incoming := (OpenClosedFamily.forall_boundary α).2 X.isCollar_incoming
  tendsto_incoming := (OpenClosedFamily.forall_boundary α).2 X.tendsto_incoming
  incoming_ne := (OpenClosedFamily.forall_boundary α).2 fun i =>
    (OpenClosedFamily.forall_boundary α).2 fun i' h => X.incoming_ne i i' fun e => h (e ▸ rfl)
  outgoing
    | .inl j => ((OpenClosedFamily.isEmpty_closed β).false j).elim
    | .inr j => X.outgoing j
  isCollar_outgoing := (OpenClosedFamily.forall_boundary β).2 X.isCollar_outgoing
  tendsto_outgoing := (OpenClosedFamily.forall_boundary β).2 X.tendsto_outgoing
  outgoing_ne := (OpenClosedFamily.forall_boundary β).2 fun j =>
    (OpenClosedFamily.forall_boundary β).2 fun j' h => X.outgoing_ne j j' fun e => h (e ▸ rfl)
  radius_le_radius := (OpenClosedFamily.forall_boundary α).2 fun i =>
    (OpenClosedFamily.forall_boundary β).2 fun j => X.radius_le_radius i j
  isCompact_core b := by
    rw [OpenClosedFamily.iUnion_boundaries α, OpenClosedFamily.iUnion_boundaries β]
    exact X.isCompact_core b
  nonempty_boundary _ x := .inl (X.nonempty_freeBoundary x)
  label := X.label
  isLocallyConstant_label := X.isLocallyConstant_label
  label_incoming := X.label_incoming
  label_outgoing := X.label_outgoing

end StatementNotions.OpenModuli

end
