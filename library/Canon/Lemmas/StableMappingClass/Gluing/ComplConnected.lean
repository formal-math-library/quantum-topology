/-
The complement of an embedded surface with one boundary circle is connected.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.StableMappingClass.Gluing.Bicollar

/-!
# The complement of an embedded surface with one boundary circle

Let `e : S → X` be an orientation-preserving closed embedding of a compact surface with one
boundary circle off the boundary of a connected surface.  Each component of the complement of the
image reaches the outer half of the bicollar, so the complement is connected; hence any of its
points is moved to any other by a diffeomorphism which fixes the image.

## Main results

* `StableMappingClass.isConnected_compl_range`: the complement is connected.
* `StableMappingClass.exists_diffeomorph_apply_eq_fixing_range`: moving a point off the image.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

variable {S : Type*} [TopologicalSpace S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H'}
  {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace H' X]
  [IsManifold I' ∞ X] {o' : Manifold.Orientation I' X} {e : S → X}

/-- **The complement of a surface with one boundary circle in a connected surface is
connected.** -/
theorem isConnected_compl_range [LocallyConnectedSpace H'] [ConnectedSpace X] [Nonempty S] (hcl : IsClosedEmbedding e)
    (hes : ContMDiff (𝓡∂ 2) I' ∞ e) (heo : o.Preserves o' e)
    (hd : Disjoint (range e) (I'.boundary X)) (c : C(Circle, S)) (hci : Injective c)
    (hc : range c = (𝓡∂ 2).boundary S) : IsConnected (range e)ᶜ := by
  have : LocallyConnectedSpace X :=
    ChartedSpace.locallyConnectedSpace H' X
  obtain ⟨U, φ, hU, hsub, hlo, hhi, hmid⟩ := exists_bicollar_range hcl hes heo hd c hci hc
  have hK := range_inter_closure_compl hcl hes heo hd
  let F : Circle × ℝ → X := fun p => (φ.symm p : X)
  set P : Set X := F '' (univ ×ˢ Ioi 0) with hP
  have hPc : IsConnected P :=
    ((isConnected_univ (α := Circle)).prod isConnected_Ioi).image F
      (continuous_subtype_val.comp φ.symm.continuous).continuousOn
  have hPsub : P ⊆ (range e)ᶜ := by
    rintro _ ⟨p, hp, rfl⟩ hr
    have h := (hlo _).1 hr
    rw [φ.apply_symm_apply] at h
    exact h.not_gt hp.2
  refine ⟨hPc.nonempty.mono hPsub, ?_⟩
  obtain ⟨q, hq⟩ := hPc.nonempty
  refine isPreconnected_of_forall q fun x hx => ?_
  set C := connectedComponentIn (range e)ᶜ x with hC
  have hCo : IsOpen C := hcl.isClosed_range.isOpen_compl.connectedComponentIn
  -- the closure of the component reaches the image of the circle
  obtain ⟨y, hyC, hyA⟩ : ∃ y ∈ closure C, y ∈ range e := by
    by_contra hne
    push Not at hne
    have hCc : IsClosed C := closure_subset_iff_isClosed.1 fun y hy =>
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hx)) (fun z hz => hne z hz)) hy
    have hne' : C.Nonempty := ⟨x, mem_connectedComponentIn hx⟩
    rcases isClopen_iff.1 ⟨hCc, hCo⟩ with h | h
    · exact hne'.ne_empty h
    · obtain ⟨s⟩ : Nonempty S := inferInstance
      exact hne (e s) (subset_closure (h.symm ▸ mem_univ _)) (mem_range_self s)
  have hyU : y ∈ U :=
    hsub ⟨hyA, closure_mono (connectedComponentIn_subset _ _) hyC⟩
  obtain ⟨w, hwU, hwC⟩ := mem_closure_iff.1 hyC U hU hyU
  have hwP : w ∈ P := by
    refine ⟨φ ⟨w, hwU⟩, ⟨mem_univ _, mem_Ioi.2 (lt_of_not_ge fun h => ?_)⟩, ?_⟩
    · exact connectedComponentIn_subset _ _ hwC ((hlo ⟨w, hwU⟩).2 h)
    · simp [F]
  exact ⟨C ∪ P, union_subset (connectedComponentIn_subset _ _) hPsub,
    Or.inr hq, Or.inl (mem_connectedComponentIn hx),
    isPreconnected_connectedComponentIn.union w hwC hwP hPc.isPreconnected⟩

/-- **Moving a point in the complement**: two points off the image are related by an
orientation-preserving diffeomorphism, smoothly isotopic to the identity, which fixes the image
pointwise. -/
theorem exists_diffeomorph_apply_eq_fixing_range [LocallyConnectedSpace H'] [ConnectedSpace X] [BoundarylessManifold I' X]
    [Nonempty S] (hcl : IsClosedEmbedding e) (hes : ContMDiff (𝓡∂ 2) I' ∞ e)
    (heo : o.Preserves o' e) (c : C(Circle, S)) (hci : Injective c)
    (hc : range c = (𝓡∂ 2).boundary S) {x y : X} (hx : x ∉ range e) (hy : y ∉ range e) :
    ∃ φ : X ≃ₘ⟮I', I'⟯ X, φ x = y ∧ (∀ p, φ (e p) = e p) ∧ o'.Preserves o' φ := by
  have hd : Disjoint (range e) (I'.boundary X) := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty (I := I')]
    exact disjoint_empty _
  obtain ⟨φ, hφ, hfix, hor, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    hcl.isClosed_range.isOpen_compl (isConnected_compl_range hcl hes heo hd c hci hc).isPreconnected
    (fun _ _ => BoundarylessManifold.isInteriorPoint (I := I')) hx hy
  exact ⟨φ, hφ, fun p => hfix _ fun h => h (mem_range_self p), hor o'⟩

end StableMappingClass
