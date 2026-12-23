import Canon.Models.BoundaryOneDiscrete

universe u

open CategoryTheory Simplicial Opposite SSet

namespace BoundaryConnected

open BoundaryOneDiscrete

/-- The constant map from a simplicial set `Y` to the discrete simplicial set on `T`, at `t`.
See more: none; a support lemma, not in Lurie.
-/
def constDiscrete (Y : SSet.{u}) {T : Type u} (t : T) : Y ⟶ discreteSSet T where
  app _ := ↾fun _ ↦ t

/-- A map into a discrete simplicial set takes on a simplex the value of its first vertex.
See more: none; a support lemma, not in Lurie.
-/
theorem app_eq_app_vertex {X : SSet.{u}} {T : Type u} (φ : X ⟶ discreteSSet T)
    {m : SimplexCategoryᵒᵖ} (x : X.obj m) :
    φ.app m x = φ.app (op ⦋0⦌) (X.map (SimplexCategory.const ⦋0⦌ m.unop 0).op x) :=
  (app_map_discrete φ (SimplexCategory.const ⦋0⦌ m.unop 0).op x).symm

/-- The edge of `∂Δ[n + 2]` from the vertex `0` to the vertex `i`.
See more: none; a support lemma, not in Lurie.
-/
def boundaryEdge (n : ℕ) (i : Fin (n + 3)) : (∂Δ[n + 2] : SSet.{u}) _⦋1⦌ :=
  ⟨stdSimplex.edge (n + 2) 0 i (Fin.zero_le i), by rw [boundary_obj_eq_univ 1 (n + 2)]; trivial⟩

/-- A map from `∂Δ[n + 2]` into a discrete simplicial set takes the same value at the vertex `0`
and at any vertex `i`: the two ends of `boundaryEdge n i`.
See more: none; a support lemma, not in Lurie.
-/
theorem app_boundaryVertex_eq {n : ℕ} {T : Type u} (φ : (∂Δ[n + 2] : SSet.{u}) ⟶ discreteSSet T)
    (i : Fin (n + 3)) :
    φ.app _ (boundaryVertex (n + 1) i) = φ.app _ (boundaryVertex (n + 1) 0) := by
  have h0 : (∂Δ[n + 2] : SSet.{u}).map (SimplexCategory.δ 1).op (boundaryEdge n i) =
      boundaryVertex (n + 1) 0 :=
    Subtype.ext (stdSimplex.obj₀Equiv.injective rfl)
  have h1 : (∂Δ[n + 2] : SSet.{u}).map (SimplexCategory.δ 0).op (boundaryEdge n i) =
      boundaryVertex (n + 1) i :=
    Subtype.ext (stdSimplex.obj₀Equiv.injective rfl)
  rw [← h0, ← h1, app_map_discrete, app_map_discrete]

/-- Every map from `∂Δ[n + 2]` into a discrete simplicial set is constant.
See more: none; a support lemma, not in Lurie.
-/
theorem eq_constDiscrete {n : ℕ} {T : Type u} (φ : (∂Δ[n + 2] : SSet.{u}) ⟶ discreteSSet T) :
    φ = constDiscrete _ (φ.app _ (boundaryVertex (n + 1) 0)) := by
  ext m x
  change φ.app m x = φ.app _ (boundaryVertex (n + 1) 0)
  rw [app_eq_app_vertex φ x]
  have hv : (∂Δ[n + 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ m.unop 0).op x =
      boundaryVertex (n + 1) (stdSimplex.obj₀Equiv
        ((∂Δ[n + 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ m.unop 0).op x).1) :=
    Subtype.ext (stdSimplex.obj₀Equiv.symm_apply_apply _).symm
  rw [hv, app_boundaryVertex_eq]

/-- No simplicial set `Y` receives weak equivalences both from `∂Δ[1]` and from `∂Δ[n + 2]`:
maps `Y ⟶ {0, 1}` separate the two components seen by `∂Δ[1]`, and are constant once restricted
along a weak equivalence from the connected `∂Δ[n + 2]`.
See more: none; a support lemma, not in Lurie.
-/
theorem not_isWeakEquivalence_boundaryOne_boundary {n : ℕ} {Y : SSet.{u}}
    (f : (∂Δ[1] : SSet.{u}) ⟶ Y) (hf : IsWeakEquivalence f)
    (g : (∂Δ[n + 2] : SSet.{u}) ⟶ Y) (hg : IsWeakEquivalence g) : False := by
  have := kanComplex_discrete (ULift.{u} (Fin 2))
  obtain ⟨h, hh⟩ := (hf _).1 boundaryOneSplit
  have e₁ : f ≫ h = boundaryOneSplit := eq_of_eqvGen_discrete hh
  obtain ⟨t, ht⟩ : ∃ t, (g ≫ h).app _ (boundaryVertex (n + 1) 0) = t := ⟨_, rfl⟩
  have e₂ : g ≫ h = g ≫ constDiscrete Y t := by
    rw [← ht]
    ext m x
    exact congrArg (fun φ ↦ φ.app m x) (eq_constDiscrete (g ≫ h))
  have e₃ : h = constDiscrete Y t :=
    eq_of_eqvGen_discrete ((hg _).2 h (constDiscrete Y t) (by rw [e₂]; exact .refl _))
  have key : ∀ i : Fin 2, (boundaryOneSplit.{u}.app _ (boundaryVertex 0 i)).down = i :=
    fun i ↦ rfl
  have hv : boundaryOneSplit.{u}.app _ (boundaryVertex 0 0) =
      boundaryOneSplit.{u}.app _ (boundaryVertex 0 1) := by
    rw [← e₁, e₃]
    rfl
  have := (key 0).symm.trans ((congrArg ULift.down hv).trans (key 1))
  exact absurd this (by decide)

end BoundaryConnected
