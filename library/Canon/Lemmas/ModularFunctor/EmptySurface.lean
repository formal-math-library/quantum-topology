/-
The empty extended surface, and the constant pre-modular functors.
-/
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Core
import Canon.Lemmas.ExtendedSurface.CrossingVanishing

/-!
# The empty extended surface and constant pre-modular functors

An extended surface with empty carrier exists, it has no boundary circles, and so it carries
exactly one labelling.  A finite-dimensional complex vector space `W` gives the constant
pre-modular functor, with the space `W` for every labelled extended surface and the identity
for every morphism.
-/

open ModularFunctor.LabelSet

namespace PreModularFunctor

/-- An extended surface with empty carrier has no boundary circles. -/
theorem isEmpty_boundaryIndex_of_isEmpty_carrier (Y : ExtendedSurface) [IsEmpty Y.carrier] :
    IsEmpty Y.boundaryIndex := by
  refine ⟨fun i => IsEmpty.false (Y.param i ⟨Finsupp.single 0 1, ?_⟩)⟩
  rw [Geometry.SimplicialComplex.mem_space_iff]
  refine ⟨{Finsupp.single 0 1}, ⟨{0}, ⟨Finset.singleton_nonempty 0, fun h => ?_⟩, ?_⟩,
    subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_singleton_self _))⟩
  · have h1 : (1 : Fin (2 + 1)) ∈ ({0} : Finset (Fin (2 + 1))) := h ▸ Finset.mem_univ 1
    exact absurd (Finset.mem_singleton.1 h1) (by decide)
  · simp

/-- The empty extended surface: an extended surface with empty carrier exists. -/
theorem exists_extendedSurface_isEmpty_carrier :
    ∃ Y : ExtendedSurface, IsEmpty Y.carrier ∧ IsEmpty Y.boundaryIndex := by
  have : IsEmpty ↥(⊥ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 0))).space :=
    ⟨fun x => by have := x.2; simp [Geometry.SimplicialComplex.space_bot] at this⟩
  let pl : PLManifold 2 Empty :=
    PLManifold.mk 0 ⊥ (by
      unfold Geometry.SimplicialComplex.IsCombinatorialManifoldWithBoundary
      refine ⟨by simp [Geometry.SimplicialComplex.faces_bot], fun v hv => ?_⟩
      exact absurd hv (by
        simp [Geometry.SimplicialComplex.mem_vertices, Geometry.SimplicialComplex.faces_bot]))
      Homeomorph.empty
  let o : pl.complex.Orientation 2 :=
    ⟨fun _ => 0, fun _ _ => rfl,
      fun f hf => by
        simp only [pl, Geometry.SimplicialComplex.IsOrderedFace,
          Geometry.SimplicialComplex.faces_bot] at hf
        exact ((Set.mem_empty_iff_false _).1 hf.2).elim,
      fun _ _ => by simp,
      fun _ _ _ _ _ _ _ => by simp⟩
  exact ⟨{ carrier := Empty
           pl := pl
           orientation := o
           boundaryIndex := Empty
           param := fun i => i.elim
           param_injective := fun i => i.elim
           param_isPLMap := fun i => i.elim
           param_disjoint := fun i => i.elim
           param_orientation := fun i => i.elim
           iUnion_range_param := by ext x; exact (x : Empty).elim
           form := 0
           form_isAlt := fun _ => by simp
           form_isPLIntersectionForm :=
             haveI : IsEmpty (PLIntersection.DualEdge pl) := ⟨fun f => by
               simpa [pl, Geometry.SimplicialComplex.faces_bot] using f.2.1⟩
             PLIntersection.isPLIntersectionForm_zero _ _
           lagrangian := ⊤
           maximal_isotropic := ⟨fun _ _ _ _ => by simp, fun _ _ _ => le_top⟩ },
    ⟨fun x => Empty.elim x⟩, ⟨fun i => Empty.elim i⟩⟩

/-- The empty labelled extended surface: for every label set, a labelled extended surface with
empty carrier exists. -/
theorem exists_labeledExtendedSurface_isEmpty_carrier (L : Type) [ModularFunctor.LabelSet L] :
    ∃ Y : LabeledExtendedSurface L,
      IsEmpty Y.toExtendedSurface.carrier ∧ IsEmpty Y.toExtendedSurface.boundaryIndex := by
  obtain ⟨Y, hY, hb⟩ := exists_extendedSurface_isEmpty_carrier
  exact ⟨⟨Y, fun i => (hb.false i).elim⟩, hY, hb⟩

/-- An extended surface with empty carrier has only one labelling. -/
theorem labeledExtendedSurface_eq_of_isEmpty_carrier {L : Type} [ModularFunctor.LabelSet L]
    (Y : ExtendedSurface) [IsEmpty Y.carrier] (l l' : Y.boundaryIndex → L) :
    (⟨Y, l⟩ : LabeledExtendedSurface L) = ⟨Y, l'⟩ := by
  have := isEmpty_boundaryIndex_of_isEmpty_carrier Y
  rw [Subsingleton.elim l l']

/-- The constant pre-modular functor with value a finite-dimensional complex vector space `W`:
every labelled extended surface gets the space `W`, and every morphism the identity. -/
def const (L : Type) [ModularFunctor.LabelSet L] [Finite L] (W : ModuleCat.{0} ℂ)
    [FiniteDimensional ℂ W] : PreModularFunctor L where
  space _ := W
  finiteDimensional _ := inferInstance
  map _ := LinearEquiv.refl ℂ W
  map_id _ _ := rfl
  map_comp _ _ _ _ := rfl

/-- The constant pre-modular functor has the same space for every surface. -/
theorem const_space (L : Type) [ModularFunctor.LabelSet L] [Finite L] (W : ModuleCat.{0} ℂ)
    [FiniteDimensional ℂ W] (Y : LabeledExtendedSurface L) : (const L W).space Y = W :=
  rfl

end PreModularFunctor
