import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.CubeSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.MappingSimplexMap

/-!
# Families of subcomplexes in cube spaces

A monotone family of Kan subcomplexes of a Kan complex whose mapping simplex models it gives one
of its cube space: the maps of chains with values in the members.

## Main results

* `Canon.coherentNerve.isWeakEquivalence_snd_cubePart`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.coherentNerve

variable {M : SSet.{u}}

/-- The maps of chains with values in a subcomplex. -/
def cubePart (A : M.Subcomplex) : (cubeSpace M).Subcomplex where
  obj _n := {(φ : cube.obj _n.unop ⟶ M) | ∀ l T, φ.app l T ∈ A.obj l}
  map _ _ hφ l _ := hφ l _

/-- The maps of chains with values in a subcomplex form its cube space. -/
def cubePartIso (A : M.Subcomplex) :
    cubeSpace (A : SSet.{u}) ≅ (cubePart A : SSet.{u}) where
  hom :=
    { app := fun n ↦ ↾fun (φ : cube.obj n.unop ⟶ (A : SSet.{u})) ↦
        ⟨φ ≫ A.ι, fun l T ↦ (φ.app l T).2⟩
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun n ↦ ↾fun φ ↦ SSet.Subcomplex.lift (show cube.obj n.unop ⟶ M from φ.1) (by
        rintro l - ⟨T, rfl⟩
        exact φ.2 l T)
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- A monotone family of Kan subcomplexes whose mapping simplex models the Kan complex gives one of
the cube space. -/
theorem isWeakEquivalence_snd_cubePart [SSet.KanComplex M] {T : SSet.{u}}
    (P : T _⦋0⦌ → M.Subcomplex) (hP : ∀ e : T _⦋1⦌, P (T.δ 1 e) ≤ P (T.δ 0 e))
    (hK : ∀ t, SSet.KanComplex (P t : SSet.{u}))
    (h : IsWeakEquivalence ((SSet.mappingSimplex P).ι ≫ snd T M)) :
    IsWeakEquivalence
      ((SSet.mappingSimplex fun t ↦ cubePart (P t)).ι ≫ snd T (cubeSpace M)) := by
  let Q := fun t ↦ cubePart (P t)
  have hle : ∀ t, P t ≤ (Q t).preimage (cubeUnit M) := fun t n x hx l T ↦ by
    change (SSet.yonedaEquiv.symm x).app l ((lastVertex.app n.unop).app l T) ∈ (P t).obj l
    exact (P t).map (SSet.stdSimplex.objEquiv.{u} ((lastVertex.app n.unop).app l T)).op hx
  have hmap : IsWeakEquivalence (SSet.mappingSimplex.map hle) := by
    refine SSet.mappingSimplex.isWeakEquivalence_map hle hP
      (fun e _ φ hφ l T ↦ hP e l (hφ l T)) fun t ↦ ?_
    have := hK t
    have : IsIso (cubePartIso (P t)).hom := (cubePartIso (P t)).isIso_hom
    have e : SSet.mappingSimplex.fibreMap hle t =
        cubeUnit (P t : SSet.{u}) ≫ (cubePartIso (P t)).hom := rfl
    rw [e]
    exact isWeakEquivalence_cubeUnit.comp (.of_isIso _)
  refine hmap.comp_iff_right.1 ?_
  have w : ((SSet.mappingSimplex P).ι ≫ snd T M) ≫ cubeUnit M =
      SSet.mappingSimplex.map hle ≫ (SSet.mappingSimplex Q).ι ≫ snd T (cubeSpace M) := rfl
  rw [← w]
  exact h.comp isWeakEquivalence_cubeUnit

end Canon.coherentNerve
