/-
Vertices of mapping spaces of simplicial sets.
-/
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Canon.Lemmas.SSet.HomSpaceNerve

/-!
# Vertices of mapping spaces of simplicial sets

The vertices of the mapping space `sHom K L` of simplicial sets are the maps `K ⟶ L`
(`SimplicialCategory.homEquiv'`). This file records how the maps between mapping spaces induced
by a map of simplicial sets act on these vertices, together with a few facts on vertices of
simplicial sets.

## Main results

* `CategoryTheory.eHomEquiv_comp_eHomWhiskerRight`, `CategoryTheory.eHomEquiv_comp_eHomWhiskerLeft`:
  in an enriched ordinary category, restriction and composition act on the points of the
  enriched hom as composition of morphisms does.
* `SSet.eHomWhiskerRight_app_homEquiv'`, `SSet.eHomWhiskerLeft_app_homEquiv'`: the same on the
  vertices of mapping spaces of simplicial sets.
* `SSet.unitHomEquiv_symm_comp`: the image of a vertex, as maps from the unit.
* `SSet.const_app_vertex`: a constant map sends every vertex to its value.
* `SSet.subsingleton_stdSimplex_zero`: `Δ[0]` has one simplex in each dimension.
* `SSet.stdSimplex.obj₀Equiv_app_le`: a map `Δ[1] ⟶ Δ[n]` is monotone on vertices.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial SimplicialCategory Opposite

namespace CategoryTheory

variable (V : Type*) [Category* V] [MonoidalCategory V] {C : Type*} [Category* C]
  [EnrichedOrdinaryCategory V C]

/-- Restricting the point `g` of an enriched hom along `f` gives the point `f ≫ g`. -/
theorem eHomEquiv_comp_eHomWhiskerRight {X X' Y : C} (f : X ⟶ X') (g : X' ⟶ Y) :
    eHomEquiv V g ≫ eHomWhiskerRight V f Y = eHomEquiv V (f ≫ g) := by
  rw [eHomEquiv_comp, eHomWhiskerRight, leftUnitor_inv_naturality_assoc, tensorHom_def']
  simp

/-- Composing the point `g` of an enriched hom with `f` gives the point `g ≫ f`. -/
theorem eHomEquiv_comp_eHomWhiskerLeft {X Y Y' : C} (g : X ⟶ Y) (f : Y ⟶ Y') :
    eHomEquiv V g ≫ eHomWhiskerLeft V X f = eHomEquiv V (g ≫ f) := by
  rw [eHomEquiv_comp, eHomWhiskerLeft, rightUnitor_inv_naturality_assoc, tensorHom_def]
  simp [unitors_inv_equal]

end CategoryTheory

namespace SSet

/-- Restriction along `f` sends the vertex `g` of the mapping space to the vertex `f ≫ g`. -/
theorem eHomWhiskerRight_app_homEquiv' {X X' Y : SSet.{u}} (f : X ⟶ X') (g : X' ⟶ Y) :
    (eHomWhiskerRight SSet f Y).app (op ⦋0⦌) (homEquiv' X' Y g) = homEquiv' X Y (f ≫ g) := by
  show ((eHomEquiv SSet g ≫ eHomWhiskerRight SSet f Y).app (op ⦋0⦌)) PUnit.unit = _
  rw [eHomEquiv_comp_eHomWhiskerRight]
  rfl

/-- Composition with `f` sends the vertex `g` of the mapping space to the vertex `g ≫ f`. -/
theorem eHomWhiskerLeft_app_homEquiv' {X Y Y' : SSet.{u}} (g : X ⟶ Y) (f : Y ⟶ Y') :
    (eHomWhiskerLeft SSet X f).app (op ⦋0⦌) (homEquiv' X Y g) = homEquiv' X Y' (g ≫ f) := by
  show ((eHomEquiv SSet g ≫ eHomWhiskerLeft SSet X f).app (op ⦋0⦌)) PUnit.unit = _
  rw [eHomEquiv_comp_eHomWhiskerLeft]
  rfl

/-- A vertex, seen as a map from the unit, composed with a map is the image of the vertex. -/
theorem unitHomEquiv_symm_comp {K L : SSet.{u}} (x : K _⦋0⦌) (f : K ⟶ L) :
    K.unitHomEquiv.symm x ≫ f = L.unitHomEquiv.symm (f.app (op ⦋0⦌) x) := by
  apply L.unitHomEquiv.injective
  rw [Equiv.apply_symm_apply]
  show f.app (op ⦋0⦌) (K.unitHomEquiv (K.unitHomEquiv.symm x)) = _
  rw [Equiv.apply_symm_apply]

/-- `Δ[0]` has exactly one simplex in each dimension. -/
theorem subsingleton_stdSimplex_zero (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((Δ[0] : SSet.{u}).obj n) := by
  obtain ⟨n⟩ := n
  exact ⟨fun a b => stdSimplex.objEquiv.injective (by ext; simp)⟩

/-- A map `Δ[1] ⟶ Δ[n]` is monotone on vertices: the image of the vertex `0` is at most the image
of the vertex `1`. -/
theorem stdSimplex.obj₀Equiv_app_le {n : ℕ} (g : (Δ[1] : SSet.{u}) ⟶ Δ[n]) :
    stdSimplex.obj₀Equiv (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ≤
      stdSimplex.obj₀Equiv (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
  have key : ∀ i : Fin 2,
      stdSimplex.obj₀Equiv (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) =
        (g.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) i := by
    intro i
    have h := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    have h' : g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
        (Δ[n] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op
          (g.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) := h
    rw [h']
    rfl
  rw [key 0, key 1]
  exact stdSimplex.monotone_apply _ (by decide)

end SSet
