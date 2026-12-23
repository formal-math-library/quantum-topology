import Canon.Lemmas.SSet.HomSpaceNerveCat

/-!
# Edges between two vertices with a contractible mapping space

If the map from the mapping space `Map(x, y)` of a simplicial set to `Δ⁰` is a trivial fibration,
any two edges from `x` to `y` are homotopic: an edge of `Map(x, y)` joining them is a square with
degenerate sides, cut by its diagonal into two triangles.  In the nerve of a category the two
edges are then equal; in a simplicial set over a nerve their images are equal.

## Main results

* `SSet.exists_compStruct_of_trivialFibrations_toUnit_homSpace`: the two triangles.
* `SSet.map_edge_eq_of_trivialFibrations_toUnit_homSpace`: a map to the nerve of a category sends
  the two edges to the same morphism.
-/

universe v u

namespace SSet

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
open Opposite

variable {X : SSet.{u}} {x y : X _⦋0⦌}

/-- If the map from `Map(x, y)` to `Δ⁰` is a trivial fibration, two edges `E₀`, `E₁` from `x` to
`y` are the sides of a square with degenerate edges at `x` and at `y`: its diagonal is a composite
of the degenerate edge at `x` with `E₁` and of `E₀` with the degenerate edge at `y`. -/
theorem exists_compStruct_of_trivialFibrations_toUnit_homSpace
    (h : trivialFibrations (toUnit (homSpace X x y))) (E₀ E₁ : Edge x y) :
    ∃ Dg : Edge x y, Nonempty (Edge.CompStruct (Edge.id x) E₁ Dg) ∧
      Nonempty (Edge.CompStruct E₀ (Edge.id y) Dg) := by
  have hv : ∀ E : Edge x y, ∃ k : (Δ[0] : SSet.{u}) ⟶ homSpace X x y,
      homSpaceCylinder k = fst _ _ ≫ yonedaEquiv.symm E.edge := fun E =>
    exists_homSpaceCylinder_eq _
      (by rw [lift_fst_assoc, const_comp]; exact congrArg const (Edge.yonedaEquiv_symm_app_zero _))
      (by rw [lift_fst_assoc, const_comp]; exact congrArg const (Edge.yonedaEquiv_symm_app_one _))
  obtain ⟨kf, hkf⟩ := hv E₀
  obtain ⟨kg, hkg⟩ := hv E₁
  obtain ⟨e⟩ := nonempty_edge_of_trivialFibrations_toUnit h (yonedaEquiv kf) (yonedaEquiv kg)
  have hd0 : const (stdSimplex.obj₀Equiv.symm 0) ≫ yonedaEquiv.symm e.edge = kf := by
    rw [const_comp]
    exact (congrArg const (Edge.yonedaEquiv_symm_app_zero e)).trans
      ((yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _))
  have hd1 : const (stdSimplex.obj₀Equiv.symm 1) ≫ yonedaEquiv.symm e.edge = kg := by
    rw [const_comp]
    exact (congrArg const (Edge.yonedaEquiv_symm_app_one e)).trans
      ((yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _))
  have hI : (stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{u}) _⦋1⦌) = yonedaEquiv (𝟙 _) :=
    stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
  have hE : ∀ E : Edge x y, (yonedaEquiv.symm E.edge).app _
      (stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{u}) _⦋1⦌) = E.edge := fun E => by
    rw [hI]; exact yonedaEquiv_symm_app_id _
  have h₀ := homSpaceCylinder_app_of_const_comp _ kf _ hd0 _ hkf (stdSimplex.objMk₁ 1)
  have h₁ := homSpaceCylinder_app_of_const_comp _ kg _ hd1 _ hkg (stdSimplex.objMk₁ 1)
  rw [hE] at h₀ h₁
  exact exists_compStruct_of_homSpace_edge (yonedaEquiv.symm e.edge) E₀ E₁
    (h₀.symm.trans (congrArg (fun t => (homSpaceCylinder (yonedaEquiv.symm e.edge)).app (op ⦋1⦌)
      (stdSimplex.objMk₁ 1, t)) (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)))
    (h₁.symm.trans (congrArg (fun t => (homSpaceCylinder (yonedaEquiv.symm e.edge)).app (op ⦋1⦌)
      (stdSimplex.objMk₁ 1, t)) (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)))

/-- If the map from `Map(x, y)` to `Δ⁰` is a trivial fibration, a map `F` from `X` to the nerve
of a category sends any two edges from `x` to `y` to the same morphism. -/
theorem map_edge_eq_of_trivialFibrations_toUnit_homSpace {D : Type u} [Category.{v} D]
    {X : SSet.{max u v}} {x y : X _⦋0⦌} (h : trivialFibrations (toUnit (homSpace X x y)))
    (F : X ⟶ nerve D) (E₀ E₁ : Edge x y) :
    nerve.homEquiv (E₀.map F) = nerve.homEquiv (E₁.map F) := by
  obtain ⟨Dg, ⟨cA⟩, ⟨cB⟩⟩ := exists_compStruct_of_trivialFibrations_toUnit_homSpace h E₀ E₁
  have hid : ∀ v : X _⦋0⦌, nerve.homEquiv ((Edge.id v).map F) = 𝟙 _ := fun v =>
    (congrArg nerve.homEquiv (Edge.map_id v F)).trans (nerve.homEquiv_id _)
  have eA := nerve.homEquiv_comp (cA.map F)
  have eB := nerve.homEquiv_comp (cB.map F)
  rw [hid] at eA eB
  exact ((Category.comp_id _).symm.trans eB).trans (eA.symm.trans (Category.id_comp _))

end SSet
