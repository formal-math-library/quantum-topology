import Canon.AlgebraicTopology.Spectrum.Symmetric.SuspensionSpectrum

/-! # The smash cubes of the simplicial 0-sphere

The 0-sphere is the constant simplicial set on two points, based at `false`. Its smash cubes
`S⁰ ∧ Sⁿ` are simplicial spheres: level 0 has two vertices, level 1 has one vertex, and appending
a circle coordinate sends the cylinder over the point `true` to a 1-simplex of `S⁰ ∧ S¹` that is
not the basepoint. -/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial TypeCat Opposite

namespace SSet

/-- The simplicial 0-sphere: the constant simplicial set on the two points `false` and `true`. -/
abbrev twoPoints : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)

/-- The basepoint `false` of the 0-sphere. -/
def twoPointsBase : 𝟙_ SSet.{u} ⟶ twoPoints.{u} where
  app _ := ↾fun _ => ⟨false⟩

/-- The point `true` of `S⁰ ∧ S⁰`, in every degree. -/
def twoPointsOther : 𝟙_ SSet.{u} ⟶ smashCube twoPoints.{u} twoPointsBase 0 where
  app _ := ↾fun _ => Quotient.mk _ (⟨true⟩, Fin.elim0)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => by
    change Quotient.mk _ (_, _) = Quotient.mk _ (_, _)
    exact congrArg (Quotient.mk _) (Prod.ext rfl (funext fun i => Fin.elim0 i))

/-- Appending the circle coordinate `id` to the point `true` of `S⁰ ∧ S⁰` gives a 1-simplex of
`S⁰ ∧ S¹` that is not the basepoint. -/
theorem smashCubeSnoc_twoPoints_ne :
    (smashCubeSnoc twoPoints.{u} twoPointsBase 0).app (op ⦋1⦌)
        (Quotient.mk _ ((⟨true⟩ : ULift.{u} Bool), Fin.elim0),
          stdSimplex.objMk (m := op ⦋1⦌) .id) ≠
      (smashCubeBase twoPoints.{u} twoPointsBase 1).app (op ⦋1⦌) PUnit.unit := fun e => by
  rcases Quotient.exact e with h1 | ⟨h1, -⟩
  · exact absurd (congrArg (fun p => p.1.down) h1) (by decide)
  · rcases h1 with h1 | ⟨i, hi⟩
    · exact absurd (congrArg ULift.down h1) (by decide)
    · refine stdSimplex.notMem_boundary.{u} 1 ?_
      have : Fin.snoc (α := fun _ => (Δ[1] : SSet.{u}).obj (op ⦋1⦌)) Fin.elim0
          (stdSimplex.objMk (m := op ⦋1⦌) .id) i = stdSimplex.objMk (m := op ⦋1⦌) .id := by
        fin_cases i
        rfl
      rw [← this]
      exact hi

/-- `S⁰ ∧ S⁰` has exactly two vertices. -/
theorem smashCube_twoPoints_zero_vertices :
    ∃ x y : (smashCube twoPoints.{u} twoPointsBase 0) _⦋0⦌, x ≠ y ∧ ∀ z, z = x ∨ z = y := by
  refine ⟨Quotient.mk _ (⟨false⟩, Fin.elim0), Quotient.mk _ (⟨true⟩, Fin.elim0), fun h => ?_,
    fun z => ?_⟩
  · rcases Quotient.exact h with h1 | ⟨-, h1 | ⟨i, -⟩⟩
    · exact absurd (congrArg (fun p => p.1.down) h1) (by decide)
    · exact absurd (congrArg ULift.down h1) (by decide)
    · exact i.elim0
  · induction z using Quotient.ind with | _ p => ?_
    obtain ⟨⟨b⟩, v⟩ := p
    have hv : v = Fin.elim0 := funext fun i => i.elim0
    subst hv
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- `S⁰ ∧ S¹` has one vertex: both ends of `Δ[1]` are collapsed to the basepoint. -/
theorem smashCube_twoPoints_one_vertices
    (x y : (smashCube twoPoints.{u} twoPointsBase 1) _⦋0⦌) : x = y := by
  induction x using Quotient.ind with | _ p => ?_
  induction y using Quotient.ind with | _ q => ?_
  have hb : ∀ r : (twoPoints.{u}).obj (op ⦋0⦌) × (Fin 1 → (Δ[1] : SSet.{u}).obj (op ⦋0⦌)),
      r ∈ smashCubeBad twoPoints.{u} twoPointsBase 1 (op ⦋0⦌) := fun r =>
    Or.inr ⟨0, by rw [boundary_obj_eq_univ 0 1]; trivial⟩
  exact Quotient.sound (Or.inr ⟨hb p, hb q⟩)

end SSet
