import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.LevelGrading

/-!
# The levels of two classes of weights

Where the cohomology of an object lives in degrees of one parity so does that of each of its
members, and two classes of weights `i` and `j` come at all late levels from elements whose tensor
product is of weight `i + j` among those of two levels.

## Main results

* `LanglandsSatake.even_sub_of_part_ne_bot`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation

open scoped TensorProduct DirectSum

namespace SatakePackage.LanglandsSatake

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P : HopfAlgebra.BorelTorus k H X}
  (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

include hγ in
/-- **Parity passes to the members**: the degrees of the classes of a member are among those of
cohomology. -/
theorem even_sub_of_part_ne_bot (A : ρ.SatakeCategory P) {r : ℤ}
    (hr : ∀ e, (ρ.cohomologyGrading P γ).part A e ≠ ⊥ → Even (e - r)) {N : ℕ}
    (hN : StableSystem.start A.obj ≤ N) {e : ℤ}
    (he : (totalPointPushforwardGrading (ρ.latticeAmbient N k)).part
      (StableSystem.obj A.obj N) e ≠ ⊥) : Even (e - r) := by
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
  refine hr e fun h0 => hz0 ((bijective_cohomologyLevel P ρ γ hγ A hN).1 ?_)
  rw [map_zero, ← Submodule.mem_bot k, ← h0]
  exact cohomologyLevel_mem_cohomologyGrading ρ γ A hN e hz

end SatakePackage.LanglandsSatake

end
