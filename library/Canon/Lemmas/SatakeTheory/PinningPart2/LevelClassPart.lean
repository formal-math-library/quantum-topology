import Canon.Lemmas.LanglandsSatake.Fibre.LevelGrading
import Canon.Lemmas.LanglandsSatake.Fibre.TransportDegrees
import Canon.Lemmas.SatakeTheory.ClosedCohomology.PairedGrassmannian

/-!
# The classes of one degree come from a level

For fundamental classes the transition maps between the levels are bijective and preserve degrees,
so the classes of a level in degree `e` map bijectively onto the part of degree `e` of the
cohomology of an object of the Satake category.

## Main results

* `SatakeTheory.levelClass_eq_comp`, `SatakeTheory.injective_levelClass`
* `SatakeTheory.range_levelClass`: the classes of a level in degree `e` fill the part of degree `e`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.StableSystemCat AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsSatake
open scoped DirectSum

namespace SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H X}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}

set_option maxHeartbeats 1000000 in
-- the two types of germs are compared by unfolding
/-- The classes of a level in one degree are classes of that level. -/
theorem levelClass_eq_comp (A : ρ.SatakeCategory P) {n : ℕ}
    (hn : StableSystem.start ((ρ.IsSatakeSystem P).ι.obj A) ≤ n) (e : ℤ) :
    levelClass ρ γ P A hn e = (cohomologyLevel γ A hn).comp (DirectSum.lof k ℤ (fun e =>
      ((pointPushforward (ρ.latticeAmbient n k) e).obj
        (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n) : Type u)) e) :=
  rfl

variable (hγ : ∀ n, IsFundamentalClass (γ n))

include hγ in
/-- Classes of a level in one degree are determined by their classes in cohomology. -/
theorem injective_levelClass (A : ρ.SatakeCategory P) {n : ℕ}
    (hn : StableSystem.start ((ρ.IsSatakeSystem P).ι.obj A) ≤ n) (e : ℤ) :
    Function.Injective (levelClass ρ γ P A hn e) := by
  rw [levelClass_eq_comp]
  exact fun _ _ h => DirectSum.of_injective e ((bijective_cohomologyLevel P ρ γ hγ A hn).1 h)

set_option maxHeartbeats 1000000 in
-- the two types of germs are compared by unfolding
include hγ in
/-- **The part of degree `e` of cohomology is the classes of degree `e` of any level.** -/
theorem range_levelClass (A : ρ.SatakeCategory P) {n : ℕ}
    (hn : StableSystem.start ((ρ.IsSatakeSystem P).ι.obj A) ≤ n) (e : ℤ) :
    LinearMap.range (levelClass ρ γ P A hn e) = (ρ.cohomologyGrading P γ).part A e := by
  rw [levelClass_eq_comp]
  refine le_antisymm ?_ fun z hz => ?_
  · rintro _ ⟨h, rfl⟩
    exact cohomologyLevel_mem_cohomologyGrading ρ γ A hn e ⟨h, rfl⟩
  · obtain ⟨w, rfl⟩ := (bijective_cohomologyLevel P ρ γ hγ A hn).2 z
    obtain ⟨h, rfl⟩ := mem_part_of_map_mem (j := cohomologyLevel γ A hn)
      (bijective_cohomologyLevel P ρ γ hγ A hn).1
      ((totalPointPushforwardGrading (ρ.latticeAmbient n k)).iSup_eq_top _)
      ((ρ.cohomologyGrading P γ).independent _)
      (fun i u hu => cohomologyLevel_mem_cohomologyGrading ρ γ A hn i hu) hz
    exact ⟨h, rfl⟩

end SatakeTheory

end
