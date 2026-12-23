import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.LanglandsSatake.Pinning.AdjointWindow
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CommutesWithCup
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.CupComponent
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.CupLevels
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.LowestDetection
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.SeparatingPlace

/-!
# The determinant classes on the lowest weight of the objects `IC_μ`

Let `y` be the antidominant translation in the orbit of a dominant `μ`. A place whose windows tell
`t^y` from `t^μ` at the levels gives a class that does not kill the part of weight `y` of the
cohomology of `IC_μ`: at a level it is seen on the big cell at `t^y`, and the transition maps
carry this to the germs. If `y` is negative on a simple root, a place with the adjoint
representation separates them, and so does some place of any faithful realisation.

## Main results

* `LanglandsSatake.exists_cohomologyCupMap_ne_zero`: for places that separate at the levels.
* `LanglandsSatake.exists_place_cohomologyCupMap_ne_zero`: for some place.
* `LanglandsSatake.exists_adjoint_cohomologyCupMap_ne_zero`: for an adjoint place.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry ClassicalLanglands
  DerivedGeometry LanglandsStatement LanglandsStatement.MatrixRealisation
  SatakePackage.LanglandsStatement.MatrixRealisation

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient
  SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  (hγ : ∀ n, IsFundamentalClass (γ n))

include hG hγ

set_option maxHeartbeats 1000000 in
-- the members of a system are read through the inclusion of the Satake category
/-- **Places separating `t^y` from `t^μ` at the levels do not kill the lowest weight.** -/
theorem exists_cohomologyCupMap_ne_zero {μ y : X →+ ℤ} (hμ : P.IsDominant μ)
    (hy : P.IsDominant (-y)) (hyμ : P.grassmannianPoint y ∈ P.arcOrbit μ)
    {A : ρ.SatakeCategory P} (hA : ρ.IsIntersectionCohomologySystem P μ A)
    (s : Set (Fin ρ.count))
    (hs : ∀ N, ρ.IsBounded N (P.loopPoint μ) → ρ.IsBounded N (P.loopPoint y) →
      ∃ j ∈ s, ρ.window N (P.loopPoint μ) j ≠ ρ.window N (P.loopPoint y) j) :
    ∃ j ∈ s, ∃ x ∈ ρ.closureWeightPart P γ A y,
      ((ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass j γ)).app A).hom x ≠ 0 := by
  obtain ⟨a, ha⟩ := A.property
  obtain ⟨b, hb⟩ := hA
  let m := max (max a b) (StableSystem.start A.obj)
  have hm : StableSystem.start A.obj ≤ m := le_max_right _ _
  have hAn : ∀ n, m ≤ n →
      ρ.IsSatakeModule P n (StableSystem.obj A.obj n) := fun n hn =>
    ha n (((le_max_left a b).trans (le_max_left _ _)).trans hn)
  have hIC : ρ.IsIntersectionCohomology P m μ
      (StableSystem.obj A.obj m) :=
    hb m ((le_max_right a b).trans (le_max_left _ _))
  have hby : ρ.IsBounded m (P.loopPoint y) := by
    obtain ⟨g, hg⟩ := hyμ
    exact ρ.isBounded_of_class_eq hG P hg (ρ.isBounded_toLoopGroup_mul hIC.1 g)
  obtain ⟨j, hj, hne⟩ := hs m hIC.1 hby
  refine ⟨j, hj, ?_⟩
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ ρ.closureWeights P m y
      (StableSystem.obj A.obj m), v ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun h0 => ?_
    have hpos := (finrank_weightFunctor_intersectionCohomology hG P ρ m y hμ hIC hyμ).2
    rw [← finrank_closureWeights hG P ρ m (hAn m le_rfl) y, h0, finrank_bot] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨n, i, hi⟩ :=
    exists_determinantClass_comp_ne_zero hG P ρ hμ hy hyμ hIC hby j hne fun h0 => hv0
      ((weightFunctorToClosure_and_bijOn_closureWeights hG ρ P (hAn m le_rfl) y).2.2.1 hv
        (Submodule.zero_mem _) (h0.trans (map_zero _).symm))
  rw [ρ.cohomologyCupMap_eq P]
  exact exists_mem_closureWeightPart_cup_ne_zero hG ρ P hγ
    (ρ.commutesWithCup_determinantClass j γ) A y hm hAn (Submodule.mem_map_of_mem hv)
    (pointPushforwardCup_lof_ne_zero (ρ.determinantClass j m) v i hi)

/-- **Some determinant class does not kill the lowest weight.** -/
theorem exists_place_cohomologyCupMap_ne_zero (μ y : X →+ ℤ) (A : ρ.SatakeCategory P)
    (hμ : P.IsDominant μ) (hy : P.IsDominant (-y))
    (hyμ : P.grassmannianPoint y ∈ P.arcOrbit μ) (hne : ∃ β ∈ P.simpleRoots, y β < 0)
    (hA : ρ.IsIntersectionCohomologySystem P μ A) :
    ∃ j, ∃ x ∈ ρ.closureWeightPart P γ A y,
      ((ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass j γ)).app A).hom x ≠ 0 := by
  obtain ⟨β, hβ, hyβ⟩ := hne
  have hμy : μ ≠ y := fun h => absurd (h ▸ hyβ) (not_lt.2 (hμ β hβ.1))
  obtain ⟨j, -, hj⟩ := exists_cohomologyCupMap_ne_zero hG P ρ hγ hμ hy hyμ hA Set.univ
    fun N h h' => (exists_window_loopPoint_ne hG P ρ h h' hμy).imp fun j hj => ⟨trivial, hj⟩
  exact ⟨j, hj⟩

/-- **The class of an adjoint place does not kill the lowest weight.** -/
theorem exists_adjoint_cohomologyCupMap_ne_zero {j : Fin ρ.count}
    (hadj : ρ.IsAdjointRepresentation j) (μ y : X →+ ℤ) (A : ρ.SatakeCategory P)
    (hμ : P.IsDominant μ) (hy : P.IsDominant (-y))
    (hyμ : P.grassmannianPoint y ∈ P.arcOrbit μ) (hne : ∃ β ∈ P.simpleRoots, y β < 0)
    (hA : ρ.IsIntersectionCohomologySystem P μ A) :
    ∃ x ∈ ρ.closureWeightPart P γ A y,
      ((ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass j γ)).app A).hom x ≠ 0 := by
  obtain ⟨β, hβ, hyβ⟩ := hne
  obtain ⟨i, rfl, hi⟩ := exists_cohomologyCupMap_ne_zero hG P ρ hγ hμ hy hyμ hA {j}
    fun N h h' => ⟨j, rfl, window_loopPoint_ne_of_adjoint hadj (P.positiveRoots_subset hβ.1)
      (hμ β hβ.1) hyβ h h'⟩
  exact hi

end SatakePackage.LanglandsSatake

end
