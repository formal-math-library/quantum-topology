/-
The `Spin^c` structure of the generators of the crossed diagram of the shell.
-/
import Canon.Models.FloerTheory.SuturedShellCount.ModTwo
import Canon.Lemmas.Sutured.CountedSpinc
import Canon.Lemmas.Sutured.GeneratorSpinc.ExistsUnique
import Canon.Sutured.FloerModTwo

/-!
# The one `Spin^c` structure of the crossed diagram

The bigons join the two generators, so one structure has both and its summand is everything.

## Main results

* `FloerTheory.SuturedShellCount.exists_spinc`: the structure of both generators.
* `FloerTheory.SuturedShellCount.finrank_spincHomologyModTwo`: its summand modulo two.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Complex HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel
open Sutured Sutured.Shell

noncomputable section

namespace FloerTheory.SuturedShellCount

attribute [local instance] finrank_real_complex_fact'
attribute [local instance 50] FirstPower.chartedSpace
attribute [local instance] FirstPower.isManifold

variable {T : SurfaceFloerData (range ∘ crossed.lower) (range ∘ crossed.upper)} (J : T.Path)

/-- **Both generators have one `Spin^c` structure.** -/
theorem exists_spinc : ∃ s : Shell.sutures.Spinc,
    ∀ x : crossed.Generator, crossed.IsGeneratorSpinc x s := by
  obtain ⟨s, hx, hy⟩ := BalancedDiagram.exists_isGeneratorSpinc_of_class
    (x := startGenerator) (y := finishGenerator) (bigonClass false)
    (isCounted_bigonClass false).2
  exact ⟨s, fun x => (generator_eq_or x).elim (fun h => h ▸ hx) (fun h => h ▸ hy)⟩

/-- The summand of that structure is everything, modulo two as over the integers. -/
theorem setOf_isGeneratorSpinc {s : Shell.sutures.Spinc}
    (hs : ∀ x : crossed.Generator, crossed.IsGeneratorSpinc x s) :
    {x : crossed.Generator | crossed.IsGeneratorSpinc x s} = univ :=
  eq_univ_of_forall hs

/-- Where every count is even the summand of the structure has dimension two modulo two. -/
theorem finrank_spincHomologyModTwo_of_diskCount {s : Shell.sutures.Spinc}
    (hs : ∀ x : crossed.Generator, crossed.IsGeneratorSpinc x s)
    (hzero : ∀ x y : crossed.Generator, diskCount SymmetricProductSpace.mk (range ∘ crossed.lower)
      (range ∘ crossed.upper) J.1 (x : crossed.SymProduct) y (crossed.IsCounted x y) = 0) :
    Module.finrank (ZMod 2) (crossed.spincHomologyModTwo T J s) = 2 := by
  classical
  rw [BalancedDiagram.spincHomologyModTwo, setOf_isGeneratorSpinc hs]
  have : Finite crossed.Generator := Nat.finite_of_card_ne_zero (by rw [natCard_generator]; simp)
  have := Fintype.ofFinite ↥(univ : Set crossed.Generator)
  have h : (fun x : ↥(univ : Set crossed.Generator) => ∑ᶠ y : ↥(univ : Set crossed.Generator),
      Finsupp.single y (diskCount SymmetricProductSpace.mk (range ∘ crossed.lower)
        (range ∘ crossed.upper) J.1 ((x : crossed.Generator) : crossed.SymProduct)
        ((y : crossed.Generator) : crossed.SymProduct) (crossed.IsCounted x y))) = 0 := by
    funext x
    simp [hzero]
  unfold BalancedDiagram.homologyModTwoOn differentialHomology
  rw [h, Finsupp.linearCombination_zero]
  have hb : (LinearMap.range (0 : (↥(univ : Set crossed.Generator) →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(univ : Set crossed.Generator) →₀ ZMod 2))).comap
        (LinearMap.ker (0 : (↥(univ : Set crossed.Generator) →₀ ZMod 2) →ₗ[ZMod 2]
          (↥(univ : Set crossed.Generator) →₀ ZMod 2))).subtype = ⊥ := by
    simp [LinearMap.range_zero, Submodule.comap_bot]
  refine ((Submodule.quotEquivOfEqBot _ hb).trans
    ((LinearEquiv.ofEq _ _ LinearMap.ker_zero).trans Submodule.topEquiv)).finrank_eq.trans ?_
  rw [Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card, Nat.card_univ, natCard_generator]

/-- **At the complex structure the summand has dimension two.** -/
theorem finrank_spincHomologyModTwo {s : Shell.sutures.Spinc}
    (hs : ∀ x : crossed.Generator, crossed.IsGeneratorSpinc x s)
    (hJ : J.1 = complexStructurePath (d := crossed.size) crossed.SymProduct) :
    Module.finrank (ZMod 2) (crossed.spincHomologyModTwo T J s) = 2 :=
  finrank_spincHomologyModTwo_of_diskCount J hs (diskCount_eq_zero T J hJ)

end FloerTheory.SuturedShellCount
