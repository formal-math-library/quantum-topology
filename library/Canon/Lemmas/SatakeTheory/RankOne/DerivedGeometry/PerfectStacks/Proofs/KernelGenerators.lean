import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.ModuleTorsionGenerators

/-!
# Generators of the modules killed by some of the restrictions

A property of the modules over a semifree algebra that holds exactly when the homology is torsion
for finitely many elements of `H₀` describes the modules killed by the restriction to an affine
open.  Finitely many such properties together have compact generators.

See more: Ben-Zvi–Francis–Nadler, Proposition 3.19.

## Main results

* `DerivedGeometry.PerfectStacks.exists_kernel_generators`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial SSet InfinityCat
  InfinityFoundations
open CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

open _root_.DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- **Finitely many torsion conditions on modules have compact generators.** -/
theorem exists_kernel_generators {v : (DGAlgebra k) _⦋0⦌}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hR : v = algebraVertex R)
    [HasShift (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) ℤ]
    [HasZeroObject (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
    [Preadditive (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
    [∀ n : ℤ, (shiftFunctor (hoFunctor.obj
      (underlying (modProj v) : SSet.{u + 1})) n).Additive]
    [Pretriangulated (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
    (φ : SuspensionIso (underlying (modProj v) : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) (1 : ℤ)))
    (hdist : ∀ T : Triangle (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})),
      T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
    {ι : Type*} (s : Finset ι)
    (P : ι → ObjectProperty (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})))
    (hP : ∀ j ∈ s, ∃ S : Finset R.1.zeroHomology,
      ∀ (x : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌) (M : SemifreeModule R.1.obj),
        tupleOf x.1.1 = oneTuple R M →
          (P j (hoObj x) ↔ ∀ n, ∀ d ∈ S, ∀ m : M.toDGModule.homology n, ∃ N : ℕ, d ^ N • m = 0)) :
    ∃ (κ : Type u) (Q : κ → hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})),
      (∀ a, factorsFiniteSums.{u} _ (Q a)) ∧ (∀ a, ∀ j ∈ s, P j (Q a)) ∧
        ∀ b, (∀ j ∈ s, P j b) → (∀ (a : κ) (n : ℤ) (f : (Q a)⟦n⟧ ⟶ b), f = 0) → IsZero b := by
  classical
  subst hR
  choose! S hS using hP
  obtain ⟨Q, hQc, hQt, hQd⟩ := exists_torsion_generator (R := R) φ hdist (s.biUnion S)
  have key : ∀ b, (∀ j ∈ s, P j b) ↔
      torsionModules ((s.biUnion S : Finset R.1.zeroHomology) : Set R.1.zeroHomology) b := by
    intro b
    obtain ⟨M, rfl⟩ := exists_hoObj_eq (R := R) b
    have hM : tupleOf ((moduleObject R M).1.1) = oneTuple R M :=
      (tupleOf_moduleCategoryIncl R (moduleObject R M)).trans
        (congrArg (oneTuple R) (moduleOf_moduleObject M))
    refine Iff.trans ⟨fun h n d hd m => ?_, fun h j hj => ?_⟩ (torsionModules_iff φ M).symm
    · obtain ⟨j, hj, hdj⟩ := Finset.mem_biUnion.1 hd
      exact (hS j hj _ M hM).1 (h j hj) n d hdj m
    · exact (hS j hj _ M hM).2 fun n d hd => h n d (Finset.mem_biUnion.2 ⟨j, hj, hd⟩)
  exact ⟨PUnit, fun _ => Q, fun _ => hQc, fun _ => (key Q).2 hQt,
    fun b hb h => hQd b ((key b).1 hb) (h PUnit.unit)⟩

end SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

end
