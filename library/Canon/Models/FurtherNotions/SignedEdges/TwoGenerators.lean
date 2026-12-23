/-
The maps over the integers of a diagram with two generators.
-/
import Canon.Lemmas.FurtherNotions.SignedEdges.MixedSigns
import Canon.Models.StatementNotions.SignedStepMap.SphereCircle

/-!
# Signed maps of a diagram with two generators

The diagram of genus one of `S² × S¹` has two crossings, which two bigons join.  Its strips of
Maslov index zero are constant, so its maps over the integers match each crossing with itself, and
from a path and a system of orientations to themselves they are the identity and its negative alone.
The matching with different signs at the two crossings is a map of hat homology too, where the
bigons cancel, and none of these.

## Main results

* `FurtherNotions.SignedEdges.isLowDiagram`: strips of Maslov index zero are constant.
* `FurtherNotions.SignedEdges.exists_card_spinGenerators_eq_two`: the two generators.
* `FurtherNotions.SignedEdges.exists_matching_ne`: the matching with different signs.
-/

open scoped Manifold ContDiff Polynomial
open Set hiding inclusion
open HeegaardFloer FloerAnalysis FurtherTheory.OrientationSystems
open FurtherTheory.OrientationSystems.SphereCircle StatementNotions.SphereCircle
open FarFloer.ContactIndependence
open FloerTheory.SphereCircleVertex (based)

noncomputable section

namespace FurtherNotions.SignedEdges

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- Strips of Maslov index zero of the diagram are constant: the bigons have index one. -/
theorem isLowDiagram : IsLowDiagram (diagram base) where
  genus := rfl
  domain x y φ f h0 hf hf0 := by
    obtain ⟨ha, hb⟩ := curves_eq base
    rcases FloerTheory.SphereCircleVertex.index_one_or_trivial ha hb x.2 y.2 hf hf0 with h1 | ⟨h, -⟩
    · exact absurd (isMaslovIndex_unique (D := AnalyticBridge.pointed (diagram base) Nat.one_pos)
        h0 h1) (by norm_num)
    · exact h

/-- The two crossings are the generators of one `Spin^c` structure. -/
theorem exists_card_spinGenerators_eq_two : ∃ s : based.SpinClass,
    (diagram base).spinGenerators s = univ ∧ Nat.card ((diagram base).spinGenerators s) = 2 := by
  obtain ⟨s, hs⟩ := exists_spinGenerators_eq_univ base
  refine ⟨s, hs, ?_⟩
  rw [hs, Nat.card_congr (Equiv.Set.univ _), Nat.card_eq_two_iff]
  exact ⟨source base, target base, source_ne_target base,
    eq_univ_of_forall fun x => eq_source_or_eq_target base x⟩

variable {f : Flavour} {J J' J'' : (diagram base).StructurePath}
  {o o' o'' : (diagram base).Orientations} {G : Set (diagram base).Generator}

/-- Signed matchings of the diagram compose up to sign. -/
theorem eq_comp_or_eq_neg_comp
    {m : (diagram base).integralHomology o J f G →ₗ[ℤ[X]]
      (diagram base).integralHomology o' J' f G}
    {m' : (diagram base).integralHomology o' J' f G →ₗ[ℤ[X]]
      (diagram base).integralHomology o'' J'' f G}
    {m'' : (diagram base).integralHomology o J f G →ₗ[ℤ[X]]
      (diagram base).integralHomology o'' J'' f G}
    (h : IsMatching (X := based) o o' f J J' G m)
    (h' : IsMatching (X := based) o' o'' f J' J'' G m')
    (h'' : IsMatching (X := based) o o'' f J J'' G m'') : m'' = m' ∘ₗ m ∨ m'' = -(m' ∘ₗ m) :=
  h.comp Nat.one_pos (fun x _ y _ => (nonempty_generator_and_diskClass base).2 x y) h' h''

/-- Signed matchings of the diagram from a path and a system to themselves are the identity and its
negative. -/
theorem exists_eq_units_smul_id
    {m : (diagram base).integralHomology o J f G →ₗ[ℤ[X]]
      (diagram base).integralHomology o J f G}
    (h : IsMatching (X := based) o o f J J G m) : ∃ u : ℤˣ, m = (u : ℤ) • LinearMap.id := by
  rcases h.eq_id_or_eq_neg Nat.one_pos
    fun x _ y _ => (nonempty_generator_and_diskClass base).2 x y with rfl | rfl
  exacts [⟨1, (one_smul ℤ _).symm⟩, ⟨-1, (neg_one_smul ℤ _).symm⟩]

/-- **The matching with two signs**: for some system of orientations the matching of each generator
with itself, with different signs at the two crossings, induces a map of hat homology, which is
neither the identity nor its negative. -/
theorem exists_matching_ne {s : based.SpinClass} (hs : (diagram base).spinGenerators s = univ) :
    ∃ (o : (diagram base).Orientations) (ε : (diagram base).Generator → ℤˣ)
      (m : (diagram base).integralHomology o (complexPath base) .hat
          ((diagram base).spinGenerators s) →ₗ[ℤ[X]]
        (diagram base).integralHomology o (complexPath base) .hat
          ((diagram base).spinGenerators s)),
      IsInducedBySignedRelation (X := based) (D := diagram base) (D' := diagram base) (· = ·)
        (fun x _ => ε x) o o .hat (complexPath base) (complexPath base)
        ((diagram base).spinGenerators s) ((diagram base).spinGenerators s) m ∧
          ∀ u : ℤˣ, m ≠ (u : ℤ) • LinearMap.id := by
  classical
  obtain ⟨o, ho⟩ := exists_diskCoefficient_eq_zero
  let ε : (diagram base).Generator → ℤˣ := fun x => if x = source base then 1 else -1
  refine ⟨o, ε, ?_⟩
  rw [hs]
  have hd : levelDifferential (StatementNotions.StepParity.diskCoefficient (X := based)
      (D := diagram base) o (complexPath base) univ) Flavour.hat.levels = 0 :=
    Finsupp.lhom_ext fun p r => by simp [levelDifferential, ho]
  obtain ⟨m, hm, h1, h2⟩ := IsDiagonal.exists_ne (ε := fun x => ε x.1)
    (c := signedPointCoefficient (fun x y : (univ : Set (diagram base).Generator) => x.1.1 = y.1.1)
      fun x _ => ε x.1) hd
    (fun x y n => ⟨fun h => if_pos ⟨h.2, by rw [h.1]⟩,
      fun h => if_neg fun h' => h ⟨(Subtype.ext (Subtype.ext h'.2)).symm, h'.1⟩⟩)
    (x := ⟨source base, mem_univ _⟩) (y := ⟨target base, mem_univ _⟩)
    (by simp [ε, (source_ne_target base).symm]) ⟨0, rfl⟩
  refine ⟨m, hm, fun u => ?_⟩
  rcases Int.units_eq_one_or u with rfl | rfl
  exacts [fun h => h1 (h.trans (one_smul ℤ _)), fun h => h2 (h.trans (neg_one_smul ℤ _))]

end FurtherNotions.SignedEdges

end
