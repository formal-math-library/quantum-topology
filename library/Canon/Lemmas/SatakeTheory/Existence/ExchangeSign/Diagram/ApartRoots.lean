import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.ApartGenerators
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.JoinedGenerators

/-!
# The joins with labels apart as chains with roots

Seen from the joins with labels apart, the first order of two joined steps keeps generators of
relative determinants, and the second one multiplies the roots of the steps by the values of their
turns.  Their product is a sign, the sign of the root of the output.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main definitions

* `SatakeTheory.SpacedSteps.ApartGenerators`: generators, with units for the roots.

## Main results

* `SatakeTheory.SpacedSteps.nonempty_apartGenerators`: their existence.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral FactorisationOperation FactorisationOperad
open SatakeTheory.RunGenerators

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

namespace SpacedSteps

variable {K R R' : CommAlgCat.{u} k} (p : ChartedPoint K X) {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] (T : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ)

section Apart

variable {τ : Fin 2 → (K ⟶ R)} {hτ : IsPair p.value τ}
  (hu : ∀ i j, i ≠ j → IsUnit ((τ i).hom p.value - (τ j).hom p.value)) (m : ℤ) {p T l}

/-- Generators for the joins with labels apart, with units for the roots: those of the second order
are the values of the turns. -/
structure ApartGenerators (G : JoinedGenerators.{u, w} p T l hτ) where
  /-- The generators for the joins with labels apart. -/
  apart : RunGenerators ((apartAt hτ hu).chain p T l)
  /-- The generator for the output with its labels made apart. -/
  separated : RunGenerators ((separatedAt hτ hu).chain p T l)
  /-- The generator for the output with labels apart. -/
  output : RunGenerators ((outputAt hτ hu).chain p T l)
  /-- The units of the joins. -/
  toJoin (i : Fin 2) : Scalars apart (G.join i) ((apartToJoinAt hτ hu i).chain p T l)
  /-- The units of the output. -/
  toSeparated (i : Fin 2) : Scalars apart separated ((apartToSeparatedAt hτ hu i).chain p T l)
  /-- The units of the turns. -/
  turn (a : Fin 2) : Scalars (G.step a) (G.step a) (turn p T l (turnUnits p hu a))
  isKept_toTwo : IsKept separated G.two ((separatedToTwoAt hτ hu).chain p T l)
  isKept_toOutput : IsKept separated output ((separatedToOutputAt hτ hu).chain p T l)
  toJoin_zero (D) : (toJoin 0).scalar D = 1
  toJoin_one (D) : (toJoin 1).scalar D = turnProduct hu m D.carrier
  toSeparated_zero (D) : (toSeparated 0).scalar D = 1
  toSeparated_one (D) : (toSeparated 1).scalar D = (-1) ^ m
  turn_scalar (a D) : (turn a).scalar D = turnValue hu a ^ m

variable {hu m}

/-- **Generators for the joins with labels apart.** -/
theorem nonempty_apartGenerators (hH : HopfAlgebra.IsReductive k H)
    (G : JoinedGenerators.{u, w} p T l hτ)
    (hm : ∀ a (g : RunGenerators ((stepAt.{u, w} a (τ a)).chain p T l)),
      ∃ s : Scalars g g (SpacedSteps.turn p T l (turnUnits p hu a)),
        ∀ D, s.scalar D = turnValue hu a ^ m) :
    Nonempty (ApartGenerators hu m G) := by
  choose s hs using fun a => hm a (G.step a)
  obtain ⟨g, hg⟩ := exists_isKept_of_equiv hH (G.join 0) ((apartToJoinAt hτ hu 0).chain p T l)
    (inferInstanceAs (IsIso (𝟙 R))) (Equiv.refl (Fin 2)) fun U b => mem_inputsOver_apartToJoin_iff 0
  obtain ⟨g', g'', h, h', h''⟩ := exists_isKept_separatedAt p T l hH hg (G.isKept_toTwo 0)
  have k₁ := isScaledAt_apartToJoinAt p T l hH G.isKept_toStep (hu := hu) (m := m) (fun a D => by
    rw [← hs a D]
    exact (s a).isScaledAt D) hg
  have k₂ : ∀ D, IsScaledAt g g' ((apartToSeparatedAt hτ hu 1).chain p T l) D
      (((-1) ^ m : Rˣ).val ^ 2) := fun D =>
    (congrArg (fun c : R => IsScaledAt g g' ((apartToSeparatedAt hτ hu 1).chain p T l) D c)
      (sq_neg_one_zpow R m)).mpr (h 1 D)
  exact ⟨{
    apart := g
    separated := g'
    output := g''
    toJoin := fun i => match i with
      | 0 => hg.scalars
      | 1 => scalarsOf (fun D => turnProduct hu m D.carrier)
        (fun h => turnProduct_of_union_eq hu m h.union_eq h.disjoint) k₁
    toSeparated := fun i => match i with
      | 0 => (h 0).scalars
      | 1 => scalarsOf (fun D => (-1) ^ m)
        (fun h => (not_isSplit_of_card rfl h).elim) k₂
    turn := s
    isKept_toTwo := h'
    isKept_toOutput := h''
    toJoin_zero := fun _ => rfl
    toJoin_one := fun _ => rfl
    toSeparated_zero := fun _ => rfl
    toSeparated_one := fun _ => rfl
    turn_scalar := hs }⟩

end Apart

end SpacedSteps

end SatakeTheory
