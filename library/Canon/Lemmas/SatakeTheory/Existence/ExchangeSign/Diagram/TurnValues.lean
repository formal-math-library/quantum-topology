import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.TurnPath
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.Turns

/-!
# The values of the turns between the two orders of joins

The two orders of the joins with labels apart differ by automorphisms of the steps.  The values of
their units have product `-1`, and the roots of the steps are multiplied by their powers.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main definitions

* `SatakeTheory.SpacedSteps.turnValue`: the values.
* `SatakeTheory.SpacedSteps.turnProduct`: products of their powers.

## Main results

* `SatakeTheory.SpacedSteps.turnValue_mul`: their product.
* `SatakeTheory.SpacedSteps.exists_scalars_turnUnits`: their action on the roots of the steps.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral FactorisationOperation
open SatakeTheory.RunGenerators

namespace SatakeTheory.SpacedSteps

section Value

variable {k : Type u} [Field k] {K R : CommAlgCat.{u} k} {c : K} {τ : Fin 2 → (K ⟶ R)}
  (hu : ∀ i j, i ≠ j → IsUnit ((τ i).hom c - (τ j).hom c))

/-- The values of the units by which the two orders of the joins differ. -/
def turnValue (a : Fin 2) : Rˣ :=
  match a with
  | 0 => (hu 0 1 zero_ne_one).unit
  | 1 => (hu 1 0 one_ne_zero).unit⁻¹

/-- **The values have product `-1`.** -/
theorem turnValue_mul : turnValue hu 0 * turnValue hu 1 = -1 := by
  refine mul_inv_eq_iff_eq_mul.2 (Units.ext ?_)
  change (τ 0).hom c - (τ 1).hom c = -1 * ((τ 1).hom c - (τ 0).hom c)
  rw [neg_one_mul, neg_sub]

/-- The product of powers of the values at a set of steps. -/
def turnProduct (m : ℤ) (s : Set (Fin 2)) : Rˣ :=
  ∏ᶠ a ∈ s, turnValue hu a ^ m

theorem turnProduct_univ (m : ℤ) : turnProduct hu m Set.univ = (-1) ^ m := by
  rw [turnProduct, finprod_mem_univ, finprod_eq_prod_of_fintype, Fin.prod_univ_two, ← mul_zpow,
    turnValue_mul]

variable (R) in
/-- Signs have square one. -/
theorem sq_neg_one_zpow (m : ℤ) : (((-1) ^ m : Rˣ) : R) ^ 2 = 1 := by
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
    neg_one_sq, one_zpow, Units.val_one]

theorem turnProduct_singleton (m : ℤ) (a : Fin 2) : turnProduct hu m {a} = turnValue hu a ^ m :=
  finprod_mem_singleton

theorem turnProduct_of_union_eq (m : ℤ) {s t u : Set (Fin 2)} (h : s ∪ t = u)
    (hd : Disjoint s t) : turnProduct hu m u = turnProduct hu m s * turnProduct hu m t :=
  h ▸ finprod_mem_union hd (Set.toFinite _) (Set.toFinite _)

theorem sq_turnProduct_of_union_eq (m : ℤ) {s t u : Set (Fin 2)} (h : s ∪ t = u)
    (hd : Disjoint s t) : (turnProduct hu m u : R) ^ 2 =
      (turnProduct hu m s : R) ^ 2 * (turnProduct hu m t : R) ^ 2 := by
  rw [turnProduct_of_union_eq hu m h hd, Units.val_mul, mul_pow]

end Value

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

theorem hasValue_turnUnits {K R : CommAlgCat.{u} k} (p : ChartedPoint K X) {τ : Fin 2 → (K ⟶ R)}
    (hu : ∀ i j, i ≠ j → IsUnit ((τ i).hom p.value - (τ j).hom p.value)) (a : Fin 2) :
    (stepAt.{u, w} a (τ a)).HasValue p (turnUnits p hu a) (turnValue hu a) :=
  match a with
  | 0 => hasValue_awayUnits p _ (fun _ => hu 0 1 zero_ne_one) fun _ => rfl
  | 1 => (hasValue_awayUnits p _ (fun _ => hu 1 0 one_ne_zero) fun _ => rfl).inv

variable [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  (hH : HopfAlgebra.IsReductive k H) (T : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ)
  {K R : CommAlgCat.{u} k} {p : ChartedPoint K X} {m : ℤ}
  (hm : ∀ (A : SpacedSteps.{u, u + 1} p.value) (w : DiscUnits (A.disjoint_points p))
    {c : A.algebraˣ} (_ : A.HasValue p w c) {D : RootSet A.operation}
    (h : RootSet.IsComap (𝟙 A.operation) D D) (j : Label A.operation) (_ : ∀ i, i = j)
    (_ : setMultiplicity A.multiplicity D.carrier j = 1) (ω : (A.chain p T l).RunDet D),
    ChainPoint.IsRunPushed (turn p T l w) h ω
      ((show (A.chain p T l).algebra from (c ^ (2 * m) : A.algebraˣ).val) • ω))

include hH hm in
/-- **The turns of the steps on their roots.** -/
theorem exists_scalars_turnUnits {τ : Fin 2 → (K ⟶ R)}
    (hu : ∀ i j, i ≠ j → IsUnit ((τ i).hom p.value - (τ j).hom p.value)) (a : Fin 2)
    (g : RunGenerators ((stepAt.{u, u + 1} a (τ a)).chain p T l)) :
    ∃ s : Scalars g g (turn p T l (turnUnits p hu a)), ∀ D, s.scalar D = turnValue hu a ^ m :=
  exists_scalars_turn hH T l hm (j := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _)
    setMultiplicity_step (hasValue_turnUnits p hu a) g

end SatakeTheory.SpacedSteps
