import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.DiscUnits
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.SignOrder

/-!
# The joins with labels apart in both orders

Where two steps do not meet, their joins in both orders are parts of one chain.  The second step of
a join is seen from there through the coordinate less its value at the first one, so the two orders
differ by automorphisms of the steps by these units.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main definitions

* `SatakeTheory.SpacedSteps.turnUnits`: the units of the steps.

## Main results

* `SatakeTheory.SpacedSteps.apartToJoinAt_turn`: the two orders differ by them.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  FactorisationOperation FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace SatakeTheory

theorem apartToJoin_comp (i a : Fin 2) :
    apartToJoin.{w} i ≫ joinToStep i a = apartToJoin 0 ≫ joinToStep 0 a :=
  InfinityCat.Operation.Hom.ext rfl ((join_separateLabels i).trans (join_separateLabels 0).symm)

/-- The first step of a join with labels apart is exact. -/
theorem isExact_apartToJoin (a : Fin 2) : IsExact (apartToJoin.{w} a) (joinToStep a a) := fun n =>
  ((lift_lift_apart a a n).trans (Set.union_eq_self_of_subset_right fun _ h => (h.2 h.1).elim)).symm

namespace SpacedSteps

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {K R : CommAlgCat.{u} k}
  (p : ChartedPoint K X) {τ : Fin 2 → (K ⟶ R)} (hτ : IsPair p.value τ)
  (hu : ∀ i j, i ≠ j → IsUnit ((τ i).hom p.value - (τ j).hom p.value))

/-- The multiplicities of the lifts of a node of the second step of a join differ at the first. -/
theorem setMultiplicity_lift_apart {i a : Fin 2} (hia : i ≠ a)
    (n : ChainNode (partAt (𝟙 (steps.{w} 2)) a)) (j : Fin 2) :
    setMultiplicity (apartAt hτ hu).multiplicity
        ((n.lift (joinToStep i a)).lift (apartToJoin i)).inputs j -
      setMultiplicity (apartAt hτ hu).multiplicity
        (n.lift (apartToJoin 0 ≫ joinToStep 0 a)).inputs j = if i = j then 1 else 0 := by
  rw [← apartToJoin_comp i a]
  have h₁ : {b : Fin 2 | b = i ∧ b ≠ a} = {i} :=
    Set.ext fun b => ⟨fun h => h.1, fun h => ⟨h, fun e => hia (h.symm.trans e)⟩⟩
  have h₂ : i ∉ (n.lift (apartToJoin.{w} i ≫ joinToStep i a)).inputs := by
    rintro (h | h)
    · exact hia ((mem_inputsOver_joinToStep_iff i a).1
        ((mem_inputsOver_apartToJoin_iff i).1 (mem_inputsOver_comp.1 h))).1
    · exact (predecessors_apart _).le h
  rw [lift_lift_apart, h₁, sub_eq_iff_eq_add']
  refine (finsum_mem_union (Set.disjoint_singleton_right.2 h₂) (Set.toFinite _)
    (Set.toFinite _)).trans ?_
  exact congrArg _ finsum_mem_singleton

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  (T : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ)

/-- A step of the joins with labels apart. -/
def apartToStepAt (a : Fin 2) : (apartAt.{u, w} hτ hu).Hom (stepAt a (τ a)) :=
  (apartToJoinAt hτ hu 0).comp (joinToStepAt hτ 0 a)

/-- The first step of a join. -/
theorem apartToJoinAt_comp_self (a : Fin 2) :
    ChainPoint.Hom.comp ((apartToJoinAt.{u, w} hτ hu a).chain p T l)
      ((joinToStepAt hτ a a).chain p T l) = (apartToStepAt p hτ hu a).chain p T l :=
  (Hom.comp_chain p T l _ _ (isExact_apartToJoin a)).trans
    (congrArg (Hom.chain p T l) (Hom.ext (apartToJoin_comp a a) rfl))

/-- **The second step of a join with labels apart** is turned by the coordinate less its value at
the first one. -/
theorem apartToJoinAt_comp_of_ne {i a : Fin 2} (hia : i ≠ a) :
    ChainPoint.Hom.comp ((apartToJoinAt.{u, w} hτ hu i).chain p T l)
        ((joinToStepAt hτ i a).chain p T l) =
      ChainPoint.Hom.comp ((apartToStepAt p hτ hu a).chain p T l)
        (turn p T l ((stepAt a (τ a)).awayUnits p (τ i) fun _ => hu a i hia.symm)) := by
  refine Hom.comp_chain_eq p T l _ _ _ (apartToJoin_comp i a) rfl _ fun n => Units.ext ?_
  let A := apartAt.{u, w} hτ hu
  let N : ChainNode A.operation := (n.lift (joinToStep i a)).lift (apartToJoin i)
  have h₀ := setMultiplicity_lift_apart p hτ hu hia n
  have h₁ : (A.units p).unit (n.lift (apartToJoin 0 ≫ joinToStep 0 a)) N =
      unitOrOne ((A.functions p).fn i N) := by
    refine (Finset.prod_eq_single i (fun j _ hj => ?_)
      fun h => (h (Finset.mem_univ i)).elim).trans ?_
    · exact (congrArg (unitOrOne ((A.functions p).fn j N) ^ ·)
        ((h₀ j).trans (if_neg (Ne.symm hj)))).trans (zpow_zero _)
    · exact (congrArg (unitOrOne ((A.functions p).fn i N) ^ ·)
        ((h₀ i).trans (if_pos rfl))).trans (zpow_one _)
  have h₂ : IsUnit ((A.functions p).fn i N) := (A.functions p).isUnit_fn i N fun hn => by
    obtain ⟨_, ⟨_, ⟨j, -, rfl⟩, rfl⟩, h⟩ := hn
    have hj : ∀ i, labelMap (apartToJoin i) (labelMap (joinToStep i a) j) = a :=
      Fin.forall_fin_two.2 ⟨rfl, rfl⟩
    exact (hia (Eq.trans h (hj i))).elim
  refine Eq.trans ?_ (congrArg (fun v => (mapUnit _ (mapUnit _ v)).val) h₁).symm
  refine Eq.trans ?_ (congrArg (fun v => (functionsFunctor.map _).hom
    ((functionsFunctor.map _).hom v)) (val_unitOrOne h₂)).symm
  have hJ := (joinAt hτ i).top_le_points p
  have e := map_curveValue_sub_baseHom
    (nodeLift (apartToJoin i) (𝟙 R) ((apartToJoinAt hτ hu i).points_eq p) (n.lift (joinToStep i a)))
    (le_preimage_of_mem_disc (A.top_le_points p) N) (le_preimage_of_mem_disc hJ _) p.coordinate
    (r := curveValue (A.points p i) (A.top_le_points p i) p.coordinate) rfl
  have e' := map_curveValue_sub_baseHom
    (nodeLift (joinToStep i a) (𝟙 R) ((joinToStepAt hτ i a).points_eq p) n)
    (le_preimage_of_mem_disc hJ _)
    (le_preimage_of_mem_disc ((stepAt a (τ a)).top_le_points p) _) p.coordinate
    (A.curveValue_points p i p.coordinate)
  exact e'.symm.trans (congrArg (functionsFunctor.map _).hom e.symm)

/-- The units by which the two orders of the joins differ at the steps. -/
def turnUnits (a : Fin 2) : DiscUnits ((stepAt.{u, w} a (τ a)).disjoint_points p) :=
  match a with
  | 0 => (stepAt 0 (τ 0)).awayUnits p (τ 1) fun _ => hu 0 1 zero_ne_one
  | 1 => ((stepAt 1 (τ 1)).awayUnits p (τ 0) fun _ => hu 1 0 one_ne_zero)⁻¹

/-- **The two orders of the joins with labels apart** differ by automorphisms of the steps. -/
theorem apartToJoinAt_turn (a : Fin 2) :
    ChainPoint.Hom.comp ((apartToJoinAt.{u, w} hτ hu 1).chain p T l)
        ((joinToStepAt hτ 1 a).chain p T l) =
      ChainPoint.Hom.comp ((apartToJoinAt hτ hu 0).chain p T l)
        (ChainPoint.Hom.comp ((joinToStepAt hτ 0 a).chain p T l)
          (turn p T l (turnUnits p hu a))) := by
  refine Eq.trans ?_ (ChainPoint.Hom.assoc _ _ _)
  match a with
  | 0 =>
    rw [apartToJoinAt_comp_self]
    exact apartToJoinAt_comp_of_ne p hτ hu T l one_ne_zero
  | 1 =>
    rw [apartToJoinAt_comp_self, apartToJoinAt_comp_of_ne p hτ hu T l zero_ne_one,
      ChainPoint.Hom.assoc, turnUnits, turn_comp_turn, DiscUnits.mul_inv_eq_one, turn_one,
      ChainPoint.Hom.comp_id]

end SpacedSteps

end SatakeTheory
