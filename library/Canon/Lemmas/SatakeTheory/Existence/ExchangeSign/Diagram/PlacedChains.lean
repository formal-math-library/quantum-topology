import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.SpacedSteps

/-!
# Chains of spaced steps and their composites

A cocharacter glues trivial bundles to a chain at spaced steps, and maps to parts with the same
multiplicities give maps of these chains.  They compose when the lifts of nodes along a composite
hold the same steps, in particular when all steps of the middle part belong to the last one.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main definitions

* `SatakeTheory.SpacedSteps.chain`, `SatakeTheory.SpacedSteps.Hom.chain`: the chains and their maps.
* `SatakeTheory.IsExact f g`: the lifts of nodes along a composite hold the same steps.

## Main results

* `SatakeTheory.SpacedSteps.Hom.comp_chain`: composites.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  FactorisationOperation
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace SatakeTheory

section Exact

variable {ρ ρ' ρ'' : FactorisationOperation.{w}} (f : ρ ⟶ ρ') (g : ρ' ⟶ ρ'')

/-- The lifts of nodes along a composite hold the same steps. -/
def IsExact : Prop :=
  ∀ n : ChainNode ρ'', (n.lift (f ≫ g)).inputs = ((n.lift g).lift f).inputs

theorem inputsOver_comp (U : Set (Fin ρ''.src.index.card)) :
    inputsOver (f ≫ g) U = inputsOver f (inputsOver g U) :=
  Set.ext fun _ => mem_inputsOver_comp

theorem isExact_id_left : IsExact (𝟙 ρ') g := fun n => by
  rw [Category.id_comp, ChainNode.lift_id]

variable {g} in
/-- A part that holds all steps is exact. -/
theorem isExact_of_subset (h : heckeInputs ρ' ⊆ inputsBelow g) : IsExact f g := fun n => by
  have h₁ : predecessors ρ' (inputsBelow g) = ∅ := Set.eq_empty_iff_forall_notMem.2 fun a ha => by
    obtain ⟨b, -, hab⟩ := ha.2
    obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.1 hab
    exact ha.1 (h (mem_heckeInputs_of_precedes hc).1)
  have h₂ : inputsBelow (f ≫ g) = inputsBelow f := by
    refine (inputsOver_comp f g _).trans (Set.Subset.antisymm (fun a ha => mem_inputsBelow ha) ?_)
    rintro a ⟨hk, a', -, ha, ha'⟩
    exact ⟨hk, a', h (mem_heckeInputs_pre hk ha ha'), ha, ha'⟩
  change inputsOver (f ≫ g) n.inputs ∪ predecessors ρ (inputsBelow (f ≫ g)) =
    inputsOver f (inputsOver g n.inputs ∪ predecessors ρ' (inputsBelow g)) ∪
      predecessors ρ (inputsBelow f)
  rw [h₁, h₂, Set.union_empty, inputsOver_comp]

end Exact

namespace SpacedSteps

variable {k : Type u} [Field k] {K : CommAlgCat.{u} k} {c : K} {A B C : SpacedSteps.{u, w} c}

/-- The identity. -/
def Hom.id (A : SpacedSteps.{u, w} c) : A.Hom A where
  operation := 𝟙 _
  map := 𝟙 _
  place_comp i := by rw [Category.comp_id, labelMap_id]
  multiplicity_eq b hb j := by
    have h₁ : inputsOver (𝟙 A.operation) {b} = {b} := Set.ext fun a =>
      ⟨fun ⟨_, _, hx, he, _⟩ => (Option.some_injective _ he).trans hx, fun ha =>
        ⟨ha ▸ hb.1, a, ha, rfl, ha ▸ hb.2⟩⟩
    simp [h₁, setMultiplicity, labelMap_id, Finset.filter_eq']

/-- The composite. -/
def Hom.comp (f : A.Hom B) (g : B.Hom C) : A.Hom C where
  operation := f.operation ≫ g.operation
  map := f.map ≫ g.map
  place_comp i := by rw [← Category.assoc, labelMap_comp, f.place_comp, g.place_comp]
  multiplicity_eq b hb j := by
    rw [inputsOver_comp, setMultiplicity_inputsOver f.multiplicity_eq
      (fun a ha => inputsBelow_subset (mem_inputsBelow ha))]
    refine Eq.trans (Finset.sum_congr rfl fun i hi => (g.multiplicity_eq b hb i).trans ?_)
      (Finset.sum_fiberwise_of_maps_to (g := labelMap g.operation) (fun i hi =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (labelMap_comp g.operation i).symm.trans
          (Finset.mem_filter.1 hi).2⟩) _)
    refine Finset.sum_congr (Finset.ext fun i' => ?_) fun _ _ => rfl
    rw [Finset.filter_filter, Finset.mem_filter, Finset.mem_filter]
    refine and_congr_right fun _ => ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    rw [labelMap_comp, h]
    exact (Finset.mem_filter.1 hi).2

variable {X : Over (Spec (CommRingCat.of k))} [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]

section

variable (p : ChartedPoint K X) (T : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ)
  {A B C : SpacedSteps.{u, w} p.value}

variable (A) in
/-- **The chain that a cocharacter glues at spaced steps.** -/
def chain : ChainPoint.{u, w} X (hopfGroup k H) :=
  (A.units p).chain T l

/-- The map of chains along a map to a part. -/
def Hom.chain (f : A.Hom B) : ChainPoint.Hom (A.chain p T l) (B.chain p T l) :=
  NodeUnits.hom T l (f.carries_one p)

variable (A) in
/-- The cocycle is trivial between nodes with the same steps. -/
theorem unit_eq_one {n n' : ChainNode A.operation} (h : n.inputs = n'.inputs) :
    (A.units p).unit n n' = 1 := by
  change ∏ j, unitOrOne ((A.functions p).fn j n') ^ (setMultiplicity A.multiplicity n'.inputs j -
    setMultiplicity A.multiplicity n.inputs j) = 1
  exact Finset.prod_eq_one fun j _ => by rw [h, sub_self, zpow_zero]

/-- **Maps of chains along exact maps compose.** -/
theorem Hom.comp_chain (f : A.Hom B) (g : B.Hom C) (h : IsExact f.operation g.operation) :
    ChainPoint.Hom.comp (f.chain p T l) (g.chain p T l) = (f.comp g).chain p T l :=
  NodeUnits.hom_comp T l (f.carries_one p) (g.carries_one p) ((f.comp g).carries_one p) fun n =>
    ((mul_one _).trans ((congrArg _ ((mul_one _).trans ((congrArg _ (A.unit_eq_one p (h n))).trans
      (map_one _)))).trans (map_one _))).symm

end

end SpacedSteps

end SatakeTheory
