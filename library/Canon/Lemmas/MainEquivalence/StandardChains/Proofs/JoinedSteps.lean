import Canon.Lemmas.MainEquivalence.MovingSteps.ChartRatios
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.StandardJoins
import Canon.Lemmas.MainEquivalence.StandardChains.StandardMoves

/-!
# The steps of a standard chain

A standard chain is glued by a cocharacter at equations of the labels of its steps, which may meet.
Each of its steps, taken alone, modifies a bundle by the cocharacter at an equation of its label.

## Main results

* `MainEquivalence.IsStandard.isCocharacterStep`: parts with one step.
* `MainEquivalence.IsStandard.isCocharacterStep_toInputIdentity`: the steps of a join.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory.Hecke SatakeTheory SatakeTheory.LocalHecke
open FactorisationOperation
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {T : HopfAlgebra.BorelTorus k H Λ} {κ : Λ →+ ℤ} {V : X.left.Opens}
  {ρ σ : FactorisationOperation.{u + 1}} {e : Fin ρ.src.index.card → Label ρ → ℤ}
  {he : ∀ a j, e a j ≠ 0 → Reaches ρ a j}

section

variable {R S : CommAlgCat.{u} k} {x : Label ρ → (testScheme R ⟶ X)}
  {y : Label ρ → (testScheme S ⟶ X)} {hx : IsClusterDisjoint X (colour ρ) x}
  (hy : IsClusterDisjoint X (colour ρ) y) (z : LabelFunctions hx) (g : R ⟶ S)
  (hp : ∀ i, y i = testHom g ≫ x i)

omit [Algebra.FiniteType k H] in
/-- The chain of a cocharacter over a larger algebra. -/
theorem exists_unitsHom : ∃ q : ChainPoint.Hom ((z.units e he).chain T κ)
    (((partFunctions hy z (𝟙 ρ) g hp).units e he).chain T κ), q.operation = 𝟙 ρ ∧ q.map = g := by
  have key : ∀ a ∈ heckeInputs ρ, ∀ i, setMultiplicity e (inputsOver (𝟙 ρ) {a}) i =
      ∑ l with labelMap (𝟙 ρ) l = i, e a l := fun a ha i => by
    refine (setMultiplicity_inputsOver_id e ha i).trans (Eq.symm ?_)
    refine Finset.sum_eq_single_of_mem i (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) ?_
    exact fun b hb h => (h (Finset.mem_filter.1 hb).2).elim
  have ha := LabelFunctions.carries_ratioUnit (z := z) (z' := partFunctions hy z (𝟙 ρ) g hp)
    (f := 𝟙 ρ) (φ := g) (hp := hp) (e := e) (he := he) (e' := e) (he' := he) (g := fun _ => 1)
    (fun _ _ => (mul_one _).symm) fun n n' _ j => setMultiplicity_lift_sub key n n' j
  exact ⟨NodeUnits.hom T κ ha, rfl, rfl⟩

end

/-- Standard chains are glued over their own algebra. -/
theorem IsStandard.exists_isIso {w : (localFibre hL ρ).obj} (hw : IsStandard hL T κ e he w) :
    ∃ (R : CommAlgCat.{u} k) (x : Label ρ → (testScheme R ⟶ X))
      (hx : IsClusterDisjoint X (colour ρ) x) (z : LabelFunctions hx)
      (m : ChainPoint.Hom ((z.units e he).chain T κ) w.1.chain), m.operation = eqToHom w.2.symm ∧
        IsIso m.map ∧ (∀ {V : X.left.Opens}, (∀ i, ⊤ ≤ (w.1.chain.points i).left ⁻¹ᵁ V) →
          ∀ i, ⊤ ≤ (x i).left ⁻¹ᵁ V) ∧ ∀ i (n : ChainNode ρ), n.support = {i} →
            n.punctured = ∅ → graphsFunctionsIdeal (n.disc x) = Ideal.span {z.fn i n} := by
  obtain ⟨w, rfl⟩ := w
  obtain ⟨R, x, hx, z, m, hm, hz⟩ := hw
  have hp : ∀ i, w.chain.points i = testHom m.map ≫ x i := fun i =>
    (m.points_eq i).trans (congrArg (fun o => _ ≫ x (labelMap o i)) hm)
  obtain ⟨q, hq, hq'⟩ := exists_unitsHom (T := T) (κ := κ) (e := e) (he := he) w.chain.disjoint z
    m.map hp
  obtain ⟨χ, ⟨h₁, h₂, -⟩, -⟩ := LanglandsSpectral.ChainPoint.existsUnique_factor q m (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (hq.trans hm.symm)) ((Category.comp_id _).trans hq')
  exact ⟨_, _, _, _, χ, h₁, h₂ ▸ inferInstanceAs (IsIso (𝟙 _)), id,
    graphsFunctionsIdeal_partFunctions z (𝟙 _) m.map hp hz⟩

open Classical in
/-- **Each step of a standard chain** modifies a bundle by the cocharacter. -/
theorem IsStandard.isCocharacterStep {w : (localFibre hL ρ).obj} (hw : IsStandard hL T κ e he w)
    (hV : ∀ i, ⊤ ≤ (w.1.chain.points i).left ⁻¹ᵁ V) (hσ : (colour σ).isHecke = true) {o : ρ ⟶ σ}
    {a : Fin σ.src.index.card} (ha : heckeInputs σ = {a}) {j : Label σ} (hj : ∀ i, i = j)
    (hm : ∀ i, setMultiplicity e (inputsOver o {a}) i = if i = labelMap o j then 1 else 0) :
    IsCocharacterStep T κ V ((localTransport hL o).obj w).1.chain := by
  obtain ⟨R, x, hx, z, m, hm', hi, hx', hz⟩ := hw.exists_isIso
  let q := RootedChainPoint.Hom.chain (toImage hL o w)
  have hq : IsIso q.map := isIso_map_toImage hL o w
  have : IsIso (ChainPoint.Hom.comp m q).map := IsIso.comp_isIso (f := m.map) (h := q.map)
  refine isCocharacterStep_of_units z hz e he (hx' hV) (ChainPoint.Hom.comp m q) hσ
    ((localTransport hL o).obj w).2.symm ?_ ha hj hm
  exact (congrArg₂ (· ≫ ·) hm' (operation_toImage hL o w)).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (eqToHom_trans w.2.symm w.2)).trans (Category.id_comp _)))

variable {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z} {c : Fin Z.index.card}
  {e : Fin Y.index.card → Label ⟨Y, Z, f, c⟩ → ℤ}
  {he : ∀ a j, e a j ≠ 0 → Reaches ⟨Y, Z, f, c⟩ a j}

open Classical in
/-- **Each step of a standard chain over a join**, taken alone, modifies a bundle by the
cocharacter. -/
theorem IsStandard.isCocharacterStep_toInputIdentity {w : (localFibre hL ⟨Y, Z, f, c⟩).obj}
    (hw : IsStandard hL T κ e he w) (hV : ∀ i, ⊤ ≤ (w.1.chain.points i).left ⁻¹ᵁ V)
    {a : Fin Y.index.card} (ha : InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some c)
    (hY : (Y.colour a).isHecke = true) {j : Label (colourIdentity Y a)} (hj : ∀ i, i = j)
    (hm : ∀ i, e a i = if i = labelMap (toInputIdentity ha) j then 1 else 0) :
    IsCocharacterStep T κ V ((localTransport hL (toInputIdentity ha)).obj w).1.chain := by
  refine hw.isCocharacterStep hV (σ := colourIdentity Y a) hY (a := a) (Set.ext fun b =>
    ⟨fun h => Option.some_injective _ h.2, fun h => ⟨h ▸ hY, congrArg some h⟩⟩) hj fun i => ?_
  have hs : inputsOver (toInputIdentity ha) {a} = {a} :=
    Set.ext fun b => ⟨fun ⟨_, d, hd, h, _⟩ => (Option.some_injective _ h).trans hd,
      fun h => ⟨h ▸ hY, b, h, rfl, congrArg some h⟩⟩
  refine Eq.trans ?_ (hm i)
  refine (congrArg (fun U : Set (Fin Y.index.card) => setMultiplicity (ρ := ⟨Y, Z, f, c⟩) e U i)
    hs).trans ?_
  exact finsum_mem_singleton (f := fun b => e b i)

end MainEquivalence

end
