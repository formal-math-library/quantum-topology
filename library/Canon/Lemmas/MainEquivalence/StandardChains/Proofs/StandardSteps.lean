import Canon.Lemmas.MainEquivalence.Commutators.Proofs.LabelledSteps
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.MemberPoles
import Canon.Lemmas.MainEquivalence.StandardChains.StandardMoves
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.PlacedChains

/-!
# The steps of a standard chain with two steps

A cocharacter glues a chain with two steps, at two images of a point of a curve.  Each of its steps,
taken alone, modifies a bundle by the cocharacter at an equation of its label.

## Main results

* `MainEquivalence.isCocharacterStep_localTransport_iff`, `MainEquivalence.IsCocharacterStep.of_iso`
* `MainEquivalence.exists_isCocharacterStep_toAlone`: members of tuples.
* `MainEquivalence.isCocharacterStep_joinInput`: the steps of a standard chain with two steps.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory.Hecke SatakeTheory SatakeTheory.LocalHecke SatakeTheory.MainEquivalence
open FactorisationOperation

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {T : HopfAlgebra.BorelTorus k H Λ} {κ : Λ →+ ℤ} {V : X.left.Opens}
  {ρ σ : FactorisationOperation.{u + 1}}

/-- **Modifications by a cocharacter do not see transport** that keeps all labels and inputs. -/
theorem isCocharacterStep_localTransport_iff {o : ρ ⟶ σ} (ho : inputsBelow o = heckeInputs ρ)
    (ho' : Function.Surjective (labelMap o))
    (hσ : (FactorisationOperation.colour σ).isHecke = true) (y : (localFibre hL ρ).obj) :
    IsCocharacterStep T κ V ((localTransport hL o).obj y).1.chain ↔
      IsCocharacterStep T κ V y.1.chain := by
  let m := RootedChainPoint.Hom.chain (toImage hL o y)
  have : IsIso m.map := isIso_map_toImage hL o y
  have hm : m.operation = _ := operation_toImage hL o y
  have h₁ : inputsBelow m.operation = heckeInputs y.1.chain.operation := by
    rw [hm]
    exact inputsBelow_conj _ _ ho
  have h₂ : Function.Surjective (labelMap m.operation) := by
    rw [hm]
    exact surjective_labelMap_conj _ _ ho'
  exact ⟨.of_image m h₁ h₂, .image m h₁ h₂
    ((congrArg (fun σ => (FactorisationOperation.colour σ).isHecke = true)
      ((localTransport hL o).obj y).2).mpr hσ)⟩

/-- They do not see isomorphisms. -/
theorem IsCocharacterStep.of_iso {y z : (localFibre hL ρ).obj} (i : y ≅ z)
    (h : IsCocharacterStep T κ V y.1.chain) : IsCocharacterStep T κ V z.1.chain := by
  let m := RootedChainPoint.Hom.chain i.inv.1
  have : IsIso m.map := ((localFibre hL ρ).p.mapIso i).isIso_inv
  have hm : m.operation = eqToHom z.2 ≫ 𝟙 ρ ≫ eqToHom y.2.symm :=
    (fiber_map_fst (RootedChainPoint.toBase k H X) i.inv).trans (by simp)
  have h₁ : inputsBelow m.operation = heckeInputs z.1.chain.operation := by
    rw [hm]
    exact inputsBelow_conj _ _ inputsBelow_id
  have h₂ : Function.Surjective (labelMap m.operation) := by
    rw [hm]
    exact surjective_labelMap_conj _ _ fun i => ⟨i, rfl⟩
  exact .of_image m h₁ h₂ h

/-- **A modification at a member of a tuple** is one at the member alone. -/
theorem exists_isCocharacterStep_toAlone [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) {S : FactorisationOperad.{u + 1}}
    {r : Fin (FactorisationOperad.toFinPtd.obj S).card} (hS : (S.colour r).isHecke = true)
    {w : (localFibre hL (colourIdentity S r)).obj} (hw : IsCocharacterStep T κ V w.1.chain) :
    ∃ b, b.1.chain.algebra = w.1.chain.algebra ∧
      Nonempty ((localTransport hL (toMember S r)).obj b ≅ w) ∧
        IsCocharacterStep T κ V ((localTransport hL (toAlone S r)).obj b).1.chain := by
  have hI : IsBijectivePart (toMember S r) := isBijectivePart_toInputIdentity S r _
  obtain ⟨b, hb, ⟨i⟩⟩ := exists_localTransport_iso hL hH hI w
  have h₁ : IsCocharacterStep T κ V ((localTransport hL (toMember S r)).obj b).1.chain :=
    IsCocharacterStep.of_iso hL (y := w) i.symm hw
  refine ⟨b, hb, ⟨i⟩, (isCocharacterStep_localTransport_iff hL (o := toAlone S r)
    (inputsBelow_toOutputPart _) (fun i => ⟨i, rfl⟩) hS b).2
      ((isCocharacterStep_localTransport_iff hL ?_ hI.bijective_labelMap.2 hS b).1 h₁)⟩
  exact Set.Subset.antisymm inputsBelow_subset fun a ha =>
    ⟨ha.1, a, trivial, rfl, congrArg some (eq_of_positionIndex ha.2)⟩

variable [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {K R : CommAlgCat.{u} k} {p : ChartedPoint K X} {τ : Fin 2 → (K ⟶ R)}
  (hτ : SpacedSteps.IsPair p.value τ) {o : Equiv.Perm (Fin 2)}
  {y : (localFibre hL (labelledJoin.{u + 1} o)).obj}

/-- **Each step of a standard chain with two steps** modifies a bundle by the cocharacter. -/
theorem isCocharacterStep_joinInput (i : forgetObj y ≅ ⟨(labelledJoinAt hτ o).chain p T κ, rfl⟩)
    (a : Fin 2) :
    IsCocharacterStep T κ p.opens ((localTransport hL (joinInput o a)).obj y).1.chain := by
  let A := labelledJoinAt.{u, u + 1} hτ o
  let w := (localTransport hL (joinInput o a)).obj y
  let m := RootedChainPoint.Hom.chain (toImage hL (joinInput o a) y)
  let t : ChainPoint.Hom (((A.functions p).units A.multiplicity A.reaches).chain T κ) w.1.chain :=
    ChainPoint.Hom.comp i.inv.1 m
  have ht : t.operation = joinInput o a ≫ eqToHom w.2.symm :=
    (congrArg₂ (· ≫ ·) (chainFibre_hom_operation i.inv)
      (operation_toImage hL (joinInput o a) y)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (eqToHom_comp_back _ _)).trans (Category.id_comp _)))
  have : IsIso t.map := by
    have h₁ : IsIso m.map := isIso_map_toImage hL (joinInput o a) y
    have h₂ : IsIso (ChainPoint.Hom.map i.inv.1) := ((Functor.Fiber.fiberInclusion ⋙
      chainBase k H X ⋙ CategoryTheory.Prod.snd _ _).mapIso i).isIso_inv
    exact IsIso.comp_isIso (f := ChainPoint.Hom.map i.inv.1) (h := m.map)
  have hs (c : Fin 2) (hc : ((pairColours.{u + 1} 0 0).colour c).isHecke = true) :
      inputsOver (joinInput.{u} o c) {c} = {c} :=
    Set.ext fun b => ⟨fun ⟨_, d, hd, h, _⟩ => (Option.some_injective _ h).trans hd,
      fun h => ⟨h ▸ hc, b, h, rfl, congrArg some h⟩⟩
  have key {j : Label (colourIdentity (pairColours.{u + 1} 0 0) a)}
      (hσ : (FactorisationOperation.colour
        (colourIdentity (pairColours.{u + 1} 0 0) a)).isHecke = true) :=
    isCocharacterStep_of_units (T := T) (κ := κ) (A.functions p) (fun i n hn hn' =>
      graphsFunctionsIdeal_coordinateFunctions _ _ _ _ _ hn hn') A.multiplicity A.reaches
        (A.top_le_points p) t hσ w.2.symm ht (a := a) (Set.ext fun b =>
          ⟨fun h => Option.some_injective _ h.2, fun h => ⟨h ▸ hσ, congrArg some h⟩⟩) (j := j)
  have hm (c i : Fin 2) (hc : ((pairColours.{u + 1} 0 0).colour c).isHecke = true) :
      setMultiplicity A.multiplicity (inputsOver (joinInput.{u} o c) {c}) i =
        if i = c then 1 else 0 := by
    refine (congrArg (fun U => setMultiplicity A.multiplicity U i) (hs c hc)).trans
      ((finsum_mem_singleton (f := fun b => A.multiplicity b i)).trans ?_)
    by_cases h : c = i
    exacts [(if_pos h).trans (if_pos h.symm).symm, (if_neg h).trans (if_neg (Ne.symm h)).symm]
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  · exact key (j := (0 : Fin 1)) rfl (fun i => Subsingleton.elim (α := Fin 1) i 0)
      fun i => hm 0 i rfl
  · exact key (j := (0 : Fin 1)) rfl (fun i => Subsingleton.elim (α := Fin 1) i 0)
      fun i => hm 1 i rfl

end MainEquivalence

end
