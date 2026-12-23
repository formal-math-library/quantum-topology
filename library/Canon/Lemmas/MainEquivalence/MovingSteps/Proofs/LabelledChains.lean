import Canon.Lemmas.MainEquivalence.Commutators.Proofs.LabelledSteps
import Canon.Lemmas.MainEquivalence.MovingSteps.Proofs.PairPoints
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.SignRuns

/-!
# The chains of two steps joined at different labels

Two colours with one label each are joined at different labels.  These operations are the joins of
two steps, so spaced steps for the one are such for the other, with the same chains.

## Main definitions

* `SatakeTheory.MainEquivalence.joinToLabelled`: the comparison of the operations.
* `SatakeTheory.MainEquivalence.joinToLabelledAt`: the comparison of the spaced steps.

## Main results

* `SatakeTheory.MainEquivalence.exists_joinToLabelled`: the comparison of the chains.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement FactorisationOperation
  HopfAlgebra SSet InfinityCat LanglandsSpectral SatakeTheory.LocalHecke
open LanglandsTheory.Hecke (IsMapOver chainBase chainBase_exists_lift chainBase_existsUnique_factor
  forgetObj forgetTransportIso)
open LanglandsTheory.UnitAssociative (steps)
open _root_.MainEquivalence (exists_imageIso)

namespace SatakeTheory.MainEquivalence

/-! ### The operations -/

/-- Two steps as two colours with one label each. -/
def stepsToPair : steps.{w} 2 ⟶ pairColours 0 0 :=
  ofOrder (fun a : Fin 2 => some a) (fun _ _ _ _ => ⟨0, Nat.succ_pos _⟩)
    (fun a : Fin 2 => a.val) Fin.val_injective (fun _ => rfl)
    (fun b : Fin 2 => match b with | 0 => rfl | 1 => rfl) (fun _ _ _ _ _ _ => trivial)
    fun b : Fin 2 => match b with
      | 0 => fun j => ⟨(0 : Fin 2), rfl, j, Subsingleton.elim (α := Fin 1) _ _⟩
      | 1 => fun j => ⟨(1 : Fin 2), rfl, j, Subsingleton.elim (α := Fin 1) _ _⟩

/-- The joins of the two colours at different labels are the joins of the steps. -/
theorem stepsToPair_joinPair (o : Equiv.Perm (Fin 2)) :
    stepsToPair.{w} ≫ joinPair areJointlySurjective_pair o = join (o 0) := by
  have h : join.{w} (o 0) = joinSteps 1 o := by
    have ho : ∀ o : Equiv.Perm (Fin 2), o = Equiv.refl _ ∨ o = Equiv.swap 0 1 := by decide
    obtain rfl | rfl := ho o
    · rfl
    · rfl
  rw [h, ← Category.id_comp (joinSteps 1 o)]
  refine (isOrderedBy_ofOrder _ _ _ _ _ _ _ _).comp_eq_comp_of_total
    (isOrderedBy_ofOrder _ _ _ _ _ _ _ _) (isOrderedBy_of_injective (f := 𝟙 (steps 2))
      (fun _ _ _ h h' => (Option.some_injective _ h).trans (Option.some_injective _ h').symm)
      fun _ => 0) (isOrderedBy_joinSteps 1 o)
    (fun a : Fin 2 => (o a).val) (fun a : Fin 2 => a) (fun a : Fin 2 => a) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
    (fun (a : Fin 2) _ _ _ _ => match a with | 0 => rfl | 1 => rfl) ?_ ?_
  · have h : ∀ (o : Equiv.Perm (Fin 2)) (a a' : Fin 2), (o a).val < (o a').val ↔
      (o a).val < (o a').val ∨ a.val = a'.val ∧ a.val < a'.val := by decide
    exact h o
  · have h : ∀ (o : Equiv.Perm (Fin 2)) (a a' : Fin 2), (o a).val < (o a').val ↔
      (o a).val < (o a').val ∨ a.val = a'.val ∧ 0 < 0 := by decide
    exact h o

/-- A join of two steps as that of two colours at different labels. -/
def joinToLabelled (o : Equiv.Perm (Fin 2)) :
    partAt (join.{w} (o 0)) (0 : Fin 1) ⟶ labelledJoin o :=
  ⟨stepsToPair, 𝟙 _, (congrArg _ (Category.comp_id _)).trans (stepsToPair_joinPair o), rfl⟩

/-- The steps of a join as those of two colours at different labels. -/
def joinToLabelledAt {k : Type u} [Field k] {K R : CommAlgCat.{u} k} {c : K} {τ : Fin 2 → (K ⟶ R)}
    (hτ : SpacedSteps.IsPair c τ) (o : Equiv.Perm (Fin 2)) :
    (SpacedSteps.joinAt.{u, w} hτ (o 0)).Hom (labelledJoinAt hτ o) where
  operation := joinToLabelled o
  map := 𝟙 R
  place_comp _ := Category.comp_id _
  multiplicity_eq (b : Fin 2) hb (j : Fin 2) := by
    refine (setMultiplicity_of_total (f := joinToLabelled o) (fun a : Fin 2 => a)
      (fun _ => rfl) (fun _ => rfl) _ hb j).trans ?_
    have key : ∀ b j : Fin 2, ∑ a : Fin 2 with a = b, (if a = j then (1 : ℤ) else 0) =
      ∑ i : Fin 2 with i = j, if b = i then 1 else 0 := by decide
    exact key b j

/-! ### The chains -/

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- **The joins of two steps** are those of two colours at different labels, with the same
chains. -/
theorem exists_joinToLabelled (o : Equiv.Perm (Fin 2)) :
    ∃ f : partAt (join.{u + 1} (o 0)) (0 : Fin 1) ⟶ labelledJoin o,
      f ≫ joinOutput o = joinToTwo (o 0) ∧
      RootSet.IsComap f (RootSet.comap (joinToStep (o 0) 0) (stepRun 0))
        (LanglandsTheory.inputRun (x := (0 : Fin 2)) ⟨rfl, rfl⟩) ∧
      ∀ {K R : CommAlgCat.{u} k} {p : ChartedPoint K X} {τ : Fin 2 → (K ⟶ R)}
        (hτ : SpacedSteps.IsPair p.value τ) (T : BorelTorus k H Λ) (l : Λ →+ ℤ)
        (y : (localFibre hL (partAt (join.{u + 1} (o 0)) (0 : Fin 1))).obj),
        y.1.chain = (SpacedSteps.joinAt hτ (o 0)).chain p T l →
          Nonempty (forgetObj ((localTransport hL f).obj y) ≅
            ⟨(labelledJoinAt hτ o).chain p T l, rfl⟩) := by
  refine ⟨joinToLabelled o, Operation.Hom.ext (stepsToPair_joinPair o) (Category.comp_id _),
    (carrier_comap_joinToStep _ _ _).trans (Set.ext fun (a : Fin 2) => ⟨fun h =>
      ⟨rfl, a, h, rfl, rfl⟩, fun ⟨_, _, h, h', _⟩ => (Option.some_injective _ h').trans h⟩),
    fun {K R p τ} hτ T l y hy => ?_⟩
  have key {a b c : ChainPoint.{u, u + 1} X (hopfGroup k H)} (e : a = b) (n : b ⟶ c)
      (h : b.algebra = c.algebra) (hn : n.map = eqToHom h) :
      IsMapOver (chainBase k H X) n.operation (eqToHom e ≫ n) := by
    subst e
    rw [eqToHom_refl, Category.id_comp]
    exact ⟨rfl, rfl, h, Prod.ext ((Category.id_comp _).trans (Category.comp_id _)).symm hn⟩
  obtain ⟨t, -⟩ := exists_imageIso (hlift := chainBase_exists_lift)
    (hfac := chainBase_existsUnique_factor) (a := forgetObj y) (b := ⟨_, rfl⟩)
    (key hy ((joinToLabelledAt hτ o).chain p T l) rfl rfl)
  exact ⟨forgetTransportIso (LanglandsTheory.exists_isHomLift_of_leftFibrations hL)
    chainBase_exists_lift chainBase_existsUnique_factor _ y ≪≫ t⟩

end SatakeTheory.MainEquivalence

end
