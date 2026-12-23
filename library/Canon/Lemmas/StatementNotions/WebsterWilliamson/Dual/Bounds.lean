import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.SumStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.RationalComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.WeightUniqueness

/-!
# The dual of a sum of constant sheaves on the strata

Let a sum of shifted constant sheaves on the closures of strata be perverse after a shift, and pure.
The shift gives the highest degree where the dual of the sum has stalks, and the weights of these
stalks are those of the dual.

## Main results

* `WebsterWilliamson.Charts.IsPerverse.eq_of_shift`: the shift that makes a complex perverse.
* `WebsterWilliamson.HasDualBounds.of_isConstantPure`
-/

open CategoryTheory DerivedCategory Limits StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

open Charts QuotientStack

section

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]

/-- An object is zero if it has no maps but zero to itself. -/
theorem isZero_of_shift_zero {K : C} (h : ∀ f : K ⟶ K⟦(0 : ℤ)⟧, f = 0) : IsZero K :=
  (IsZero.iff_id_eq_zero _).2 ((cancel_mono ((shiftFunctorZero _ ℤ).inv.app _)).1
    ((h _).trans zero_comp.symm))

/-- The shift of a sum of shifted objects. -/
theorem nonempty_shift_biproduct_iso [∀ n : ℤ, (shiftFunctor C n).Additive] [HasFiniteBiproducts C]
    {m : ℕ} {X : Fin m → C} {t t' : Fin m → ℤ} {K L : C} {a : ℤ} (h : ∀ i, t i + a = t' i)
    (e : L ≅ K⟦a⟧) (e' : Nonempty (K ≅ ⨁ fun i ↦ (X i)⟦t i⟧)) :
    Nonempty (L ≅ ⨁ fun i ↦ (X i)⟦t' i⟧) := by
  obtain ⟨e'⟩ := e'
  exact ⟨e ≪≫ (shiftFunctor _ a).mapIso e' ≪≫ (shiftFunctor _ a).mapBiproduct _ ≪≫
    biproduct.mapIso fun i ↦ (shiftFunctorAdd' _ _ a _ (h i)).symm.app _⟩

end

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E] {d v : ℤ}
  {K : Charts.RationalComplex (braidStack w k) F E}

/-- A complex that is not zero is perverse after one shift only. -/
theorem Charts.IsPerverse.eq_of_shift {a b : ℤ} (ha : IsPerverse (K⟦a⟧)) (hb : IsPerverse (K⟦b⟧))
    (hK : ¬ IsZero K) : a = b := by
  have key {a b : ℤ} (ha : IsPerverse (K⟦a⟧)) (hb : IsPerverse (K⟦b⟧)) : b ≤ a := by
    by_contra! h
    exact hK (isZero_of_shift_zero (ha.eq_zero_of_shift hb (by omega)))
  exact (key hb ha).antisymm (key ha hb)

/-- The shift that makes a sum of constant sheaves on the closures of strata perverse. -/
theorem isPerverse_of_sum {m : ℕ} {S : Fin m → Finset (Fin w.length)}
    {u : Fin m → (IntegerRing E)ˣ} {c : ℤ}
    (h : HasLattice (fun L ↦ Nonempty (L ≅ ⨁ fun i ↦ ((Plus.singleFunctor _ 0).obj
      (locallyConstantSheaf F (adicQuotients ℓ _) (scalarAut _ (u i))
        (braidStack.letter w k '' S i)))⟦(c - (S i).card : ℤ)⟧)) K) :
    IsPerverse (K⟦(w.length * (n + 2) + n - c : ℤ)⟧) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨X, hX, ⟨r⟩⟩ := hasLattice_iff.1 (h.shift (w.length - c) fun L L' e h ↦
    nonempty_shift_biproduct_iso (t' := fun i ↦ w.length - (S i).card) (fun i ↦ by omega) e h)
  refine IsPerverse.prop_of_iso ((shiftFunctorAdd' _ (w.length - c : ℤ) (w.length * (n + 1) + n)
    _ (by ring)).symm.app K) ?_
  have h₁ (J) : (stratumPart J false X.obj).IsLE (J.card - w.length) := isLE_stratumPart_of_sum J hX
  have h₂ (J) : (stratumPart J true X.obj).IsGE (J.card - w.length) := isGE_stratumPart_of_sum J hX
  exact (HasLattice _).prop_of_retract
    (r.map (shiftFunctor (RationalComplex (braidStack w k) F E) (w.length * (n + 1) + n : ℤ)))
      (isPerverse_shift_of_strata X.property (strataComplex_of_sum hX) fun J ↦ ⟨h₁ J, h₂ J⟩)

variable {J : GeometricPoint (braidStack w k) F → Finset (Fin w.length)}
  (hJ : ∀ P a, P.point ∈ (braidStack.openCell w k a).1 F ↔ a ∉ J P)
  {Ψ : Charts.RationalComplex (braidStack w k) F E ⥤ Weil.RationalComplex (braidStack w k) F E}
  [Ψ.Full] [Ψ.Faithful] (i : Nonempty (Charts.ofLattice _ F E ⋙ Ψ ≅
    toSystemComplex _ F E ⋙ Weil.ofLattice _ F E))

include hJ i

/-- The stalks of the dual of a sum of constant sheaves on the closures of strata. -/
theorem HasDualBounds.of_isConstantPure (h : Charts.IsConstantPure v K)
    (h' : Charts.IsPerverse (K⟦d⟧)) (P : GeometricPoint (braidStack w k) F) :
    HasDualBounds P (w.length * (n + 2) + n + (J P).card - d) v (Ψ.obj K) := by
  obtain ⟨i⟩ := i
  obtain ⟨X, ⟨m, S, u, c, hu, e⟩, ⟨r⟩⟩ := hasLattice_iff.1 h
  let s : Retract (Ψ.obj K) ((Weil.ofLattice _ F E).obj ((toSystemComplex _ F E).obj X)) :=
    (r.map Ψ).trans (.ofIso (i.app X))
  have key {q : ℕ} (φ : frobeniusPoint^[q] P.toPoint ≅ P.toPoint) (j : ℤ) :=
    prop_largeDual (A := IsKilledBy _) s φ (isKilledBy_dualStalk_sum φ hu e j)
  refine ⟨fun {q} φ {j} hj ↦ ?_, fun {q} φ hq j ↦ ?_⟩
  · by_cases hK : IsZero K
    · exact ((toLarge _ F E ⋙ largeDual E φ j).map_isZero ((IsZero.iff_id_eq_zero _).2
        ((Functor.FullyFaithful.ofFullyFaithful Ψ).homEquiv.symm.injective
          (hK.eq_of_src _ _)))).unop
    · obtain rfl := h'.eq_of_shift (isPerverse_of_sum (hasLattice_iff.2 ⟨X, e, ⟨r⟩⟩)) hK
      obtain ⟨p, hp, h₁, h₂⟩ := key φ j
      refine IsKilledBy.isZero ⟨p, hp, fun α hα ↦ ?_, h₂⟩
      obtain ⟨-, l, h₃, h₄⟩ := h₁ α hα
      have := Finset.card_le_card fun a ha ↦ not_not.1 ((hJ P a).not.1 (h₄ a ha))
      omega
  · obtain ⟨p, hp, h₁, h₂⟩ := key φ j
    exact ⟨p, hp, fun α hα ↦ ⟨_, le_rfl, (h₁ α hα).1 hq⟩, h₂⟩

end WebsterWilliamson
