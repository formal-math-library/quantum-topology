import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.IntegerRing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConstantWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MixedRestrictions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.ConstantStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.StratumSupport
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.SupportSystem

/-!
# The weights of the sections of constant sheaves with support

Every closed substack of the stack of a closed braid has a nonempty open part on which the sections
with support in it of a sum of constant sheaves of the same weight have one weight.

## Main results

* `WebsterWilliamson.exists_hasPointwiseWeights_sum`
-/

open CategoryTheory Limits StatementNotions.WebsterWilliamson DerivedCategory

attribute [local instance] Abelian.hasFiniteBiproducts

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

variable (F) in
/-- In the open part `V` the sections with support in the complement of `U` of the constant sheaves
on the closures of the strata vanish, or they are constant sheaves on the zeros of `Z`. -/
def HasConstantSupport (U V : OpenPart (braidStack w k)) (J : Finset (Fin w.length)) (r : ℕ)
    (Z : Set (SemiInvariant (braidStack w k))) (q : (IntegerRing E)ˣ) : Prop :=
  ∀ (S : Finset (Fin w.length)) (u : (IntegerRing E)ˣ) (d : ℤ),
    let K := (extension F _ V false).obj ((closedPart F _ U true).obj
      (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E))
        (scalarAut _ u) (braidStack.letter w k '' S)))⟦d⟧))
    (¬ S ⊆ J → IsZero K) ∧ (S ⊆ J → Nonempty (K ≅ (extension F _ V false).obj
      (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E))
        (scalarAut _ (q ^ ((J \ S).card + r) * u)) Z))⟦d - 2 * ((J \ S).card + r : ℕ)⟧)))

/-- The weights of the sections of a sum of constant sheaves with support in a closed part, in an
open part where they are constant. -/
theorem HasConstantSupport.hasStalkWeights {U V : OpenPart (braidStack w k)}
    {J : Finset (Fin w.length)} {r : ℕ} {Z : Set (SemiInvariant (braidStack w k))}
    {q : (IntegerRing E)ˣ} (h : HasConstantSupport F U V J r Z q) (hZ : Z.Finite)
    (hq : (q : IntegerRing E) = Nat.card k) {m : ℕ} {S : Fin m → Finset (Fin w.length)}
    {u : Fin m → (IntegerRing E)ˣ} {d : Fin m → ℤ} {v : ℤ}
    {K : Plus (Charts.WeilSheaf (braidStack w k) F (IntegerRing E))}
    (hu : ∀ i, IsWeilNumber (Nat.card k) (v - d i)
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) (u i)))
    (e : Nonempty (K ≅ ⨁ fun i ↦ ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
      (adicQuotients ℓ _) (scalarAut _ (u i)) (braidStack.letter w k '' S i)))⟦d i⟧)) (j : ℤ) :
    HasStalkWeights ((Plus.homologyFunctor _ j).obj ((Weil.closedPart F _ U true ⋙
      (Weil.closedImage F _ U ⋙ Weil.restriction F V _).mapDerivedPlus ⋙
        Weil.extension F _ V false).obj ((toSystem _ F _).mapDerivedPlus.obj K))) {v + j} := by
  obtain ⟨e⟩ := e
  obtain ⟨t⟩ := nonempty_support_toSystem_iso F (IntegerRing E) U V
  let T := toSystem (braidStack w k) F (IntegerRing E)
  have : (closedPart F (IntegerRing E) U true).Additive :=
    inferInstanceAs (Functor.rightDerivedFunctorPlus _).Additive
  have : (extension F (IntegerRing E) V false).Additive :=
    inferInstanceAs (Functor.rightDerivedFunctorPlus _).Additive
  let G := closedPart F (IntegerRing E) U true ⋙ extension F (IntegerRing E) V false ⋙
    T.mapDerivedPlus ⋙ Plus.homologyFunctor _ j
  refine (HasStalkWeights.biproduct fun i ↦ ?_).of_iso
    ((Plus.homologyFunctor _ j).mapIso (t.symm.app K) ≪≫ G.mapIso e ≪≫ G.mapBiproduct _)
  obtain ⟨h₁, h₂⟩ := h (S i) (u i) (d i)
  by_cases hS : S i ⊆ J
  · obtain ⟨e'⟩ := h₂ hS
    have hu' : IsWeilNumber (Nat.card k) (v - d i + 2 * ((J \ S i).card + r : ℕ))
        (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E)))
          (q ^ ((J \ S i).card + r) * u i : (IntegerRing E)ˣ)) := by
      rw [Units.val_mul, Units.val_pow_eq_pow_val, hq, map_mul, map_pow, map_natCast]
      exact isWeilNumber_pow_mul Nat.card_pos (hu i) _
    have h₃ := hasStalkWeights_extension_constant (F := F) hZ hu'
      (d i - 2 * ((J \ S i).card + r : ℕ)) j V
    rw [add_add_sub_cancel, sub_add_cancel] at h₃
    exact h₃.of_iso ((T.mapDerivedPlus ⋙ Plus.homologyFunctor _ j).mapIso e')
  · exact hasStalkWeights_of_isZero
      ((T.mapDerivedPlus ⋙ Plus.homologyFunctor _ j).map_isZero (h₁ hS)) _

variable [NeZero (ℓ : k)] {U : OpenPart (braidStack w k)} (hU : U.1 ≠ ⊤)

include hU

variable (F E) in
/-- Every closed part meets an open part where the sections with support in it of the constant
sheaves on the closures of the strata are constant. -/
theorem exists_hasConstantSupport :
    ∃ (V : OpenPart (braidStack w k)) (J : Finset (Fin w.length)) (r : ℕ)
      (Z : Set (SemiInvariant (braidStack w k))) (q : (IntegerRing E)ˣ), ¬ V.1 ≤ U.1 ∧ Z.Finite ∧
      (q : IntegerRing E) = Nat.card k ∧ HasConstantSupport F U V J r Z q ∧
      ∀ K, ∀ a ∈ J, IsZero ((closedPart F (IntegerRing E) (braidStack.letter w k a).openPart
        true).obj K) → IsZero ((closedPart F _ U true ⋙ extension F _ V false).obj K) := by
  obtain ⟨_, _⟩ := hasFrobeniusForm_padicInt ℓ (IntegerRing E)
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have hq : ((Units.map (algebraMap ℤ_[ℓ] (IntegerRing E)).toMonoidHom (isUnit_natCard k ℓ).unit :
    (IntegerRing E)ˣ) : IntegerRing E) = Nat.card k := by simp
  obtain ⟨V, J, r, Z, hV, hZ, h', h⟩ :=
    braidStack.exists_extension_closedPart_iso (F := F) (ℓ := ℓ) hq hU
  exact ⟨V, J, r, Z, _, hV, hZ, hq, h, h'⟩

/-- In an open part that meets a closed part, the sections of sums of constant sheaves with support
in the closed part have one weight. -/
theorem exists_hasPointwiseWeights_sum :
    ∃ V : OpenPart (braidStack w k), ¬ V.1 ≤ U.1 ∧ ∀ {m : ℕ} {S : Fin m → Finset (Fin w.length)}
      {u : Fin m → (IntegerRing E)ˣ} {d : Fin m → ℤ} {v : ℤ}
      {K : Plus (Charts.WeilSheaf (braidStack w k) F (IntegerRing E))},
      (∀ i, IsWeilNumber (Nat.card k) (v - d i)
        (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) (u i))) →
      Nonempty (K ≅ ⨁ fun i ↦ ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
        (adicQuotients ℓ _) (scalarAut _ (u i)) (braidStack.letter w k '' S i)))⟦d i⟧) →
      ∀ j, HasPointwiseWeights ((Weil.closedPart F _ U true ⋙ Plus.homologyFunctor _ j ⋙
        Weil.closedImage F _ U ⋙ Weil.restriction F V _).obj
          ((toSystem _ F _).mapDerivedPlus.obj K)) {v + j} := by
  obtain ⟨V, J, r, Z, q, hV, hZ, hq, h, -⟩ := exists_hasConstantSupport F E hU
  exact ⟨V, hV, fun hu e j ↦
    hasPointwiseWeights_support_iff.2 ((h.hasStalkWeights hZ hq hu e j).hasPointwiseWeights rfl)⟩

end WebsterWilliamson
