import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.FrobeniusStalk
import Canon.StatementNotions.WebsterWilliamson.PointwiseWeights

/-!
# The weights of the stalks of Weil sheaves

## Main definitions

* `WebsterWilliamson.HasStalkWeights V U`: the eigenvalues on the stalks have weights in `U`.
-/

open CategoryTheory Limits

namespace WebsterWilliamson

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {O : Type} [CommRing O] [IsDomain O] [CharZero O]

/-- The eigenvalues of the Frobenius automorphisms on the stalks of the Weil sheaf `V` have weights
in the set `U`. -/
def HasStalkWeights (V : WeilSystem S F O) (U : Set ℤ) : Prop :=
  ∀ (P : GeometricPoint S F) (n : ℕ) (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint), n ≠ 0 →
    ∀ α : AlgebraicClosure (FractionRing O), withEigenvalue α ((frobeniusStalk f).obj V) →
      ∃ u ∈ U, IsWeilNumber (Nat.card k ^ n) u α

variable {V W : WeilSystem S F O} {U : Set ℤ}

theorem isPointwisePure_iff {u : ℤ} : IsPointwisePure V u ↔ HasStalkWeights V {u} := by
  simp only [HasStalkWeights, Set.mem_singleton_iff, exists_eq_left]
  rfl

/-- The weights of the stalks of a direct summand up to isogeny. -/
theorem HasStalkWeights.of_comp_eq (h : HasStalkWeights W U) {i : V ⟶ W} {p : W ⟶ V} {c : ℕ}
    (hc : c ≠ 0) (hip : i ≫ p = c • 𝟙 V) : HasStalkWeights V U := fun P n f hn α hα ↦
  h P n f hn α (withEigenvalue_frobeniusStalk_of_comp_eq f hc hip hα)

theorem HasStalkWeights.of_iso (h : HasStalkWeights W U) (e : V ≅ W) : HasStalkWeights V U :=
  h.of_comp_eq one_ne_zero (e.hom_inv_id.trans (one_smul _ _).symm)

theorem hasStalkWeights_of_isZero (hV : IsZero V) (U : Set ℤ) : HasStalkWeights V U := by
  intro P n f _ α hα
  have : Subsingleton ((frobeniusStalk f).obj V).a :=
    ModuleCat.subsingleton_of_isZero ((stalkLimit P.toPoint).map_isZero hV)
  obtain ⟨v, hv⟩ := hα.exists_hasEigenvector
  exact (hv.2 (Subsingleton.elim _ _)).elim

/-- The stalks of the constant Weil sheaf with the fibre `M` have the weights of `M`. -/
theorem hasStalkWeights_constantSystem {ℓ : ℕ} {M : ModuleCat.{0} O} [Module.Finite O M]
    [IsAdicComplete (Ideal.span {(ℓ : O)}) M] (φ : Aut M)
    (h : ∀ α : AlgebraicClosure (FractionRing O), Module.End.HasEigenvalue
      (LinearMap.baseChange (AlgebraicClosure (FractionRing O)) φ.hom.hom) α →
        ∃ u ∈ U, IsWeilNumber (Nat.card k) u α) :
    HasStalkWeights (Weil.constantSystem S F ((Weil.adicSystem ℓ).mapIso φ)) U := by
  intro P n f hn α hα
  obtain ⟨e⟩ := nonempty_frobeniusStalk_constantSystem_iso (ℓ := ℓ) φ f
  exact exists_isWeilNumber_of_hasEigenvalue_pow h hn (((withEigenvalue α).prop_iff_of_iso e).1 hα)

end WebsterWilliamson
