import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.WeilRoots
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.DualHomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.StratumDual
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.TorsionWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.SumWeights

/-!
# The weights of the dual of a sum of constant sheaves on the strata

The dual of a constant sheaf of rank one on the closure of a stratum is, up to torsion, a part of a
shifted constant sheaf. So the dual of a sum of such sheaves that is pure of weight `v` has weights
at most `-v`.

## Main results

* `WebsterWilliamson.embedsUpTo_dualHomology_constant`
* `WebsterWilliamson.hasPointwiseWeights_dualHomology_sum`
-/

open CategoryTheory DerivedCategory Limits Opposite StatementNotions.WebsterWilliamson

attribute [local instance] Abelian.hasFiniteBiproducts

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

/-- The weight of the inverse of a unit, times a power of `q`. -/
theorem isWeilNumber_inv_mul_pow {O K : Type} [CommRing O] [Field K] [CharZero K] [IsAlgClosed K]
    [Algebra O K] {p : ℕ} (hp : 0 < p) {q u : Oˣ} (hq : (q : O) = p) {v : ℤ}
    (hu : IsWeilNumber p v (algebraMap O K u)) (c : ℕ) :
    IsWeilNumber p (2 * c - v) (algebraMap O K (u⁻¹ * q ^ c : Oˣ)) := by
  have h := isWeilNumber_pow_mul hp (isWeilNumber_inv hu) c
  rw [← map_units_inv, mul_comm (_ ^ c)] at h
  rwa [Units.val_mul, Units.val_pow_eq_pow_val, hq, map_mul, map_pow, map_natCast, sub_eq_neg_add]

/-- A contravariant functor on a direct sum. -/
theorem sum_map_op_comp_map_op {C B : Type*} [Category* C] [Category* B] [Preadditive C]
    [Preadditive B] (G : Cᵒᵖ ⥤ B) [G.Additive] {ι : Type} [Fintype ι] {K : C} {X : ι → C}
    [HasBiproduct X] (e : K ≅ ⨁ X) :
    ∑ i, G.map (biproduct.ι X i ≫ e.inv).op ≫ G.map (e.hom ≫ biproduct.π X i).op =
      𝟙 (G.obj (op K)) := by
  have h : ∑ i, (e.hom ≫ biproduct.π X i) ≫ biproduct.ι X i ≫ e.inv = 𝟙 K := by
    have h := congr(e.hom ≫ $(biproduct.total (f := X)) ≫ e.inv)
    rw [Preadditive.sum_comp, Preadditive.comp_sum, Category.id_comp, e.hom_inv_id] at h
    simpa using h
  rw [← G.map_id, ← op_id, ← h, op_sum, G.map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (G.map_comp _ _).symm

/-- The weights of a direct sum, in terms of the maps to and from the summands. -/
theorem HasStalkWeights.of_total {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type}
    [Field F] [Algebra k F] [IsAlgClosure k F] {O : Type} [CommRing O] [IsDomain O] [CharZero O]
    {U : Set ℤ} {ι : Type} [Fintype ι] {V : WeilSystem S F O} {Y : ι → WeilSystem S F O}
    (p : ∀ i, V ⟶ Y i) (q : ∀ i, Y i ⟶ V) (h : ∑ i, p i ≫ q i = 𝟙 V)
    (hY : ∀ i, HasStalkWeights (Y i) U) : HasStalkWeights V U := by
  intro P n f hn α hα
  obtain ⟨i, hi⟩ := exists_withEigenvalue_of_total (fun i ↦ (frobeniusStalk f).map (p i))
    (fun i ↦ (stalkLimit P.toPoint).map (q i)) (by
      refine Eq.trans ?_ ((stalkLimit P.toPoint).map_id V)
      rw [← h, Functor.map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ ((stalkLimit P.toPoint).map_comp _ _).symm) hα
  exact hY i P n f hn α hi

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

variable (F) in
/-- Up to torsion, the dual of the constant sheaf on the closure of a stratum is a part of a
constant sheaf. -/
theorem embedsUpTo_dualHomology_constant {q : (IntegerRing E)ˣ}
    (hq : (q : IntegerRing E) = Nat.card k) (S : Finset (Fin w.length)) (u : (IntegerRing E)ˣ)
    (j : ℤ) : EmbedsUpTo (ℓ : IntegerRing E)
      ((Weil.dualHomology (braidStack w k) F (IntegerRing E) ℓ j).obj
        (op ((toSystem _ F _).mapDerivedPlus.obj ((Plus.singleFunctor _ 0).obj
          (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u)
            (braidStack.letter w k '' S))))))
      ((Plus.homologyFunctor _ 0).obj ((toSystem _ F _).mapDerivedPlus.obj
        (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E))
          (scalarAut _ (u⁻¹ * q ^ S.card)) (braidStack.letter w k '' S)))⟦j - 2 * S.card⟧))) := by
  obtain ⟨_, _⟩ := hasFrobeniusForm_padicInt ℓ (IntegerRing E)
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨b⟩ := Weil.nonempty_toSystem_dualHomology_iso (S := braidStack w k) (F := F)
    (R := IntegerRing E) (ℓ := ℓ) (j := j)
  obtain ⟨e⟩ := nonempty_dual_constantValues_iso (F := F) (ℓ := ℓ) hq S u j
  exact ((embedsUpTo_dual_constantValues (F := F) (ℓ := ℓ) u (braidStack.letter w k '' S) j).map
    (toSystem (braidStack w k) F (IntegerRing E))).of_iso (b.app _) ((toSystem _ F _).mapIso e ≪≫
      ((toSystem _ F _).mapDerivedPlusHomologyIso 0).symm.app _)

section

variable (S : Finset (Fin w.length)) {u : (IntegerRing E)ˣ} {v : ℤ}
  (hu : IsWeilNumber (Nat.card k) v
    (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u)) (j : ℤ)

include hu

/-- The weights of the dual of a constant sheaf on the closure of a stratum. -/
theorem hasStalkWeights_dualHomology_constant :
    HasStalkWeights ((Weil.dualHomology (braidStack w k) F (IntegerRing E) ℓ j).obj
      (op ((toSystem _ F _).mapDerivedPlus.obj ((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u)
          (braidStack.letter w k '' S)))))) {j - v} := by
  have hq : (Units.map (algebraMap ℤ_[ℓ] (IntegerRing E)).toMonoidHom (isUnit_natCard k ℓ).unit :
    IntegerRing E) = Nat.card k := by simp
  have h := hasStalkWeights_constant (F := F) (S.finite_toSet.image (braidStack.letter w k))
    (isWeilNumber_inv_mul_pow Nat.card_pos hq hu S.card) (j - 2 * S.card) 0
  rw [show (2 * S.card - v + (j - 2 * S.card) + 0 : ℤ) = j - v by ring] at h
  exact h.of_embedsUpTo (NeZero.ne ℓ) (embedsUpTo_dualHomology_constant F hq S u j)

/-- The weights of the dual of a shifted constant sheaf on the closure of a stratum. -/
theorem hasStalkWeights_dualHomology_shift (d : ℤ) :
    HasStalkWeights ((Weil.dualHomology (braidStack w k) F (IntegerRing E) ℓ j).obj
      (op ((toSystem _ F _).mapDerivedPlus.obj (((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u)
          (braidStack.letter w k '' S)))⟦d⟧)))) {j - (v + d)} := by
  obtain ⟨e⟩ := Weil.nonempty_shift_dualHomology_iso (S := braidStack w k) (F := F)
    (R := IntegerRing E) (ℓ := ℓ) (sub_add_cancel j d)
  have h := hasStalkWeights_dualHomology_constant (F := F) (ℓ := ℓ) S hu (j - d)
  rw [sub_sub, add_comm d] at h
  exact h.of_iso ((Weil.dualHomology (braidStack w k) F (IntegerRing E) ℓ j).mapIso
    (((toSystem _ F _).mapDerivedPlus.commShiftIso d).symm.app _).op ≪≫ e.app _)

end

/-- The dual of a sum of shifted constant sheaves on the closures of the strata that is pure of
weight `v` has weights at most `-v`. -/
theorem hasPointwiseWeights_dualHomology_sum {m : ℕ} {S : Fin m → Finset (Fin w.length)}
    {u : Fin m → (IntegerRing E)ˣ} {d : Fin m → ℤ} {v : ℤ}
    {K : Plus (WeilSheaf (braidStack w k) F (IntegerRing E))}
    (hu : ∀ i, IsWeilNumber (Nat.card k) (v - d i)
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) (u i)))
    (e : Nonempty (K ≅ ⨁ fun i ↦ ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
      (adicQuotients ℓ _) (scalarAut _ (u i)) (braidStack.letter w k '' S i)))⟦d i⟧)) (j : ℤ) :
    HasPointwiseWeights ((Weil.dualHomology _ F _ ℓ j).obj
      (.op ((toSystem _ F _).mapDerivedPlus.obj K))) (Set.Iic (-v + j)) := by
  obtain ⟨e⟩ := e
  let X (i : Fin m) := ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
      (adicQuotients ℓ (IntegerRing E)) (scalarAut _ (u i)) (braidStack.letter w k '' S i)))⟦d i⟧
  let G := (toSystem (braidStack w k) F (IntegerRing E)).mapDerivedPlus.op ⋙
    Weil.dualHomology _ F _ ℓ j
  refine HasStalkWeights.hasPointwiseWeights (u := j - v) (HasStalkWeights.of_total
    (fun i ↦ G.map (biproduct.ι X i ≫ e.inv).op) (fun i ↦ G.map (e.hom ≫ biproduct.π X i).op) ?_
      fun i ↦ ?_) (by simp [neg_add_eq_sub])
  · exact sum_map_op_comp_map_op G e
  · have h := hasStalkWeights_dualHomology_shift (F := F) (ℓ := ℓ) (S i) (hu i) j (d i)
    rw [sub_add_cancel] at h
    exact h

end WebsterWilliamson
