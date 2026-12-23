import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.WeightPart
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.EquivariantExtension

/-!
# The pieces of the complex of a closed braid

With half twists, the graded pieces of the complex of a closed braid are sums of shifted constant
sheaves on the closures of strata, whose Frobenius automorphisms have the right weights.

## Main results

* `WebsterWilliamson.Charts.IsPureSum.exists_iso`, `WebsterWilliamson.exists_isPureSum_wordComplex`
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

/-- The number of the letters in a set that have a property. -/
theorem card_filter_get_le {A : Type*} (w : List A) (p : A → Bool) (S : Finset (Fin w.length)) :
    (S.filter fun a ↦ p (w.get a)).card ≤ w.countP p := by
  have h := (List.nodup_finRange w.length).card_eq_countP (P := fun a ↦ p (w.get a))
  simp_rw [Bool.decide_eq_true] at h
  refine (Finset.card_le_card (Finset.filter_subset_filter _ fun a _ ↦ ?_)).trans
    (h.trans (List.countP_map.symm.trans (congrArg _ (List.map_get_finRange w)))).le
  exact List.mem_toFinset.2 (List.mem_finRange a)

section

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] {O : Type} [CommRing O] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O]

/-- The twisted extension of scalars of a sum of constant sheaves. -/
theorem exists_twistedExtension_iso [Algebra.IsAlgebraic k F] {m : ℕ}
    {S : Fin m → Finset (Fin w.length)} {b : Fin m → ℤ} {E : WeilComplex (braidStack w k) F ℓ}
    (e : Nonempty (E ≅ ⨁ fun i ↦ constantOn F ℓ (S i) (b i))) {r : Oˣ}
    (hr : (r ^ 2 : O) = Nat.card k) (a : ℤ) :
    ∃ u : Fin m → Oˣ, (∀ i, u i = r ^ (2 * b i + a)) ∧
      Nonempty ((twistedExtension (braidStack w k) F ℤ_[ℓ] (r ^ a)).mapDerivedPlus.obj E ≅
        ⨁ fun i ↦ ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O)
          (scalarAut _ (u i)) (braidStack.letter w k '' S i)))⟦(w.length - (S i).card : ℤ)⟧) := by
  obtain ⟨e⟩ := e
  obtain ⟨u, hu⟩ : ∃ u : Fin m → Oˣ, ∀ i, u i = r ^ (2 * b i + a) := ⟨_, fun _ ↦ rfl⟩
  have hq : Units.map (algebraMap ℤ_[ℓ] O).toMonoidHom (isUnit_natCard k ℓ).unit = r ^ 2 :=
    Units.ext ((map_natCast (algebraMap ℤ_[ℓ] O) _).trans hr.symm)
  have key (i : Fin m) := nonempty_mapDerivedPlus_constantSheaf_iso F ℓ (r ^ a)
    (braidStack.letter w k '' S i) (-b i) (v := u i) (by
      rw [map_zpow, hq, neg_neg, ← zpow_natCast, ← zpow_mul, ← zpow_add, hu, add_comm]
      rfl)
  let T := (twistedExtension (braidStack w k) F ℤ_[ℓ] (r ^ a)).mapDerivedPlus
  exact ⟨u, hu, ⟨T.mapIso e ≪≫ T.mapBiproduct _ ≪≫ biproduct.mapIso fun i ↦
    (T.commShiftIso _).app _ ≪≫ (shiftFunctor _ _).mapIso (key i).some⟩⟩

variable [IsAlgClosure k F] [IsDomain O] [CharZero O] {r : Oˣ}
  (hr : (r ^ 2 : O) = Nat.card k)

include hr

/-- With half twists, the complexes that are pure of weight `v` are sums of shifted constant sheaves
whose Frobenius automorphisms have the right weights. -/
theorem Charts.IsPureSum.exists_iso {v : ℤ} {E : WeilComplex (braidStack w k) F ℓ}
    (hE : IsPureSum v E) :
    ∃ (m : ℕ) (S : Fin m → Finset (Fin w.length)) (u : Fin m → Oˣ),
      (∀ i, IsWeilNumber (Nat.card k) (v - (w.length - (S i).card))
        (algebraMap O (AlgebraicClosure (FractionRing O)) (u i))) ∧
      Nonempty ((twistedExtension _ F ℤ_[ℓ] (r ^ (-w.length : ℤ))).mapDerivedPlus.obj E ≅
        ⨁ fun i ↦ ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O)
          (scalarAut _ (u i)) (braidStack.letter w k '' S i)))⟦(w.length - (S i).card : ℤ)⟧) := by
  obtain ⟨m, S, b, h, e⟩ := hE
  obtain ⟨u, hu, e'⟩ := exists_twistedExtension_iso e hr (-w.length)
  refine ⟨m, S, u, fun i ↦ ?_, e'⟩
  have : v - (w.length - (S i).card) = 2 * b i + -w.length := by rw [← h i]; ring
  rw [hu, this]
  exact isWeilNumber_algebraMap_zpow _ hr _

end

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]

/-- The numbers of the signs bound the weights of the pieces of the weight filtration. -/
theorem exists_isPureSum_wordComplex (p : ℤ) :
    ∃ v ∈ Set.Icc (-(w.countP (!·.2)) : ℤ) (w.countP (·.2)),
      IsPureSum v ((((wordComplex w F ℓ (k := k)).X p)⟦(w.length : ℤ)⟧)⟦-p⟧) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨_ | r, S, h, e⟩ := exists_wordComplex_iso (hasPurity w k F ℓ) p
  · exact ⟨0, by simp, 0, S, _, fun i ↦ i.elim0, e⟩
  · refine ⟨-p, ?_, isPureSum_wordComplex (hasPurity w k F ℓ) p⟩
    have h₁ := card_filter_get_le w (·.2) (S 0)
    have h₂ := card_filter_get_le w (!·.2) (S 0)
    have h₃ := (S 0).card_filter_add_card_filter_not fun a ↦ (w.get a).2
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_true] at h₂ h₃
    have := h 0
    exact ⟨by lia, by lia⟩

end WebsterWilliamson
