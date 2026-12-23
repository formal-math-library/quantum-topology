import Canon.Lemmas.SmallIndexSubfactors.FixedPoints.Factor
import Canon.Lemmas.Subfactor.TraceBasic
import Canon.Lemmas.VonNeumann.TraceStarEquiv
import Canon.Subfactor.Index

/-!
# The index of the fixed points of a subgroup over those of the group

For an outer action of a finite group `G` on a factor `R` of type II₁ and a subgroup `S`, the
Galois coordinates give a dual basis of the fixed points of `S` as a module over those of `G`,
and the trace of its idempotent is `[G : S]`.

## Main results

* `SmallIndexSubfactors.jonesIndex_eq_subgroup_index`
* `SmallIndexSubfactors.isIrreducible_and_jonesIndex_of_isFixedPointAlgebra`
-/

open Subfactor

universe u v

namespace SmallIndexSubfactors

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R P Q : VonNeumannAlgebra H} {G : Type v} [Group G]
  {α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)}

/-- **The index is `[G : S]`.** For an outer action of a finite group `G` on a factor of type II₁
the fixed points of a subgroup `S` have Jones index `[G : S]` over those of `G`. -/
theorem jonesIndex_eq_subgroup_index [Finite G] (hα : IsOuterAction R α) (hR : R.IsIIOneFactor)
    {S : Subgroup G} (hP : IsFixedPointAlgebra R α Set.univ P)
    (hQ : IsFixedPointAlgebra R α (S : Set G) Q) :
    VonNeumannAlgebra.jonesIndex P Q = S.index := by
  classical
  have := Fintype.ofFinite G
  have hPQ : P ≤ Q := (isIrreducible_of_isFixedPointAlgebra hα hR hP hQ).1
  have hPf : P.IsIIOneFactor := isIIOneFactor_of_isFixedPointAlgebra hα hR (S := ⊤)
    (by rwa [Subgroup.coe_top])
  obtain ⟨τ, hτ⟩ := hR.2.2
  obtain ⟨n, u, v, huv⟩ := exists_groupCoordinates hα hR
  let s : ℂ := Nat.card S
  have hs : s ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  let b : Fin n → R.toStarSubalgebra := fun i => s⁻¹ • ∑ h : S, α h (u i)
  let f : Fin n → R.toStarSubalgebra → R.toStarSubalgebra := fun i x => ∑ g, α g (x * v i)
  have hexp : ∀ x, (∀ g ∈ S, α g x = x) → ∑ i, f i x * b i = x := fun x hx => by
    have hall : ∑ i, f i x * u i = x := by
      simp only [f, Finset.sum_mul, map_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum, huv]
    calc ∑ i, f i x * b i = s⁻¹ • ∑ h : S, α h (∑ i, f i x * u i) := by
          simp only [b, mul_smul_comm, ← Finset.smul_sum, Finset.mul_sum, map_sum, map_mul]
          rw [Finset.sum_comm]
          exact congrArg _ (Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun i _ => by
            simp only [f, action_sum_univ])
      _ = x := by
          rw [hall, Finset.sum_congr rfl fun (h : S) _ => hx h h.2, Finset.sum_const,
            Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
            inv_mul_cancel₀ hs, one_smul]
  let F : Fin n → (H →L[ℂ] H) → H →L[ℂ] H := fun i x =>
    if hx : x ∈ R then (f i ⟨x, hx⟩ : H →L[ℂ] H) else 0
  have hF : ∀ i (x : R.toStarSubalgebra), F i x = f i x := fun i x => dif_pos x.2
  have hbf : VonNeumannAlgebra.IsDualBasis P Q (fun i => (b i : H →L[ℂ] H)) F := by
    refine ⟨fun i => (hQ.2 (b i)).2 fun g hg => ?_, fun i x hx => ?_, fun i x hx y hy => ?_,
      fun i a ha x hx => ?_, fun x hx => ?_⟩
    · simp only [b, map_smul]
      rw [action_sum_subgroup S (u i) g hg]
    · rw [hF i ⟨x, hQ.1 hx⟩]
      exact (hP.2 _).2 fun g _ => action_sum_univ _ g
    · rw [hF i ⟨x, hQ.1 hx⟩, hF i ⟨y, hQ.1 hy⟩]
      refine (hF i (⟨x, hQ.1 hx⟩ + ⟨y, hQ.1 hy⟩)).trans ?_
      simp only [f, add_mul, map_add, Finset.sum_add_distrib]
      rfl
    · rw [hF i ⟨x, hQ.1 hx⟩]
      refine (hF i (⟨a, hP.1 ha⟩ * ⟨x, hQ.1 hx⟩)).trans ?_
      have hfix : ∀ g, α g ⟨a, hP.1 ha⟩ = ⟨a, hP.1 ha⟩ := fun g =>
        (hP.2 ⟨a, hP.1 ha⟩).1 ha g trivial
      have e : f i (⟨a, hP.1 ha⟩ * ⟨x, hQ.1 hx⟩) = ⟨a, hP.1 ha⟩ * f i ⟨x, hQ.1 hx⟩ := by
        simp only [f, map_mul, hfix, Finset.mul_sum, mul_assoc]
      exact congrArg Subtype.val e
    · have e := congrArg (fun y : R.toStarSubalgebra => (y : H →L[ℂ] H))
        (hexp ⟨x, hQ.1 hx⟩ ((hQ.2 _).1 hx))
      simp only [AddSubmonoidClass.coe_finsetSum] at e
      simp only [hF _ ⟨x, hQ.1 hx⟩]
      simpa using e
  have hinv : ∀ g (x : R.toStarSubalgebra), τ (α g x) = τ x := fun g x =>
    hτ.apply_starAlgEquiv hR.1 hτ (α g) x
  have hmem : ∀ y : R.toStarSubalgebra, (y : H →L[ℂ] H) ∈ R := fun y => y.2
  have hval : ∑ i, τ (F i (b i)) = (Nat.card G : ℂ) * s⁻¹ := by
    calc ∑ i, τ (F i (b i)) = ∑ i, (Nat.card G : ℂ) * τ (b i * v i : R.toStarSubalgebra) :=
          Finset.sum_congr rfl fun i _ => by
            rw [hF, AddSubmonoidClass.coe_finsetSum, hτ.map_sum _ _ fun g _ => hmem _,
              Finset.sum_congr rfl fun g _ => hinv g _, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, Nat.card_eq_fintype_card]
      _ = (Nat.card G : ℂ) * (s⁻¹ * ∑ h : S, ∑ i, τ (α h (u i) * v i : R.toStarSubalgebra)) := by
          simp only [b, smul_mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [SetLike.val_smul, hτ.map_smul _ (hmem _), AddSubmonoidClass.coe_finsetSum,
            hτ.map_sum _ _ fun g _ => hmem _]
      _ = (Nat.card G : ℂ) * s⁻¹ := by
          have key : ∀ h : S, ∑ i, τ (α h (u i) * v i : R.toStarSubalgebra) =
              if h = 1 then 1 else 0 := fun h => by
            have e : ∀ i, τ (α h (u i) * v i : R.toStarSubalgebra) =
                τ (α (h : G)⁻¹ (v i) * u i : R.toStarSubalgebra) := fun i => by
              rw [← hinv (h : G)⁻¹ (α h (u i) * v i), map_mul, ← action_mul_apply,
                inv_mul_cancel, action_one_apply]
              exact hτ.mul_comm (hmem _) (hmem _)
            rw [Finset.sum_congr rfl fun i _ => e i, ← hτ.map_sum _ _ fun i _ => hmem _,
              ← AddSubmonoidClass.coe_finsetSum, huv]
            split_ifs with h1 h2 h2
            · exact hτ.map_one
            · exact absurd (Subtype.ext (inv_eq_one.1 h1)) h2
            · exact absurd (by simp [h2]) h1
            · exact hτ.map_zero
          rw [Finset.sum_congr rfl fun h _ => key h, Finset.sum_ite_eq' Finset.univ (1 : S),
            if_pos (Finset.mem_univ _), mul_one]
  rw [VonNeumannAlgebra.jonesIndex_eq_of_isDualBasis hPQ ⟨τ, hτ.of_le hP.1⟩ hbf S.index,
    ENNReal.ofReal_natCast]
  intro τ' hτ'
  have hmemP : ∀ i, F i (b i) ∈ P := fun i => hbf.2.1 i _ (hbf.1 i)
  rw [Finset.sum_congr rfl fun i _ => (hτ.of_le hP.1).eq_of_isFactor hPf.1 hτ' (hmemP i), hval,
    ← S.index_mul_card]
  push_cast
  rw [mul_assoc, mul_inv_cancel₀ hs, mul_one]

/-- An inclusion `R ^ G ≤ R ^ S` of fixed points as in the definition of group–subgroup subfactors
is an irreducible inclusion of factors of type II₁ of index `[G : S]`. -/
theorem isIrreducible_and_jonesIndex_of_isFixedPointAlgebra [Finite G] (hα : IsOuterAction R α)
    (hR : R.IsIIOneFactor) {S : Subgroup G} (hP : IsFixedPointAlgebra R α Set.univ P)
    (hQ : IsFixedPointAlgebra R α (S : Set G) Q) :
    P.IsIIOneFactor ∧ Q.IsIIOneFactor ∧ IsIrreducible P Q ∧
      VonNeumannAlgebra.jonesIndex P Q = S.index :=
  ⟨isIIOneFactor_of_isFixedPointAlgebra hα hR (S := ⊤) (by rwa [Subgroup.coe_top]),
    isIIOneFactor_of_isFixedPointAlgebra hα hR hQ,
    isIrreducible_of_isFixedPointAlgebra hα hR hP hQ,
    jonesIndex_eq_subgroup_index hα hR hP hQ⟩

end SmallIndexSubfactors
