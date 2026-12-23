/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.ModuleRelations
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.PairingRank
import Canon.QuantumGroup.HernandezLeclerc.Category

/-!
# ℓ-weight spaces in the truncation of a simple module of `C_1`

For a simply laced datum with a bipartition let `c k = q ^ (ξ k + 1)`.  The ℓ-weight space of
`m ∏ A (k, c k)^(-β k)` in a simple module with highest monomial `m` has the dimension of the rank
of `pairingValue` for any order of the variables in which the nodes off `I₀` come first.

## Main definitions

* `QuantumGroup.QuantumAffine.truncationPoint`: the points `c k`.

## Main statements

* `QuantumGroup.QuantumAffine.finrank_lWeightSpace_eq_pairingRank`.
-/

open Module
open scoped Polynomial

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type}

/-- The point `q ^ (ξ k + 1)` of the node `k`, for the height `ξ` of a bipartition. -/
def truncationPoint [DecidableEq I] (q : ℂˣ) (I₀ : Finset I) (k : I) : ℂˣ :=
  q ^ (bipartiteHeight I₀ k + 1)

variable [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- An edge of the diagram between the two parts: the points do not differ by the degree of the
exchange in the direction from `I₀`. -/
theorem truncationPoint_ne (hq : ¬ IsOfFinOrder q) (hC : C.IsFiniteType) (hd : C.IsSymmetric)
    {I₀ : Finset I} {a b : I} (ha : a ∈ I₀) (hb : b ∉ I₀) (h : C.cartan a b < 0) :
    (truncationPoint q I₀ a : ℂ) ≠
        ((q ^ (-((C.d a : ℤ) * C.cartan a b)) : ℂˣ) : ℂ) * truncationPoint q I₀ b ∧
      (truncationPoint q I₀ b : ℂ) ≠
        ((q⁻¹ ^ (-((C.d b : ℤ) * C.cartan b a)) : ℂˣ) : ℂ) * truncationPoint q I₀ a := by
  have hab : a ≠ b := fun he => hb (he ▸ ha)
  have h1 := neg_one_le_cartan_of_isSymmetric hC hd hab
  have hsym := C.symm a b
  rw [hd a, hd b, Nat.cast_one, one_mul, one_mul] at hsym
  have hab' : C.cartan a b = -1 := by omega
  have hinj := injective_zpow_iff_not_isOfFinOrder.mpr hq
  refine ⟨fun he => ?_, fun he => ?_⟩
  · rw [← Units.val_mul] at he
    have he' := Units.ext he
    simp only [truncationPoint, bipartiteHeight, if_pos ha, if_neg hb, hd a, hab', ← zpow_add] at he'
    have := hinj he'
    simp at this
  · rw [← Units.val_mul] at he
    have he' := Units.ext he
    simp only [truncationPoint, bipartiteHeight, if_pos ha, if_neg hb, hd b, ← hsym, hab', inv_zpow',
      ← zpow_add] at he'
    have := hinj he'
    simp at this

/-- The number of variables of a node in a list of all of them. -/
theorem count_map_fst {β : I → ℕ} {l : List (Σ k, Fin (β k))} (hl : l.Nodup) (hmem : ∀ b, b ∈ l)
    (i : I) : (l.map Sigma.fst).count i = β i := by
  have hu : l.toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun b => List.mem_toFinset.mpr (hmem b)
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hl.filter _), List.toFinset_filter, hu]
  rw [show (Finset.univ.filter fun b : Σ k, Fin (β k) => ((· == i) ∘ Sigma.fst) b = true) =
      (Finset.univ : Finset (Fin (β i))).map (Function.Embedding.sigmaMk i) from ?_]
  · simp
  · ext ⟨k, a⟩
    constructor
    · intro h
      obtain rfl : k = i := by simpa using h
      simp
    · intro h
      obtain ⟨a', -, ha'⟩ := Finset.mem_map.1 h
      obtain rfl := congrArg Sigma.fst ha'
      simp

/-- **ℓ-weight spaces of a truncation as ranks.** -/
theorem finrank_lWeightSpace_eq_pairingRank (hC : C.IsFiniteType) (hd : C.IsSymmetric)
    {I₀ : Finset I} (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q)
    (L : TypeOneModule C q) [IsSimpleModule (QuantumAffine C q) L] {m : I × ℂˣ →₀ ℤ}
    (hm : HasTopMonomial C q (qCharacter C q L) m) (β : I → ℕ) {D : I → ℂ[X]}
    (hD : ∀ i, (D i).eval (truncationPoint q I₀ i : ℂ) ≠ 0) (M : ℕ)
    {l : List (Σ k, Fin (β k))} (hl : l.Nodup) (hmem : ∀ b, b ∈ l)
    (hord : (l.map Sigma.fst).Pairwise fun b a => a ∉ I₀ → b ∉ I₀) :
    ∃ eM eP : I → ℂ[X],
      (∀ i, D i ∣ eM i ∧
        (Polynomial.X - Polynomial.C (truncationPoint q I₀ i : ℂ)) ^ M ∣ eM i - 1) ∧
      (∀ i, D i ∣ eP i ∧
        (Polynomial.X - Polynomial.C (truncationPoint q I₀ i : ℂ)) ^ M ∣ eP i - 1) ∧
      finrank ℂ (lWeightSpace C q L
          (m - ∑ k, β k • aExponent C q k (truncationPoint q I₀ k))) =
        finrank ℂ (LinearMap.range (LinearMap.pi fun Ps : (Σ k, Fin (β k)) → ℂ[X] =>
          pairingValue Sigma.fst (LoopAction.exchangeDegree (fun i j => C.cartan i j) C.d q)
              (fun i => PowerSeries.mk fun k => monomialEigen C.d q m (.inl (i, k)))
              (fun i => monomialEigen C.d q m (.inr (i, 0)))
              (fun i => ((q : ℂ) ^ C.d i - ((q : ℂ) ^ C.d i)⁻¹)⁻¹)
              (l.map fun b => (b.1, eP b.1 * Ps b)) l ∘ₗ
            LinearMap.mulLeft ℂ (LoopAction.listProjector Sigma.fst eM l))) := by
  set hq1 := qPow_sub_inv_ne_zero (C := C) hq
  set A := loopAction C q L L.typeOne.1 hq1
  set c := truncationPoint q I₀
  obtain ⟨v, hv0, hvp, hv⟩ := exists_highest_of_hasTopMonomial hC hq L hm
  choose eM heM hDM hMM using fun i => A.exists_isProjectorAt i (c i : ℂ) (hD i) M
  choose eP heP hDP hMP using fun i => A.swap.exists_isProjectorAt i (c i : ℂ) (hD i) M
  refine ⟨eM, eP, fun i => ⟨hDM i, hMM i⟩, fun i => ⟨hDP i, hMP i⟩, ?_⟩
  have hq' : ¬ IsOfFinOrder q⁻¹ := fun h => hq (by simpa using h.inv)
  have hown := fun i =>
    LoopAction.ownDegree_mul_self_ne_one (C := fun i j => C.cartan i j) C.cartan_diag C.d_pos hq i
  have hown' := fun i =>
    LoopAction.ownDegree_mul_self_ne_one (C := fun i j => C.cartan i j) C.cartan_diag C.d_pos hq' i
  obtain ⟨hx, hx'⟩ := hasCurrentExchange_loopAction (V := (L : Type)) L.typeOne.1 hq1
  -- a later node may change places with an earlier one
  have hpair : ∀ b a, (a ∉ I₀ → b ∉ I₀) →
      (a = b ∨ A.Movable eM a b) ∧ (a = b ∨ A.swap.Movable eP b a) := by
    intro b a hab
    by_cases he : a = b
    · exact ⟨Or.inl he, Or.inl he⟩
    rcases eq_or_lt_of_le (C.cartan_nonpos a b he) with h0 | hlt
    · have hsym := C.symm a b
      rw [hd a, hd b, Nat.cast_one, one_mul, one_mul] at hsym
      exact ⟨Or.inr (A.movable_of_commute (hown a) (hown b)
          (commute_lsmul_x_of_cartan_eq_zero (-1) he h0) eM),
        Or.inr (A.swap.movable_of_commute (hown' b) (hown' a)
          (commute_lsmul_x_of_cartan_eq_zero 1 (Ne.symm he) (hsym ▸ h0)) eP)⟩
    · have ha : a ∈ I₀ := by
        by_contra ha
        exact hab ha (by by_contra hb; exact ha ((hI₀ a b hlt).mpr hb))
      have hb : b ∉ I₀ := (hI₀ a b hlt).mp ha
      obtain ⟨h1, h2⟩ := truncationPoint_ne hq hC hd ha hb hlt
      exact ⟨Or.inr (A.movable_of_exchange hx (c := fun i => (c i : ℂ)) (hown a) (hown b) (heM a)
          (heM b) h1),
        Or.inr (A.swap.movable_of_exchange hx' (c := fun i => (c i : ℂ)) (hown' b) (hown' a) (heP b)
          (heP a) h2)⟩
  have h := A.finrank_truncSpace (m := m) (c := c) (v := v) Sigma.fst C.cartan_diag C.cartan_nonpos
    C.d_pos hq hC.shortStrings hv hv0 hvp (isSimple_loopAction L.typeOne.1 hq1)
    (isFull_loopAction L.typeOne.1 hq1) heM heP hl (hord.imp fun hab => (hpair _ _ hab).1)
    (hord.imp fun hab => (hpair _ _ hab).2)
  rw [show (fun i => (l.map Sigma.fst).count i) = β from funext (count_map_fst hl hmem)] at h
  refine Eq.trans ?_ h
  have hsum : rootSum (fun i j => C.cartan i j) C.d q (LoopAction.kept c β) =
      ∑ k, β k • aExponent C q k (c k) := by
    simp only [LoopAction.kept, map_sum, rootSum_single]
    rfl
  rw [lWeightSpace_eq_lSpace L.typeOne.1 hq1, ← hsum]
  rfl

end QuantumGroup.QuantumAffine
