/-
The boundary subgroups of a large bordered Seifert group are malnormal modulo the fibre.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.BoundaryWord
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Malnormal boundary subgroups

In a large bordered Seifert group a boundary element off the fibre is conjugate into a boundary
subgroup only into its own and only by elements of it.  In the free product of the base the
circles but the last are generators, and the last one generates the centraliser of its powers
and is not conjugate to its inverse: an abelian quotient, or the trace in a finite linear group
of three by three matrices, tells them apart.

## Main results

* `LowDimensionalTopology.SeifertBordered.eq_and_mem_of_conj_periph`
-/

open NormalSurfaces.SeifertClass Monoid

noncomputable section

namespace LowDimensionalTopology.SeifertBordered

variable {ε : Bool} {g r m n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}

/-- A product with one entry that is not one is that entry. -/
theorem prod_ofFn_eq_single {G : Type*} [Monoid G] {k : ℕ} (f : Fin k → G) (i : Fin k)
    (hf : ∀ j, j ≠ i → f j = 1) : (List.ofFn f).prod = f i := by
  rw [List.ofFn_eq_map, List.prod_map_eq_pow_single i f fun j hj _ => hf j hj,
    List.count_eq_one_of_mem (List.nodup_finRange k) (List.mem_finRange i), pow_one]

/-- The surface word is one when all its generators are. -/
theorem lift_surfaceWord_of_one {G : Type*} [Group G] (f : Gen ε g n → G)
    (hf : ∀ p, f (Sum.inr p) = 1) : FreeGroup.lift f (surfaceWord ε g n) = 1 := by
  rw [surfaceWord_eq, map_list_prod, List.map_ofFn]
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
  cases ε <;> simp [handleWord, hf]

/-- The surface word when only the first block is not one. -/
theorem lift_surfaceWord_single {G : Type*} [Group G] {g : ℕ} (f : Gen ε (g + 1) n → G)
    (hf : ∀ j, j ≠ 0 → ∀ e, f (Sum.inr (j, e)) = 1) :
    FreeGroup.lift f (surfaceWord ε (g + 1) n) =
      FreeGroup.lift f (handleWord ε (g + 1) n 0) := by
  rw [surfaceWord_eq, map_list_prod, List.map_ofFn, prod_ofFn_eq_single _ 0 fun j hj => ?_]
  · rfl
  · cases ε <;> simp [handleWord, hf j hj]

/-- **The word of the last circle is not conjugate to its inverse.** -/
theorem conj_lastValue_ne_inv (hL : IsLarge ε g (m + 1) α) (X : FactorProduct ε g m α) :
    X * (lastValue (ε := ε) (g := g) (m := m) (α := α))⁻¹ * X⁻¹ ≠ lastValue := by
  intro h
  classical
  have himage : ∀ {G : Type} [Group G] (Ψ : FactorProduct ε g m α →* G) {W : G},
      Ψ (lastValue (ε := ε) (g := g) (m := m) (α := α))⁻¹ = W → ∃ Y, Y * W * Y⁻¹ = W⁻¹ :=
    fun {G} _ Ψ W hW => ⟨Ψ X, by
      rw [← hW, ← map_inv, ← map_inv, ← map_mul, ← map_mul, h, inv_inv]⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  swap
  · obtain ⟨Ψ, -, hW⟩ := exists_factorHom (ε := ε) (g := g) (m := m) (α := α)
      (fun x => if x = .inr (.inl ⟨0, hm⟩) then Multiplicative.ofAdd (1 : ℤ) else 1)
      (by rintro (i | x) <;> simp)
    rw [lift_surfaceWord_of_one _ (fun p => by simp), prod_ofFn_eq_single _ ⟨0, hm⟩
      (fun j hj => by simp [hj])] at hW
    obtain ⟨Y, h1⟩ := himage Ψ hW
    rw [mul_inv_cancel_comm] at h1
    simp at h1
    exact absurd (congrArg Multiplicative.toAdd h1) (by decide)
  by_cases h3 : ∃ i, 3 ≤ α i
  · obtain ⟨i, hi⟩ := h3
    obtain ⟨Ψ, -, hW⟩ := exists_factorHom (ε := ε) (g := g) (m := 0) (α := α)
      (fun x => if x = .inl i then Multiplicative.ofAdd (1 : ZMod (α i)) else 1)
      (by
        rintro (l | x)
        · rcases eq_or_ne l i with rfl | hl
          · simp only [if_true, factorOrder, Sum.elim_inl]
            rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero]
          · simp [hl]
        · simp)
    rw [lift_surfaceWord_of_one _ (fun p => by simp), prod_ofFn_eq_single _ i
      (fun j hj => by simp [hj])] at hW
    obtain ⟨Y, h1⟩ := himage Ψ hW
    rw [mul_inv_cancel_comm] at h1
    simp only [if_true, List.ofFn_zero, List.prod_nil, mul_one, one_mul] at h1
    have h2 : ((2 : ℕ) : ZMod (α i)) = 0 := by
      have := congrArg Multiplicative.toAdd h1
      rw [toAdd_inv, toAdd_ofAdd, eq_neg_iff_add_eq_zero] at this
      rw [Nat.cast_ofNat, ← this]
      norm_num
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 _).1 h2)
    omega
  push Not at h3
  have hone : ∀ (G : Type) [Group G] (u : G), u * u = 1 → ∀ i, u ^ α i = 1 := fun G _ u hu i => by
    rw [show α i = 2 by have := h3 i; have := hL.two_le i; omega, pow_two, hu]
  -- values in the linear group of the plane over the field with two elements
  let A : (Matrix (Fin 3) (Fin 3) (ZMod 2))ˣ :=
    ⟨!![0, 0, 1; 1, 0, 0; 0, 1, 0], !![0, 1, 0; 0, 0, 1; 1, 0, 0], by decide, by decide⟩
  let B : (Matrix (Fin 3) (Fin 3) (ZMod 2))ˣ :=
    ⟨!![0, 0, 1; 0, 1, 0; 1, 0, 1], !![1, 0, 1; 0, 1, 0; 1, 0, 0], by decide, by decide⟩
  let a : (Matrix (Fin 3) (Fin 3) (ZMod 2))ˣ :=
    ⟨!![0, 0, 1; 0, 1, 0; 1, 0, 0], !![0, 0, 1; 0, 1, 0; 1, 0, 0], by decide, by decide⟩
  let b : (Matrix (Fin 3) (Fin 3) (ZMod 2))ˣ :=
    ⟨!![0, 1, 0; 1, 0, 0; 0, 0, 1], !![0, 1, 0; 1, 0, 0; 0, 0, 1], by decide, by decide⟩
  let c : (Matrix (Fin 3) (Fin 3) (ZMod 2))ˣ :=
    ⟨!![1, 0, 0; 0, 1, 0; 0, 1, 1], !![1, 0, 0; 0, 1, 0; 0, 1, 1], by decide, by decide⟩
  have htrace : ∀ (Ψ : FactorProduct ε g 0 α →* (Matrix (Fin 3) (Fin 3) (ZMod 2))ˣ) W,
      Ψ (lastValue (ε := ε) (g := g) (m := 0) (α := α))⁻¹ = W →
      Matrix.trace (W : Matrix (Fin 3) (Fin 3) (ZMod 2)) =
        Matrix.trace (↑W⁻¹ : Matrix (Fin 3) (Fin 3) (ZMod 2)) := fun Ψ W hW => by
    obtain ⟨Y, h1⟩ := himage Ψ hW
    rw [← h1, Units.val_mul, Units.val_mul, Matrix.trace_units_conj]
  cases ε
  · -- crosscaps
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (hL.crosscap rfl)
    obtain ⟨Ψ, -, hW⟩ := exists_factorHom (ε := false) (g := k + 1) (m := 0) (α := α)
      (fun x => if x = .inr (.inr (0, ())) then Multiplicative.ofAdd (1 : ℤ) else 1)
      (by rintro (i | x) <;> simp)
    rw [lift_surfaceWord_single _ (fun j hj e => by simp [hj]),
      List.prod_eq_one (fun x hx => by simp at hx; exact hx.2)] at hW
    obtain ⟨Y, h1⟩ := himage Ψ hW
    rw [mul_inv_cancel_comm] at h1
    simp [handleWord] at h1
    exact absurd (congrArg Multiplicative.toAdd h1) (by decide)
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · -- at least three cones of order two
    have hr : 3 ≤ r := by
      have := hL.sphere rfl rfl
      rcases (show r = 2 ∨ 3 ≤ r by omega) with h2 | h2
      · obtain ⟨i, hi⟩ := hL.notTwoTwo rfl rfl rfl h2
        have := h3 i
        omega
      · exact h2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
    let U : Fin (k + 3) → (Matrix (Fin 3) (Fin 3) (ZMod 2))ˣ :=
      Fin.cons a (Fin.cons b (Fin.cons c fun _ => 1))
    have hU : ∀ i, U i * U i = 1 := by
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => ?_))
      all_goals simp only [U, Fin.cons_zero, Fin.cons_succ]
      · decide
      · decide
      · decide
      · exact one_mul 1
    obtain ⟨Ψ, -, hW⟩ := exists_factorHom (ε := true) (g := 0) (m := 0) (α := α)
      (Sum.elim U fun _ => 1)
      (by
        rintro (i | x)
        · exact hone _ _ (hU i) i
        · simp)
    have hrest : ((List.ofFn fun i => U i).prod : (Matrix (Fin 3) (Fin 3) (ZMod 2))ˣ) =
        a * (b * c) := by
      simp [U, List.ofFn_succ, List.ofFn_const]
    rw [lift_surfaceWord_of_one _ (fun p => rfl)] at hW
    simp only [Sum.elim_inl, List.ofFn_zero, List.prod_nil, mul_one, one_mul, hrest] at hW
    exact absurd (htrace Ψ _ hW) (by decide)
  · -- handles
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hg
    obtain ⟨Ψ, -, hW⟩ := exists_factorHom (ε := true) (g := k + 1) (m := 0) (α := α)
      (fun x => if x = .inr (.inr (0, false)) then A else if x =
          .inr (.inr (0, true)) then B else 1)
      (by rintro (i | x) <;> simp)
    rw [lift_surfaceWord_single _ (fun j hj e => by simp [hj]),
      List.prod_eq_one (fun x hx => by simp at hx; exact hx.2)] at hW
    simp [handleWord] at hW
    exact absurd (htrace Ψ _ ((map_inv Ψ _).trans hW)) (by decide)

/-- A cyclic word of two letters or more is not conjugate to a letter. -/
theorem not_conj_letter {w : CoprodI.Word fun x => Multiplicative (ZMod (factorOrder ε g m α x))}
    (hcyc : ∀ a ∈ w.toList.getLast?, ∀ b ∈ w.toList.head?, a.1 ≠ b.1)
    (hlen : 2 ≤ w.toList.length) {x : Fin r ⊕ (Fin m ⊕ Fin g × cond ε Bool Unit)}
    {e : Multiplicative (ZMod (factorOrder ε g m α x))} (u : FactorProduct ε g m α) :
    u * CoprodI.of (M := fun x => Multiplicative (ZMod (factorOrder ε g m α x))) e * u⁻¹ ≠
      w.prod := by
  classical
  intro h
  obtain ⟨i, j, v, hv⟩ := CoprodI.NeWord.of_word w fun e => by
    rw [e] at hlen
    simp [CoprodI.Word.empty] at hlen
  subst hv
  have hij : i ≠ j := fun e =>
    hcyc _ (CoprodI.NeWord.toList_getLast? v) _ (CoprodI.NeWord.toList_head? v) e.symm
  have h1 := v.length_le_of_conj hij h
  have h2 := CoprodI.syllableLength_of_le
    (G := fun x => Multiplicative (ZMod (factorOrder ε g m α x))) e
  change 2 ≤ v.toList.length at hlen
  omega

/-- **Boundary subgroups are malnormal modulo the fibre.** -/
theorem eq_and_mem_of_conj_periph (hL : IsLarge ε g n α) {j k : Fin n}
    {b : BorderedGroup ε g n α β} {p q : ℤ} (hp : p ≠ 0)
    (h : b * (periph j ^ p * fibre ^ q) * b⁻¹ ∈ peripheralSubgroup k) :
    j = k ∧ b ∈ peripheralSubgroup j := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL.bordered
  obtain ⟨ρ, -, hker, hρ⟩ := exists_toFreeProduct ε g m α β
  obtain ⟨p', q', hpq⟩ := mem_peripheralSubgroup.1 h
  have hfib : ρ fibre = 1 := MonoidHom.mem_ker.1 (hker ▸ Subgroup.mem_zpowers _)
  have hconj : ρ b * ρ (periph j) ^ p * (ρ b)⁻¹ = ρ (periph k) ^ p' := by
    have := congrArg ρ hpq
    simp only [map_mul, map_zpow, map_inv, hfib, one_zpow, mul_one] at this
    exact this.symm
  obtain ⟨w, hw, hcyc, hnd, hlen⟩ := exists_lastWord (ε := ε) (g := g) (m := m) hL.two_le
    (fun hg => by
      cases ε
      · exact absurd hg (Nat.pos_iff_ne_zero.1 (hL.crosscap rfl))
      · have := hL.sphere rfl hg
        omega)
    (fun hε hg => by have := hL.projective hε hg; omega)
  have hlast : ρ (periph (Fin.last m)) = w.prod⁻¹ := by
    rw [map_periph_last hρ, hw, inv_inv]
  have hwne : w.toList ≠ [] := fun e => by rw [e] at hlen; simp at hlen
  have hletter : ∀ (x : Fin m) (e : ℤ), ρ (periph x.castSucc) ^ e =
      CoprodI.of (M := fun x => Multiplicative (ZMod (factorOrder ε g m α x)))
        (i := .inr (.inl x)) (Multiplicative.ofAdd 1 ^ e) := fun x e => by
    rw [map_periph_castSucc hρ, factorUnit, ← map_zpow]
  have hne1 : ∀ (x : Fin m) (e : ℤ), e ≠ 0 →
      (Multiplicative.ofAdd 1 ^ e :
        Multiplicative (ZMod (factorOrder ε g m α (.inr (.inl x))))) ≠ 1 := fun x e he h1 => by
    have h2 := congrArg Multiplicative.toAdd h1
    rw [toAdd_zpow, toAdd_ofAdd, toAdd_one, zsmul_one] at h2
    exact he ((ZMod.intCast_zmod_eq_zero_iff_dvd e _).1 h2 |> Int.zero_dvd.1)
  have hinf : ∀ (i : Fin (m + 1)) (e : ℤ), e ≠ 0 → ρ (periph i) ^ e ≠ 1 := by
    intro i e he h1
    cases i using Fin.lastCases with
    | last =>
      rw [hlast, inv_zpow'] at h1
      exact FreeProduct.zpow_ne_one hcyc hwne (neg_ne_zero.2 he) h1
    | cast x =>
      rw [hletter] at h1
      exact hne1 x e he (CoprodI.of_injective
        (M := fun x => Multiplicative (ZMod (factorOrder ε g m α x))) _
        (h1.trans (map_one _).symm))
  have hp' : p' ≠ 0 := fun e => by
    rw [e, zpow_zero, conj_eq_one_iff] at hconj
    exact hinf j p hp hconj
  suffices H : j = k ∧ ρ b ∈ Subgroup.zpowers (ρ (periph j)) by
    obtain ⟨hjk, e, he⟩ := H
    refine ⟨hjk, ?_⟩
    have hmem : (periph j ^ e)⁻¹ * b ∈ Subgroup.zpowers fibre := by
      rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, map_zpow, ← he, inv_mul_cancel]
    obtain ⟨z, hz⟩ := hmem
    exact mem_peripheralSubgroup.2 ⟨e, z, by rw [show fibre ^ z = _ from hz]; group⟩
  -- a letter is not conjugate to a power of the word
  have hmix : ∀ (u : FactorProduct ε g m α) (x : Fin m) (e f : ℤ), e ≠ 0 → f ≠ 0 →
      u * w.prod ^ f * u⁻¹ ≠ ρ (periph x.castSucc) ^ e := by
    intro u x e f he hf hu
    rw [hletter, ← conj_zpow] at hu
    obtain ⟨-, d, hd⟩ := FreeProduct.eq_and_mem_range_of_conj
      (G := fun x => Multiplicative (ZMod (factorOrder ε g m α x))) (hne1 x e he)
      (u := u * w.prod * u⁻¹) (b := Multiplicative.ofAdd 1 ^ e) (by
        rw [← hu, ← conj_zpow]
        group)
    exact not_conj_letter hcyc hlen u⁻¹ (e := d) (by rw [hd]; group)
  cases j using Fin.lastCases with
  | cast x =>
    cases k using Fin.lastCases with
    | last =>
      exfalso
      rw [hlast, inv_zpow'] at hconj
      exact hmix (ρ b)⁻¹ x p (-p') hp (neg_ne_zero.2 hp') (by rw [← hconj]; group)
    | cast y =>
      rw [hletter, hletter] at hconj
      obtain ⟨hxy, d, hd⟩ := FreeProduct.eq_and_mem_range_of_conj
        (G := fun x => Multiplicative (ZMod (factorOrder ε g m α x))) (hne1 x p hp) hconj
      simp only [Sum.inr.injEq, Sum.inl.injEq] at hxy
      refine ⟨by rw [hxy], ?_⟩
      obtain ⟨e, -, he⟩ := exists_zpow_factorUnit (Sum.inr (Sum.inl x)) d
      exact Subgroup.mem_zpowers_iff.2 ⟨e, by rw [map_periph_castSucc hρ, ← he, hd]⟩
  | last =>
    cases k using Fin.lastCases with
    | cast y =>
      exfalso
      rw [hlast, inv_zpow'] at hconj
      exact hmix (ρ b) y p' (-p) hp' (neg_ne_zero.2 hp) hconj
    | last =>
      refine ⟨rfl, ?_⟩
      rw [hlast, Subgroup.zpowers_inv]
      rw [hlast, inv_zpow', inv_zpow'] at hconj
      set W := w.prod
      set Y := ρ b
      have hcom : ∀ (u : FactorProduct ε g m α) (e f : ℤ), f ≠ 0 →
          u * W ^ e * u⁻¹ = W ^ f → u * W * u⁻¹ ∈ Subgroup.zpowers W := by
        intro u e f hf hu
        refine FreeProduct.mem_zpowers_of_commute_zpow hcyc hnd hlen hf ?_
        rw [← hu, ← conj_zpow]
        exact Commute.self_zpow _ _
      obtain ⟨K, hK⟩ := hcom Y (-p) (-p') (neg_ne_zero.2 hp') hconj
      obtain ⟨l, hl⟩ := hcom Y⁻¹ (-p') (-p) (neg_ne_zero.2 hp) (by rw [← hconj]; group)
      simp only at hK hl
      have hlK : W ^ (l * K) = W := by
        rw [zpow_mul, hl, conj_zpow, hK]
        group
      have h1 : l * K = 1 := by
        by_contra hne
        exact FreeProduct.zpow_ne_one hcyc hwne (n := l * K - 1) (by omega)
          (by rw [zpow_sub_one, hlK, mul_inv_cancel])
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' h1 with ⟨-, hK1⟩ | ⟨-, hK1⟩
      · rw [hK1, zpow_one] at hK
        exact FreeProduct.mem_zpowers_of_commute_zpow hcyc hnd hlen one_ne_zero
          (by rw [zpow_one]; exact mul_inv_eq_iff_eq_mul.1 hK.symm)
      · rw [hK1, zpow_neg_one] at hK
        refine absurd ?_ (conj_lastValue_ne_inv hL Y)
        rw [← hw, show (lastValue (ε := ε) (g := g) (m := m) (α := α)) = W⁻¹ by
          simp [W, hw]]
        exact hK.symm

end LowDimensionalTopology.SeifertBordered

end
