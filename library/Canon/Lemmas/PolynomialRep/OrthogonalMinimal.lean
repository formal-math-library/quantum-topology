/-
Faithful representations of the orthogonal group of the dimension of the vector representation.
-/
import Canon.Lemmas.LinearAlgebra.JointEigenvectors
import Canon.Lemmas.PolynomialRep.OrthogonalRotation
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Representations of `O(N, ℂ)` of dimension `N`

For `3 ≤ N` a faithful polynomial representation of `O(N, ℂ)` of dimension `N` is the vector
representation or its product with the determinant
(`OrthogonalGroup.exists_basis_eq_toLin`). The joint eigenlines of the sign changes are the
coordinate axes, the exchanges of coordinates permute suitable generators of these lines, and the
rotations of a plane act on two of them by a power of their parameter.
-/

open Matrix Module

/-- A binomial coefficient in the middle range is at least the size of the set. -/
theorem Nat.le_choose_of_pos_of_lt : ∀ {n j : ℕ}, 0 < j → j < n → n ≤ n.choose j
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, h, _ => absurd h (lt_irrefl _)
  | n + 1, j + 1, _, hn => by
    simp only [Nat.choose_succ_succ, Nat.succ_eq_add_one]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [Nat.add_comm]
    · have h1 := Nat.le_choose_of_pos_of_lt hj (by omega : j < n)
      have h2 : 0 < n.choose (j + 1) := Nat.choose_pos (by omega)
      omega

/-- A binomial coefficient strictly inside the range exceeds the size of the set. -/
theorem Nat.lt_choose_of_two_le {n j : ℕ} (hj : 2 ≤ j) (hn : j + 2 ≤ n) : n < n.choose j := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [Nat.choose_succ_succ]
  have h1 := Nat.le_choose_of_pos_of_lt (by omega : 0 < j) (by omega : j < n)
  have h2 := Nat.le_choose_of_pos_of_lt (by omega : 0 < j + 1) (by omega : j + 1 < n)
  simp only [Nat.succ_eq_add_one]
  omega

namespace OrthogonalGroup

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  (ρ : orthogonalGroup (Fin N) ℂ →* Module.End ℂ W)

/-- The joint eigenspace of the sign changes, with eigenvalue minus one at the coordinates in
`A`. -/
noncomputable def weightSpace (A : Finset (Fin N)) : Submodule ℂ W :=
  ⨅ a, LinearMap.ker (ρ (signElem a) - (if a ∈ A then (-1 : ℂ) else 1) • (1 : Module.End ℂ W))

/-- Membership in a joint eigenspace. -/
theorem mem_weightSpace {A : Finset (Fin N)} {v : W} :
    v ∈ weightSpace ρ A ↔ ∀ a, ρ (signElem a) v = if a ∈ A then -v else v := by
  simp only [weightSpace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
  refine forall_congr' fun a => ?_
  split <;> simp

/-- A permutation carries a joint eigenspace to that of the image set. -/
theorem permElem_mem_weightSpace (σ : Equiv.Perm (Fin N)) {A : Finset (Fin N)} {v : W}
    (hv : v ∈ weightSpace ρ A) :
    ρ (permElem σ) v ∈ weightSpace ρ (A.map σ.toEmbedding) := by
  rw [mem_weightSpace] at hv ⊢
  intro a
  have h := congrArg (fun g => ρ g v) (permElem_mul_signElem σ (σ.symm a))
  simp only [map_mul, Module.End.mul_apply, Equiv.apply_symm_apply, hv] at h
  simp only [← h, Finset.mem_map_equiv]
  split <;> simp

/-- A joint eigenvector inside an eigenspace of one operator that commutes with the sign
changes. -/
theorem exists_mem_weightSpace {T : Module.End ℂ W} {c : ℂ}
    (hT : ∀ a, ρ (signElem a) * T = T * ρ (signElem a)) {w : W} (hw0 : w ≠ 0) (hw : T w = c • w) :
    ∃ A, ∃ v ∈ weightSpace ρ A, v ≠ 0 ∧ T v = c • v := by
  classical
  suffices h : ∀ s : Finset (Fin N), ∃ v : W, v ≠ 0 ∧ T v = c • v ∧
      ∀ a ∈ s, ρ (signElem a) v = v ∨ ρ (signElem a) v = -v by
    obtain ⟨v, hv0, hv, hs⟩ := h Finset.univ
    refine ⟨Finset.univ.filter fun a => ρ (signElem a) v = -v, v,
      (mem_weightSpace ρ).2 fun a => ?_, hv0, hv⟩
    by_cases h : ρ (signElem a) v = -v
    · rw [if_pos (Finset.mem_filter.2 ⟨Finset.mem_univ a, h⟩), h]
    · rw [if_neg (fun h' : a ∈ Finset.univ.filter fun a => ρ (signElem a) v = -v =>
        h (Finset.mem_filter.1 h').2), (hs a (Finset.mem_univ a)).resolve_right h]
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨w, hw0, hw, by simp⟩
  | insert a s _ ih =>
    obtain ⟨v, hv0, hv, hs⟩ := ih
    by_cases h : v + ρ (signElem a) v = 0
    · refine ⟨v, hv0, hv, fun b hb => ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact Or.inr (eq_neg_of_add_eq_zero_right h)
      · exact hs b hb
    refine ⟨_, h, ?_, fun b hb => ?_⟩
    · have hc : T (ρ (signElem a) v) = ρ (signElem a) (T v) :=
        (LinearMap.congr_fun (hT a) v).symm
      rw [map_add, hc, hv, map_smul, smul_add]
    rcases Finset.mem_insert.1 hb with rfl | hb
    · refine Or.inl ?_
      have hb2 : ρ (signElem b) (ρ (signElem b) v) = v := by
        rw [← Module.End.mul_apply, ← map_mul, signElem_mul_self, map_one, Module.End.one_apply]
      rw [map_add, hb2, add_comm]
    · have hc : ρ (signElem b) (ρ (signElem a) v) = ρ (signElem a) (ρ (signElem b) v) := by
        rw [← Module.End.mul_apply, ← map_mul, signElem_mul_comm, map_mul, Module.End.mul_apply]
      rcases hs b hb with h' | h'
      · exact Or.inl (by rw [map_add, hc, h'])
      · exact Or.inr (by rw [map_add, hc, h', map_neg, neg_add])

/-- Non-zero joint eigenvectors with different sets of coordinates are linearly independent. -/
theorem linearIndependent_of_mem_weightSpace {T : Type*} (A : T → Finset (Fin N))
    (hA : Function.Injective A) (v : T → W) (hv : ∀ t, v t ∈ weightSpace ρ (A t))
    (hv0 : ∀ t, v t ≠ 0) : LinearIndependent ℂ v := by
  refine Module.End.linearIndependent_of_forall_apply_eq_smul (fun a => ρ (signElem a))
    (fun t a => if a ∈ A t then -1 else 1) (fun t u h => hA (Finset.ext fun a => ?_)) v
    (fun t a => ?_) hv0
  · have h' := congrFun h a
    by_cases h1 : a ∈ A t <;> by_cases h2 : a ∈ A u <;>
      simp [h1, h2] at h' ⊢ <;> norm_num at h'
  · rw [(mem_weightSpace ρ).1 (hv t) a]
    split <;> simp

/-- In dimension `N` every weight is one of the sets with `1` or `N - 1` elements, and the sets of
that size give a basis of eigenvectors. -/
theorem exists_basis_weight [FiniteDimensional ℂ W] (hN : 3 ≤ N) (hdim : finrank ℂ W = N)
    (hinj : Function.Injective ρ) :
    ∃ (A : Fin N → Finset (Fin N)) (b : Basis (Fin N) ℂ W), (∀ i, b i ∈ weightSpace ρ (A i)) ∧
      ((∀ i, A i = {i}) ∨ ∀ i, A i = ({i} : Finset (Fin N))ᶜ) := by
  classical
  have : NeZero N := ⟨by omega⟩
  let a₀ : Fin N := ⟨0, by omega⟩
  let a₁ : Fin N := ⟨1, by omega⟩
  let T := ρ (signElem a₀ * signElem a₁)
  have hT1 : T ≠ 1 := by
    intro h
    have hg : signElem a₀ * signElem a₁ = 1 := hinj (h.trans (map_one ρ).symm)
    have h' := congrArg (fun g : orthogonalGroup (Fin N) ℂ => (g.1 *ᵥ Pi.single a₀ 1) a₀) hg
    simp only [Submonoid.coe_mul, ← mulVec_mulVec, signElem_mulVec, OneMemClass.coe_one,
      one_mulVec, Pi.single_eq_same, if_pos] at h'
    have hne : a₀ ≠ a₁ := Fin.ne_of_val_ne Nat.zero_ne_one
    rw [if_neg hne] at h'
    norm_num at h'
  obtain ⟨w, hw⟩ : ∃ w, T w ≠ w := by
    by_contra h
    push Not at h
    exact hT1 (LinearMap.ext h)
  have hcomm : ∀ a, signElem a * (signElem a₀ * signElem a₁) =
      signElem a₀ * signElem a₁ * signElem a := fun a => by
    rw [← mul_assoc, signElem_mul_comm a a₀, mul_assoc, signElem_mul_comm a a₁, mul_assoc]
  have hTT : T (T w) = w := by
    rw [← Module.End.mul_apply, ← map_mul, mul_assoc, hcomm a₁, ← mul_assoc, ← mul_assoc,
      signElem_mul_self, one_mul, signElem_mul_self, map_one, Module.End.one_apply]
  obtain ⟨A, v, hv, hv0, hvT⟩ := exists_mem_weightSpace ρ (T := T) (c := -1)
    (fun a => by rw [← map_mul, ← map_mul, hcomm]) (w := w - T w)
    (sub_ne_zero.2 hw.symm) (by rw [map_sub, hTT]; module)
  have hA : A.Nonempty ∧ A ≠ Finset.univ := by
    have hTv : T v = ρ (signElem a₀) (ρ (signElem a₁) v) :=
      LinearMap.congr_fun (map_mul ρ _ _) v
    have hneg : -v = v → v = 0 := fun h => by
      have h2 : (2 : ℂ) • v = 0 := by linear_combination (norm := module) -h
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    have hfix : (a₀ ∈ A ↔ a₁ ∈ A) → False := fun hiff => by
      rw [(mem_weightSpace ρ).1 hv a₁] at hTv
      have h0 := (mem_weightSpace ρ).1 hv a₀
      by_cases h : a₁ ∈ A
      · rw [if_pos h, map_neg, h0, if_pos (hiff.2 h), neg_neg, hvT, neg_smul, one_smul]
          at hTv
        exact hv0 (hneg hTv)
      · rw [if_neg h, h0, if_neg (fun h' => h (hiff.1 h')), hvT, neg_smul, one_smul]
          at hTv
        exact hv0 (hneg hTv)
    constructor
    · rw [Finset.nonempty_iff_ne_empty]
      intro h
      exact hfix (by simp [h])
    · intro h
      exact hfix (by simp [h])
  -- the orbit of `A` under permutations
  let S := Finset.powersetCard A.card (Finset.univ : Finset (Fin N))
  have hperm : ∀ B : S, ∃ u ∈ weightSpace ρ B.1, u ≠ 0 := by
    intro B
    obtain ⟨-, hB⟩ := Finset.mem_powersetCard.1 B.2
    let e : {a // a ∈ A} ≃ {a // a ∈ B.1} := Fintype.equivOfCardEq (by simp [hB])
    have hmap : A.map (e.extendSubtype).toEmbedding = B.1 := by
      refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) (by rw [Finset.card_map, hB])
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 ha
      exact e.extendSubtype_mem c hc
    refine ⟨_, hmap ▸ permElem_mem_weightSpace ρ e.extendSubtype hv, fun h => hv0 ?_⟩
    have := congrArg (ρ (permElem e.extendSubtype⁻¹)) h
    rwa [map_zero, ← Module.End.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel, map_one,
      map_one, Module.End.one_apply] at this
  choose u hu hu0 using hperm
  have hcard : S.card ≤ N := by
    have := (linearIndependent_of_mem_weightSpace ρ (fun B : S => B.1) Subtype.val_injective u hu
      hu0).fintype_card_le_finrank
    rwa [Fintype.card_coe, hdim] at this
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hcard
  have hpos : 0 < A.card := hA.1.card_pos
  have hlt : A.card < N := by
    have := (Finset.card_lt_iff_ne_univ A).2 hA.2
    rwa [Fintype.card_fin] at this
  have hsize : A.card = 1 ∨ A.card + 1 = N := by
    by_contra h
    push Not at h
    exact absurd hcard (not_le.2 (Nat.lt_choose_of_two_le (by omega) (by omega)))
  obtain ⟨F, hF, hF'⟩ : ∃ F : Fin N → S, Function.Injective F ∧
      ((∀ i, (F i).1 = {i}) ∨ ∀ i, (F i).1 = ({i} : Finset (Fin N))ᶜ) := by
    rcases hsize with h | h
    · refine ⟨fun i => ⟨{i}, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by simp [h]⟩⟩,
        fun i j hij => ?_, Or.inl fun i => rfl⟩
      exact Finset.singleton_injective (congrArg Subtype.val hij)
    · refine ⟨fun i => ⟨({i} : Finset (Fin N))ᶜ, Finset.mem_powersetCard.2
        ⟨Finset.subset_univ _, by simp [Finset.card_compl]; omega⟩⟩,
        fun i j hij => ?_, Or.inr fun i => rfl⟩
      exact Finset.singleton_injective (compl_injective (congrArg Subtype.val hij))
  have hli := linearIndependent_of_mem_weightSpace ρ (fun i => (F i).1)
    (Subtype.val_injective.comp hF) (fun i => u (F i)) (fun i => hu _) (fun i => hu0 _)
  have : Nonempty (Fin N) := ⟨a₀⟩
  refine ⟨fun i => (F i).1, basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim]),
    fun i => ?_, hF'⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  exact hu _

end OrthogonalGroup
