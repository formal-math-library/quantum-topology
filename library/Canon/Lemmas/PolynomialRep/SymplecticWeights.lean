/-
Weights of representations of the complex symplectic group of small dimension.
-/
import Canon.Lemmas.LinearAlgebra.JointEigenvectors
import Canon.Lemmas.PolynomialRep.CurveRestriction
import Canon.Lemmas.PolynomialRep.OrthogonalMinimal
import Canon.Lemmas.PolynomialRep.SymplecticGeneration

/-!
# Weights of representations of `Sp(2N, ℂ)`

A vector has weight `μ : Fin N → ℤ` when the torus element of parameter `z` in the `j`-th pair
multiplies it by `z ^ μ j`. The weights that occur are stable under permutations and changes of
sign. For `2 ≤ N` a faithful polynomial representation of dimension `2N` has a basis with the
weights `± m e k` for an odd positive `m` (`SymplecticGroup.exists_basis_isWeight`).
-/

open Matrix Module

namespace SymplecticGroup

variable {N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The torus of the pair with index `j`. -/
noncomputable def torusHom (j : Fin N) : ℂˣ →* symplecticGroup (Fin N) ℂ :=
  (pairsHom {j}).comp torus

/-- The elements of the tori commute. -/
theorem torusHom_mul_comm (i j : Fin N) (z w : ℂˣ) :
    torusHom i z * torusHom j w = torusHom j w * torusHom i z := by
  by_cases h : i = j
  · subst h
    rw [← map_mul, ← map_mul, mul_comm]
  · exact pairsHom_mul_comm (by simpa using h) _ _

variable (ρ : symplecticGroup (Fin N) ℂ →* Module.End ℂ W)

/-- The vectors of weight `μ`. -/
def IsWeight (μ : Fin N → ℤ) (v : W) : Prop :=
  ∀ j (z : ℂˣ), ρ (torusHom j z) v = (z : ℂ) ^ μ j • v

/-- The torus acting on a set of pairs multiplies a weight vector by the sum of its weights. -/
theorem IsWeight.pairsHom_torus {μ : Fin N → ℤ} {v : W} (h : IsWeight ρ μ v)
    (s : Finset (Fin N)) (z : ℂˣ) :
    ρ (pairsHom s (torus z)) v = (z : ℂ) ^ (∑ j ∈ s, μ j) • v := by
  induction s using Finset.cons_induction with
  | empty =>
    have : pairsHom (∅ : Finset (Fin N)) (torus z) = 1 :=
      Subtype.ext (Matrix.ext_of_mulVec_single fun b => funext fun a => by
        rw [OneMemClass.coe_one, one_mulVec]
        rcases a with i | i
        · simp [pairsHom_mulVec_inl]
        · simp [pairsHom_mulVec_inr])
    rw [this, map_one, Finset.sum_empty, zpow_zero, one_smul, Module.End.one_apply]
  | cons a s ha ih =>
    rw [Finset.sum_cons, zpow_add₀ z.ne_zero, mul_smul,
      show Finset.cons a s ha = ({a} : Finset (Fin N)).disjUnion s
        (Finset.disjoint_singleton_left.2 ha) from (Finset.singleton_disjUnion _ _ _).symm,
      pairsHom_disjUnion, map_mul, Module.End.mul_apply, ih, map_smul,
      show ρ (pairsHom {a} (torus z)) v = _ from h a z, smul_comm]

/-- A permutation permutes the weights. -/
theorem IsWeight.permElem {μ : Fin N → ℤ} {v : W} (h : IsWeight ρ μ v)
    (σ : Equiv.Perm (Fin N)) :
    IsWeight ρ (fun j => μ (σ.symm j)) (ρ (diagHom (OrthogonalGroup.permElem σ)) v) := by
  intro j z
  have h' := congrArg (fun g => ρ g v) (diagHom_permElem_mul_pairsHom σ {σ.symm j} (torus z))
  simp only [Finset.map_singleton, Equiv.toEmbedding_apply, Equiv.apply_symm_apply, map_mul,
    Module.End.mul_apply] at h'
  rw [show ρ (pairsHom {σ.symm j} (torus z)) v = _ from h _ z, map_smul] at h'
  exact h'.symm

/-- The quarter turns of a set of pairs change the signs of the weights there. -/
theorem IsWeight.weyl {μ : Fin N → ℤ} {v : W} (h : IsWeight ρ μ v) (s : Finset (Fin N)) :
    IsWeight ρ (fun j => if j ∈ s then -μ j else μ j) (ρ (pairsHom s SymplecticGroup.weyl) v) := by
  intro j z
  by_cases hj : j ∈ s
  · have hd : Disjoint ({j} : Finset (Fin N)) (s.erase j) := by simp
    have hs : s = ({j} : Finset (Fin N)).disjUnion (s.erase j) hd := by
      ext i
      by_cases hi : i = j <;> simp [hi, hj]
    have hc : torusHom j z * pairsHom s SymplecticGroup.weyl =
        pairsHom s SymplecticGroup.weyl * torusHom j z⁻¹ := by
      rw [hs, pairsHom_disjUnion, ← mul_assoc]
      change pairsHom {j} (torus z) * pairsHom {j} _ * _ = _ * pairsHom {j} (torus z⁻¹)
      rw [← map_mul, torus_mul_weyl, map_mul, mul_assoc, pairsHom_mul_comm hd, ← mul_assoc]
    rw [← Module.End.mul_apply, ← map_mul, hc, map_mul, Module.End.mul_apply, h, map_smul]
    simp only [if_pos hj, Units.val_inv_eq_inv_val, inv_zpow']
  · have hc : torusHom j z * pairsHom s SymplecticGroup.weyl =
        pairsHom s SymplecticGroup.weyl * torusHom j z :=
      pairsHom_mul_comm (Finset.disjoint_singleton_left.2 hj) _ _
    rw [← Module.End.mul_apply, ← map_mul, hc, map_mul, Module.End.mul_apply, h, map_smul]
    simp only [if_neg hj]

/-- The images of non-zero vectors under the group are non-zero. -/
theorem apply_ne_zero (g : symplecticGroup (Fin N) ℂ) {v : W} (hv : v ≠ 0) : ρ g v ≠ 0 :=
  fun h => hv (by
    rw [← Module.End.one_apply (R := ℂ) v, ← map_one ρ, ← inv_mul_cancel g, map_mul,
      Module.End.mul_apply, h, map_zero])

/-- Non-zero weight vectors of different weights are linearly independent. -/
theorem linearIndependent_of_isWeight {R : Type*} (μ : R → Fin N → ℤ)
    (hμ : Function.Injective μ) (v : R → W) (hv : ∀ r, IsWeight ρ (μ r) (v r))
    (hv0 : ∀ r, v r ≠ 0) : LinearIndependent ℂ v := by
  refine Module.End.linearIndependent_of_forall_apply_eq_smul
    (fun p : Fin N × ℂˣ => ρ (torusHom p.1 p.2)) (fun r p => (p.2 : ℂ) ^ μ r p.1)
    (fun r r' h => hμ (funext fun j => ?_)) v (fun r p => hv r p.1 p.2) hv0
  have h2 := congrFun h (j, Units.mk0 2 two_ne_zero)
  simp only [Units.val_mk0] at h2
  have h3 : (((2 : ℝ) ^ μ r j : ℝ) : ℂ) = (((2 : ℝ) ^ μ r' j : ℝ) : ℂ) := by
    push_cast
    exact h2
  exact zpow_right_injective₀ two_pos (by norm_num) (Complex.ofReal_inj.1 h3)

section Polynomial

variable (hpoly : ∀ (v : W) (φ : W →ₗ[ℂ] ℂ),
  ∃ P : MvPolynomial ((Fin N ⊕ Fin N) × (Fin N ⊕ Fin N)) ℂ,
  ∀ g : symplecticGroup (Fin N) ℂ, φ (ρ g v) = MvPolynomial.eval (Function.uncurry g.1) P)
include hpoly

/-- A joint eigenvector of the tori has a weight. -/
theorem exists_isWeight_of_eigenvector {v : W} (hv0 : v ≠ 0)
    (hv : ∀ p : Fin N × ℂˣ, ∃ c : ℂ, ρ (torusHom p.1 p.2) v = c • v) :
    ∃ μ : Fin N → ℤ, IsWeight ρ μ v := by
  choose c hc using hv
  obtain ⟨φ, hφ⟩ : ∃ φ : W →ₗ[ℂ] ℂ, φ v ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 ((Module.forall_dual_apply_eq_zero_iff ℂ v).1 h)
  suffices h : ∀ j, ∃ m : ℤ, ∀ z : ℂˣ, c (j, z) = (z : ℂ) ^ m by
    choose μ hμ using h
    exact ⟨μ, fun j z => by rw [← hμ j z]; exact hc (j, z)⟩
  intro j
  let u : ℂ → ℂ := fun w => if hw : w = 0 then 0 else c (j, Units.mk0 w hw)
  have hu : ∀ z : ℂˣ, u (z : ℂ) = c (j, z) := fun z => by
    change dite _ _ _ = _
    rw [dif_neg z.ne_zero, Units.mk0_val]
  have humul : ∀ z w, z ≠ 0 → w ≠ 0 → u (z * w) = u z * u w := fun z w hz hw => by
    have h := hc (j, Units.mk0 z hz * Units.mk0 w hw)
    rw [map_mul, map_mul, Module.End.mul_apply, hc (j, Units.mk0 w hw), map_smul,
      hc (j, Units.mk0 z hz), smul_smul, ← hu, ← hu, ← hu, Units.val_mul, Units.val_mk0,
      Units.val_mk0] at h
    rw [← smul_left_injective ℂ hv0 h, mul_comm]
  have hu1 : u 1 = 1 := by
    have h := hc (j, 1)
    rw [map_one, map_one, Module.End.one_apply, ← hu, Units.val_one] at h
    exact (smul_left_injective ℂ hv0 ((one_smul ℂ v).trans h)).symm
  obtain ⟨P, hP⟩ := hpoly v φ
  obtain ⟨K, Q, hQ⟩ := MvPolynomial.exists_pow_mul_eval_eq
    (fun z => Function.uncurry (torusHom j z).1) (fun ab => by
      obtain ⟨a, b⟩ := ab
      refine ⟨if a = b then a.elim (fun i => if i = j then Polynomial.X ^ 2 else Polynomial.X)
        (fun i => if i = j then 1 else Polynomial.X) else 0, fun z => ?_⟩
      change (z : ℂ) * pairsMatrix {j} (torus z).1 a b = _
      rw [torus_val]
      rcases a with i | i <;> rcases b with l | l <;>
        by_cases hi : i = j <;> by_cases hl : i = l <;>
        simp [pairsMatrix, hi, hl, Matrix.diagonal_apply, Finset.mem_singleton, sq] <;>
        first | done | (subst hi; simp [hl]) | (subst hl; simp [hi])) P
  obtain ⟨m, hm⟩ := Polynomial.exists_zpow_of_mul u humul hu1 K
    (Polynomial.C (φ v)⁻¹ * Q) (fun w hw => by
      have h := hQ (Units.mk0 w hw)
      rw [← hP, hc (j, Units.mk0 w hw), map_smul, smul_eq_mul, ← hu, Units.val_mk0] at h
      rw [Polynomial.eval_mul, Polynomial.eval_C, ← h]
      field_simp)
  exact ⟨m, fun z => by rw [← hu]; exact hm _ z.ne_zero⟩

/-- **Weights in dimension `2N`.** A faithful polynomial representation of `Sp(2N, ℂ)` of
dimension `2N` has a basis of weight vectors with the weights `± m e k`, the second half being
the image of the first under the quarter turn of all pairs. -/
theorem exists_basis_isWeight [FiniteDimensional ℂ W] (hN : 2 ≤ N)
    (hdim : finrank ℂ W = 2 * N) (hinj : Function.Injective ρ) :
    ∃ (m : ℕ) (b : Basis (Fin N ⊕ Fin N) ℂ W), Odd m ∧
      (∀ k, IsWeight ρ (Pi.single k (m : ℤ)) (b (Sum.inl k))) ∧
      (∀ k, IsWeight ρ (Pi.single k (-m : ℤ)) (b (Sum.inr k))) ∧
      ∀ k, ρ (pairsHom Finset.univ SymplecticGroup.weyl) (b (Sum.inl k)) = b (Sum.inr k) := by
  classical
  let a₀ : Fin N := ⟨0, by omega⟩
  let a₁ : Fin N := ⟨1, by omega⟩
  have hne : a₀ ≠ a₁ := Fin.ne_of_val_ne Nat.zero_ne_one
  let n : ℂˣ := -1
  let g := torusHom a₀ n * torusHom a₁ n
  have hg : g ≠ 1 := by
    intro h
    have h' := congrArg (fun g : symplecticGroup (Fin N) ℂ =>
      (g.1 *ᵥ Pi.single (Sum.inl a₀) 1) (Sum.inl a₀)) h
    simp only [g, n, torusHom, MonoidHom.comp_apply, Submonoid.coe_mul, ← mulVec_mulVec,
      pairsHom_mulVec_inl, Finset.mem_singleton, hne, if_true, if_false] at h'
    simp [torus_val] at h'
    norm_num at h'
  have hgg : g * g = 1 := by
    have hn : ∀ a : Fin N, torusHom a n * torusHom a n = 1 := fun a => by
      rw [← map_mul, neg_mul_neg, one_mul, map_one]
    rw [show g * g = torusHom a₀ n * (torusHom a₁ n * torusHom a₀ n) * torusHom a₁ n from by
        simp only [g, mul_assoc], torusHom_mul_comm a₁ a₀, ← mul_assoc, hn, one_mul, hn]
  obtain ⟨w, hw⟩ : ∃ w, ρ g w ≠ w := by
    by_contra h
    push Not at h
    exact hg (hinj ((LinearMap.ext h).trans (map_one ρ).symm))
  have hgw : ρ g (ρ g w) = w := by
    rw [← Module.End.mul_apply, ← map_mul, hgg, map_one, Module.End.one_apply]
  have hcomm : ∀ p : Fin N × ℂˣ, torusHom p.1 p.2 * g = g * torusHom p.1 p.2 := fun p => by
    change _ * (_ * _) = _
    rw [← mul_assoc, torusHom_mul_comm p.1 a₀, mul_assoc, torusHom_mul_comm p.1 a₁, ← mul_assoc]
  obtain ⟨v, hvY, hv0, hv⟩ := Module.End.exists_forall_apply_eq_smul_of_commute
    (fun p : Fin N × ℂˣ => ρ (torusHom p.1 p.2))
    (fun p q => by
      change ρ _ * ρ _ = ρ _ * ρ _
      rw [← map_mul, ← map_mul, torusHom_mul_comm])
    (Module.End.eigenspace (ρ g) (-1))
    (fun h => sub_ne_zero.2 hw ((Submodule.eq_bot_iff _).1 h _
      (Module.End.mem_eigenspace_iff.2 (by rw [map_sub, hgw]; module))))
    (fun p x hx => Module.End.mem_eigenspace_iff.2 (by
      rw [← Module.End.mul_apply, ← map_mul, ← hcomm, map_mul, Module.End.mul_apply,
        Module.End.mem_eigenspace_iff.1 hx, map_smul]))
  obtain ⟨μ, hμ⟩ := exists_isWeight_of_eigenvector ρ hpoly hv0 hv
  have hodd : Odd (μ a₀ + μ a₁) := by
    rw [← Int.not_even_iff_odd]
    intro he
    have h := Module.End.mem_eigenspace_iff.1 hvY
    rw [map_mul, Module.End.mul_apply, hμ a₁, map_smul, hμ a₀, smul_smul,
      ← zpow_add₀ n.ne_zero, show (n : ℂ) = -1 by simp [n], add_comm (μ a₁), he.neg_one_zpow,
      one_smul, neg_smul, one_smul] at h
    exact hv0 ((smul_eq_zero.1 (show (2 : ℂ) • v = 0 by
      linear_combination (norm := module) h)).resolve_left two_ne_zero)
  -- the weights that occur
  let Occ : (Fin N → ℤ) → Prop := fun ν => ∃ u, u ≠ 0 ∧ IsWeight ρ ν u
  have hperm : ∀ ν (σ : Equiv.Perm (Fin N)), Occ ν → Occ fun j => ν (σ.symm j) :=
    fun ν σ ⟨u, hu0, hu⟩ => ⟨_, apply_ne_zero ρ _ hu0, hu.permElem ρ σ⟩
  have hflip : ∀ ν (s : Finset (Fin N)), Occ ν → Occ fun j => if j ∈ s then -ν j else ν j :=
    fun ν s ⟨u, hu0, hu⟩ => ⟨_, apply_ne_zero ρ _ hu0, hu.weyl ρ s⟩
  have hμO : Occ μ := ⟨v, hv0, hμ⟩
  let O := Finset.univ.filter fun j => Odd (μ j)
  have hmem : ∀ j, j ∈ O ↔ Odd (μ j) := fun j => by simp [O]
  have hO : O.Nonempty ∧ O ≠ Finset.univ := by
    rw [Int.odd_add, ← Int.not_odd_iff_even, ← hmem, ← hmem] at hodd
    constructor
    · rw [Finset.nonempty_iff_ne_empty]
      intro h
      simp [h] at hodd
    · intro h
      simp [h] at hodd
  obtain ⟨a, ha⟩ := hO.1
  have ha0 : μ a ≠ 0 := fun h => by
    have := (hmem a).1 ha
    rw [h] at this
    exact absurd this (Int.not_odd_iff_even.2 ⟨0, rfl⟩)
  have hsupp : ∀ b, b ≠ a → μ b = 0 := by
    by_contra h
    push Not at h
    obtain ⟨b, hba, hb⟩ := h
    let S := Finset.powersetCard O.card (Finset.univ : Finset (Fin N))
    have hσ : ∀ B : S, ∃ σ : Equiv.Perm (Fin N), O.map σ.toEmbedding = B.1 := fun B => by
      obtain ⟨-, hB⟩ := Finset.mem_powersetCard.1 B.2
      let e : {i // i ∈ O} ≃ {i // i ∈ B.1} := Fintype.equivOfCardEq (by simp [hB])
      refine ⟨e.extendSubtype, Finset.eq_of_subset_of_card_le (fun i hi => ?_)
        (by rw [Finset.card_map, hB])⟩
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 hi
      exact e.extendSubtype_mem c hc
    choose σ hσ using hσ
    let flips : Bool × Bool → Finset (Fin N) := fun p =>
      (if p.1 then {a} else ∅) ∪ (if p.2 then {b} else ∅)
    let ν : S × Bool × Bool → Fin N → ℤ := fun t j =>
      if (σ t.1).symm j ∈ flips t.2 then -μ ((σ t.1).symm j) else μ ((σ t.1).symm j)
    have hν : Function.Injective ν := by
      rintro ⟨B, p⟩ ⟨B', p'⟩ heq
      have hodd' : ∀ (t : S × Bool × Bool) j, Odd (ν t j) ↔ j ∈ t.1.1 := fun t j => by
        rw [← hσ t.1, Finset.mem_map_equiv, hmem]
        simp only [ν]
        split <;> simp
      have hB : B = B' := Subtype.ext (Finset.ext fun j => by
        rw [← hodd' (B, p) j, ← hodd' (B', p') j, heq])
      subst hB
      have h1 := congrFun heq (σ B a)
      have h2 := congrFun heq (σ B b)
      simp only [ν, Equiv.symm_apply_apply] at h1 h2
      rcases p with ⟨p₁, p₂⟩
      rcases p' with ⟨p₁', p₂'⟩
      have e1 : p₁ = p₁' := by
        cases p₁ <;> cases p₁' <;> first
          | rfl
          | (cases p₂ <;> cases p₂' <;> simp [flips, Ne.symm hba] at h1 <;> omega)
      have e2 : p₂ = p₂' := by
        cases p₂ <;> cases p₂' <;> first
          | rfl
          | (cases p₁ <;> cases p₁' <;> simp [flips, hba] at h2 <;> omega)
      rw [e1, e2]
    have hocc : ∀ t, Occ (ν t) := fun t => hperm _ (σ t.1) (hflip μ (flips t.2) hμO)
    choose u hu0 hu using hocc
    have hcard := (linearIndependent_of_isWeight ρ ν hν u hu hu0).fintype_card_le_finrank
    rw [hdim, Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at hcard
    have hlt : O.card < N := by
      have := (Finset.card_lt_iff_ne_univ O).2 hO.2
      rwa [Fintype.card_fin] at this
    have := Nat.le_choose_of_pos_of_lt hO.1.card_pos hlt
    omega
  obtain ⟨c, hc0, hc⟩ : ∃ c : W, c ≠ 0 ∧ IsWeight ρ (Pi.single a ((μ a).natAbs : ℤ)) c := by
    have hμa : μ = Pi.single a (μ a) := funext fun j => by
      by_cases hj : j = a
      · rw [hj, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hj, hsupp j hj]
    rcases Int.natAbs_eq (μ a) with h | h
    · exact ⟨v, hv0, h ▸ hμa ▸ hμ⟩
    · obtain ⟨u, hu0, hu⟩ := hflip μ {a} hμO
      refine ⟨u, hu0, ?_⟩
      convert hu using 1
      funext j
      by_cases hj : j = a
      · rw [hj, Pi.single_eq_same, if_pos (Finset.mem_singleton_self a)]
        omega
      · rw [Pi.single_eq_of_ne hj, if_neg (mt Finset.mem_singleton.1 hj), hsupp j hj]
  let m := (μ a).natAbs
  have hm0 : m ≠ 0 := Int.natAbs_ne_zero.2 ha0
  let x : Fin N → W := fun k => ρ (diagHom (OrthogonalGroup.permElem (Equiv.swap a k))) c
  have hx : ∀ k, IsWeight ρ (Pi.single k (m : ℤ)) (x k) := fun k => by
    convert hc.permElem ρ (Equiv.swap a k) using 1
    funext j
    by_cases hj : j = k
    · rw [hj, Pi.single_eq_same, Equiv.symm_swap, Equiv.swap_apply_right, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj, Equiv.symm_swap, Pi.single_eq_of_ne]
      rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
      exact hj
  let y : Fin N → W := fun k => ρ (pairsHom Finset.univ SymplecticGroup.weyl) (x k)
  have hy : ∀ k, IsWeight ρ (Pi.single k (-m : ℤ)) (y k) := fun k => by
    convert (hx k).weyl ρ Finset.univ using 1
    funext j
    rw [if_pos (Finset.mem_univ j), Pi.single_neg, Pi.neg_apply]
  have hinj' : Function.Injective (Sum.elim (fun k => (Pi.single k (m : ℤ) : Fin N → ℤ))
      fun k => Pi.single k (-m : ℤ)) := by
    rintro (k | k) (l | l) h <;> have h' := congrFun h k <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.single_eq_same] at h' <;>
      by_cases hkl : k = l
    all_goals first
      | (subst hkl; rfl)
      | (subst hkl; rw [Pi.single_eq_same] at h'; omega)
      | (rw [Pi.single_eq_of_ne hkl] at h'; omega)
  have hli := linearIndependent_of_isWeight ρ _ hinj' (Sum.elim x y)
    (fun r => by rcases r with k | k; exacts [hx k, hy k])
    (fun r => by
      rcases r with k | k
      exacts [apply_ne_zero ρ _ hc0, apply_ne_zero ρ _ (apply_ne_zero ρ _ hc0)])
  have : Nonempty (Fin N ⊕ Fin N) := ⟨Sum.inl a⟩
  refine ⟨m, basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim, two_mul]),
    Int.natAbs_odd.2 ((hmem a).1 ha), fun k => ?_, fun k => ?_, fun k => ?_⟩
  all_goals simp only [coe_basisOfLinearIndependentOfCardEqFinrank, Sum.elim_inl, Sum.elim_inr]
  exacts [hx k, hy k, rfl]

end Polynomial

end SymplecticGroup
