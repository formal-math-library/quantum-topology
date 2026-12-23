/-
The braiding of a module of a quantum group as a finite sum of tensors of monomial operators.
-/
import Canon.Lemmas.QHolonomic.SimpleLie.Unfold
import Canon.Lemmas.QHolonomic.SimpleLie.BraidElt
import Canon.Lemmas.QuantumInvariant.BraidingInverse

/-!
# The braiding as a sum of tensors of monomial operators

This file assembles the schemes of the product formula of the R-matrix of a module of a quantum
group and of its inverse from the schemes of their factors, and reads the result as identities
of matrices on pairs: the braiding and its inverse are finite sums of the matrices
`(p, q) ↦ A κ p.1 q.2 * B κ p.2 q.1` with `A κ`, `B κ` monomial operators whose words and scalar
functions do not depend on the module.

## Main definitions

* `QuantumGroup.expScheme`: the schemes of the sums over the root vectors.
* `QuantumGroup.Scheme.delta`: a scheme of the unit element with a prescribed type of
  parameters, all of which are forced to vanish.
* `QuantumGroup.braidingScheme`, `QuantumGroup.braidingInvScheme`: the schemes of the product
  formula and of its inverse.

## Main results

* `QuantumGroup.isQProperOne_rootCoeff`: the coefficients of the product formula are `q`-proper.
* `QuantumGroup.exists_scheme_braiding`: the braiding and its inverse as finite sums of
  Kronecker products of monomial operators with `q`-proper scalars and affine exponents.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open scoped TensorProduct

noncomputable section

namespace QuantumGroup

open QHolonomic

/-- Two lists of the values of two functions on `Fin n` are related when the values are. -/
theorem forall₂_ofFn {α β : Type*} {R : α → β → Prop} :
    ∀ {n : ℕ} (f : Fin n → α) (g : Fin n → β), (∀ r, R (f r) (g r)) →
      List.Forall₂ R (List.ofFn f) (List.ofFn g)
  | 0, _, _, _ => by
    rw [List.ofFn_zero, List.ofFn_zero]
    exact List.Forall₂.nil
  | n + 1, f, g, h => by
    rw [List.ofFn_succ, List.ofFn_succ]
    exact List.Forall₂.cons (h 0) (forall₂_ofFn _ _ fun r => h r.succ)

section Coeff

variable {K : Type*} [Field K]

/-- The recursion of the coefficients of the product formula:
`c (t + 1) = (v ^ (2 t + 1) - v⁻¹) c t`. -/
theorem rootCoeff_succ (v : Kˣ) (t : ℕ) :
    rootCoeff v (t + 1) =
      (((v ^ (2 * (t : ℤ) + 1) : Kˣ) : K) - ((v ^ (-1 : ℤ) : Kˣ) : K)) * rootCoeff v t := by
  have h1 : (t + 1) * (t + 1 + 1) / 2 = t * (t + 1) / 2 + (t + 1) := by
    have e : (t + 1) * (t + 1 + 1) = t * (t + 1) + 2 * (t + 1) := by ring
    rw [e, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
  have h2 : (1 : K) - ((v ^ (-2 : ℤ) : Kˣ) : K) =
      ((v ^ (-1 : ℤ) : Kˣ) : K) * ((v : K) - ((v⁻¹ : Kˣ) : K)) := by
    rw [mul_sub, ← Units.val_mul, ← Units.val_mul]
    congr 2
    · simp
    · rw [zpow_neg_one, ← mul_inv, ← sq, ← zpow_natCast, ← zpow_neg]
      rfl
  have h3 := sub_inv_mul_qInt (R := K) v ((t : ℤ) + 1)
  have h4 : ((v ^ (t + 1) : Kˣ) : K) * (1 - ((v ^ (-2 : ℤ) : Kˣ) : K)) * qInt v ((t : ℤ) + 1) =
      ((v ^ (2 * (t : ℤ) + 1) : Kˣ) : K) - ((v ^ (-1 : ℤ) : Kˣ) : K) := by
    rw [h2, mul_assoc, mul_assoc, h3, ← mul_assoc, mul_sub]
    simp only [← Units.val_mul]
    congr 2
    · rw [← zpow_natCast, ← zpow_add, ← zpow_add]
      congr 1
      push_cast
      ring
    · rw [← zpow_natCast, ← zpow_add, ← zpow_add]
      congr 1
      push_cast
      ring
  have key : rootCoeff v (t + 1) =
      (((v ^ (t + 1) : Kˣ) : K) * (1 - ((v ^ (-2 : ℤ) : Kˣ) : K)) * qInt v ((t : ℤ) + 1)) *
        rootCoeff v t := by
    unfold rootCoeff
    rw [h1, pow_add, Units.val_mul, qFactorial_succ]
    ring
  rw [key, h4]

/-- The coefficients of the product formula for the parameter `v = s ^ e`, extended by zero to
the negative integers, form a `q`-proper function, when `s` is not a root of unity. -/
theorem isQProperOne_rootCoeff (s : Kˣ) (hv : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) (e : ℤ) :
    IsQProperOne s (fun z : ℤ => if 0 ≤ z then rootCoeff (s ^ e) z.toNat else 0) := by
  have h1 := qchar_unit_mem_polySpan s (N := (2 * e).natAbs) (a := 2 * e)
    (by rw [Int.abs_eq_natAbs])
  have h2 := one_mem_polySpan (ι := Unit) s (2 * e).natAbs
  refine isQProperOne_of_nat_rec s hv _ (2 * e).natAbs
    (((s ^ e : Kˣ) : K) • (fun x : Unit → ℤ => ((s ^ (2 * e * x ()) : Kˣ) : K)) -
      ((s ^ (-e) : Kˣ) : K) • (1 : (Unit → ℤ) → K))
    (Submodule.sub_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)) fun n => ?_
  rw [rootCoeff_succ]
  congr 1
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, ← Units.val_mul,
    ← zpow_add, ← zpow_mul]
  congr 3
  · ring
  · ring

end Coeff

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] {s : Kˣ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}

/-- The scheme of the product, over the positions `r` of the word `w`, of the sums over the
divided powers of the `r`-th root vector; `u j` is the scalar function of the sums for the
index `j`. -/
def expScheme (gT gT' : I → (I ⊕ Fin 3 → ℤ) → K) (wT wT' : I → PWord I (Fin 3))
    (u : I → ℤ → K) (w : List I) : List (Scheme I K) :=
  List.ofFn fun r : Fin w.length => rootScheme C gT gT' wT wT' (w.take r) (w.get r) (u (w.get r))

variable {C}

/-- The schemes of `expScheme` represent the sums over the divided powers of the root vectors of
the word. -/
theorem forall₂_expScheme (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {gT gT' : I → (I ⊕ Fin 3 → ℤ) → K}
    {wT wT' : I → PWord I (Fin 3)}
    (hT : ∀ j, (Function.support (monoOp C s ρ (gT j) (wT j))).Finite ∧
      braidElt ((s ^ C.index) ^ C.d j) (eDiv C s ρ j) (fDiv C s ρ j)
        (coordProj (weightProj C s ρ) j) = ∑ᶠ κ, monoOp C s ρ (gT j) (wT j) κ)
    (hT' : ∀ j, (Function.support (monoOp C s ρ (gT' j) (wT' j))).Finite ∧
      braidElt ((s ^ C.index) ^ C.d j)⁻¹ (fDiv C s ρ j) (eDiv C s ρ j)
        (fun n => coordProj (weightProj C s ρ) j (-n)) = ∑ᶠ κ, monoOp C s ρ (gT' j) (wT' j) κ)
    (c : I → ℕ → K) (w : List I) :
    List.Forall₂ (fun S X => S.Represents C s ρ X)
      (expScheme C gT gT' wT wT' (fun j z => if 0 ≤ z then c j z.toNat else 0) w)
      (List.ofFn fun r : Fin w.length => ∑ᶠ t : ℕ, c (w.get r) t •
        (braidConj (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
            (w.take r) (eDiv C s ρ (w.get r) t) ⊗ₜ[K]
          braidConj (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
            (w.take r) (fDiv C s ρ (w.get r) t))) :=
  forall₂_ofFn _ _ fun r => represents_rootScheme hq hW hT hT' (w.take r) (w.get r) (c (w.get r))

/-- The schemes of `expScheme` are proper when their ingredients are. -/
theorem isProper_of_mem_expScheme {gT gT' : I → (I ⊕ Fin 3 → ℤ) → K}
    {wT wT' : I → PWord I (Fin 3)} (hg : ∀ j, IsQProper s (gT j)) (hg' : ∀ j, IsQProper s (gT' j))
    (hw : ∀ j, (wT j).IsAff) (hw' : ∀ j, (wT' j).IsAff) {u : I → ℤ → K}
    (hu : ∀ j, IsQProperOne s (u j)) (w : List I) {S : Scheme I K}
    (hS : S ∈ expScheme C gT gT' wT wT' u w) : S.IsProper s := by
  obtain ⟨r, rfl⟩ := (List.mem_ofFn' _ _).1 hS
  exact isProper_rootScheme hg hg' hw hw' _ _ (hu _)

/-- A scheme of the unit element with the parameters `W`: the scalar function forces all the
parameters to vanish. -/
def Scheme.delta (I K : Type*) [Field K] (W : Type) [Fintype W] [DecidableEq W] : Scheme I K where
  V := W
  gA := fun z => ∏ x : W, kron K (z (Sum.inr x))
  wA := []
  gB := fun _ => 1
  wB := []

/-- The scheme `Scheme.delta` represents the unit element. -/
theorem Scheme.represents_delta (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (W : Type) [Fintype W] [DecidableEq W] :
    (Scheme.delta I K W).Represents C s ρ (1 : Matrix ι ι K ⊗[K] Matrix ι ι K) := by
  set f : (W → ℤ) → Matrix ι ι K ⊗[K] Matrix ι ι K := fun κ =>
    (∏ x : W, kron K (κ x)) • (1 : Matrix ι ι K ⊗[K] Matrix ι ι K) with hf
  have e1 : (Scheme.delta I K W).term C s ρ = f := by
    funext κ
    have hA := monoOp_const (C := C) (s := s) (ρ := ρ) hq hW
      (fun κ : W → ℤ => ∏ x : W, kron K (κ x)) ([] : PWord I W) κ
    have hB := monoOp_one_nil (C := C) (s := s) (ρ := ρ) hq hW κ
    change monoOp C s ρ _ ([] : PWord I W) κ ⊗ₜ[K] monoOp C s ρ _ ([] : PWord I W) κ = _
    erw [hA, hB]
    simp only [PWord.eval, List.map_nil, wordElt_nil, map_one, hf]
    rfl
  have h0 : ∀ κ : W → ℤ, κ ≠ 0 → f κ = 0 := by
    intro κ hκ
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hκ
    have : ∏ x : W, kron K (κ x) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ x) (by simpa [kron] using hx)
    simp only [hf]
    rw [this, zero_smul]
  have h1 : (Function.support f).Finite :=
    (Set.finite_singleton (0 : W → ℤ)).subset fun κ hκ => by
      by_contra hne
      exact hκ (h0 κ hne)
  have h2 : (1 : Matrix ι ι K ⊗[K] Matrix ι ι K) = ∑ᶠ κ, f κ := by
    rw [finsum_eq_single f 0 h0]
    simp [hf, kron]
  exact ⟨e1 ▸ h1, e1 ▸ h2⟩

/-- The scheme `Scheme.delta` is proper, when `s` is not a root of unity. -/
theorem Scheme.isProper_delta (hv : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) (W : Type) [Fintype W]
    [DecidableEq W] : (Scheme.delta I K W).IsProper s := by
  have h := isQProper_prod (v := s) (Finset.univ : Finset W)
    (fun x => fun z : I ⊕ W → ℤ => kron K (z (Sum.inr x))) fun x _ =>
      (isQProperOne_kron (K := K) s hv).comp_aff (isAff_coord (Sum.inr x))
  have e : (fun z : I ⊕ W → ℤ => ∏ x : W, kron K (z (Sum.inr x))) =
      ∏ x : W, fun z : I ⊕ W → ℤ => kron K (z (Sum.inr x)) := by
    funext z
    rw [Finset.prod_apply]
  rw [← e] at h
  exact ⟨h, isQProper_const s 1, fun _ h => absurd h (List.not_mem_nil),
    fun _ h => absurd h (List.not_mem_nil)⟩

/-- A tensor of two matrices over a field vanishes only if one of them does. -/
theorem tmul_eq_zero_matrix {A B : Matrix ι ι K} (h : A ⊗ₜ[K] B = 0) : A = 0 ∨ B = 0 := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra h0
    exact hcon.1 (Matrix.ext fun i j => by
      by_contra hne
      exact h0 ⟨i, j, hne⟩)
  obtain ⟨k, l, hkl⟩ : ∃ k l, B k l ≠ 0 := by
    by_contra h0
    exact hcon.2 (Matrix.ext fun k l => by
      by_contra hne
      exact h0 ⟨k, l, hne⟩)
  have h1 := congrArg (fun X => Matrix.kroneckerAlgEquiv ι ι K X (i, k) (j, l)) h
  simp only [Matrix.kroneckerAlgEquiv_apply, kroneckerLinearEquiv_tmul, map_zero] at h1
  exact mul_ne_zero hij hkl h1

/-- An element represented by a scheme is, as a matrix on pairs, a finite sum of Kronecker
products of monomial operators; outside the finite set of the sum one of the two monomial
operators vanishes. -/
theorem Scheme.Represents.exists_finset {S : Scheme I K} {X : Matrix ι ι K ⊗[K] Matrix ι ι K}
    (h : S.Represents C s ρ X) :
    ∃ T : Finset (S.V → ℤ),
      (∀ κ, κ ∉ T → monoOp C s ρ S.gA S.wA κ = 0 ∨ monoOp C s ρ S.gB S.wB κ = 0) ∧
      ∀ p q : ι × ι, Matrix.kroneckerAlgEquiv ι ι K X p q =
        ∑ κ ∈ T, monoOp C s ρ S.gA S.wA κ p.1 q.1 * monoOp C s ρ S.gB S.wB κ p.2 q.2 := by
  obtain ⟨hfin, hX⟩ := h
  refine ⟨hfin.toFinset, fun κ hκ => tmul_eq_zero_matrix ?_, fun p q => ?_⟩
  · by_contra hne
    exact hκ ((Set.Finite.mem_toFinset _).2 hne)
  · have h1 : X = ∑ κ ∈ hfin.toFinset, S.term C s ρ κ := by
      rw [hX]
      exact finsum_eq_sum_of_support_subset _ fun κ hκ => (Set.Finite.mem_toFinset _).2 hκ
    rw [h1, map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun κ _ => ?_
    simp [Scheme.term, kroneckerLinearEquiv_tmul]

/-! ### The schemes of the product formula and of its inverse -/

variable (C s)

/-- The scheme of the product formula along the word `w`: the diagonal part, then the sums over
the divided powers of the root vectors of `w`. -/
def braidingScheme (w : List I) : Scheme I K :=
  (Scheme.diag C s 1).mul C (Scheme.prod C
    (expScheme C (braidCoeff C s) (braidInvCoeff C s) braidWord braidInvWord
      (fun j z => if 0 ≤ z then rootCoeff ((s ^ C.index) ^ C.d j) z.toNat else 0) w))

/-- The scheme of the inverse of the product formula along the word `w`: the sums over the
divided powers of the root vectors of `w` with the inverse parameters, in the reverse order,
then the inverse of the diagonal part. -/
def braidingInvScheme (w : List I) : Scheme I K :=
  (Scheme.prod C
    (expScheme C (braidCoeff C s) (braidInvCoeff C s) braidWord braidInvWord
      (fun j z => if 0 ≤ z then rootCoeff ((s ^ C.index) ^ C.d j)⁻¹ z.toNat else 0) w).reverse).mul
    C (Scheme.diag C s (-1))

variable {C s}

/-- The scheme `braidingScheme` represents the product formula. -/
theorem represents_braidingScheme (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (w : List I) :
    (braidingScheme C s w).Represents C s ρ (diagFactor C s ρ * expFactor C s ρ w) := by
  rw [expFactor_eq_prod]
  exact (Scheme.represents_diagFactor hq hW).mul hq hW (Scheme.represents_prod hq hW
    (forall₂_expScheme hq hW (fun j => braidElt_eq_finsum_monoOp hq hW j)
      (fun j => braidElt_inv_eq_finsum_monoOp hq hW j)
      (fun j t => rootCoeff ((s ^ C.index) ^ C.d j) t) w))

/-- The scheme `braidingInvScheme` represents the inverse of the product formula. -/
theorem represents_braidingInvScheme (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (w : List I) :
    (braidingInvScheme C s w).Represents C s ρ (expFactorInv C s ρ w * diagFactorInv C s ρ) := by
  have h1 := Scheme.represents_diag (C := C) (s := s) (ρ := ρ) hq hW (-1)
  simp only [neg_one_mul] at h1
  exact (Scheme.represents_prod hq hW (List.forall₂_reverse_iff.2
    (forall₂_expScheme hq hW (fun j => braidElt_eq_finsum_monoOp hq hW j)
      (fun j => braidElt_inv_eq_finsum_monoOp hq hW j)
      (fun j t => rootCoeff ((s ^ C.index) ^ C.d j)⁻¹ t) w))).mul hq hW h1

/-- The parameter `v_i = (s ^ D) ^ d i` and its inverse are powers of `s`. -/
theorem pow_index_pow_d_eq_zpow (i : I) :
    (s ^ C.index) ^ C.d i = s ^ (C.index * (C.d i : ℤ)) ∧
      ((s ^ C.index) ^ C.d i)⁻¹ = s ^ (-(C.index * (C.d i : ℤ))) := by
  have h := pow_index_pow_d_zpow (C := C) (s := s) i 1
  rw [zpow_one, mul_one] at h
  exact ⟨h, by rw [h, zpow_neg]⟩

/-- The scheme `braidingScheme` is proper, when `s` is not a root of unity. -/
theorem isProper_braidingScheme (hs : ¬ IsOfFinOrder s) (w : List I) :
    (braidingScheme C s w).IsProper s := by
  have hv := zpow_ne_one_of_not_isOfFinOrder hs
  refine (Scheme.isProper_diag hv 1).mul (Scheme.isProper_prod fun S hS => ?_)
  refine isProper_of_mem_expScheme (fun j => isQProper_braidCoeff hs j)
    (fun j => isQProper_braidInvCoeff hs j) braidWord_isAff braidInvWord_isAff (fun j => ?_) w hS
  rw [(pow_index_pow_d_eq_zpow j).1]
  exact isQProperOne_rootCoeff s hv _

/-- The scheme `braidingInvScheme` is proper, when `s` is not a root of unity. -/
theorem isProper_braidingInvScheme (hs : ¬ IsOfFinOrder s) (w : List I) :
    (braidingInvScheme C s w).IsProper s := by
  have hv := zpow_ne_one_of_not_isOfFinOrder hs
  refine (Scheme.isProper_prod fun S hS => ?_).mul (Scheme.isProper_diag hv (-1))
  refine isProper_of_mem_expScheme (fun j => isQProper_braidCoeff hs j)
    (fun j => isQProper_braidInvCoeff hs j) braidWord_isAff braidInvWord_isAff (fun j => ?_) w
    (List.mem_reverse.1 hS)
  rw [(pow_index_pow_d_eq_zpow j).2]
  exact isQProperOne_rootCoeff s hv _

omit [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι] in
/-- Two finite sums of Kronecker products of families of matrices with the same parameters may
be taken over one finite set, outside of which one matrix of each product vanishes. -/
theorem exists_finset_sum_kronecker {V : Type*} (A₁ B₁ A₂ B₂ : (V → ℤ) → Matrix ι ι K)
    (M₁ M₂ : Matrix (ι × ι) (ι × ι) K)
    (h₁ : ∃ T : Finset (V → ℤ), (∀ κ, κ ∉ T → A₁ κ = 0 ∨ B₁ κ = 0) ∧
      ∀ p q : ι × ι, M₁ p q = ∑ κ ∈ T, A₁ κ p.1 q.1 * B₁ κ p.2 q.2)
    (h₂ : ∃ T : Finset (V → ℤ), (∀ κ, κ ∉ T → A₂ κ = 0 ∨ B₂ κ = 0) ∧
      ∀ p q : ι × ι, M₂ p q = ∑ κ ∈ T, A₂ κ p.1 q.1 * B₂ κ p.2 q.2) :
    ∃ T : Finset (V → ℤ),
      (∀ κ, κ ∉ T → (A₁ κ = 0 ∨ B₁ κ = 0) ∧ (A₂ κ = 0 ∨ B₂ κ = 0)) ∧
      ∀ p q : ι × ι, M₁ p q = ∑ κ ∈ T, A₁ κ p.1 q.1 * B₁ κ p.2 q.2 ∧
        M₂ p q = ∑ κ ∈ T, A₂ κ p.1 q.1 * B₂ κ p.2 q.2 := by
  classical
  obtain ⟨T₁, hT₁, hM₁⟩ := h₁
  obtain ⟨T₂, hT₂, hM₂⟩ := h₂
  refine ⟨T₁ ∪ T₂, fun κ hκ => ⟨hT₁ κ fun h => hκ (Finset.mem_union_left _ h),
    hT₂ κ fun h => hκ (Finset.mem_union_right _ h)⟩, fun p q => ⟨?_, ?_⟩⟩
  · rw [hM₁]
    refine Finset.sum_subset Finset.subset_union_left fun κ _ hκ => ?_
    rcases hT₁ κ hκ with h | h
    · rw [h, Matrix.zero_apply, zero_mul]
    · rw [h, Matrix.zero_apply, mul_zero]
  · rw [hM₂]
    refine Finset.sum_subset Finset.subset_union_right fun κ _ hκ => ?_
    rcases hT₂ κ hκ with h | h
    · rw [h, Matrix.zero_apply, zero_mul]
    · rw [h, Matrix.zero_apply, mul_zero]

/-- Two proper schemes can be given the same parameters: the monomial operators of both, with
`q`-proper scalar functions and affine exponents on the sum of the two types of parameters, and
one finite set over which both elements that they represent in a module are the sums of the
Kronecker products. -/
theorem Scheme.exists_common (hv : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) (S₁ S₂ : Scheme I K)
    (h₁ : S₁.IsProper s) (h₂ : S₂.IsProper s) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (g₁A g₁B g₂A g₂B : (I ⊕ V → ℤ) → K)
      (w₁A w₁B w₂A w₂B : PWord I V),
      (IsQProper s g₁A ∧ IsQProper s g₁B ∧ w₁A.IsAff ∧ w₁B.IsAff) ∧
      (IsQProper s g₂A ∧ IsQProper s g₂B ∧ w₂A.IsAff ∧ w₂B.IsAff) ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
        (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K),
        (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) → (⨆ μ, weightVectors C s ρ μ = ⊤) →
        ∀ X₁ X₂ : Matrix ι ι K ⊗[K] Matrix ι ι K, S₁.Represents C s ρ X₁ →
          S₂.Represents C s ρ X₂ → ∃ T : Finset (V → ℤ),
            (∀ κ, κ ∉ T → (monoOp C s ρ g₁A w₁A κ = 0 ∨ monoOp C s ρ g₁B w₁B κ = 0) ∧
              (monoOp C s ρ g₂A w₂A κ = 0 ∨ monoOp C s ρ g₂B w₂B κ = 0)) ∧
            ∀ p q : ι × ι,
              Matrix.kroneckerAlgEquiv ι ι K X₁ p q =
                ∑ κ ∈ T, monoOp C s ρ g₁A w₁A κ p.1 q.1 * monoOp C s ρ g₁B w₁B κ p.2 q.2 ∧
              Matrix.kroneckerAlgEquiv ι ι K X₂ p q =
                ∑ κ ∈ T, monoOp C s ρ g₂A w₂A κ p.1 q.1 * monoOp C s ρ g₂B w₂B κ p.2 q.2 := by
  have hP₁ : (S₁.mul C (Scheme.delta I K S₂.V)).IsProper s := h₁.mul (Scheme.isProper_delta hv _)
  have hP₂ : ((Scheme.delta I K S₁.V).mul C S₂).IsProper s := (Scheme.isProper_delta hv _).mul h₂
  refine ⟨S₁.V ⊕ S₂.V, inferInstance, inferInstance,
    (S₁.mul C (Scheme.delta I K S₂.V)).gA, (S₁.mul C (Scheme.delta I K S₂.V)).gB,
    ((Scheme.delta I K S₁.V).mul C S₂).gA, ((Scheme.delta I K S₁.V).mul C S₂).gB,
    (S₁.mul C (Scheme.delta I K S₂.V)).wA, (S₁.mul C (Scheme.delta I K S₂.V)).wB,
    ((Scheme.delta I K S₁.V).mul C S₂).wA, ((Scheme.delta I K S₁.V).mul C S₂).wB, hP₁, hP₂, ?_⟩
  intro ι _ _ ρ hq hW X₁ X₂ hX₁ hX₂
  have e₁ : (S₁.mul C (Scheme.delta I K S₂.V)).Represents C s ρ X₁ := by
    have h := hX₁.mul hq hW (Scheme.represents_delta hq hW S₂.V)
    rwa [mul_one] at h
  have e₂ : ((Scheme.delta I K S₁.V).mul C S₂).Represents C s ρ X₂ := by
    have h := (Scheme.represents_delta hq hW S₁.V).mul hq hW hX₂
    rwa [one_mul] at h
  exact exists_finset_sum_kronecker _ _ _ _ _ _ e₁.exists_finset e₂.exists_finset

/-- The braiding of a module which is the sum of its weight spaces, and its inverse, are finite
sums of Kronecker products of two monomial operators: the parameters of the sums, the words and
the `q`-proper scalar functions of the monomial operators do not depend on the module, and the
finite set of the sum may be taken so that outside it one of the two monomial operators
vanishes.  The Boolean `true` stands for the braiding and `false` for its inverse. -/
theorem exists_scheme_braiding (hC : C.IsFiniteType) (hs : ¬ IsOfFinOrder s) {w₀ : List I}
    (hw₀ : C.IsLongestWord w₀) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (gA gB : Bool → (I ⊕ V → ℤ) → K)
      (wA wB : Bool → PWord I V),
      (∀ b, IsQProper s (gA b) ∧ IsQProper s (gB b) ∧ (wA b).IsAff ∧ (wB b).IsAff) ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
        (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K),
        (⨆ μ, weightVectors C s ρ μ = ⊤) → ∃ T : Finset (V → ℤ),
          (∀ b κ, κ ∉ T →
            monoOp C s ρ (gA b) (wA b) κ = 0 ∨ monoOp C s ρ (gB b) (wB b) κ = 0) ∧
          ∀ b : Bool, (if b then braiding C s ρ ρ w₀ else (braiding C s ρ ρ w₀)⁻¹) =
            ∑ κ ∈ T, Matrix.of fun p q : ι × ι =>
              monoOp C s ρ (gA b) (wA b) κ p.1 q.2 * monoOp C s ρ (gB b) (wB b) κ p.2 q.1 := by
  have hv := zpow_ne_one_of_not_isOfFinOrder hs
  have hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1 := fun n hn h => by
    rw [← zpow_natCast, ← zpow_mul] at h
    exact hv _ (mul_ne_zero (C.index_pos hC).ne' (by exact_mod_cast hn)) h
  obtain ⟨V, hV₁, hV₂, g₁A, g₁B, g₂A, g₂B, w₁A, w₁B, w₂A, w₂B, hp₁, hp₂, hrep⟩ :=
    Scheme.exists_common (C := C) hv (braidingScheme C s w₀) (braidingInvScheme C s w₀)
      (isProper_braidingScheme hs w₀) (isProper_braidingInvScheme hs w₀)
  refine ⟨V, hV₁, hV₂, fun b => if b then g₁A else g₂B, fun b => if b then g₁B else g₂A,
    fun b => if b then w₁A else w₂B, fun b => if b then w₁B else w₂A, ?_, ?_⟩
  · rintro (_ | _)
    · simpa using ⟨hp₂.2.1, hp₂.1, hp₂.2.2.2, hp₂.2.2.1⟩
    · simpa using hp₁
  · intro ι _ _ ρ hW
    obtain ⟨T, hT, hX⟩ := hrep ρ hq hW _ _ (represents_braidingScheme hq hW w₀)
      (represents_braidingInvScheme hq hW w₀)
    refine ⟨T, ?_, ?_⟩
    · rintro (_ | _) κ hκ
      · simpa using (hT κ hκ).2.symm
      · simpa using (hT κ hκ).1
    · rintro (_ | _)
      · simp only [Bool.false_eq_true, if_false]
        rw [braiding_inv_eq hq hW hw₀]
        ext p q
        rw [Matrix.submatrix_apply, (hX _ _).2, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun κ _ => ?_
        simp only [Matrix.of_apply, Prod.fst_swap, Prod.snd_swap, id_eq]
        exact mul_comm _ _
      · simp only [if_true]
        rw [braiding_eq_submatrix hw₀]
        ext p q
        rw [Matrix.submatrix_apply, (hX _ _).1, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun κ _ => ?_
        simp only [Matrix.of_apply, Prod.fst_swap, Prod.snd_swap, id_eq]

end QuantumGroup

end
