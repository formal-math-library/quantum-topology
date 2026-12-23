/-
The schemes of the factors of the product formula: one-leg sums, the diagonal part, and the
exponential of a simple root.
-/
import Canon.Lemmas.QHolonomic.SimpleLie.Scheme

/-!
# The schemes of the factors of the product formula

This file gives the schemes (`QuantumGroup.Scheme`) of the elementary factors from which the
product formula of the R-matrix of a module is built:

* `QuantumGroup.Scheme.left`, `QuantumGroup.Scheme.right`: a sum of monomial operators in one
  tensor factor, the other factor being `1`;
* `QuantumGroup.Scheme.diag`: the diagonal part `∑ s ^ (e D (λ, μ)) • P_λ ⊗ P_μ`;
* `QuantumGroup.Scheme.theta`: a sum `∑_t c t • E_i^(t) ⊗ F_i^(t)` over the divided powers of a
  simple root.

Each is shown to represent the corresponding element in every module which is the sum of its
weight spaces, and to be proper when its coefficients are.
-/

open scoped TensorProduct

noncomputable section

namespace QHolonomic

/-- A sum over a type is the sum over the domain of an injective map whose range contains the
support. -/
theorem finsum_eq_finsum_comp_of_injective {α β M : Type*} [AddCommMonoid M] (e : β → α)
    (he : Function.Injective e) (f : α → M) (h : ∀ a, a ∉ Set.range e → f a = 0) :
    ∑ᶠ a, f a = ∑ᶠ b, f (e b) := by
  classical
  rw [← finsum_mem_range he, finsum_mem_def]
  refine finsum_congr fun a => ?_
  by_cases ha : a ∈ Set.range e
  · rw [Set.indicator_of_mem ha]
  · rw [Set.indicator_of_notMem ha, h a ha]

/-- A sum over the integers of a function that vanishes on the negative integers is the sum over
the natural numbers. -/
theorem finsum_int_eq_finsum_nat {M : Type*} [AddCommMonoid M] (f : ℤ → M)
    (h : ∀ z : ℤ, z < 0 → f z = 0) : ∑ᶠ z : ℤ, f z = ∑ᶠ n : ℕ, f n := by
  refine finsum_eq_finsum_comp_of_injective (fun n : ℕ => (n : ℤ)) Nat.cast_injective f
    fun a ha => h a ?_
  by_contra hneg
  exact ha ⟨a.toNat, Int.toNat_of_nonneg (not_lt.1 hneg)⟩

variable {K : Type*} [Field K]

/-- The extension by zero to the negative integers of a sequence that satisfies a first-order
recursion `c (n + 1) = ρ n * c n`, with `ρ` a Laurent polynomial in `v ^ n`, is `q`-proper. -/
theorem isQProperOne_of_nat_rec (v : Kˣ) (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (c : ℕ → K) (c₀ : ℕ)
    (ρ : (Unit → ℤ) → K) (hρ : ρ ∈ polySpan v Unit c₀)
    (hrec : ∀ n : ℕ, c (n + 1) = ρ (fun _ => (n : ℤ)) * c n) :
    IsQProperOne v (fun z : ℤ => if 0 ≤ z then c z.toNat else 0) := by
  refine isQProperOne_of_forward v hv _ c₀ ρ hρ (fun x hx => if_neg (not_le.2 hx)) fun x hx => ?_
  have h1 : (x + 1).toNat = x.toNat + 1 := by omega
  have h2 : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg hx
  rw [if_pos (by omega), if_pos hx, h1, hrec, h2]

variable {J : Type*} [Fintype J] [DecidableEq J] {I : Type*} [Fintype I]

/-- The indicator that two families of coordinates agree is `q`-proper. -/
theorem isQProper_prod_kron_coord (v : Kˣ) (hv : ∀ n : ℤ, n ≠ 0 → v ^ n ≠ 1) (a b : I → J) :
    IsQProper v (fun z : J → ℤ => ∏ i, kron K (z (a i) - z (b i))) := by
  have h := isQProper_prod (v := v) (Finset.univ : Finset I)
    (fun i => fun z : J → ℤ => kron K (z (a i) - z (b i))) fun i _ =>
      (isQProperOne_kron (K := K) v hv).comp_aff ((isAff_coord (a i)).sub (isAff_coord (b i)))
  have e : (fun z : J → ℤ => ∏ i, kron K (z (a i) - z (b i))) =
      ∏ i, fun z : J → ℤ => kron K (z (a i) - z (b i)) := by
    funext z
    rw [Finset.prod_apply]
  rw [e]
  exact h

omit [Fintype J] [DecidableEq J] [Fintype I] in
/-- A power with a sum in the exponent is the product of the powers. -/
theorem val_zpow_sum (v : Kˣ) {α : Type*} (t : Finset α) (f : α → ℤ) :
    ((v ^ (∑ i ∈ t, f i) : Kˣ) : K) = ∏ i ∈ t, ((v ^ f i : Kˣ) : K) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add, Units.val_mul, ih]

/-- `v` raised to a bilinear form in two families of coordinates is `q`-proper. -/
theorem isQProper_exp_bilinear (v : Kˣ) (M : I → I → ℤ) (a b : I → J) :
    IsQProper v (fun z : J → ℤ => ((v ^ (∑ i, ∑ j, z (a i) * M i j * z (b j)) : Kˣ) : K)) := by
  have h1 : ∀ i j, IsQProper v (fun z : J → ℤ => ((v ^ (z (a i) * M i j * z (b j)) : Kˣ) : K)) := by
    intro i j
    have h := isQProper_bilin_aff (K := K) v ((isAff_coord (a i)).const_mul (M i j))
      (isAff_coord (b j))
    have e : (fun z : J → ℤ => ((v ^ (z (a i) * M i j * z (b j)) : Kˣ) : K)) =
        fun z : J → ℤ => ((v ^ (M i j * z (a i) * z (b j)) : Kˣ) : K) := by
      funext z
      rw [mul_comm (z (a i))]
    rw [e]
    exact h
  have h2 := isQProper_prod (v := v) (Finset.univ : Finset I)
    (fun i => ∏ j, fun z : J → ℤ => ((v ^ (z (a i) * M i j * z (b j)) : Kˣ) : K)) fun i _ =>
      isQProper_prod (v := v) (Finset.univ : Finset I) _ fun j _ => h1 i j
  have e : (fun z : J → ℤ => ((v ^ (∑ i, ∑ j, z (a i) * M i j * z (b j)) : Kˣ) : K)) =
      ∏ i, ∏ j, fun z : J → ℤ => ((v ^ (z (a i) * M i j * z (b j)) : Kˣ) : K) := by
    funext z
    rw [Finset.prod_apply, val_zpow_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_apply, val_zpow_sum]
  rw [e]
  exact h2

end QHolonomic

namespace QuantumGroup

open QHolonomic

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
variable {K : Type*} [Field K] {s : Kˣ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}
variable {V : Type*}

/-- The monomial operator of a scalar function that does not depend on the weight is the scalar
times the word. -/
theorem monoOp_const (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (c : (V → ℤ) → K) (w : PWord I V) (κ : V → ℤ) :
    monoOp C s ρ (fun z => c (z ∘ Sum.inr)) w κ = c κ • ρ (wordElt C s (w.eval κ)) := by
  refine matrix_ext_of_mul_weightProj hq hW fun ν => ?_
  rw [monoOp_mul_weightProj hq hW, smul_mul_assoc]
  simp

/-- The monomial operator of the empty word whose scalar function is a scalar times the
indicator of a weight is the scalar times the projection onto the weight space. -/
theorem monoOp_proj (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (c : (V → ℤ) → K) (μ : (V → ℤ) → I → ℤ) (κ : V → ℤ) :
    monoOp C s ρ (fun z => c (z ∘ Sum.inr) * ∏ i, kron K (z (Sum.inl i) - μ (z ∘ Sum.inr) i))
        ([] : PWord I V) κ = c κ • weightProj C s ρ (μ κ) := by
  refine matrix_ext_of_mul_weightProj hq hW fun ν => ?_
  rw [monoOp_mul_weightProj hq hW, smul_mul_assoc, weightProj_mul hq hW]
  have hw : ρ (wordElt C s (PWord.eval ([] : PWord I V) κ)) = 1 := by simp [PWord.eval]
  have hz : ((Sum.elim ν κ : I ⊕ V → ℤ) ∘ Sum.inr) = κ := rfl
  simp only [hw, one_mul, hz, Sum.elim_inl]
  by_cases h : μ κ = ν
  · subst h
    have h1 : ∏ i, kron K (μ κ i - μ κ i) = 1 :=
      Finset.prod_eq_one fun i _ => by simp [kron]
    rw [h1, mul_one, if_pos rfl]
  · have h1 : ∏ i, kron K (ν i - μ κ i) = 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [kron, sub_eq_zero, Ne.symm hi]
    rw [h1, mul_zero, zero_smul, if_neg h, smul_zero]

/-- The scheme of a sum of monomial operators in the first tensor factor. -/
def Scheme.left (V : Type) [Fintype V] [DecidableEq V] (g : (I ⊕ V → ℤ) → K) (w : PWord I V) :
    Scheme I K where
  V := V
  gA := g
  wA := w
  gB := fun _ => 1
  wB := []

/-- The scheme of a sum of monomial operators in the second tensor factor. -/
def Scheme.right (V : Type) [Fintype V] [DecidableEq V] (g : (I ⊕ V → ℤ) → K) (w : PWord I V) :
    Scheme I K where
  V := V
  gA := fun _ => 1
  wA := []
  gB := g
  wB := w

/-- The monomial operator of the constant scalar `1` and the empty word is the unit matrix. -/
theorem monoOp_one_nil (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (κ : V → ℤ) :
    monoOp C s ρ (fun _ : I ⊕ V → ℤ => (1 : K)) ([] : PWord I V) κ = 1 := by
  have h0 := monoOp_nil_const (C := C) (s := s) (ρ := ρ) hq hW (fun _ : V → ℤ => (1 : K)) κ
  rwa [one_smul] at h0

/-- The term of the scheme `Scheme.left`. -/
theorem Scheme.term_left (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {V : Type} [Fintype V] [DecidableEq V]
    (g : (I ⊕ V → ℤ) → K) (w : PWord I V) (κ : V → ℤ) :
    (Scheme.left V g w).term C s ρ κ = monoOp C s ρ g w κ ⊗ₜ[K] (1 : Matrix ι ι K) := by
  change monoOp C s ρ g w κ ⊗ₜ[K] monoOp C s ρ (fun _ => 1) ([] : PWord I V) κ = _
  rw [monoOp_one_nil hq hW]

/-- The term of the scheme `Scheme.right`. -/
theorem Scheme.term_right (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {V : Type} [Fintype V] [DecidableEq V]
    (g : (I ⊕ V → ℤ) → K) (w : PWord I V) (κ : V → ℤ) :
    (Scheme.right V g w).term C s ρ κ = (1 : Matrix ι ι K) ⊗ₜ[K] monoOp C s ρ g w κ := by
  change monoOp C s ρ (fun _ => 1) ([] : PWord I V) κ ⊗ₜ[K] monoOp C s ρ g w κ = _
  rw [monoOp_one_nil hq hW]

/-- A sum of monomial operators, tensored with `1` on the right, is represented by the scheme
`Scheme.left`. -/
theorem Scheme.represents_left (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {V : Type} [Fintype V] [DecidableEq V]
    {g : (I ⊕ V → ℤ) → K} {w : PWord I V} {X : Matrix ι ι K}
    (hfin : (Function.support (monoOp C s ρ g w)).Finite) (hX : X = ∑ᶠ κ, monoOp C s ρ g w κ) :
    (Scheme.left V g w).Represents C s ρ (X ⊗ₜ[K] (1 : Matrix ι ι K)) := by
  have e : (Scheme.left V g w).term C s ρ = fun κ : V → ℤ =>
      (Algebra.TensorProduct.includeLeft : Matrix ι ι K →ₐ[K] Matrix ι ι K ⊗[K] Matrix ι ι K)
        (monoOp C s ρ g w κ) :=
    funext fun κ => Scheme.term_left hq hW g w κ
  refine ⟨?_, ?_⟩
  · rw [e]
    refine hfin.subset fun κ hκ h0 => hκ ?_
    change (Algebra.TensorProduct.includeLeft : Matrix ι ι K →ₐ[K] _) (monoOp C s ρ g w κ) = 0
    rw [h0, map_zero]
  · rw [e, hX]
    exact (Algebra.TensorProduct.includeLeft :
      Matrix ι ι K →ₐ[K] Matrix ι ι K ⊗[K] Matrix ι ι K).toAddMonoidHom.map_finsum hfin

/-- A sum of monomial operators, tensored with `1` on the left, is represented by the scheme
`Scheme.right`. -/
theorem Scheme.represents_right (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {V : Type} [Fintype V] [DecidableEq V]
    {g : (I ⊕ V → ℤ) → K} {w : PWord I V} {X : Matrix ι ι K}
    (hfin : (Function.support (monoOp C s ρ g w)).Finite) (hX : X = ∑ᶠ κ, monoOp C s ρ g w κ) :
    (Scheme.right V g w).Represents C s ρ ((1 : Matrix ι ι K) ⊗ₜ[K] X) := by
  have e : (Scheme.right V g w).term C s ρ = fun κ : V → ℤ =>
      (Algebra.TensorProduct.includeRight : Matrix ι ι K →ₐ[K] Matrix ι ι K ⊗[K] Matrix ι ι K)
        (monoOp C s ρ g w κ) :=
    funext fun κ => Scheme.term_right hq hW g w κ
  refine ⟨?_, ?_⟩
  · rw [e]
    refine hfin.subset fun κ hκ h0 => hκ ?_
    change (Algebra.TensorProduct.includeRight : Matrix ι ι K →ₐ[K] _) (monoOp C s ρ g w κ) = 0
    rw [h0, map_zero]
  · rw [e, hX]
    exact (Algebra.TensorProduct.includeRight :
      Matrix ι ι K →ₐ[K] Matrix ι ι K ⊗[K] Matrix ι ι K).toAddMonoidHom.map_finsum hfin

/-- The scheme `Scheme.left` is proper when its scalar function is `q`-proper and its word has
affine exponents. -/
theorem Scheme.isProper_left {V : Type} [Fintype V] [DecidableEq V] {g : (I ⊕ V → ℤ) → K}
    {w : PWord I V} (hg : IsQProper s g) (hw : w.IsAff) : (Scheme.left V g w).IsProper s :=
  ⟨hg, isQProper_const s 1, hw, fun _ h => absurd h (List.not_mem_nil)⟩

/-- The scheme `Scheme.right` is proper when its scalar function is `q`-proper and its word has
affine exponents. -/
theorem Scheme.isProper_right {V : Type} [Fintype V] [DecidableEq V] {g : (I ⊕ V → ℤ) → K}
    {w : PWord I V} (hg : IsQProper s g) (hw : w.IsAff) : (Scheme.right V g w).IsProper s :=
  ⟨isQProper_const s 1, hg, fun _ h => absurd h (List.not_mem_nil), hw⟩

end QuantumGroup

end
