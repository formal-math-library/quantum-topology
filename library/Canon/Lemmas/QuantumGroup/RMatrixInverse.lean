/-
The universal R-matrix of weight-graded divided-power data is a unit of a subring.
-/
import Canon.QuantumGroup.WeightBraiding
import Canon.Lemmas.QuantumGroup.Integrality
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Span.Basic

/-!
# The universal R-matrix is invertible inside a subring

The universal R-matrix `QuantumGroup.rMatrixFormula` of weight-graded divided-power data in an algebra
`B` over a commutative ring `k` is a product of a diagonal factor and of one factor for each
letter of the word.  This file shows that, when the data lie in a subring `S` of `B` which is
stable under a coefficient subring of `k`, the R-matrix lies in any subring of `B ⊗[k] B` that
contains the pure tensors of elements of `S`, and that it has a two-sided inverse there.

* `QuantumGroup.braidElt_mem`: Lusztig's braid element lies in the subring.
* `QuantumGroup.exists_braidConj_eq_mul_mul`: conjugation along a word is conjugation by one
  invertible element of the subring.
* `QuantumGroup.finsum_smul_proj_tmul_proj_mul`: the diagonal factors of inverse characters are
  inverse to each other.
* `QuantumGroup.rootFactor_mem_and_exists_inverse`: one root factor is unipotent up to conjugation,
  hence invertible in the subring.
* `QuantumGroup.rMatrix_mem_and_exists_inverse`: the R-matrix and an inverse lie in the subring.
-/

open TensorProduct

namespace QuantumGroup

variable {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B] {I : Type*}

/-- The sum of the weight projections with a prescribed coordinate lies in every subring that
contains all the weight projections. -/
theorem coordProj_mem (S : Subring B) (P : (I → ℤ) → B) (hP : ∀ μ, P μ ∈ S) (i : I) (n : ℤ) :
    coordProj P i n ∈ S := by
  unfold coordProj
  refine finsum_induction (· ∈ S) S.zero_mem (fun _ _ => S.add_mem) fun μ => ?_
  exact finsum_induction (· ∈ S) S.zero_mem (fun _ _ => S.add_mem) fun _ => hP μ

/-- Lusztig's braid element of divided powers and projections that lie in a subring `S` lies in
`S`, provided that `S` is stable under a subring of scalars containing the parameter and its
inverse. -/
theorem braidElt_mem (A' : Subring k) (S : Subring B) (hS : ∀ a ∈ A', ∀ x ∈ S, a • x ∈ S)
    (v : kˣ) (hv : (v : k) ∈ A') (hv' : ((v⁻¹ : kˣ) : k) ∈ A') (e f : ℕ → B) (P : ℤ → B)
    (he : ∀ t, e t ∈ S) (hf : ∀ t, f t ∈ S) (hP : ∀ n, P n ∈ S) :
    braidElt v e f P ∈ S := by
  unfold braidElt
  refine finsum_induction (· ∈ S) S.zero_mem (fun _ _ => S.add_mem) fun x => ?_
  unfold braidTerm
  exact hS _ (A'.mul_mem (A'.pow_mem (A'.neg_mem A'.one_mem) _) (val_zpow_mem A' v hv hv' _)) _
    (S.mul_mem (S.mul_mem (S.mul_mem (he _) (hf _)) (he _)) (hP _))

/-- Conjugation by the braid elements along a word is conjugation by a single element `g` with
a two-sided inverse `g'`, both in any subring containing the braid elements and their
inverses. -/
theorem exists_braidConj_eq_mul_mul (S : Subring B) (v : I → kˣ) (e f : I → ℕ → B)
    (P : (I → ℤ) → B)
    (hTS : ∀ i, braidElt (v i) (e i) (f i) (coordProj P i) ∈ S)
    (hTS' : ∀ i, braidElt (v i)⁻¹ (f i) (e i) (fun n => coordProj P i (-n)) ∈ S)
    (hT : ∀ i, braidElt (v i) (e i) (f i) (coordProj P i) *
      braidElt (v i)⁻¹ (f i) (e i) (fun n => coordProj P i (-n)) = 1)
    (hT' : ∀ i, braidElt (v i)⁻¹ (f i) (e i) (fun n => coordProj P i (-n)) *
      braidElt (v i) (e i) (f i) (coordProj P i) = 1) (u : List I) :
    ∃ g ∈ S, ∃ g' ∈ S, g * g' = 1 ∧ g' * g = 1 ∧ ∀ x, braidConj v e f P u x = g * x * g' := by
  induction u with
  | nil =>
    exact ⟨1, S.one_mem, 1, S.one_mem, one_mul 1, one_mul 1, fun x => by simp [braidConj]⟩
  | cons i u ih =>
    obtain ⟨g, hg, g', hg', h1, h2, h3⟩ := ih
    refine ⟨_ * g, S.mul_mem (hTS i) hg, g' * _, S.mul_mem hg' (hTS' i), ?_, ?_, fun x => ?_⟩
    · calc braidElt (v i) (e i) (f i) (coordProj P i) * g *
            (g' * braidElt (v i)⁻¹ (f i) (e i) (fun n => coordProj P i (-n)))
          = braidElt (v i) (e i) (f i) (coordProj P i) * (g * g') *
            braidElt (v i)⁻¹ (f i) (e i) (fun n => coordProj P i (-n)) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h1, mul_one, hT]
    · calc g' * braidElt (v i)⁻¹ (f i) (e i) (fun n => coordProj P i (-n)) *
            (braidElt (v i) (e i) (f i) (coordProj P i) * g)
          = g' * (braidElt (v i)⁻¹ (f i) (e i) (fun n => coordProj P i (-n)) *
            braidElt (v i) (e i) (f i) (coordProj P i)) * g := by
            simp only [mul_assoc]
        _ = 1 := by rw [hT', mul_one, h2]
    · have hcons : braidConj v e f P (i :: u) x =
          braidElt (v i) (e i) (f i) (coordProj P i) * braidConj v e f P u x *
            braidElt (v i)⁻¹ (f i) (e i) (fun n => coordProj P i (-n)) := rfl
      rw [hcons, h3]
      simp only [mul_assoc]

/-- The diagonal factor `∑ χ μ ν • P μ ⊗ P ν` lies in a subring of the tensor square that contains
the pure tensors of a subring holding the projections and is stable under the coefficients. -/
theorem finsum_smul_proj_tmul_proj_mem (A' : Subring k) (S : Subring B)
    (S₂ : Subring (B ⊗[k] B)) (hS₂ : ∀ a ∈ A', ∀ z ∈ S₂, a • z ∈ S₂)
    (htmul : ∀ x ∈ S, ∀ y ∈ S, x ⊗ₜ[k] y ∈ S₂) (χ : (I → ℤ) → (I → ℤ) → k)
    (P : (I → ℤ) → B) (hχ : ∀ μ ν, χ μ ν ∈ A') (hP : ∀ μ, P μ ∈ S) :
    (∑ᶠ x : (I → ℤ) × (I → ℤ), χ x.1 x.2 • (P x.1 ⊗ₜ[k] P x.2)) ∈ S₂ :=
  finsum_induction (· ∈ S₂) S₂.zero_mem (fun _ _ => S₂.add_mem) fun _ =>
    hS₂ _ (hχ _ _) _ (htmul _ (hP _) _ (hP _))

/-- For a finite complete family of orthogonal idempotents `P μ`, the diagonal factors
`∑ χ μ ν • P μ ⊗ P ν` of two pointwise inverse coefficient functions multiply to one. -/
theorem finsum_smul_proj_tmul_proj_mul (χ χ' : (I → ℤ) → (I → ℤ) → k) (P : (I → ℤ) → B)
    (hχχ' : ∀ μ ν, χ μ ν * χ' μ ν = 1) (hPidem : ∀ μ, P μ * P μ = P μ)
    (hPorth : ∀ μ ν, μ ≠ ν → P μ * P ν = 0) (hPfin : {μ | P μ ≠ 0}.Finite)
    (hPsum : ∑ᶠ μ, P μ = 1) :
    (∑ᶠ x : (I → ℤ) × (I → ℤ), χ x.1 x.2 • (P x.1 ⊗ₜ[k] P x.2)) *
      (∑ᶠ x : (I → ℤ) × (I → ℤ), χ' x.1 x.2 • (P x.1 ⊗ₜ[k] P x.2)) = 1 := by
  classical
  have hsupp : ∀ ψ : (I → ℤ) → (I → ℤ) → k,
      (∑ᶠ x : (I → ℤ) × (I → ℤ), ψ x.1 x.2 • (P x.1 ⊗ₜ[k] P x.2)) =
        ∑ x ∈ hPfin.toFinset ×ˢ hPfin.toFinset, ψ x.1 x.2 • (P x.1 ⊗ₜ[k] P x.2) := by
    intro ψ
    refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
    rw [Finset.coe_product, Set.mem_prod]
    by_contra hcon
    apply hx
    rw [not_and_or] at hcon
    rcases hcon with h | h
    · have h0 : P x.1 = 0 := by simpa using h
      simp [h0]
    · have h0 : P x.2 = 0 := by simpa using h
      simp [h0]
  have hone : ∑ μ ∈ hPfin.toFinset, P μ = 1 := by
    rw [← hPsum]
    refine (finsum_eq_sum_of_support_subset _ fun μ hμ => ?_).symm
    simpa using hμ
  have hdiag : ∀ x ∈ hPfin.toFinset ×ˢ hPfin.toFinset,
      ∑ y ∈ hPfin.toFinset ×ˢ hPfin.toFinset,
        χ x.1 x.2 • (P x.1 ⊗ₜ[k] P x.2) * χ' y.1 y.2 • (P y.1 ⊗ₜ[k] P y.2) =
      P x.1 ⊗ₜ[k] P x.2 := by
    intro x hx
    rw [Finset.sum_eq_single x]
    · rw [smul_mul_smul_comm, hχχ', one_smul, Algebra.TensorProduct.tmul_mul_tmul, hPidem,
        hPidem]
    · intro y _ hyx
      rw [smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul]
      by_cases h1 : x.1 = y.1
      · have h2 : x.2 ≠ y.2 := fun h2 => hyx (Prod.ext h1.symm h2.symm)
        rw [hPorth _ _ h2, tmul_zero, smul_zero]
      · rw [hPorth _ _ h1, zero_tmul, smul_zero]
    · intro h
      exact absurd hx h
  rw [hsupp χ, hsupp χ', Finset.sum_mul_sum, Finset.sum_congr rfl hdiag, Finset.sum_product]
  simp_rw [← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, hone]
  exact Algebra.TensorProduct.one_def.symm

/-- Left multiplication by a sum of tensors whose first factors are divided powers of positive
degree raises the filtration of the tensor square by the degree of the first factor. -/
theorem sum_smul_tmul_mul_mem_span (E : ℕ → B) (q : ℕ → ℕ → k)
    (hmul : ∀ t u, E t * E u = q t u • E (t + u)) (M : ℕ) (a : ℕ → k) (y : ℕ → B) (m : ℕ)
    (z : B ⊗[k] B)
    (hz : z ∈ Submodule.span k {z : B ⊗[k] B | ∃ (t : ℕ) (b : B), m ≤ t ∧ z = E t ⊗ₜ[k] b}) :
    (∑ t ∈ Finset.range M, a t • (E (t + 1) ⊗ₜ[k] y t)) * z ∈
      Submodule.span k {z : B ⊗[k] B | ∃ (t : ℕ) (b : B), m + 1 ≤ t ∧ z = E t ⊗ₜ[k] b} := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨u, b, hu, rfl⟩ := hz
    rw [Finset.sum_mul]
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, hmul, ← TensorProduct.smul_tmul']
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨t + 1 + u, y t * b, by omega, rfl⟩))
  | zero =>
    rw [mul_zero]
    exact Submodule.zero_mem _
  | add z z' _ _ hz hz' =>
    rw [mul_add]
    exact Submodule.add_mem _ hz hz'
  | smul c z _ hz =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c hz

/-- A sum of tensors whose first factors are divided powers of positive degree is nilpotent when
the divided powers vanish from some degree on. -/
theorem sum_smul_tmul_pow_eq_zero (E : ℕ → B) (q : ℕ → ℕ → k) (hE0 : E 0 = 1)
    (hmul : ∀ t u, E t * E u = q t u • E (t + u)) (N : ℕ) (hN : ∀ t, N ≤ t → E t = 0)
    (M : ℕ) (a : ℕ → k) (y : ℕ → B) :
    (∑ t ∈ Finset.range M, a t • (E (t + 1) ⊗ₜ[k] y t)) ^ N = 0 := by
  have key : ∀ j, (∑ t ∈ Finset.range M, a t • (E (t + 1) ⊗ₜ[k] y t)) ^ j ∈
      Submodule.span k {z : B ⊗[k] B | ∃ (t : ℕ) (b : B), j ≤ t ∧ z = E t ⊗ₜ[k] b} := by
    intro j
    induction j with
    | zero =>
      rw [pow_zero]
      exact Submodule.subset_span ⟨0, 1, le_rfl, by rw [hE0]; exact Algebra.TensorProduct.one_def⟩
    | succ j ih =>
      rw [pow_succ']
      exact sum_smul_tmul_mul_mem_span E q hmul M a y j _ ih
  have hbot : Submodule.span k {z : B ⊗[k] B | ∃ (t : ℕ) (b : B), N ≤ t ∧ z = E t ⊗ₜ[k] b} = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro z ⟨t, b, ht, rfl⟩
    rw [hN t ht, zero_tmul]
  have hmem := key N
  rwa [hbot, Submodule.mem_bot] at hmem

/-- If `n` is a nilpotent element of a subring, then `n + 1` has a two-sided inverse in that
subring, the finite geometric sum. -/
theorem exists_inverse_add_one_of_pow_eq_zero {R : Type*} [Ring R] (S : Subring R) (n : R)
    (hn : n ∈ S) (N : ℕ) (hN : n ^ N = 0) :
    ∃ z ∈ S, (n + 1) * z = 1 ∧ z * (n + 1) = 1 := by
  refine ⟨∑ j ∈ Finset.range N, (-n) ^ j, S.sum_mem fun j _ => S.pow_mem (S.neg_mem hn) j,
    ?_, ?_⟩
  · have h := mul_neg_geom_sum (-n) N
    rwa [neg_pow, hN, mul_zero, sub_zero, sub_neg_eq_add, add_comm] at h
  · have h := geom_sum_mul_neg (-n) N
    rwa [neg_pow, hN, mul_zero, sub_zero, sub_neg_eq_add, add_comm 1 n] at h

/-- A product of a list of elements of a subring, each with a two-sided inverse in the subring,
lies in the subring and has a two-sided inverse there. -/
theorem list_prod_mem_and_exists_inverse {R : Type*} [Ring R] (S : Subring R) (l : List R)
    (h : ∀ z ∈ l, z ∈ S ∧ ∃ z' ∈ S, z * z' = 1 ∧ z' * z = 1) :
    l.prod ∈ S ∧ ∃ z' ∈ S, l.prod * z' = 1 ∧ z' * l.prod = 1 := by
  induction l with
  | nil => exact ⟨by rw [List.prod_nil]; exact S.one_mem, 1, S.one_mem, by simp, by simp⟩
  | cons a l ih =>
    obtain ⟨ha, a', ha', h1, h2⟩ := h a List.mem_cons_self
    obtain ⟨hl, b, hb, h3, h4⟩ := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    rw [List.prod_cons]
    refine ⟨S.mul_mem ha hl, b * a', S.mul_mem hb ha', ?_, ?_⟩
    · calc a * l.prod * (b * a') = a * (l.prod * b) * a' := by simp only [mul_assoc]
        _ = 1 := by rw [h3, mul_one, h1]
    · calc b * a' * (a * l.prod) = b * (a' * a) * l.prod := by simp only [mul_assoc]
        _ = 1 := by rw [h2, mul_one, h4]

/-- One root factor of the R-matrix: the sum `∑ c t • (g E t g') ⊗ (g F t g')` over the divided
powers `E t`, `F t`, conjugated by an invertible element `g` of the subring `S`, lies in the
subring `S₂` of the tensor square and has a two-sided inverse there.  The divided powers `E t`
multiply up to scalars, start at `1` and vanish from the degree `N` on, and `c 0 = 1`. -/
theorem rootFactor_mem_and_exists_inverse (A' : Subring k) (S : Subring B)
    (S₂ : Subring (B ⊗[k] B)) (hS₂ : ∀ a ∈ A', ∀ z ∈ S₂, a • z ∈ S₂)
    (htmul : ∀ x ∈ S, ∀ y ∈ S, x ⊗ₜ[k] y ∈ S₂) (c : ℕ → k) (hc : ∀ t, c t ∈ A')
    (hc0 : c 0 = 1) (E F : ℕ → B) (hE : ∀ t, E t ∈ S) (hF : ∀ t, F t ∈ S) (hE0 : E 0 = 1)
    (hF0 : F 0 = 1) (q : ℕ → ℕ → k) (hmul : ∀ t u, E t * E u = q t u • E (t + u)) (N : ℕ)
    (hN : ∀ t, N ≤ t → E t = 0) (g g' : B) (hg : g ∈ S) (hg' : g' ∈ S) (hgg' : g * g' = 1)
    (hg'g : g' * g = 1) :
    (∑ᶠ t : ℕ, c t • ((g * E t * g') ⊗ₜ[k] (g * F t * g'))) ∈ S₂ ∧
      ∃ z ∈ S₂, (∑ᶠ t : ℕ, c t • ((g * E t * g') ⊗ₜ[k] (g * F t * g'))) * z = 1 ∧
        z * (∑ᶠ t : ℕ, c t • ((g * E t * g') ⊗ₜ[k] (g * F t * g'))) = 1 := by
  have hnS : (∑ t ∈ Finset.range N, c (t + 1) • (E (t + 1) ⊗ₜ[k] F (t + 1))) ∈ S₂ :=
    S₂.sum_mem fun t _ => hS₂ _ (hc _) _ (htmul _ (hE _) _ (hF _))
  have hnil : (∑ t ∈ Finset.range N, c (t + 1) • (E (t + 1) ⊗ₜ[k] F (t + 1))) ^ N = 0 :=
    sum_smul_tmul_pow_eq_zero E q hE0 hmul N hN N (fun t => c (t + 1)) fun t => F (t + 1)
  obtain ⟨z, hz, hz1, hz2⟩ := exists_inverse_add_one_of_pow_eq_zero S₂ _ hnS N hnil
  have hG : (g ⊗ₜ[k] g) * (g' ⊗ₜ[k] g') = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, hgg', Algebra.TensorProduct.one_def]
  have hG' : (g' ⊗ₜ[k] g') * (g ⊗ₜ[k] g) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, hg'g, Algebra.TensorProduct.one_def]
  have hterm : ∀ (a : k) (X Y : B), a • ((g * X * g') ⊗ₜ[k] (g * Y * g')) =
      (g ⊗ₜ[k] g) * (a • (X ⊗ₜ[k] Y)) * (g' ⊗ₜ[k] g') := by
    intro a X Y
    rw [mul_smul_comm, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul]
  have hΘ : (∑ᶠ t : ℕ, c t • ((g * E t * g') ⊗ₜ[k] (g * F t * g'))) =
      (g ⊗ₜ[k] g) * ((∑ t ∈ Finset.range N, c (t + 1) • (E (t + 1) ⊗ₜ[k] F (t + 1))) + 1) *
        (g' ⊗ₜ[k] g') := by
    rw [finsum_eq_sum_of_support_subset (s := Finset.range (N + 1))]
    · simp_rw [hterm]
      rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_range_succ', hc0, hE0, hF0, one_smul,
        Algebra.TensorProduct.one_def]
    · intro t ht
      by_contra hcon
      apply ht
      have h0 : E t = 0 := hN t (by
        have : t ∉ Finset.range (N + 1) := fun h => hcon (by exact_mod_cast h)
        rw [Finset.mem_range] at this
        omega)
      simp [h0]
  rw [hΘ]
  refine ⟨S₂.mul_mem (S₂.mul_mem (htmul g hg g hg) (S₂.add_mem hnS S₂.one_mem))
    (htmul g' hg' g' hg'), (g ⊗ₜ[k] g) * z * (g' ⊗ₜ[k] g'),
    S₂.mul_mem (S₂.mul_mem (htmul g hg g hg) hz) (htmul g' hg' g' hg'), ?_, ?_⟩
  · calc (g ⊗ₜ[k] g) * ((∑ t ∈ Finset.range N, c (t + 1) • (E (t + 1) ⊗ₜ[k] F (t + 1))) + 1) *
          (g' ⊗ₜ[k] g') * ((g ⊗ₜ[k] g) * z * (g' ⊗ₜ[k] g'))
        = (g ⊗ₜ[k] g) * (((∑ t ∈ Finset.range N, c (t + 1) • (E (t + 1) ⊗ₜ[k] F (t + 1))) + 1) *
          (((g' ⊗ₜ[k] g') * (g ⊗ₜ[k] g)) * z)) * (g' ⊗ₜ[k] g') := by simp only [mul_assoc]
      _ = 1 := by rw [hG', one_mul, hz1, mul_one, hG]
  · calc (g ⊗ₜ[k] g) * z * (g' ⊗ₜ[k] g') * ((g ⊗ₜ[k] g) *
          ((∑ t ∈ Finset.range N, c (t + 1) • (E (t + 1) ⊗ₜ[k] F (t + 1))) + 1) * (g' ⊗ₜ[k] g'))
        = (g ⊗ₜ[k] g) * (z * (((g' ⊗ₜ[k] g') * (g ⊗ₜ[k] g)) *
          ((∑ t ∈ Finset.range N, c (t + 1) • (E (t + 1) ⊗ₜ[k] F (t + 1))) + 1))) *
            (g' ⊗ₜ[k] g') := by simp only [mul_assoc]
      _ = 1 := by rw [hG', one_mul, hz2, mul_one, hG]

/-- The universal R-matrix of weight-graded divided-power data lies in a subring `S₂` of the
tensor square and has a two-sided inverse in `S₂`.  Here the divided powers `e i t`, `f i t` and
the weight projections `P μ` lie in a subring `S` of the algebra, the coefficients `χ μ ν`, their
inverses `χ' μ ν` and the parameters `v i` with their inverses lie in a subring `A'` of the
scalars under which `S` and `S₂` are stable, and `S₂` contains the pure tensors of elements of
`S`.  The projections form a finite complete family of orthogonal idempotents, the divided powers
`e i t` multiply by Gaussian binomial coefficients and vanish for large `t`, and the braid
elements are invertible with the expected inverses. -/
theorem rMatrix_mem_and_exists_inverse (A' : Subring k) (S : Subring B) (S₂ : Subring (B ⊗[k] B))
    (hS : ∀ a ∈ A', ∀ x ∈ S, a • x ∈ S) (hS₂ : ∀ a ∈ A', ∀ z ∈ S₂, a • z ∈ S₂)
    (htmul : ∀ x ∈ S, ∀ y ∈ S, x ⊗ₜ[k] y ∈ S₂)
    (χ χ' : (I → ℤ) → (I → ℤ) → k) (v : I → kˣ) (e f : I → ℕ → B) (P : (I → ℤ) → B)
    (hχ : ∀ μ ν, χ μ ν ∈ A') (hχ' : ∀ μ ν, χ' μ ν ∈ A') (hχχ' : ∀ μ ν, χ μ ν * χ' μ ν = 1)
    (hv : ∀ i, ((v i : kˣ) : k) ∈ A') (hv' : ∀ i, (((v i)⁻¹ : kˣ) : k) ∈ A')
    (he : ∀ i t, e i t ∈ S) (hf : ∀ i t, f i t ∈ S) (hP : ∀ μ, P μ ∈ S)
    (hPidem : ∀ μ, P μ * P μ = P μ) (hPorth : ∀ μ ν, μ ≠ ν → P μ * P ν = 0)
    (hPfin : {μ | P μ ≠ 0}.Finite) (hPsum : ∑ᶠ μ, P μ = 1)
    (he0 : ∀ i, e i 0 = 1) (hf0 : ∀ i, f i 0 = 1)
    (hemul : ∀ i t u, e i t * e i u = qBinomial (v i) (t + u) t • e i (t + u))
    (hevan : ∃ N : ℕ, ∀ i t, N ≤ t → e i t = 0)
    (hT : ∀ i, braidElt (v i) (e i) (f i) (coordProj P i) *
      braidElt (v i)⁻¹ (f i) (e i) (fun n => coordProj P i (-n)) = 1)
    (hT' : ∀ i, braidElt (v i)⁻¹ (f i) (e i) (fun n => coordProj P i (-n)) *
      braidElt (v i) (e i) (f i) (coordProj P i) = 1)
    (w : List I) :
    rMatrixFormula χ v e f P e f P w ∈ S₂ ∧ ∃ R' ∈ S₂, rMatrixFormula χ v e f P e f P w * R' = 1 ∧
      R' * rMatrixFormula χ v e f P e f P w = 1 := by
  obtain ⟨N, hN⟩ := hevan
  have hTS : ∀ i, braidElt (v i) (e i) (f i) (coordProj P i) ∈ S := fun i =>
    braidElt_mem A' S hS (v i) (hv i) (hv' i) (e i) (f i) _ (he i) (hf i)
      (coordProj_mem S P hP i)
  have hTS' : ∀ i, braidElt (v i)⁻¹ (f i) (e i) (fun n => coordProj P i (-n)) ∈ S := fun i =>
    braidElt_mem A' S hS (v i)⁻¹ (hv' i) (by rw [inv_inv]; exact hv i) (f i) (e i) _ (hf i)
      (he i) fun n => coordProj_mem S P hP i (-n)
  have hfac : ∀ z ∈ List.ofFn (fun r : Fin w.length =>
      ∑ᶠ t : ℕ, (((v (w.get r) ^ (t * (t + 1) / 2) : kˣ) : k) *
          (1 - ((v (w.get r) ^ (-2 : ℤ) : kˣ) : k)) ^ t * qFactorial (v (w.get r)) t) •
        (braidConj v e f P (w.take r) (e (w.get r) t) ⊗ₜ[k]
          braidConj v e f P (w.take r) (f (w.get r) t))),
      z ∈ S₂ ∧ ∃ z' ∈ S₂, z * z' = 1 ∧ z' * z = 1 := by
    intro z hz
    obtain ⟨r, rfl⟩ := (List.mem_ofFn' _ _).1 hz
    obtain ⟨g, hg, g', hg', h1, h2, h3⟩ :=
      exists_braidConj_eq_mul_mul S v e f P hTS hTS' hT hT' (w.take r)
    simp only [h3]
    refine rootFactor_mem_and_exists_inverse A' S S₂ hS₂ htmul _ (fun t => ?_) ?_
      (e (w.get r)) (f (w.get r)) (he _) (hf _) (he0 _) (hf0 _)
      (fun t u => qBinomial (v (w.get r)) (t + u) t) (hemul _) N (hN _) g g' hg hg' h1 h2
    · refine A'.mul_mem (A'.mul_mem ?_ (A'.pow_mem (A'.sub_mem A'.one_mem
        (val_zpow_mem A' _ (hv _) (hv' _) _)) t)) (qFactorial_mem A' _ (hv _) (hv' _) t)
      rw [Units.val_pow_eq_pow_val]
      exact A'.pow_mem (hv _) _
    · simp [qFactorial]
  obtain ⟨hprod, Z, hZ, hZ1, hZ2⟩ := list_prod_mem_and_exists_inverse S₂ _ hfac
  have hD := finsum_smul_proj_tmul_proj_mem A' S S₂ hS₂ htmul χ P hχ hP
  have hD' := finsum_smul_proj_tmul_proj_mem A' S S₂ hS₂ htmul χ' P hχ' hP
  have hDD' := finsum_smul_proj_tmul_proj_mul χ χ' P hχχ' hPidem hPorth hPfin hPsum
  have hD'D := finsum_smul_proj_tmul_proj_mul χ' χ P
    (fun μ ν => by rw [mul_comm]; exact hχχ' μ ν) hPidem hPorth hPfin hPsum
  unfold rMatrixFormula
  refine ⟨S₂.mul_mem hD hprod, Z * _, S₂.mul_mem hZ hD', ?_, ?_⟩
  · rw [mul_assoc, ← mul_assoc _ Z, hZ1, one_mul, hDD']
  · rw [mul_assoc, ← mul_assoc _ _ (List.prod _), hD'D, one_mul, hZ2]

end QuantumGroup
