/-
The universal R-matrix of weight-graded divided-power data is congruent to its diagonal factor.
-/
import Canon.Lemmas.QuantumGroup.RMatrixInverse

/-!
# The universal R-matrix modulo an element of the coefficient ring

If the coefficients `χ μ ν` of the diagonal factor are congruent to coefficients `χ₀ μ ν` modulo
an element `c` of the coefficient subring, and `1 - v i ^ (-2)` is a multiple of `c` for every
index `i`, then the universal R-matrix `QuantumGroup.rMatrixFormula` is `D₀ + c • Q` for some `Q` in the
subring of the tensor square, where `D₀` is the diagonal factor of the `χ₀ μ ν`: at `c = 0` every
root factor is the identity.  For `χ₀ = 1` the factor `D₀` is the identity.

* `QuantumGroup.list_prod_eq_one_add_smul`: a product of elements `1 + c • Q` is of this form.
* `QuantumGroup.finsum_smul_proj_tmul_proj_eq_add_smul`: the diagonal factor.
* `QuantumGroup.finsum_proj_tmul_proj`: the diagonal factor with all coefficients `1` is `1`.
* `QuantumGroup.rootFactor_eq_one_add_smul`: one root factor.
* `QuantumGroup.rMatrix_eq_add_smul`: the R-matrix.
-/

open TensorProduct

namespace QuantumGroup

variable {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B] {I : Type*}

/-- A product of a list of elements `1 + c • Q` of an algebra, with `Q` and `c • Q` in a
subring, is again of this form. -/
theorem list_prod_eq_one_add_smul {R : Type*} [Ring R] [Algebra k R] (S : Subring R) (c : k)
    (l : List R) (h : ∀ z ∈ l, ∃ Q ∈ S, c • Q ∈ S ∧ z = 1 + c • Q) :
    ∃ Q ∈ S, c • Q ∈ S ∧ l.prod = 1 + c • Q := by
  induction l with
  | nil =>
    refine ⟨0, S.zero_mem, ?_, ?_⟩
    · rw [smul_zero]
      exact S.zero_mem
    · rw [List.prod_nil, smul_zero, add_zero]
  | cons z l ih =>
    obtain ⟨Q₁, hQ₁, hcQ₁, rfl⟩ := h z List.mem_cons_self
    obtain ⟨Q₂, hQ₂, hcQ₂, hl⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    refine ⟨Q₁ + Q₂ + Q₁ * (c • Q₂), S.add_mem (S.add_mem hQ₁ hQ₂) (S.mul_mem hQ₁ hcQ₂), ?_, ?_⟩
    · rw [smul_add, smul_add, ← smul_mul_assoc]
      exact S.add_mem (S.add_mem hcQ₁ hcQ₂) (S.mul_mem hcQ₁ hcQ₂)
    · rw [List.prod_cons, hl]
      simp only [smul_add, ← smul_mul_assoc, add_mul, mul_add, one_mul, mul_one]
      abel

/-- For a family `P μ` with finitely many non-zero members, a sum over the pairs `(μ, ν)` of
multiples of `P μ ⊗ P ν` is a finite sum. -/
theorem finsum_smul_proj_tmul_proj_eq_sum (ψ : (I → ℤ) → (I → ℤ) → k)
    (P : (I → ℤ) → B) (hPfin : {μ | P μ ≠ 0}.Finite) :
    (∑ᶠ x : (I → ℤ) × (I → ℤ), ψ x.1 x.2 • (P x.1 ⊗ₜ[k] P x.2)) =
      ∑ x ∈ hPfin.toFinset ×ˢ hPfin.toFinset, ψ x.1 x.2 • (P x.1 ⊗ₜ[k] P x.2) := by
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

/-- The tensors `P μ ⊗ P ν` of a finite complete family `P μ` sum to one. -/
theorem finsum_proj_tmul_proj (P : (I → ℤ) → B) (hPfin : {μ | P μ ≠ 0}.Finite)
    (hPsum : ∑ᶠ μ, P μ = 1) :
    (∑ᶠ x : (I → ℤ) × (I → ℤ), (1 : k) • (P x.1 ⊗ₜ[k] P x.2)) = 1 := by
  have hone : ∑ μ ∈ hPfin.toFinset, P μ = 1 := by
    rw [← hPsum]
    refine (finsum_eq_sum_of_support_subset _ fun μ hμ => ?_).symm
    simpa using hμ
  rw [finsum_smul_proj_tmul_proj_eq_sum (fun _ _ => 1) P hPfin, Finset.sum_product]
  simp_rw [one_smul, ← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, hone]
  exact Algebra.TensorProduct.one_def.symm

/-- The diagonal factor `∑ χ μ ν • P μ ⊗ P ν` of a finite family `P μ`, for coefficients
`χ μ ν = χ₀ μ ν + c * a μ ν`, is the diagonal factor of the coefficients `χ₀ μ ν` plus `c • Q`,
with `Q` in a subring of the tensor square that contains the pure tensors of the `P μ` and is
stable under the coefficients `a μ ν`. -/
theorem finsum_smul_proj_tmul_proj_eq_add_smul (A' : Subring k) (S : Subring B)
    (S₂ : Subring (B ⊗[k] B)) (hS₂ : ∀ a ∈ A', ∀ z ∈ S₂, a • z ∈ S₂)
    (htmul : ∀ x ∈ S, ∀ y ∈ S, x ⊗ₜ[k] y ∈ S₂) (c : k) (χ χ₀ : (I → ℤ) → (I → ℤ) → k)
    (P : (I → ℤ) → B) (hχ : ∀ μ ν, ∃ a ∈ A', χ μ ν = χ₀ μ ν + c * a) (hP : ∀ μ, P μ ∈ S)
    (hPfin : {μ | P μ ≠ 0}.Finite) :
    ∃ Q ∈ S₂, (∑ᶠ x : (I → ℤ) × (I → ℤ), χ x.1 x.2 • (P x.1 ⊗ₜ[k] P x.2)) =
      (∑ᶠ x : (I → ℤ) × (I → ℤ), χ₀ x.1 x.2 • (P x.1 ⊗ₜ[k] P x.2)) + c • Q := by
  choose a ha hχa using hχ
  refine ⟨∑ x ∈ hPfin.toFinset ×ˢ hPfin.toFinset, a x.1 x.2 • (P x.1 ⊗ₜ[k] P x.2),
    S₂.sum_mem fun x _ => hS₂ _ (ha _ _) _ (htmul _ (hP _) _ (hP _)), ?_⟩
  rw [finsum_smul_proj_tmul_proj_eq_sum χ P hPfin, finsum_smul_proj_tmul_proj_eq_sum χ₀ P hPfin,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hχa, add_smul, mul_smul]

/-- One root factor of the R-matrix, the sum `∑ c_t(u) • (g E t g') ⊗ (g F t g')` with
`c_t(u) = u^(t(t+1)/2) (1 - u⁻²)^t [t]_u!`, is `1 + c • Q` with `Q` and `c • Q` in the subring
`S₂` of the tensor square, when `1 - u⁻²` is a multiple of `c`.  The divided powers `E t`, `F t`
lie in the subring `S`, start at `1`, and `E t` vanishes from the degree `N` on; `g` and `g'`
lie in `S` and `g * g' = 1`. -/
theorem rootFactor_eq_one_add_smul (A' : Subring k) (S : Subring B) (S₂ : Subring (B ⊗[k] B))
    (hS₂ : ∀ a ∈ A', ∀ z ∈ S₂, a • z ∈ S₂) (htmul : ∀ x ∈ S, ∀ y ∈ S, x ⊗ₜ[k] y ∈ S₂) (c : k)
    (u : kˣ) (hu : (u : k) ∈ A') (hu' : ((u⁻¹ : kˣ) : k) ∈ A')
    (huc : ∃ a ∈ A', 1 - ((u ^ (-2 : ℤ) : kˣ) : k) = c * a) (E F : ℕ → B)
    (hE : ∀ t, E t ∈ S) (hF : ∀ t, F t ∈ S) (hE0 : E 0 = 1) (hF0 : F 0 = 1) (N : ℕ)
    (hN : ∀ t, N ≤ t → E t = 0) (g g' : B) (hg : g ∈ S) (hg' : g' ∈ S) (hgg' : g * g' = 1) :
    ∃ Q ∈ S₂, c • Q ∈ S₂ ∧
      (∑ᶠ t : ℕ, (((u ^ (t * (t + 1) / 2) : kˣ) : k) * (1 - ((u ^ (-2 : ℤ) : kˣ) : k)) ^ t *
          qFactorial u t) • ((g * E t * g') ⊗ₜ[k] (g * F t * g'))) = 1 + c • Q := by
  obtain ⟨a, ha, hac⟩ := huc
  have hd : 1 - ((u ^ (-2 : ℤ) : kˣ) : k) ∈ A' :=
    A'.sub_mem A'.one_mem (val_zpow_mem A' u hu hu' _)
  have hX : ∀ t, (g * E t * g') ⊗ₜ[k] (g * F t * g') ∈ S₂ := fun t =>
    htmul _ (S.mul_mem (S.mul_mem hg (hE t)) hg') _ (S.mul_mem (S.mul_mem hg (hF t)) hg')
  have hpow : ∀ m : ℕ, ((u ^ m : kˣ) : k) ∈ A' := fun m => by
    rw [Units.val_pow_eq_pow_val]
    exact A'.pow_mem hu m
  have hcoef : ∀ t : ℕ, ((u ^ (t * (t + 1) / 2) : kˣ) : k) *
      (1 - ((u ^ (-2 : ℤ) : kˣ) : k)) ^ t * qFactorial u t ∈ A' := fun t =>
    A'.mul_mem (A'.mul_mem (hpow _) (A'.pow_mem hd t)) (qFactorial_mem A' u hu hu' t)
  -- the coefficient of a positive degree is a multiple of `c`
  have hb : ∀ t : ℕ, ((u ^ ((t + 1) * (t + 1 + 1) / 2) : kˣ) : k) *
      (a * (1 - ((u ^ (-2 : ℤ) : kˣ) : k)) ^ t) * qFactorial u (t + 1) ∈ A' := fun t =>
    A'.mul_mem (A'.mul_mem (hpow _) (A'.mul_mem ha (A'.pow_mem hd t)))
      (qFactorial_mem A' u hu hu' _)
  have hcb : ∀ t : ℕ, ((u ^ ((t + 1) * (t + 1 + 1) / 2) : kˣ) : k) *
      (1 - ((u ^ (-2 : ℤ) : kˣ) : k)) ^ (t + 1) * qFactorial u (t + 1) =
      c * (((u ^ ((t + 1) * (t + 1 + 1) / 2) : kˣ) : k) *
        (a * (1 - ((u ^ (-2 : ℤ) : kˣ) : k)) ^ t) * qFactorial u (t + 1)) := by
    intro t
    rw [pow_succ']
    nth_rewrite 1 [hac]
    ring
  have hsum : (∑ᶠ t : ℕ, (((u ^ (t * (t + 1) / 2) : kˣ) : k) *
      (1 - ((u ^ (-2 : ℤ) : kˣ) : k)) ^ t * qFactorial u t) •
        ((g * E t * g') ⊗ₜ[k] (g * F t * g'))) =
      ∑ t ∈ Finset.range (N + 1), (((u ^ (t * (t + 1) / 2) : kˣ) : k) *
        (1 - ((u ^ (-2 : ℤ) : kˣ) : k)) ^ t * qFactorial u t) •
          ((g * E t * g') ⊗ₜ[k] (g * F t * g')) := by
    refine finsum_eq_sum_of_support_subset _ fun t ht => ?_
    by_contra hcon
    apply ht
    have h0 : E t = 0 := hN t (by
      have : t ∉ Finset.range (N + 1) := fun h => hcon (by exact_mod_cast h)
      rw [Finset.mem_range] at this
      omega)
    simp [h0]
  have hzero : (((u ^ (0 * (0 + 1) / 2) : kˣ) : k) * (1 - ((u ^ (-2 : ℤ) : kˣ) : k)) ^ 0 *
      qFactorial u 0) • ((g * E 0 * g') ⊗ₜ[k] (g * F 0 * g')) = 1 := by
    rw [hE0, hF0, mul_one, hgg']
    simp [qFactorial, Algebra.TensorProduct.one_def]
  refine ⟨∑ t ∈ Finset.range N, (((u ^ ((t + 1) * (t + 1 + 1) / 2) : kˣ) : k) *
      (a * (1 - ((u ^ (-2 : ℤ) : kˣ) : k)) ^ t) * qFactorial u (t + 1)) •
        ((g * E (t + 1) * g') ⊗ₜ[k] (g * F (t + 1) * g')),
    S₂.sum_mem fun t _ => hS₂ _ (hb t) _ (hX _), ?_, ?_⟩
  · rw [Finset.smul_sum]
    refine S₂.sum_mem fun t _ => ?_
    rw [smul_smul, ← hcb]
    exact hS₂ _ (hcoef (t + 1)) _ (hX _)
  · rw [hsum, Finset.sum_range_succ', hzero, add_comm, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [smul_smul, ← hcb]

/-- The universal R-matrix is congruent modulo `c`, inside the subring `S₂` of the tensor
square, to its diagonal factor for coefficients `χ₀ μ ν` congruent to the `χ μ ν`:
`rMatrixFormula = ∑ χ₀ μ ν • P μ ⊗ P ν + c • Q` with `Q` in `S₂`. -/
theorem rMatrix_eq_add_smul (A' : Subring k) (S : Subring B) (S₂ : Subring (B ⊗[k] B))
    (hS : ∀ a ∈ A', ∀ x ∈ S, a • x ∈ S) (hS₂ : ∀ a ∈ A', ∀ z ∈ S₂, a • z ∈ S₂)
    (htmul : ∀ x ∈ S, ∀ y ∈ S, x ⊗ₜ[k] y ∈ S₂) (c : k)
    (χ χ₀ : (I → ℤ) → (I → ℤ) → k) (v : I → kˣ) (e f : I → ℕ → B) (P : (I → ℤ) → B)
    (hχ₀ : ∀ μ ν, χ₀ μ ν ∈ A') (hχ : ∀ μ ν, ∃ a ∈ A', χ μ ν = χ₀ μ ν + c * a)
    (hv : ∀ i, ((v i : kˣ) : k) ∈ A') (hv' : ∀ i, (((v i)⁻¹ : kˣ) : k) ∈ A')
    (hvc : ∀ i, ∃ a ∈ A', 1 - ((v i ^ (-2 : ℤ) : kˣ) : k) = c * a)
    (he : ∀ i t, e i t ∈ S) (hf : ∀ i t, f i t ∈ S) (hP : ∀ μ, P μ ∈ S)
    (hPfin : {μ | P μ ≠ 0}.Finite)
    (he0 : ∀ i, e i 0 = 1) (hf0 : ∀ i, f i 0 = 1)
    (hevan : ∃ N : ℕ, ∀ i t, N ≤ t → e i t = 0)
    (hT : ∀ i, braidElt (v i) (e i) (f i) (coordProj P i) *
      braidElt (v i)⁻¹ (f i) (e i) (fun n => coordProj P i (-n)) = 1)
    (hT' : ∀ i, braidElt (v i)⁻¹ (f i) (e i) (fun n => coordProj P i (-n)) *
      braidElt (v i) (e i) (f i) (coordProj P i) = 1)
    (w : List I) :
    ∃ Q ∈ S₂, rMatrixFormula χ v e f P e f P w =
      (∑ᶠ x : (I → ℤ) × (I → ℤ), χ₀ x.1 x.2 • (P x.1 ⊗ₜ[k] P x.2)) + c • Q := by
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
      ∃ Q ∈ S₂, c • Q ∈ S₂ ∧ z = 1 + c • Q := by
    intro z hz
    obtain ⟨r, rfl⟩ := (List.mem_ofFn' _ _).1 hz
    obtain ⟨g, hg, g', hg', h1, -, h3⟩ :=
      exists_braidConj_eq_mul_mul S v e f P hTS hTS' hT hT' (w.take r)
    simp only [h3]
    exact rootFactor_eq_one_add_smul A' S S₂ hS₂ htmul c (v (w.get r)) (hv _) (hv' _) (hvc _)
      (e (w.get r)) (f (w.get r)) (he _) (hf _) (he0 _) (hf0 _) N (hN _) g g' hg hg' h1
  obtain ⟨Q₂, hQ₂, hcQ₂, hprod⟩ := list_prod_eq_one_add_smul S₂ c _ hfac
  obtain ⟨Q₁, hQ₁, hD⟩ := finsum_smul_proj_tmul_proj_eq_add_smul A' S S₂ hS₂ htmul c χ χ₀ P
    hχ hP hPfin
  have hD₀ := finsum_smul_proj_tmul_proj_mem A' S S₂ hS₂ htmul χ₀ P hχ₀ hP
  refine ⟨Q₁ + (∑ᶠ x : (I → ℤ) × (I → ℤ), χ₀ x.1 x.2 • (P x.1 ⊗ₜ[k] P x.2)) * Q₂ +
    Q₁ * (c • Q₂), S₂.add_mem (S₂.add_mem hQ₁ (S₂.mul_mem hD₀ hQ₂)) (S₂.mul_mem hQ₁ hcQ₂), ?_⟩
  unfold rMatrixFormula
  rw [hD, hprod]
  simp only [smul_add, ← smul_mul_assoc, add_mul, mul_add, mul_one, mul_smul_comm]
  abel

end QuantumGroup
