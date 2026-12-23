import Canon.Lemmas.MainEquivalence.Frame.CoefficientField
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Support
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Gabber's integrability theorem

Let `h` be a central element of a ring `A` with commutative quotient `S = A / h`, a Noetherian
`ℚ`-algebra, and let `M` be an `A`-module without `h`-torsion whose quotient `V = M / h` is finitely
generated. The commutators in `A`, divided by `h`, give a Poisson bracket on `S`, and every minimal
prime of the annihilator of `V` is closed under it.

The proof compares traces. At the prime `V` is a finite dimensional vector space over a coefficient
field `K`, with a basis in which the prime acts by strictly triangular matrices. Lifting the
matrices of two elements `P` and `Q` of the prime, the commutator becomes a sum of terms that are
strictly triangular and of commutators of endomorphisms; so the trace of the bracket of `P` and `Q`
is zero.

## Main results

* `Integrability.mem_of_commutator`

## See more

* [O. Gabber, *The integrability of the characteristic variety*]
-/

open IsLocalRing Module

namespace Integrability

/-- Finitely many conditions that hold outside a prime after a localisation have a common
denominator. -/
theorem exists_common {S ι : Type*} [CommRing S] [Finite ι] {p : Ideal S} [p.IsPrime]
    {P : ι → S → Prop} (hP : ∀ i, ∀ s ∉ p, ∀ t ∉ p, P i s → P i (t * s))
    (h : ∀ i, ∃ s ∉ p, P i s) : ∃ s ∉ p, ∀ i, P i s := by
  classical
  have := Fintype.ofFinite ι
  choose f hf hPf using h
  have hprod : ∀ t : Finset ι, ∏ i ∈ t, f i ∉ p := fun t ht => by
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (p := p)).1 ht
    exact hf i hi
  refine ⟨∏ i, f i, hprod _, fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  exact hP i _ (hf i) _ (hprod _) (hPf i)

section Trace

variable {K T N : Type*} [Field K] [CommRing T] [Algebra K T] [AddCommGroup N] [Module K N]
  [Module T N] [IsScalarTower K T N] {n : ℕ} (b : Basis (Fin n) K N)

theorem sum_repr_eq_trace (H : End K N) : ∑ i, b.repr (H (b i)) i = LinearMap.trace K N H := by
  rw [LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.diag_apply, LinearMap.toMatrix_apply]

theorem sum_repr_commutator (F : End K N) (s t : T) :
    ∑ i, b.repr (s • (F (t • b i) - t • F (b i))) i = 0 := by
  let μ : T →ₐ[K] End K N := Algebra.lsmul K K N
  refine (sum_repr_eq_trace b (μ s * (F * μ t - μ t * F))).trans ?_
  rw [mul_sub, map_sub, ← mul_assoc, LinearMap.trace_mul_comm, ← mul_assoc, ← mul_assoc,
    ← map_mul, ← map_mul, mul_comm t s, sub_self]

variable {m : Ideal T} (hK : ∀ t : T, ∃ c : K, t - algebraMap K T c ∈ m)
  (hb : ∀ t ∈ m, ∀ i j, j ≤ i → b.repr (t • b i) j = 0)

include hb

theorem repr_smul_self {t : T} {c : K} (h : t - algebraMap K T c ∈ m) (i : Fin n) :
    b.repr (t • b i) i = c := by
  have := hb _ h i i le_rfl
  rw [sub_smul, algebraMap_smul, map_sub, map_smul b.repr, b.repr_self, Finsupp.sub_apply,
    Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, sub_eq_zero] at this
  exact this

include hK

theorem repr_smul_of_lt (t : T) {i j : Fin n} (hij : j < i) : b.repr (t • b i) j = 0 := by
  obtain ⟨c, hc⟩ := hK t
  have := hb _ hc i j hij.le
  rw [sub_smul, algebraMap_smul, map_sub, map_smul b.repr, b.repr_self, Finsupp.sub_apply,
    Finsupp.smul_apply, Finsupp.single_eq_of_ne hij.ne, smul_zero, sub_zero] at this
  exact this

end Trace

section Lifts

variable {A S M V K T N : Type*} [Ring A] [CommRing S] [AddCommGroup M] [Module A M]
  [AddCommGroup V] [Module S V] [Field K] [CharZero K] [CommRing T] [Algebra K T]
  [AddCommGroup N] [Module K N] [Module T N] [IsScalarTower K T N]
  {σ : A →+* S} {π : M →+ V} {h : A} {τ : S →+* T} {q : V →+ N} {p : Ideal S} {m : Ideal T}

/-- An element of `A` over the square of the annihilator of `V` acts on `M` as `h` times an element
of `A`, modulo `h ^ 2`. -/
theorem exists_smul_eq_of_mem_sq
    (hσ : Function.Surjective σ) (hπσ : ∀ a x, π (a • x) = σ a • π x)
    (hσ0 : ∀ a, σ a = 0 → ∃ a', a = h * a') (hπ0 : ∀ x, π x = 0 → ∃ x', x = h • x')
    (hcomm : ∀ a, h * a = a * h) {w : S} (hw : w ∈ Module.annihilator S V ^ 2) :
    ∀ a, σ a = w → ∃ f : A, ∀ x : M, ∃ x', a • x = h • (f • x + h • x') := by
  rw [sq] at hw
  induction hw using Submodule.mul_induction_on' with
  | mem_mul_mem s hs t ht =>
    intro a ha
    obtain ⟨s, rfl⟩ := hσ s
    obtain ⟨t, rfl⟩ := hσ t
    obtain ⟨f, hf⟩ := hσ0 (a - s * t) (by rw [map_sub, map_mul, ha, sub_self])
    have key : ∀ s : A, σ s ∈ Module.annihilator S V → ∀ x : M, ∃ x', s • x = h • x' :=
      fun s hs x => hπ0 _ (by rw [hπσ, Module.mem_annihilator.1 hs])
    refine ⟨f, fun x => ?_⟩
    obtain ⟨y, hy⟩ := key t ht x
    obtain ⟨z, hz⟩ := key s hs y
    refine ⟨z, ?_⟩
    rw [smul_add, ← hz, smul_smul h s, hcomm, mul_smul s, ← hy, ← mul_smul h, ← hf, sub_smul,
      mul_smul s, sub_add_cancel]
  | add s _ t _ hs ht =>
    intro a ha
    obtain ⟨s', rfl⟩ := hσ s
    obtain ⟨f, hf⟩ := hs s' rfl
    obtain ⟨g, hg⟩ := ht (a - s') (by rw [map_sub, ha, add_sub_cancel_left])
    refine ⟨f + g, fun x => ?_⟩
    obtain ⟨y, hy⟩ := hf x
    obtain ⟨z, hz⟩ := hg x
    refine ⟨y + z, ?_⟩
    rw [← add_sub_cancel s' a, add_smul, hy, hz, add_smul]
    simp only [smul_add]
    abel

/-- The product of two elements of `A` on lifts of a basis, when their matrices are lifted to `A`,
the second one strictly triangular. -/
theorem exists_smul_smul_eq {n : ℕ} (hσ0 : ∀ a, σ a = 0 → ∃ a', a = h * a')
    (hπσ : ∀ a x, π (a • x) = σ a • π x)
    (hcomm : ∀ a, h * a = a * h) {e x y : Fin n → M} {α β : Fin n → Fin n → A} {P Q : A}
    (hP : ∀ i, P • e i = ∑ j, α i j • e j + h • x i)
    (hQ : ∀ i, Q • e i = ∑ j, β i j • e j + h • y i) (hβ : ∀ i j, j ≤ i → β i j = 0) :
    ∃ (g : Fin n → Fin n → S) (w : Fin n → M), (∀ i j, j ≤ i → g i j = 0) ∧
      (∀ i, P • Q • e i = ∑ j, ∑ k, (β i j * α j k) • e k + h • w i) ∧
      ∀ i, π (w i) = ∑ j, σ (β i j) • π (x j) + ∑ j, g i j • π (e j) + σ P • π (y i) := by
  have hco : ∀ i j, ∃ g, P * β i j = β i j * P + h * g ∧ (j ≤ i → g = 0) := fun i j => by
    by_cases h0 : j ≤ i
    · exact ⟨0, by simp [hβ i j h0], fun _ => rfl⟩
    · obtain ⟨g, hg⟩ := hσ0 (P * β i j - β i j * P)
        (by rw [map_sub, map_mul, map_mul, mul_comm, sub_self])
      exact ⟨g, by rw [← hg]; abel, fun h => (h0 h).elim⟩
  choose g hg hg0 using hco
  refine ⟨fun i j => σ (g i j), fun i => ∑ j, β i j • x j + ∑ j, g i j • e j + P • y i,
    fun i j hij => by simp [hg0 i j hij], fun i => ?_, fun i => ?_⟩
  · have : ∀ j, P • β i j • e j = ∑ k, (β i j * α j k) • e k + h • (β i j • x j + g i j • e j) :=
      fun j => by
        rw [smul_smul, hg, add_smul, mul_smul, hP, smul_add, Finset.smul_sum, smul_add, add_assoc]
        congr 1
        · exact Finset.sum_congr rfl fun k _ => smul_smul _ _ _
        · rw [smul_smul, ← hcomm, mul_smul, mul_smul]
    rw [hQ, smul_add, Finset.smul_sum, Finset.sum_congr rfl fun j _ => this j,
      Finset.sum_add_distrib, smul_add, smul_add, smul_smul P h, ← hcomm, mul_smul, add_assoc,
      ← smul_add, ← Finset.sum_add_distrib, ← Finset.smul_sum]
  · simp only [map_add, map_sum, hπσ]

end Lifts

section Bases

variable {A S M V K T N : Type*} [Ring A] [CommRing S] [AddCommGroup M] [Module A M]
  [AddCommGroup V] [Module S V] [Field K] [CommRing T] [Algebra K T]
  [AddCommGroup N] [Module K N] [Module T N] [IsScalarTower K T N]
  {σ : A →+* S} {π : M →+ V} {h : A} {τ : S →+* T} {q : V →+ N} {p : Ideal S} {m : Ideal T}

/-- The matrix of an element of the prime, after multiplication by an element outside the prime. -/
theorem exists_matrix [p.IsPrime] {n : ℕ} {b : Basis (Fin n) K N} {e : Fin n → V} {u : T}
    (he : ∀ i, q (e i) = u • b i) (hq : ∀ s v, q (s • v) = τ s • q v)
    (hq0 : ∀ v, q v = 0 → ∃ s ∉ p, s • v = 0) (hτ1 : ∀ t, ∃ s ∉ p, ∃ a, τ a = τ s * t) {a : S}
    (ha : ∀ i j, j ≤ i → b.repr (τ a • b i) j = 0) :
    ∃ s ∉ p, ∃ α : Fin n → Fin n → S,
      (∀ i j, τ (α i j) = τ s * algebraMap K T (b.repr (τ a • b i) j)) ∧
        (∀ i j, j ≤ i → α i j = 0) ∧ ∀ i, (s * a) • e i = ∑ j, α i j • e j := by
  obtain ⟨s, hs, hs'⟩ := exists_common (p := p) (P := fun (ij : Fin n × Fin n) s =>
      ∃ c, τ c = τ s * algebraMap K T (b.repr (τ a • b ij.1) ij.2) ∧ (ij.2 ≤ ij.1 → c = 0))
    (fun ij s _ t _ ⟨c, h₁, h₂⟩ => ⟨t * c, by rw [map_mul, h₁, map_mul, mul_assoc],
      fun h => by rw [h₂ h, mul_zero]⟩)
    fun ij => by
      by_cases hij : ij.2 ≤ ij.1
      · exact ⟨1, fun h1 => ‹p.IsPrime›.ne_top ((Ideal.eq_top_iff_one _).2 h1), 0,
          by rw [map_zero, ha _ _ hij, map_zero, mul_zero], fun _ => rfl⟩
      · obtain ⟨s, hs, c, hc⟩ := hτ1 (algebraMap K T (b.repr (τ a • b ij.1) ij.2))
        exact ⟨s, hs, c, hc, fun h => (hij h).elim⟩
  choose α hα hα0 using hs'
  obtain ⟨t, ht, ht'⟩ := exists_common (p := p)
    (P := fun (i : Fin n) t => t • ((s * a) • e i - ∑ j, α (i, j) • e j) = 0)
    (fun i s _ t _ h => by rw [mul_smul, h, smul_zero]) fun i => hq0 _ (by
      have h₁ : τ a • b i = ∑ j, algebraMap K T (b.repr (τ a • b i) j) • b j := by
        simp only [algebraMap_smul]
        exact (b.sum_repr _).symm
      rw [map_sub, map_sum, hq, he, map_mul, mul_smul, smul_comm (τ a), h₁, Finset.smul_sum,
        Finset.smul_sum, sub_eq_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hq, he, hα, mul_smul, smul_comm u])
  refine ⟨t * s, ‹p.IsPrime›.mul_notMem ht hs, fun i j => t * α (i, j), fun i j => ?_,
    fun i j hij => ?_, fun i => ?_⟩
  · rw [map_mul, hα, map_mul, mul_assoc]
  · show t * α (i, j) = 0
    rw [hα0 (i, j) hij, mul_zero]
  · have := ht' i
    rw [smul_sub, sub_eq_zero, Finset.smul_sum] at this
    rw [mul_assoc, mul_smul, this]
    exact Finset.sum_congr rfl fun j _ => (mul_smul _ _ _).symm

/-- The integrability theorem for a module with a basis at the prime in which the maximal ideal acts
by strictly triangular matrices. -/
theorem mem_of_commutator_of_basis [CharZero K] [p.IsPrime]
    (hσ : Function.Surjective σ) (hπ : Function.Surjective π)
    (hπσ : ∀ a x, π (a • x) = σ a • π x) (hσh : σ h = 0)
    (hσ0 : ∀ a, σ a = 0 → ∃ a', a = h * a') (hπ0 : ∀ x, π x = 0 → ∃ x', x = h • x')
    (hcomm : ∀ a, h * a = a * h) (hinj : ∀ x : M, h • x = 0 → x = 0)
    (hq : ∀ s v, q (s • v) = τ s • q v)
    (hq0 : ∀ v, q v = 0 → ∃ s ∉ p, s • v = 0) (hq1 : ∀ x, ∃ s ∉ p, ∃ v, q v = τ s • x)
    (hτ0 : ∀ w, τ w = 0 → ∃ s ∉ p, s * w ∈ Module.annihilator S V ^ 2)
    (hτ1 : ∀ t, ∃ s ∉ p, ∃ a, τ a = τ s * t)
    (hK : ∀ t : T, ∃ c : K, t - algebraMap K T c ∈ m)
    (hp : ∀ s, s ∈ p ↔ τ s ∈ m) {n : ℕ} (b : Basis (Fin (n + 1)) K N)
    (hb : ∀ t ∈ m, ∀ i j, j ≤ i → b.repr (t • b i) j = 0)
    {P Q C : A} (hPQ : P * Q - Q * P = h * C) (hP : σ P ∈ p) (hQ : σ Q ∈ p) : σ C ∈ p := by
  classical
  obtain ⟨l, hl, hl0⟩ : ∃ l : S → A, (∀ s, σ (l s) = s) ∧ l 0 = 0 :=
    ⟨fun s => Function.surjInv hσ s - Function.surjInv hσ 0, fun s => by
      rw [map_sub, Function.surjInv_eq hσ, Function.surjInv_eq hσ, sub_zero], sub_self _⟩
  obtain ⟨u, hu, hu'⟩ := exists_common (p := p)
    (P := fun (i : Fin (n + 1)) s => ∃ v, q v = τ s • b i)
    (fun i s _ t _ ⟨v, hv⟩ => ⟨t • v, by rw [hq, hv, map_mul, mul_smul]⟩) fun i => hq1 (b i)
  choose e he using hu'
  obtain ⟨s₁, hs₁, α, hα, hα0, hαe⟩ := exists_matrix he hq hq0 hτ1 (hb _ ((hp _).1 hP))
  obtain ⟨s₂, hs₂, β, hβ, hβ0, hβe⟩ := exists_matrix he hq hq0 hτ1 (hb _ ((hp _).1 hQ))
  choose e' he' using fun i => hπ (e i)
  have hlift : ∀ (s : S) (P : A) (α : Fin (n + 1) → Fin (n + 1) → S),
      (∀ i, (s * σ P) • e i = ∑ j, α i j • e j) →
      ∃ x : Fin (n + 1) → M, ∀ i, (l s * P) • e' i = ∑ j, l (α i j) • e' j + h • x i := by
    intro s P α hα
    choose x hx using fun i => hπ0 ((l s * P) • e' i - ∑ j, l (α i j) • e' j) (by
      rw [map_sub, map_sum, hπσ, map_mul, hl, he', hα, sub_eq_zero]
      exact Finset.sum_congr rfl fun j _ => by rw [hπσ, hl, he'])
    exact ⟨x, fun i => by rw [← hx, add_sub_cancel]⟩
  obtain ⟨x, hx⟩ := hlift s₁ P α hαe
  obtain ⟨y, hy⟩ := hlift s₂ Q β hβe
  obtain ⟨g, w, hg, hw, hπw⟩ := exists_smul_smul_eq hσ0 hπσ hcomm hx hy
    fun i j hij => by rw [hβ0 i j hij, hl0]
  obtain ⟨g', w', hg', hw', hπw'⟩ := exists_smul_smul_eq hσ0 hπσ hcomm hy hx
    fun i j hij => by rw [hα0 i j hij, hl0]
  -- the commutator of the two multiples
  obtain ⟨C', hC', hCC'⟩ : ∃ C' : A, l s₁ * P * (l s₂ * Q) - l s₂ * Q * (l s₁ * P) = h * C' ∧
      σ C' - s₁ * s₂ * σ C ∈ p := by
    have hco : ∀ a b : A, ∃ g, a * b = b * a + h * g := fun a b => by
      obtain ⟨g, hg⟩ := hσ0 (a * b - b * a) (by rw [map_sub, map_mul, map_mul, mul_comm, sub_self])
      exact ⟨g, by rw [← hg, add_sub_cancel]⟩
    obtain ⟨g₁, hg₁⟩ := hco P (l s₂)
    obtain ⟨g₂, hg₂⟩ := hco Q (l s₁)
    obtain ⟨g₃, hg₃⟩ := hco (l s₂) (l s₁)
    refine ⟨l s₁ * l s₂ * C + l s₁ * g₁ * Q - g₃ * Q * P - l s₂ * g₂ * P, ?_, ?_⟩
    · linear_combination (norm := noncomm_ring) l s₁ * hg₁ * Q - l s₂ * hg₂ * P -
        hg₃ * (Q * P) + l s₁ * l s₂ * hPQ - hcomm (l s₁) * (g₁ * Q) + hcomm (l s₂) * (g₂ * P) -
        hcomm (l s₁ * l s₂) * C
    · simp only [map_sub, map_add, map_mul, hl]
      have : s₁ * s₂ * σ C + s₁ * σ g₁ * σ Q - σ g₃ * σ Q * σ P - s₂ * σ g₂ * σ P -
          s₁ * s₂ * σ C = s₁ * σ g₁ * σ Q - (σ g₃ * σ Q + s₂ * σ g₂) * σ P := by ring
      rw [this]
      exact sub_mem (Ideal.mul_mem_left _ _ hQ) (Ideal.mul_mem_left _ _ hP)
  let W : Fin (n + 1) → Fin (n + 1) → A := fun i k =>
    ∑ j, (l (β i j) * l (α j k) - l (α i j) * l (β j k))
  have hW : ∀ i, h • (C' • e' i - w i + w' i) = ∑ k, W i k • e' k := fun i => by
    have h₁ : (l s₁ * P) • (l s₂ * Q) • e' i - (l s₂ * Q) • (l s₁ * P) • e' i =
        h • C' • e' i := by
      rw [smul_smul, smul_smul, ← sub_smul, hC', mul_smul]
    have h₂ : ∑ k, W i k • e' k = ∑ j, ∑ k, (l (β i j) * l (α j k)) • e' k -
        ∑ j, ∑ k, (l (α i j) * l (β j k)) • e' k := by
      simp only [W, Finset.sum_smul, sub_smul]
      rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => Finset.sum_sub_distrib _ _,
        Finset.sum_sub_distrib]
    rw [h₂, smul_add, smul_sub, ← h₁, hw, hw']
    abel
  have hW0 : ∀ i k, k ≤ i → W i k = 0 := fun i k hik => Finset.sum_eq_zero fun j _ => by
    rcases le_or_gt j i with hj | hj
    · rw [hα0 i j hj, hβ0 i j hj, hl0, zero_mul, zero_mul, sub_zero]
    · rw [hα0 j k (hik.trans hj.le), hβ0 j k (hik.trans hj.le), hl0, mul_zero, mul_zero, sub_zero]
  have hmul : ∀ (t t' : T) i k, ∑ j, b.repr (t • b i) j * b.repr (t' • b j) k =
      b.repr ((t * t') • b i) k := fun t t' i k => by
    conv_rhs => rw [mul_comm, mul_smul, ← b.sum_repr (t • b i), Finset.smul_sum, map_sum,
      Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun j _ => by
      rw [smul_comm, map_smul b.repr, Finsupp.smul_apply, smul_eq_mul]
  have hWτ : ∀ i k, τ (σ (W i k)) = 0 := fun i k => by
    have h₁ : τ (σ (W i k)) = τ s₁ * τ s₂ * algebraMap K T
        (∑ j, b.repr (τ (σ Q) • b i) j * b.repr (τ (σ P) • b j) k -
          ∑ j, b.repr (τ (σ P) • b i) j * b.repr (τ (σ Q) • b j) k) := by
      simp only [W, map_sum, map_sub, map_mul, hl, hα, hβ, Finset.mul_sum, mul_sub,
        Finset.sum_sub_distrib]
      congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
    rw [h₁, hmul, hmul, mul_comm (τ (σ Q)), sub_self, map_zero, mul_zero]
  obtain ⟨s', hs', hs'W⟩ := exists_common (p := p)
    (P := fun (ik : Fin (n + 1) × Fin (n + 1)) s =>
      s * σ (W ik.1 ik.2) ∈ Module.annihilator S V ^ 2)
    (fun ik s _ t _ h => by rw [mul_assoc]; exact Ideal.mul_mem_left _ _ h)
    fun ik => hτ0 _ (hWτ ik.1 ik.2)
  have hf : ∀ i k, ∃ f : A, (k ≤ i → f = 0) ∧ ∃ x' : M,
      (l s' * W i k) • e' k = h • (f • e' k + h • x') := fun i k => by
    by_cases hik : k ≤ i
    · exact ⟨0, fun _ => rfl, 0, by simp [hW0 i k hik]⟩
    · obtain ⟨f, hf⟩ := exists_smul_eq_of_mem_sq hσ hπσ hσ0 hπ0 hcomm (hs'W (i, k))
        (l s' * W i k) (by rw [map_mul, hl])
      exact ⟨f, fun h => (hik h).elim, hf _⟩
  choose f hf0 x' hx' using hf
  have hfin : ∀ i, s' • (σ C' • e i - π (w i) + π (w' i)) = ∑ k, σ (f i k) • e k := fun i => by
    have h₁ : h • (l s' • (C' • e' i - w i + w' i) - ∑ k, (f i k • e' k + h • x' i k)) = 0 := by
      rw [smul_sub, smul_smul, hcomm, mul_smul, hW, Finset.smul_sum, Finset.smul_sum, sub_eq_zero]
      exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, hx']
    have h₂ := congrArg π (sub_eq_zero.1 (hinj _ h₁))
    simpa only [map_add, map_sub, map_sum, hπσ, hl, he', hσh, zero_smul, add_zero] using h₂
  -- the diagonal coefficients
  have hdiag : ∀ (t : T) (g : Fin (n + 1) → Fin (n + 1) → S), (∀ i j, j ≤ i → g i j = 0) → ∀ i,
      b.repr (t • ∑ j, τ (g i j) • q (e j)) i = 0 := fun t g hg i => by
    rw [Finset.smul_sum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases le_or_gt j i with hj | hj
    · rw [hg i j hj, map_zero, zero_smul, smul_zero, map_zero, Finsupp.zero_apply]
    · rw [he, smul_smul, smul_smul]
      exact repr_smul_of_lt b hK hb _ hj
  let F : End K N := b.constr K fun i => q (π (x i))
  let G : End K N := b.constr K fun i => q (π (y i))
  have hFG : ∀ (X : Fin (n + 1) → N) (t : T) i,
      ∑ j, algebraMap K T (b.repr (t • b i) j) • X j = b.constr K X (t • b i) := fun X t i => by
    rw [b.constr_apply_fintype K]
    exact Finset.sum_congr rfl fun j _ => algebraMap_smul _ _ _
  have hsum : ∀ i, b.repr (τ (s' * σ C' * u) • b i) i =
      b.repr ((τ s' * τ s₂) • (F (τ (σ Q) • b i) - τ (σ Q) • F (b i))) i -
        b.repr ((τ s' * τ s₁) • (G (τ (σ P) • b i) - τ (σ P) • G (b i))) i := fun i => by
    have e₁ : q (π (w i)) = τ s₂ • F (τ (σ Q) • b i) + ∑ j, τ (g i j) • q (e j) +
        (τ s₁ * τ (σ P)) • G (b i) := by
      rw [hπw]
      simp only [map_add, map_sum, hq, hl, hβ, he', map_mul, F, G, b.constr_basis, ← hFG,
        Finset.smul_sum, mul_smul]
    have e₂ : q (π (w' i)) = τ s₁ • G (τ (σ P) • b i) + ∑ j, τ (g' i j) • q (e j) +
        (τ s₂ * τ (σ Q)) • F (b i) := by
      rw [hπw']
      simp only [map_add, map_sum, hq, hl, hα, he', map_mul, F, G, b.constr_basis, ← hFG,
        Finset.smul_sum, mul_smul]
    have h₁ := congrArg q (hfin i)
    rw [hq, map_add, map_sub, hq, he, map_sum, Finset.sum_congr rfl fun k _ => hq _ _] at h₁
    have h₂ : τ (s' * σ C' * u) • b i =
        (τ s' * τ s₂) • (F (τ (σ Q) • b i) - τ (σ Q) • F (b i)) -
          (τ s' * τ s₁) • (G (τ (σ P) • b i) - τ (σ P) • G (b i)) +
          τ s' • ∑ j, τ (g i j) • q (e j) - τ s' • ∑ j, τ (g' i j) • q (e j) +
          (1 : T) • ∑ k, τ (σ (f i k)) • q (e k) := by
      rw [one_smul, ← h₁, e₁, e₂]
      simp only [map_mul, smul_add, smul_sub, mul_smul]
      abel
    rw [h₂]
    simp only [map_add, map_sub b.repr, Finsupp.add_apply, Finsupp.sub_apply]
    rw [hdiag _ _ hg, hdiag _ _ hg', hdiag _ (fun i k => σ (f i k))
      fun i k hik => by rw [hf0 i k hik, map_zero], add_zero, add_zero, sub_zero]
  obtain ⟨c, hc⟩ := hK (τ (s' * σ C' * u))
  have h0 : ((n + 1 : ℕ) : K) * c = 0 := by
    have h₁ := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hsum i
    rw [Finset.sum_sub_distrib, sum_repr_commutator, sum_repr_commutator, sub_zero,
      Finset.sum_congr rfl fun i _ => repr_smul_self b hb hc i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h₁
    exact h₁
  have hc0 : c = 0 := (mul_eq_zero.1 h0).resolve_left (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n))
  rw [hc0, map_zero, sub_zero, ← hp] at hc
  have h₁ : σ C' ∈ p := (‹p.IsPrime›.mem_or_mem
    ((‹p.IsPrime›.mem_or_mem hc).resolve_right hu)).resolve_left hs'
  have h₂ := sub_mem h₁ hCC'
  rw [sub_sub_cancel] at h₂
  exact (‹p.IsPrime›.mem_or_mem h₂).resolve_left (‹p.IsPrime›.mul_notMem hs₁ hs₂)

end Bases

section Localization

variable {A S M V : Type*} [Ring A] [CommRing S] [IsNoetherianRing S] [Algebra ℚ S]
  [AddCommGroup M] [Module A M] [AddCommGroup V] [Module S V] [Module.Finite S V]
  {σ : A →+* S} {π : M →+ V} {h : A} {p : Ideal S}

/-- **Gabber's integrability theorem**: a minimal prime of the annihilator of `V = M / h` is closed
under the bracket given by commutators divided by `h`. -/
theorem mem_of_commutator (hp : p ∈ (Module.annihilator S V).minimalPrimes)
    (hσ : Function.Surjective σ) (hπ : Function.Surjective π)
    (hπσ : ∀ a x, π (a • x) = σ a • π x) (hσh : σ h = 0)
    (hσ0 : ∀ a, σ a = 0 → ∃ a', a = h * a') (hπ0 : ∀ x, π x = 0 → ∃ x', x = h • x')
    (hcomm : ∀ a, h * a = a * h) (hinj : ∀ x : M, h • x = 0 → x = 0)
    {P Q C : A} (hPQ : P * Q - Q * P = h * C) (hP : σ P ∈ p) (hQ : σ Q ∈ p) : σ C ∈ p := by
  have hp' : p.IsPrime := hp.1.1
  have hJp : Module.annihilator S V ≤ p := hp.1.2
  let L := Localization.AtPrime p
  let I : Ideal L := (Module.annihilator S V ^ 2).map (algebraMap S L)
  have hLp : (maximalIdeal L).comap (algebraMap S L) = p := Localization.AtPrime.under_maximalIdeal
  have hIp : I ≤ maximalIdeal L := Ideal.map_le_iff_le_comap.2
    (((Ideal.pow_le_self two_ne_zero).trans hJp).trans hLp.ge)
  let T := L ⧸ I
  have : Nontrivial T := Ideal.Quotient.nontrivial_iff.2 fun h =>
    (maximalIdeal.isMaximal L).ne_top (top_le_iff.1 (h ▸ hIp))
  have : IsLocalRing T := .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  let τ : S →+* T := (Ideal.Quotient.mk I).comp (algebraMap S L)
  have hτp : ∀ s, s ∈ p ↔ τ s ∈ maximalIdeal T := fun s => by
    have h₁ : (maximalIdeal T).comap (Ideal.Quotient.mk I) = maximalIdeal L :=
      eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
    rw [show τ s = Ideal.Quotient.mk I (algebraMap S L s) from rfl, ← Ideal.mem_comap, h₁,
      ← Ideal.mem_comap, hLp]
  have hτ1 : ∀ t : T, ∃ s ∉ p, ∃ a, τ a = τ s * t := fun t => by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj p.primeCompl t
    exact ⟨s, s.2, a, by rw [RingHom.comp_apply, ← h, mul_comm, map_mul]; rfl⟩
  have hnil : IsNilpotent (maximalIdeal T) := by
    have : maximalIdeal T ≤ nilradical T := by
      rw [nilradical_eq_sInf]
      refine le_sInf fun Q (hQ' : Q.IsPrime) t ht => ?_
      have hQ₁ : Q ≤ maximalIdeal T := le_maximalIdeal hQ'.ne_top
      have hQ₂ : p ≤ Q.comap τ := hp.2 ⟨Ideal.comap_isPrime τ Q, fun w hw =>
        (Ideal.comap_isPrime τ Q).mem_of_pow_mem 2 (by
          rw [Ideal.mem_comap, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2
            (Ideal.mem_map_of_mem _ (Ideal.pow_mem_pow hw 2))]
          exact zero_mem _)⟩ fun s hs => (hτp s).2 (hQ₁ hs)
      obtain ⟨s, hs, a, ha⟩ := hτ1 t
      have h₁ : τ s * t ∈ Q := ha ▸ hQ₂ ((hτp a).2 (ha ▸ Ideal.mul_mem_left _ _ ht))
      exact (hQ'.mem_or_mem h₁).resolve_left fun h => hs ((hτp s).2 (hQ₁ h))
    obtain ⟨k, hk⟩ := IsNoetherianRing.isNilpotent_nilradical T
    exact ⟨k, le_bot_iff.1 ((Ideal.pow_right_mono this k).trans hk.le)⟩
  obtain ⟨ι, hι⟩ := exists_coefficientField T hnil
  let K := ResidueField T
  let N := LocalizedModule p.primeCompl V
  let _ : Algebra K T := ι.toAlgebra
  have hK : ∀ t : T, ∃ c : K, t - algebraMap K T c ∈ maximalIdeal T := fun t =>
    ⟨residue T t, by
      rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
      exact (hι _).symm⟩
  have hN : Module.IsTorsionBySet L N I := fun x ⟨a, ha⟩ => by
    have : I ≤ Module.annihilator L N := Ideal.map_le_iff_le_comap.2 fun w hw =>
      Module.mem_annihilator.2 fun x => by
        rw [algebraMap_smul]
        induction x using LocalizedModule.induction_on with
        | h v s =>
          rw [LocalizedModule.smul'_mk, Module.mem_annihilator.1 (Ideal.pow_le_self two_ne_zero hw),
            LocalizedModule.zero_mk]
    exact Module.mem_annihilator.1 (this ha) x
  let _ : Module T N := hN.module
  let _ : Module K N := Module.compHom N ι
  have : IsScalarTower K T N := ⟨fun c t x => mul_smul (ι c) t x⟩
  have : CharZero K := algebraRat.charZero K
  have : IsArtinianRing T := (isArtinianRing_iff_isNilpotent_maximalIdeal T).2 hnil
  have : Module.Finite T N := Module.Finite.of_restrictScalars_finite L T N
  have : Module.Finite K N := finite_of_isFiniteLength hK
    (isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨inferInstance, inferInstance⟩)
  have : Nontrivial N := (Module.mem_support_iff (p := ⟨p, hp'⟩)).1
    (Module.mem_support_iff_of_finite.2 hJp)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (finrank_pos (R := K) (M := N)).ne'
  obtain ⟨b, hb⟩ := exists_triangularBasis hnil hK (n + 1) N hn
  refine mem_of_commutator_of_basis (τ := τ)
    (q := (LocalizedModule.mkLinearMap p.primeCompl V).toAddMonoidHom) hσ hπ hπσ hσh hσ0 hπ0 hcomm
    hinj (fun s v => ?_) (fun v hv => ?_) (fun x => ?_) (fun w hw => ?_) hτ1 hK hτp b hb hPQ hP hQ
  · exact (map_smul (LocalizedModule.mkLinearMap p.primeCompl V) s v).trans
      (algebraMap_smul L s _).symm
  · obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff p.primeCompl
      (LocalizedModule.mkLinearMap p.primeCompl V)).1 hv
    exact ⟨s, s.2, hs⟩
  · obtain ⟨⟨v, s⟩, hs⟩ := IsLocalizedModule.surj p.primeCompl
      (LocalizedModule.mkLinearMap p.primeCompl V) x
    exact ⟨s, s.2, v, hs.symm.trans (algebraMap_smul L (s : S) x).symm⟩
  · obtain ⟨s, hs, h⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl L _ w).1
      (Ideal.Quotient.eq_zero_iff_mem.1 hw)
    exact ⟨s, hs, h⟩

end Localization

end Integrability
