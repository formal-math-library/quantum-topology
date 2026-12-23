/-
The series in the kernels of Borot and Eynard with separate sums over the paths and the cycles.
-/
import Canon.Lemmas.Supplements.RamifiedRoot.RamifiedBase
import Canon.Lemmas.RefinedNotions.TopologicalRecursion.KernelRoot
import Mathlib.Data.Nat.Choose.Sum

/-!
# The double sum in the kernels of Borot and Eynard

In the kernels the page has separate sums over the number `n` of points that are integrated over the
paths and over the number `d` of points that are integrated over the cycles `B`, with the factor
`1 / (n! d!)`.  In `RefinedNotions.TopologicalRecursion.formSeries` all points are integrated over one
chain, made of the paths and the cycles, with the factor `1 / (n + d)!`.  For symmetric forms this
is the same, and the forms of the recursion are symmetric, as the page recalls.

## Main definition

* `RefinedNotions.TopologicalRecursion.pathCycleSeries`: the series with the double sum.

## Main results

* `RefinedNotions.TopologicalRecursion.formSeries_iteratedIntegral_eq`: the series of the kernels.
* `RefinedNotions.TopologicalRecursion.formSeries_iteratedFinitePart_eq`: the series of `J^np`.
-/

noncomputable section

namespace RefinedNotions.TopologicalRecursion

open PowerSeries _root_.TopologicalRecursion FurtherTheory EynardOrantin MeasureTheory
open Supplements.RamifiedRoot Finset
open List (ofFn equivSigmaTuple Perm)
open scoped Topology Manifold

section Words

variable {ι κ M : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid M]

/-- A sum over tuples by their first entry. -/
theorem sum_tuple_succ {m : ℕ} (F : (Fin (m + 1) → ι) → M) :
    ∑ e, F e = ∑ x, ∑ e, F (Fin.cons x e) := by
  rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
  rfl

/-- A sum over the words with `m` letters from two alphabets, if the order of the letters does not
matter. -/
theorem sum_ofFn_eq (m : ℕ) {J : List (ι ⊕ κ) → M} (hJ : ∀ {l l'}, Perm l l' → J l = J l') :
    ∑ e : Fin m → ι ⊕ κ, J (ofFn e) = ∑ p ∈ antidiagonal m, m.choose p.1 •
      ∑ a : Fin p.1 → ι, ∑ b : Fin p.2 → κ, J ((ofFn a).map Sum.inl ++ (ofFn b).map Sum.inr) := by
  induction m generalizing J with
  | zero => simp
  | succ m ih =>
    rw [sum_tuple_succ, sum_antidiagonal_choose_succ_nsmul (fun n d => ∑ a : Fin n → ι,
      ∑ b : Fin d → κ, J ((ofFn a).map Sum.inl ++ (ofFn b).map Sum.inr))]
    refine Eq.trans ?_ (add_comm _ _)
    simp only [List.ofFn_cons, Fintype.sum_sum_type]
    congr 1
    · refine (sum_congr rfl fun x _ => ih (J := fun l => J (Sum.inl x :: l)) fun h =>
        hJ (h.cons _)).trans ?_
      rw [sum_comm]
      refine sum_congr rfl fun p hp => ?_
      rw [Nat.choose_symm_of_eq_add (mem_antidiagonal.1 hp).symm, ← smul_sum, sum_tuple_succ]
      simp
    · refine (sum_congr rfl fun x _ => ih (J := fun l => J (Sum.inr x :: l)) fun h =>
        hJ (h.cons _)).trans ?_
      rw [sum_comm]
      refine sum_congr rfl fun p hp => ?_
      rw [← smul_sum, sum_comm]
      refine congrArg _ (sum_congr rfl fun a _ => ?_)
      rw [sum_tuple_succ]
      refine sum_congr rfl fun x _ => sum_congr rfl fun b _ => hJ ?_
      simpa using List.perm_middle.symm

omit [Fintype ι] in
/-- Two words with the same letters differ by a permutation of their places. -/
theorem exists_eq_comp_of_perm {n : ℕ} {e e' : Fin n → ι} (h : Perm (ofFn e) (ofFn e')) :
    ∃ σ : Equiv.Perm (Fin n), e' = e ∘ σ := by
  classical
  have h1 (c : ι) : Nonempty ({i // e' i = c} ≃ {i // e i = c}) := by
    have h2 (f : Fin n → ι) : #{i | f i = c} = (ofFn f).count c := by
      simpa using Fin.card_filter_univ_eq_vector_get_eq_count c (List.Vector.ofFn f)
    rw [← Fintype.card_eq, Fintype.card_subtype, Fintype.card_subtype, h2, h2, h.count_eq]
  exact ⟨Equiv.ofFiberEquiv fun c => (h1 c).some,
    funext fun i => (Equiv.ofFiberEquiv_map _ i).symm⟩

end Words

variable {X : Type*}

/-- The exponential of the series `∑ ħ^(2h-2+n+d) / (n! d!) ∫ ⋯ ∫ ω^h_(n+d) p^d` over all `h`, `n`
and `d` with `2h - 2 + n + d > 0` and `n + d > 0`.  The first `n` points of the form
`ω^h_(n+d) = form h (n + d)` are integrated over all paths `γ a`, the others over the cycles `δ b`,
each with the factor `p b`.  The number `I n γ f` stands for the integral of the form `f` in `n`
points over the paths `γ`.

See more: borot-eynard-all-order-asymptotics p.27
Convention: the terms with `d = 0` and `n > 0` are there, as on p.5. -/
def pathCycleSeries (form : (h n : ℕ) → (Fin n → X) → ℂ)
    (I : (n : ℕ) → (Fin n → ℝ → X) → ((Fin n → X) → ℂ) → ℂ) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : κ → ℂ) (γ : ι → ℝ → X) (δ : κ → ℝ → X) : ℂ⟦X⟧ :=
  (exp ℂ).subst (PowerSeries.mk fun χ => if χ = 0 then 0 else
    ∑ h ∈ range (χ + 2) with 2 * h < χ + 2, ∑ m ∈ antidiagonal (χ + 2 - 2 * h),
      (m.1.factorial * m.2.factorial : ℂ)⁻¹ * ∑ a : Fin m.1 → ι, ∑ b : Fin m.2 → κ,
        (∏ i, p (b i)) *
          I (m.1 + m.2) (Fin.append (γ ∘ a) (δ ∘ b)) (form h (m.1 + m.2)))

variable {form : (h n : ℕ) → (Fin n → X) → ℂ}

/-- This is the series for the chain of all paths and cycles, if the integrals are the same for
every order of the paths. -/
theorem formSeries_eq_pathCycleSeries {I : (n : ℕ) → (Fin n → ℝ → X) → ((Fin n → X) → ℂ) → ℂ}
    {ι κ : Type*} [Fintype ι] [Fintype κ] (p : κ → ℂ) {γ : ι → ℝ → X} {δ : κ → ℝ → X}
    (hI : ∀ h n, 2 < 2 * h + n → ∀ (e : Fin n → ι ⊕ κ) (σ : Equiv.Perm (Fin n)),
      I n (Sum.elim γ δ ∘ e ∘ σ) (form h n) = I n (Sum.elim γ δ ∘ e) (form h n)) :
    formSeries form I (Sum.elim (fun _ => 1) p) (Sum.elim γ δ) = pathCycleSeries form I p γ δ := by
  rw [formSeries, pathCycleSeries]
  congr 2
  funext χ
  split_ifs with hχ
  · rfl
  refine sum_congr rfl fun h hh => ?_
  have hh := (mem_filter.1 hh).2
  obtain ⟨m, hm⟩ : ∃ m, m = χ + 2 - 2 * h := ⟨_, rfl⟩
  rw [← hm]
  let G (q : Σ n, Fin n → ι ⊕ κ) : ℂ := if 2 < 2 * h + q.1 then
    (∏ i, Sum.elim (fun _ => 1) p (q.2 i)) * I q.1 (Sum.elim γ δ ∘ q.2) (form h q.1) else 0
  have hG (n : ℕ) (e : Fin n → ι ⊕ κ) : G (equivSigmaTuple (ofFn e)) = G ⟨n, e⟩ :=
    congrArg G (equivSigmaTuple.apply_symm_apply ⟨n, e⟩)
  have key := sum_ofFn_eq m (J := fun l => G (equivSigmaTuple l)) fun {l l'} hl => by
    obtain ⟨⟨n, e⟩, rfl⟩ := equivSigmaTuple.symm.surjective l
    obtain ⟨⟨n', e'⟩, rfl⟩ := equivSigmaTuple.symm.surjective l'
    obtain rfl : n = n' := by simpa [equivSigmaTuple] using hl.length_eq
    obtain ⟨σ, rfl⟩ := exists_eq_comp_of_perm hl
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    refine if_ctx_congr Iff.rfl (fun h1 => ?_) fun _ => rfl
    exact congrArg₂ _ (Equiv.prod_comp σ fun i => Sum.elim (fun _ => 1) p (e i)).symm
      (hI h n h1 e σ).symm
  have h2 : 2 < 2 * h + m := by omega
  have h3 (e : Fin m → ι ⊕ κ) : G ⟨m, e⟩ =
      (∏ i, Sum.elim (fun _ => 1) p (e i)) * I m (Sum.elim γ δ ∘ e) (form h m) := if_pos h2
  simp only [hG, h3] at key
  rw [key, mul_sum]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨n, d⟩ := q
  obtain rfl : n + d = m := mem_antidiagonal.1 hq
  have h4 (a : Fin n → ι) (b : Fin d → κ) :
      G (equivSigmaTuple ((ofFn a).map Sum.inl ++ (ofFn b).map Sum.inr)) =
        (∏ i, p (b i)) * I (n + d) (Fin.append (γ ∘ a) (δ ∘ b)) (form h (n + d)) := by
    have h5 : Sum.elim γ δ ∘ Fin.append (Sum.inl ∘ a) (Sum.inr ∘ b) = Fin.append (γ ∘ a) (δ ∘ b) :=
      funext (Fin.addCases (fun i => by simp) fun i => by simp)
    rw [List.map_ofFn, List.map_ofFn, ← List.ofFn_fin_append, hG, h3, h5]
    simp [Fin.prod_univ_add]
  have h5 : ((n + d).factorial : ℂ) = (n + d).choose n * n.factorial * d.factorial := by
    rw [Nat.choose_symm_add]
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial n d).symm
  have h6 : ((n + d).choose n : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right n d)).ne'
  simp only [h4]
  rw [nsmul_eq_mul, ← mul_assoc]
  refine congrArg (· * _) ?_
  rw [h5, mul_assoc, mul_inv, mul_right_comm, inv_mul_cancel₀ h6, one_mul]

variable [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g d : ℕ} {A B : Fin g → ℝ → X} {S : SpectralCurve x ℓ A B d}
  {c : ℂ}

/-- The forms of the recursion are sums of products of polar forms.  If they are symmetric, the
factors can be permuted. -/
theorem IsRecursive.exists_eq_sum (hω : IsRecursive S c form) {h n : ℕ} (hn : 2 < 2 * h + n)
    (hsymm : ∀ (σ : Equiv.Perm (Fin n)) (q : Fin n → X), (∀ i, q i ∉ S.ramification) →
      form h n (q ∘ σ) = form h n q) :
    ∃ (N : ℕ) (k : Fin N → ℂ) (φ : Fin N → Fin n → X → ℂ), (∀ a i, φ a i ∈ polarForms S) ∧
      ∀ (σ : Equiv.Perm (Fin n)) (q : Fin n → X), (∀ i, q i ∉ S.ramification) →
        form h n q = ∑ a, k a * ∏ i, φ a (σ i) (q i) := by
  rcases n with _ | n
  · exact ⟨1, fun _ => form h 0 Fin.elim0, fun _ i => i.elim0, fun _ i => i.elim0, fun _ q _ => by
      simp [Subsingleton.elim q Fin.elim0]⟩
  · obtain ⟨v, hv, h1⟩ := exists_form_eq S hn
    obtain ⟨N, k, φ, hφ, h2⟩ := exists_eq_sum_of_mem_productSpan hv
    refine ⟨N, fun a => (-2 * c) ^ (2 * h + n - 1) * k a, φ, hφ, fun σ q hq => ?_⟩
    have hq' : ∀ i, (q ∘ σ.symm) i ∉ S.ramification := fun i => hq _
    rw [← hsymm σ.symm q hq, hω.eq_pow_mul (by omega) hq', h1 _ hq', h2, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_assoc, ← Equiv.prod_comp σ]
    simp

/-- In the integral of a symmetric form the paths can be taken in any order. -/
theorem IsRecursive.iteratedIntegral_comp (hω : IsRecursive S c form) {h n : ℕ}
    (hn : 2 < 2 * h + n)
    (hsymm : ∀ (σ : Equiv.Perm (Fin n)) (q : Fin n → X), (∀ i, q i ∉ S.ramification) →
      form h n (q ∘ σ) = form h n q) {γ : Fin n → ℝ → X}
    (hγ : ∀ i, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ i))
    (hS : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, γ i t ∉ S.ramification) (σ : Equiv.Perm (Fin n)) :
    iteratedIntegral n (γ ∘ σ) (form h n) = iteratedIntegral n γ (form h n) := by
  have h1 : ∀ φ ∈ polarForms S, ∀ j, IntervalIntegrable (formAlong φ (γ j)) volume 0 1 := by
    rintro _ ⟨b, hb, k, rfl⟩ j
    refine ContinuousOn.intervalIntegrable (continuousOn_formAlong (hγ j) fun t ht => ?_)
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact analyticAt_polarForm S.isNormalised (ne_of_mem_of_not_mem hb (hS j t ht)).symm k
  obtain ⟨N, k, φ, hφ, h2⟩ := hω.exists_eq_sum hn hsymm
  have h3 (τ : Equiv.Perm (Fin n)) : iteratedIntegral n (γ ∘ τ) (form h n) =
      ∑ a, k a * ∏ i, integralAlong (φ a i) (γ i) := by
    rw [iteratedIntegral_eq (γ := γ ∘ τ) (fun q hq => h2 τ q fun i => ?_) fun a i =>
      h1 _ (hφ a (τ i)) (τ i)]
    · exact sum_congr rfl fun a _ => congrArg _
        (Equiv.prod_comp τ fun i => integralAlong (φ a i) (γ i))
    · obtain ⟨t, ht, h4⟩ := hq i
      exact h4 ▸ hS (τ i) t ht
  exact (h3 σ).trans (h3 1).symm

/-- The same for its finite part. -/
theorem IsRecursive.iteratedFinitePart_comp (hω : IsRecursive S c form) {h n : ℕ}
    (hn : 2 < 2 * h + n)
    (hsymm : ∀ (σ : Equiv.Perm (Fin n)) (q : Fin n → X), (∀ i, q i ∉ S.ramification) →
      form h n (q ∘ σ) = form h n q) {z : ℝ → ℂ} (hz : Filter.Tendsto z (𝓝[>] 0) (𝓝[≠] 0))
    {γ : Fin n → ℝ → X} (hγ : ∀ i, (∀ t ∈ Set.Ioc (0 : ℝ) 1, γ i t ∉ S.ramification) ∧
      ∀ φ ∈ polarForms S, ∃ c, HasFinitePart z (formAlong φ (γ i)) c) (σ : Equiv.Perm (Fin n)) :
    iteratedFinitePart z n (γ ∘ σ) (form h n) = iteratedFinitePart z n γ (form h n) := by
  obtain ⟨N, k, φ, hφ, h2⟩ := hω.exists_eq_sum hn hsymm
  choose c hc using fun a i => (hγ i).2 (φ a i) (hφ a i)
  have h3 (τ : Equiv.Perm (Fin n)) : iteratedFinitePart z n (γ ∘ τ) (form h n) =
      ∑ a, k a * ∏ i, c a i := by
    rw [iteratedFinitePart_eq (γ := γ ∘ τ) hz (fun q hq => h2 τ q fun i => ?_) fun a i =>
      hc a (τ i)]
    · exact sum_congr rfl fun a _ => congrArg _ (Equiv.prod_comp τ fun i => c a i)
    · obtain ⟨t, ht, h4⟩ := hq i
      exact h4 ▸ (hγ (τ i)).1 t ht
  exact (h3 σ).trans (h3 1).symm

/-- **The double sum in the kernels.**  For symmetric forms the series of the kernels is the one
with separate sums over the points on the paths and over those on the cycles `B`. -/
theorem formSeries_iteratedIntegral_eq (hω : IsRecursive S c form)
    (hsymm : ∀ h n (σ : Equiv.Perm (Fin n)) (q : Fin n → X), (∀ i, q i ∉ S.ramification) →
      form h n (q ∘ σ) = form h n q) (hB : ∀ i t, B i t ∉ S.ramification) {N : ℕ}
    {γ : Fin N → ℝ → X} (hγ : ∀ k, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ k))
    (hS : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) 1, γ k t ∉ S.ramification) (p : Fin g → ℂ) :
    formSeries form iteratedIntegral (Sum.elim (fun _ => 1) p) (Sum.elim γ B) =
      pathCycleSeries form iteratedIntegral p γ B := by
  have h1 : ∀ j, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (Sum.elim γ B j) :=
    Sum.rec hγ fun i => (S.isMarking.contMDiff i).2
  have h2 : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, Sum.elim γ B j t ∉ S.ramification :=
    Sum.rec hS fun i t _ => hB i t
  exact formSeries_eq_pathCycleSeries p fun h n hn e σ =>
    hω.iteratedIntegral_comp hn (hsymm h n) (fun i => h1 (e i)) (fun i => h2 (e i)) σ

/-- **The double sum in `J^np`.**  The same for the finite parts of the integrals from a
ramification point. -/
theorem formSeries_iteratedFinitePart_eq (hω : IsRecursive S c form)
    (hsymm : ∀ h n (σ : Equiv.Perm (Fin n)) (q : Fin n → X), (∀ i, q i ∉ S.ramification) →
      form h n (q ∘ σ) = form h n q) (hB : ∀ i t, B i t ∉ S.ramification) {σ : X → X}
    (hσ : IsInversion x ℓ σ) {γ : ℝ → X} {z : ℝ → ℂ} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ)
    (h0 : γ 0 ∈ S.ramification) (h1 : ∀ s ∈ Set.Ioc (0 : ℝ) 1, γ s ∉ S.ramification)
    (hz : ContinuousOn z (Set.Icc 0 1))
    (hz2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t)
    (p : Fin g → ℂ) :
    formSeries form (iteratedFinitePart z) (Sum.elim (fun _ => 1) p) (Sum.elim ![γ, σ ∘ γ] B) =
      pathCycleSeries form (iteratedFinitePart z) p ![γ, σ ∘ γ] B := by
  obtain ⟨hz0, h2⟩ := exists_hasFinitePart_of_mem_ramification hσ hγ h0 h1 (fun i t _ => hB i t)
    hz hz2
  exact formSeries_eq_pathCycleSeries p fun h n hn e τ =>
    hω.iteratedFinitePart_comp hn (hsymm h n) hz0 (fun i => h2 (e i)) τ

end RefinedNotions.TopologicalRecursion
