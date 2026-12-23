import Canon.Lemmas.Links3.HilbertPolynomial
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.Growth
import Canon.Published3.QHolonomic.MonomialFiltration
import Canon.RingTheory.WeylAlgebra.QHolonomic
import Mathlib.Analysis.Polynomial.Basic

/-!
# Growth of discrete functions and `q`-holonomic functions

The operators of the proofs on functions on `ℤ ^ r` are the official monomials `Q ^ a E ^ b` of the
quantum Weyl algebra, with exponents in `ℤ ^ r`. The filtration of the proofs allows exponents of
both signs with entries bounded by `m`. The official one allows exponents in `ℕ ^ r` with sum at
most `m`. The two filtrations differ, but each is contained in the other up to an invertible
monomial and a constant factor in the index. So a function has small growth in the sense of the
proofs exactly when the dimension of its cyclic module is at most `r`, which is the official
definition of `q`-holonomic functions.

## Main results

* `Published3.Links.QHolonomic.qShift_eq_qWeylMonomial`: the operators agree.
* `Published3.Links.QHolonomic.qWeylFiltration_le_growthSpace`,
  `Published3.Links.QHolonomic.map_growthSpace_le_qWeylFiltration`: the filtrations are equivalent.
* `Published3.Links.QHolonomic.not_growthSpace_single_le`: the filtrations differ.
* `Published3.Links.QHolonomic.isQBounded_iff_isQHolonomicInt`: functions of small growth are the
  `q`-holonomic functions.
-/

open Filter Finset Polynomial Submodule Canon.QHolonomicity

namespace Published3.Links.QHolonomic

variable {K : Type*} [Field K] (t : Kˣ) {ι : Type*} [Fintype ι]

/-- **Monomials.** The multiplication by `t ^ (a · n)` after the shift by `b` is the monomial of the
quantum Weyl algebra with exponents `a` and `b`. -/
theorem qShift_eq_qWeylMonomial (a b : ι → ℤ) : qShift t a b = qWeylMonomial (V := K) t a b := rfl

variable {t} (f : (ι → ℤ) → K)

/-- A monomial applied to a monomial is a multiple of the monomial whose exponents are the sums. -/
theorem qWeylMonomial_qWeylMonomial (a b a' b' : ι → ℤ) :
    qWeylMonomial t a b (qWeylMonomial t a' b' f) =
      ((t ^ (a' ⬝ᵥ b) : Kˣ) : K) • qWeylMonomial t (a + a') (b + b') f :=
  qShift_qShift a b a' b' f

/-- The monomials of degree at most `m` take `f` into the step `m` of the filtration. -/
theorem qWeylMonomial_mem (α β : ι → ℕ) {m : ℕ} (h : ∑ i, α i + ∑ i, β i ≤ m) :
    qWeylMonomial t (fun i => (α i : ℤ)) (fun i => (β i : ℤ)) f ∈ qWeylFiltration t f m :=
  subset_span ⟨α, β, h, rfl⟩

/-- Every step of the official filtration lies in the same step of the filtration of the proofs. -/
theorem qWeylFiltration_le_growthSpace (m : ℕ) : qWeylFiltration t f m ≤ growthSpace t f m := by
  refine span_le.2 ?_
  rintro _ ⟨α, β, h, rfl⟩
  refine qShift_mem (mem_box.2 fun i => ?_) (mem_box.2 fun i => ?_)
  · have := single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [Nat.abs_cast]
    exact_mod_cast this.trans (by omega)
  · have := single_le_sum (f := β) (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [Nat.abs_cast]
    exact_mod_cast this.trans (by omega)

/-- An invertible monomial takes each step of the filtration of the proofs into a step of the
official filtration whose index is larger by a constant factor. -/
theorem map_growthSpace_le_qWeylFiltration (m : ℕ) :
    (growthSpace t f m).map (qWeylMonomial t (fun _ => (m : ℤ)) fun _ => (m : ℤ)) ≤
      qWeylFiltration t f (4 * Fintype.card ι * m) := by
  refine map_le_iff_le_comap.2 (growthSpace_le fun a ha b hb => ?_)
  rw [Submodule.mem_comap, qShift_eq_qWeylMonomial, qWeylMonomial_qWeylMonomial]
  refine smul_mem _ _ ?_
  have hnn : ∀ {a : ι → ℤ}, a ∈ box ι m → ∃ α : ι → ℕ,
      (fun _ => (m : ℤ)) + a = (fun i => (α i : ℤ)) ∧ ∑ i, α i ≤ 2 * Fintype.card ι * m := by
    intro a ha
    refine ⟨fun i => (m + a i).toNat, funext fun i => ?_, ?_⟩
    · have := abs_le.1 (mem_box.1 ha i)
      rw [Pi.add_apply, Int.toNat_of_nonneg (by linarith)]
    · refine (sum_le_card_nsmul _ _ (2 * m) fun i _ => ?_).trans (by simp [card_univ]; ring_nf; rfl)
      have := abs_le.1 (mem_box.1 ha i)
      show (m + a i).toNat ≤ 2 * m
      omega
  obtain ⟨α, hα, hα'⟩ := hnn ha
  obtain ⟨β, hβ, hβ'⟩ := hnn hb
  rw [hα, hβ]
  exact qWeylMonomial_mem f α β (by nlinarith)

/-- The two filtrations differ: for the delta function at `0` of at least one variable, no step of
the filtration of the proofs after the first lies in a step of the official filtration. -/
theorem not_growthSpace_single_le [Nonempty ι] {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    ¬ growthSpace t (Pi.single 0 1 : (ι → ℤ) → K) m ≤ qWeylFiltration t (Pi.single 0 1) k := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  intro h
  have h1 : qWeylFiltration t (Pi.single 0 1 : (ι → ℤ) → K) k ≤
      LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : ι → ℤ => K) (Pi.single i 1)) := by
    refine span_le.2 ?_
    rintro _ ⟨α, β, -, rfl⟩
    have h0 : (Pi.single i 1 + fun j => (β j : ℤ)) ≠ (0 : ι → ℤ) := fun h0 => by
      have := congrFun h0 i
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at this
      omega
    show qWeylMonomial t (fun i => (α i : ℤ)) (fun i => (β i : ℤ)) _ (Pi.single i 1) = 0
    rw [qWeylMonomial_apply, Pi.single_eq_of_ne h0, smul_zero]
  have h2 := h1 (h (qShift_mem (a := 0) (b := -Pi.single i 1) (zero_mem_box m)
    (mem_box.2 fun j => ?_)))
  · have h3 : qShift t 0 (-Pi.single i 1) (Pi.single 0 1 : (ι → ℤ) → K) (Pi.single i 1) = 0 := h2
    simp at h3
  · rw [Pi.neg_apply, abs_neg, Pi.single_apply]
    split_ifs <;> simp [Nat.one_le_iff_ne_zero, hm]

/-- The steps of the filtration increase. -/
theorem qWeylFiltration_mono {m k : ℕ} (h : m ≤ k) :
    qWeylFiltration t f m ≤ qWeylFiltration t f k :=
  span_mono fun _ ⟨α, β, hm, hg⟩ => ⟨α, β, hm.trans h, hg⟩

/-- A monomial raises the index of the filtration by at most its degree. -/
theorem qWeylMonomial_mem_of_mem {g : (ι → ℤ) → K} {m : ℕ} (hg : g ∈ qWeylFiltration t f m)
    (α β : ι → ℕ) {k : ℕ} (hk : m + (∑ i, α i + ∑ i, β i) ≤ k) :
    qWeylMonomial t (fun i => (α i : ℤ)) (fun i => (β i : ℤ)) g ∈ qWeylFiltration t f k := by
  have h : qWeylFiltration t f m ≤ (qWeylFiltration t f k).comap
      (qWeylMonomial t (fun i => (α i : ℤ)) fun i => (β i : ℤ)) := by
    refine span_le.2 ?_
    rintro _ ⟨α', β', h, rfl⟩
    show _ ∈ qWeylFiltration t f k
    rw [qWeylMonomial_qWeylMonomial]
    refine smul_mem _ _ (subset_span ⟨α + α', β + β', ?_, ?_⟩)
    · simp only [Pi.add_apply, sum_add_distrib]
      omega
    · congr 1
  exact h hg

/-- Monomials are injective operators. -/
theorem qWeylMonomial_injective (a b : ι → ℤ) :
    Function.Injective (qWeylMonomial t a b : ((ι → ℤ) → K) →ₗ[K] _) := by
  refine (injective_iff_map_eq_zero _).2 fun g hg => ?_
  have h := qWeylMonomial_qWeylMonomial g (-a) (-b) a b (t := t)
  rw [hg, map_zero, neg_add_cancel, neg_add_cancel, eq_comm,
    smul_eq_zero_iff_right (Units.ne_zero _)] at h
  exact (_root_.funext fun n => by simp [qWeylMonomial_apply]).symm.trans h

/-- The dimension of the step `m` of the filtration is, for large `m`, a polynomial in `m`. -/
theorem isEventuallyPolynomial_finrank_qWeylFiltration :
    IsEventuallyPolynomial fun m => (Module.finrank K (qWeylFiltration t f m) : ℚ) := by
  have h := isEventuallyPolynomial_finrank_span (K := K) (σ := ι ⊕ ι)
    (fun u => qWeylMonomial t (fun i => (u (.inl i) : ℤ)) (fun i => (u (.inr i) : ℤ)) f)
    (fun d => qWeylMonomial t (fun i => (d (.inl i) : ℤ)) (fun i => (d (.inr i) : ℤ)))
    fun d u => ⟨_, Units.ne_zero _, by
      rw [qWeylMonomial_qWeylMonomial, add_comm, add_comm (fun i => (d (.inr i) : ℤ))]
      rfl⟩
  have hset : ∀ m, (fun u : ι ⊕ ι → ℕ => qWeylMonomial t (fun i => (u (.inl i) : ℤ))
      (fun i => (u (.inr i) : ℤ)) f) '' {u | ∑ i, u i ≤ m} =
        {g | ∃ α β : ι → ℕ, ∑ i, α i + ∑ i, β i ≤ m ∧
          g = qWeylMonomial t (fun i => (α i : ℤ)) (fun i => (β i : ℤ)) f} := fun m => by
    ext g
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u ∘ .inl, u ∘ .inr, (Fintype.sum_sum_type u).symm.trans_le hu, rfl⟩
    · rintro ⟨α, β, h, rfl⟩
      exact ⟨Sum.elim α β, by simpa using h, rfl⟩
  have hfun : (fun m => (Module.finrank K (qWeylFiltration t f m) : ℚ)) = fun m => _ :=
    funext fun m => by rw [qWeylFiltration, ← hset m]
  rw [hfun]
  exact h

/-! ### The quantum Weyl algebra -/

section Algebra

open QWeylAlgebra

variable [DecidableEq ι]

omit [Fintype ι] in
/-- The quantum Weyl algebra acts on functions on `ℤ ^ r` by way of the quantum torus. -/
theorem actInt_mk (x : ι ⊕ ι) :
    actInt (q := t) K (RingQuot.mkAlgHom K (QWeylAlgebra.Rel K t ι) (FreeAlgebra.ι K x)) =
      QTorusAlgebra.ops (q := t) K (.inl x) := by
  have h1 : QWeylAlgebra.toQTorus
      (RingQuot.mkAlgHom K (QWeylAlgebra.Rel K t ι) (FreeAlgebra.ι K x)) =
        RingQuot.mkAlgHom K (QTorusAlgebra.Rel K t ι) (FreeAlgebra.ι K (.inl x)) := by
    rw [QWeylAlgebra.toQTorus]
    erw [RingQuot.liftAlgHom_mkAlgHom_apply]
    simp
  rw [QWeylAlgebra.actInt, AlgHom.comp_apply, h1, QTorusAlgebra.act]
  erw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp

/-- The generator `Q i` acts as the monomial `Q i`. -/
theorem actInt_Q (i : ι) :
    actInt (q := t) K (Q i) = qWeylMonomial t (Pi.single i 1) 0 := by
  refine LinearMap.ext fun f => funext fun n => ?_
  rw [Q, actInt_mk, qWeylMonomial_apply]
  simp [QTorusAlgebra.ops, QWeylAlgebra.ops, Pi.single_apply, Units.smul_def]

/-- The generator `E i` acts as the monomial `E i`. -/
theorem actInt_E (i : ι) :
    actInt (q := t) K (E i) = qWeylMonomial t 0 (Pi.single i 1) := by
  refine LinearMap.ext fun f => funext fun n => ?_
  rw [E, actInt_mk, qWeylMonomial_apply]
  simp [QTorusAlgebra.ops, QWeylAlgebra.ops]

/-- The step `m` of the filtration of the quantum Weyl algebra takes `f` onto the step `m` of the
filtration of the module that `f` generates. -/
theorem map_degFiltration (m : ℕ) :
    (degFiltration (ι := ι) (p := t) m).map
      ((LinearMap.applyₗ f).comp (actInt (q := t) K).toLinearMap) = qWeylFiltration t f m := by
  set S : Submodule K (QWeylAlgebra K t ι) := 1 ⊔ span K (Set.range Q ∪ Set.range E) with hS
  have hsingle : ∀ i : ι, (fun j => ((Pi.single i 1 : ι → ℕ) j : ℤ)) = Pi.single i 1 := fun i =>
    funext fun j => by rw [Pi.single_apply, Pi.single_apply]; split_ifs <;> rfl
  have h0 : (fun j => ((0 : ι → ℕ) j : ℤ)) = 0 := rfl
  have hone : ∀ g : (ι → ℤ) → K, qWeylMonomial t 0 0 g = g := fun g => funext fun n => by
    simp [qWeylMonomial_apply]
  have hunit : ∀ {α β : ι → ℕ}, ∑ i, α i + ∑ i, β i = 0 →
      qWeylMonomial t (fun i => (α i : ℤ)) (fun i => (β i : ℤ)) f = f := fun {α β} h => by
    obtain ⟨hα, hβ⟩ := Nat.add_eq_zero_iff.1 h
    obtain rfl : α = 0 := funext fun i => (sum_eq_zero_iff.1 hα) i (mem_univ i)
    obtain rfl : β = 0 := funext fun i => (sum_eq_zero_iff.1 hβ) i (mem_univ i)
    exact hone f
  have h1 : ∀ m, (1 : QWeylAlgebra K t ι) ∈ S ^ m := fun m => by
    simpa using pow_mem_pow S (mem_sup_left (one_le.1 le_rfl) : (1 : QWeylAlgebra K t ι) ∈ S) m
  induction m with
  | zero =>
    refine le_antisymm (map_le_iff_le_comap.2 (one_le.2 ?_)) (span_le.2 ?_)
    · show actInt (q := t) K 1 f ∈ qWeylFiltration t f 0
      have h2 : qWeylMonomial t 0 0 f ∈ qWeylFiltration t f 0 :=
        qWeylMonomial_mem f (0 : ι → ℕ) 0 (by simp)
      rw [map_one, Module.End.one_apply]
      rwa [hone] at h2
    · rintro _ ⟨α, β, h, rfl⟩
      rw [hunit (α := α) (β := β) (Nat.le_zero.1 h)]
      exact ⟨1, h1 0, by simp⟩
  | succ m ih =>
    have hF : ∀ g, g ∈ qWeylFiltration t f m ↔ ∃ y ∈ S ^ m, actInt (q := t) K y f = g := fun g => by
      rw [← ih]; rfl
    refine le_antisymm (map_le_iff_le_comap.2 ?_) (span_le.2 ?_)
    · rw [degFiltration, pow_succ', mul_le]
      intro x hx y hy
      have hy' := (hF _).2 ⟨y, hy, rfl⟩
      have hx' : S ≤ (qWeylFiltration t f (m + 1)).comap ((LinearMap.applyₗ
          (actInt (q := t) K y f)).comp (actInt (q := t) K).toLinearMap) := by
        refine sup_le (one_le.2 ?_) (span_le.2 ?_)
        · show actInt (q := t) K 1 (actInt (q := t) K y f) ∈ qWeylFiltration t f (m + 1)
          have h2 : qWeylMonomial t 0 0 (actInt (q := t) K y f) ∈ qWeylFiltration t f (m + 1) :=
            qWeylMonomial_mem_of_mem f hy' 0 0 (by simp)
          rw [hone] at h2
          rwa [map_one, Module.End.one_apply]
        · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
          · show actInt (q := t) K (Q i) (actInt (q := t) K y f) ∈ qWeylFiltration t f (m + 1)
            rw [actInt_Q, ← hsingle, ← h0]
            exact qWeylMonomial_mem_of_mem f hy' _ _ (by simp)
          · show actInt (q := t) K (E i) (actInt (q := t) K y f) ∈ qWeylFiltration t f (m + 1)
            rw [actInt_E, ← hsingle, ← h0]
            exact qWeylMonomial_mem_of_mem f hy' _ _ (by simp)
      show actInt (q := t) K (x * y) f ∈ qWeylFiltration t f (m + 1)
      rw [map_mul]
      exact hx' hx
    · set M := (degFiltration (ι := ι) (p := t) (m + 1)).map
        ((LinearMap.applyₗ f).comp (actInt (q := t) K).toLinearMap) with hM
      have hstep : ∀ x ∈ S, ∀ g ∈ qWeylFiltration t f m, actInt (q := t) K x g ∈ M := by
        intro x hx g hg
        obtain ⟨y, hy, rfl⟩ := (hF g).1 hg
        refine ⟨x * y, ?_, by simp⟩
        show x * y ∈ S ^ (m + 1)
        rw [pow_succ']
        exact mul_mem_mul hx hy
      rintro _ ⟨α, β, h, rfl⟩
      have hle : ∀ {α : ι → ℕ} {i : ι}, α i ≠ 0 → Pi.single i 1 ≤ α := fun {α i} hi j => by
        rcases eq_or_ne j i with rfl | hj
        · simpa using Nat.one_le_iff_ne_zero.2 hi
        · simp [hj]
      have hcast : ∀ (i : ι) (α : ι → ℕ), (fun j => ((Pi.single i 1 + α : ι → ℕ) j : ℤ)) =
          Pi.single i 1 + fun j => (α j : ℤ) := fun i α => by
        rw [← hsingle]
        exact funext fun j => Nat.cast_add _ _
      by_cases hα : ∃ i, α i ≠ 0
      · obtain ⟨i, hi⟩ := hα
        obtain ⟨α, rfl⟩ := exists_add_of_le (hle hi)
        have h2 := hstep (Q i) (mem_sup_right (subset_span (Or.inl ⟨i, rfl⟩))) _
          (qWeylMonomial_mem f α β (by
            simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, if_true] at h
            omega))
        rw [actInt_Q, qWeylMonomial_qWeylMonomial, zero_add] at h2
        rw [hcast]
        exact (smul_mem_iff _ (Units.ne_zero _)).1 h2
      by_cases hβ : ∃ i, β i ≠ 0
      · obtain ⟨i, hi⟩ := hβ
        obtain ⟨β, rfl⟩ := exists_add_of_le (hle hi)
        have h2 := hstep (E i) (mem_sup_right (subset_span (Or.inr ⟨i, rfl⟩))) _
          (qWeylMonomial_mem f α β (by
            simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, if_true] at h
            omega))
        rw [actInt_E, qWeylMonomial_qWeylMonomial, zero_add] at h2
        rw [hcast]
        exact (smul_mem_iff _ (Units.ne_zero _)).1 h2
      · push Not at hα hβ
        rw [hunit (α := α) (β := β) (by simp [hα, hβ])]
        exact ⟨1, h1 _, by simp⟩

/-- A function on `ℤ ^ r` is `q`-holonomic exactly when the polynomial that gives the dimensions of
the steps of its filtration for large `m` has degree at most `r`. -/
theorem isQHolonomicInt_iff_degree_le {P : ℚ[X]}
    (hP : ∀ᶠ m : ℕ in atTop, (Module.finrank K (qWeylFiltration t f m) : ℚ) = P.eval (m : ℚ)) :
    IsQHolonomicInt t f ↔ P.degree ≤ Fintype.card ι := by
  have hfin : ∀ m, Module.finrank K ((degFiltration (ι := ι) (p := t) m).map
      ((annihilatorIdeal (actInt (q := t) K) f).restrictScalars K).mkQ) =
        Module.finrank K (qWeylFiltration t f m) := fun m => by
    set φ := (LinearMap.applyₗ f).comp (actInt (q := t) (ι := ι) K).toLinearMap with hφ
    have hker : (annihilatorIdeal (actInt (q := t) K) f).restrictScalars K = LinearMap.ker φ := by
      ext x; exact Iff.rfl
    have hinj : Function.Injective ((LinearMap.ker φ).liftQ φ le_rfl) := by
      rw [← LinearMap.ker_eq_bot]
      exact ker_liftQ_eq_bot _ _ _ le_rfl
    rw [hker, LinearEquiv.finrank_eq (equivMapOfInjective _ hinj _), ← Submodule.map_comp,
      liftQ_mkQ, map_degFiltration]
  have hdim : homologicalDimension (annihilatorIdeal (actInt (q := t) K) f) =
      P.degree.map ((↑) : ℕ → ℕ∞) := by
    refine le_antisymm (iInf₂_le_of_le P (hP.mono fun m hm => by rw [hfin]; exact hm) le_rfl)
      (le_iInf₂ fun P' hP' => ?_)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hP.and hP')
    have : P' = P := by
      refine eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
        (f := fun k : ℕ => ((N + k : ℕ) : ℚ)) (fun a b h => by simpa using h) fun k => ?_)
      have := hN (N + k) (Nat.le_add_right _ _)
      rw [hfin] at this
      exact this.2.symm.trans this.1
    rw [this]
  have hcard : ((Nat.card ι : ℕ) : WithBot ℕ∞) =
      ((Fintype.card ι : ℕ) : WithBot ℕ).map ((↑) : ℕ → ℕ∞) := by
    rw [Nat.card_eq_fintype_card]; rfl
  rw [IsQHolonomicInt, hdim, hcard]
  exact WithBot.map_le_iff _ Nat.cast_le

/-- **`q`-holonomic functions.** A function on `ℤ ^ r` has small growth exactly when it is
`q`-holonomic. -/
theorem isQBounded_iff_isQHolonomicInt : IsQBounded t f ↔ IsQHolonomicInt t f := by
  obtain ⟨P, hP⟩ := isEventuallyPolynomial_finrank_qWeylFiltration (t := t) f
  rw [isQHolonomicInt_iff_degree_le f hP]
  set r := Fintype.card ι
  set R : ℚ[X] := (X + C 1) ^ r with hR
  have hRdeg : R.degree = r := by rw [hR, degree_pow, degree_X_add_C, nsmul_one]
  have hReval : ∀ m : ℕ, R.eval (m : ℚ) = ((m + 1 : ℕ) : ℚ) ^ r := fun m => by simp [hR]
  have hfd : ∀ m, FiniteDimensional K (qWeylFiltration t f m) := fun m =>
    finiteDimensional_of_le (qWeylFiltration_le_growthSpace f m)
  constructor
  · rintro ⟨c, hc⟩
    by_contra! hdeg
    have h := (abs_div_tendsto_atTop_atTop_of_degree_gt P R (hRdeg.trans_lt hdeg)
      (pow_ne_zero _ (X_add_C_ne_zero 1))).comp (tendsto_natCast_atTop_atTop (R := ℚ))
    obtain ⟨m, hm, hm'⟩ := ((h.eventually_gt_atTop (c : ℚ)).and hP).exists
    have h1 : (Module.finrank K (qWeylFiltration t f m) : ℚ) ≤ c * ((m + 1 : ℕ) : ℚ) ^ r := by
      exact_mod_cast (Submodule.finrank_mono (qWeylFiltration_le_growthSpace f m)).trans (hc m)
    rw [Function.comp_apply, hReval, ← hm', abs_of_nonneg (by positivity),
      lt_div_iff₀ (by positivity)] at hm
    exact absurd h1 (not_le.2 hm)
  · intro hdeg
    obtain ⟨c, hc⟩ := (isBigO_atTop_of_degree_le P R (hdeg.trans hRdeg.ge)).bound
    obtain ⟨N, hN⟩ :=
      eventually_atTop.1 (((tendsto_natCast_atTop_atTop (R := ℚ)).eventually hc).and hP)
    set C := ⌈c⌉₊ + Module.finrank K (qWeylFiltration t f N)
    have hC : ∀ m, Module.finrank K (qWeylFiltration t f m) ≤ C * (m + 1) ^ r := fun m => by
      rcases le_total N m with hm | hm
      · obtain ⟨h1, h2⟩ := hN m hm
        rw [← h2, hReval] at h1
        have h3 : (Module.finrank K (qWeylFiltration t f m) : ℝ) ≤ c * ((m + 1 : ℕ) : ℝ) ^ r := by
          simpa only [← Rat.norm_cast_real, Rat.cast_natCast, Rat.cast_pow, norm_pow,
            Real.norm_natCast] using h1
        have h4 : (Module.finrank K (qWeylFiltration t f m) : ℝ) ≤
            ((⌈c⌉₊ * (m + 1) ^ r : ℕ) : ℝ) := by
          push_cast at h3 ⊢
          exact h3.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (by positivity))
        exact (Nat.cast_le.1 h4).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      · exact (Submodule.finrank_mono (qWeylFiltration_mono f hm)).trans
          ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right C (by positivity)))
    refine ⟨C * (4 * r + 1) ^ r, fun m => ?_⟩
    calc Module.finrank K (growthSpace t f m)
        = Module.finrank K ((growthSpace t f m).map
            (qWeylMonomial t (fun _ => (m : ℤ)) fun _ => (m : ℤ))) :=
          (equivMapOfInjective _ (qWeylMonomial_injective _ _) _).finrank_eq
      _ ≤ Module.finrank K (qWeylFiltration t f (4 * r * m)) :=
          Submodule.finrank_mono (map_growthSpace_le_qWeylFiltration f m)
      _ ≤ C * (4 * r * m + 1) ^ r := hC _
      _ ≤ C * ((4 * r + 1) * (m + 1)) ^ r :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)
      _ = C * (4 * r + 1) ^ r * (m + 1) ^ r := by rw [mul_pow, mul_assoc]

end Algebra

end Published3.Links.QHolonomic
