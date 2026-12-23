import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Traces along the powers of a twist

Let `τ` be an endomorphism of a group that multiplies every generator by powers of an element `c`
on the two sides and fixes `c`. At a representation in `SL(2)` where `c` has eigenvalue `ev`, the
traces along the iterates of `τ` are Laurent polynomials in `ev ^ n`. So if an endomorphism `α`
commutes with `τ` up to conjugation, the eigenvalue of `α c` is a power of that of `c`.

## Main results

* `Canon.CharacterVariety.exists_zpow_eq_of_twist_commute`: the eigenvalue of `α c`.
-/

noncomputable section

open Function Matrix Set
open scoped MatrixGroups LaurentPolynomial

namespace Canon.CharacterVariety

variable {K : Type*} [Field K]

/-- The powers of a unimodular matrix in terms of its two eigenvalues. -/
theorem smul_zpow_eq_of_trace {M : SL(2, K)} {ev : Kˣ}
    (htr : (ev : K) + (ev⁻¹ : Kˣ) = Matrix.trace (M : Matrix (Fin 2) (Fin 2) K)) (n : ℕ) :
    ((ev : K) - (ev⁻¹ : Kˣ)) • ((M ^ n : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) =
      ((ev ^ n : Kˣ) : K) • ((M : Matrix (Fin 2) (Fin 2) K) - ((ev⁻¹ : Kˣ) : K) • 1) -
        (((ev ^ n)⁻¹ : Kˣ) : K) • ((M : Matrix (Fin 2) (Fin 2) K) - (ev : K) • 1) := by
  have hsq : (M : Matrix (Fin 2) (Fin 2) K) * (M : Matrix (Fin 2) (Fin 2) K) =
      ((ev : K) + (ev⁻¹ : Kˣ)) • (M : Matrix (Fin 2) (Fin 2) K) - 1 := by
    have h := aeval_self_charpoly (M : Matrix (Fin 2) (Fin 2) K)
    rw [charpoly_fin_two, M.2, ← htr] at h
    simp only [map_add, map_sub, map_mul, map_one, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, add_mul, smul_mul_assoc, one_mul, pow_two] at h
    rw [← sub_eq_zero, ← h, add_smul]
    abel
  induction n with
  | zero =>
    simp only [pow_zero, inv_one, Units.val_one, one_smul, SpecialLinearGroup.coe_one, sub_smul]
    abel
  | succ n ih =>
    rw [pow_succ, SpecialLinearGroup.coe_mul, ← smul_mul_assoc, ih, sub_mul, smul_mul_assoc,
      smul_mul_assoc, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hsq, pow_succ,
      mul_inv, Units.val_mul, Units.val_mul]
    have hev : (ev : K) * ((ev : K))⁻¹ = 1 := mul_inv_cancel₀ ev.ne_zero
    match_scalars <;> grind [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_pow]

/-- The matrix functions on the natural numbers that are Laurent polynomials in `ev ^ n`. -/
def expPolyMatrices (ev : Kˣ) : Subring (ℕ → Matrix (Fin 2) (Fin 2) K) :=
  (RingHom.pi fun n : ℕ =>
    (LaurentPolynomial.eval₂ (RingHom.id K) (ev ^ n)).mapMatrix (m := Fin 2)).range

/-- Constant functions are Laurent polynomials in `ev ^ n`. -/
theorem const_mem_expPolyMatrices (ev : Kˣ) (A : Matrix (Fin 2) (Fin 2) K) :
    (fun _ => A) ∈ expPolyMatrices ev :=
  ⟨A.map LaurentPolynomial.C, funext fun n => Matrix.ext fun i j => by
    show LaurentPolynomial.eval₂ (RingHom.id K) (ev ^ n) (LaurentPolynomial.C (A i j)) = A i j
    simp⟩

/-- The trace of a member is a Laurent polynomial in `ev ^ n`. -/
theorem exists_trace_eq_of_mem {ev : Kˣ} {f : ℕ → Matrix (Fin 2) (Fin 2) K}
    (hf : f ∈ expPolyMatrices ev) :
    ∃ P : K[T;T⁻¹], ∀ n,
      Matrix.trace (f n) = LaurentPolynomial.eval₂ (RingHom.id K) (ev ^ n) P := by
  obtain ⟨A, rfl⟩ := hf
  exact ⟨Matrix.trace A, fun n => by
    simp only [Matrix.trace, map_sum]
    rfl⟩

/-- Both orders of powers of a matrix with distinct eigenvalues are Laurent polynomials in
`ev ^ n`. -/
theorem zpow_mem_expPolyMatrices {M : SL(2, K)} {ev : Kˣ}
    (htr : (ev : K) + (ev⁻¹ : Kˣ) = Matrix.trace (M : Matrix (Fin 2) (Fin 2) K))
    (hne : (ev : K) ≠ (ev⁻¹ : Kˣ)) (k : ℤ) :
    (fun n : ℕ => ((M ^ (k * n) : SL(2, K)) : Matrix (Fin 2) (Fin 2) K)) ∈ expPolyMatrices ev := by
  have hd : (ev : K) - (ev⁻¹ : Kˣ) ≠ 0 := sub_ne_zero.2 hne
  have key : ∀ (N : SL(2, K)) (e : Kˣ),
      (e : K) + (e⁻¹ : Kˣ) = Matrix.trace (N : Matrix (Fin 2) (Fin 2) K) → (e : K) ≠ (e⁻¹ : Kˣ) →
      (∀ s : ℤ, (fun n : ℕ => (((e ^ s) ^ n : Kˣ) : K) • (1 : Matrix (Fin 2) (Fin 2) K)) ∈
        expPolyMatrices ev) →
      (fun n : ℕ => ((N ^ n : SL(2, K)) : Matrix (Fin 2) (Fin 2) K)) ∈ expPolyMatrices ev := by
    intro N e he hne' hs
    set c := ((e : K) - (e⁻¹ : Kˣ))⁻¹
    have : (fun n : ℕ => ((N ^ n : SL(2, K)) : Matrix (Fin 2) (Fin 2) K)) =
        (fun n : ℕ => (((e ^ (1 : ℤ)) ^ n : Kˣ) : K) • (1 : Matrix (Fin 2) (Fin 2) K)) *
          (fun _ => c • ((N : Matrix (Fin 2) (Fin 2) K) - ((e⁻¹ : Kˣ) : K) • 1)) -
        (fun n : ℕ => (((e ^ (-1 : ℤ)) ^ n : Kˣ) : K) • (1 : Matrix (Fin 2) (Fin 2) K)) *
          fun _ => c • ((N : Matrix (Fin 2) (Fin 2) K) - (e : K) • 1) := by
      funext n
      have h := congrArg (c • ·) (smul_zpow_eq_of_trace he n)
      simp only [smul_smul, c, inv_mul_cancel₀ (sub_ne_zero.2 hne'), one_smul] at h
      rw [h]
      simp [c, smul_sub, smul_smul, mul_comm, inv_pow]
      match_scalars <;> ring
    rw [this]
    exact sub_mem (mul_mem (hs 1) (const_mem_expPolyMatrices ev _))
      (mul_mem (hs (-1)) (const_mem_expPolyMatrices ev _))
  have hpow : ∀ s : ℤ, (fun n : ℕ => (((ev ^ s) ^ n : Kˣ) : K) •
      (1 : Matrix (Fin 2) (Fin 2) K)) ∈ expPolyMatrices ev := fun s =>
    ⟨Matrix.diagonal fun _ => LaurentPolynomial.T s, funext fun n => Matrix.ext fun i j => by
      show LaurentPolynomial.eval₂ (RingHom.id K) (ev ^ n)
        (Matrix.diagonal (fun _ => LaurentPolynomial.T s) i j) = _
      rcases eq_or_ne i j with rfl | h
      · simp [← zpow_natCast, ← zpow_mul, mul_comm]
      · simp [h]⟩
  have h1 := key M ev htr hne hpow
  have h2 : (fun n : ℕ => ((M⁻¹ ^ n : SL(2, K)) : Matrix (Fin 2) (Fin 2) K)) ∈
      expPolyMatrices ev := by
    refine key M⁻¹ ev⁻¹ ?_ (by rw [inv_inv]; exact hne.symm) fun s => by simpa using hpow (-s)
    rw [inv_inv, add_comm, htr, SpecialLinearGroup.coe_inv, adjugate_fin_two, trace_fin_two,
      trace_fin_two]
    simp [add_comm]
  rcases k.eq_nat_or_neg with ⟨a, rfl | rfl⟩
  · rw [show (fun n : ℕ => ((M ^ ((a : ℤ) * n) : SL(2, K)) : Matrix (Fin 2) (Fin 2) K)) =
      (fun n : ℕ => ((M ^ n : SL(2, K)) : Matrix (Fin 2) (Fin 2) K)) ^ a from funext fun n => by
        rw [Pi.pow_apply, ← SpecialLinearGroup.coe_pow, ← pow_mul, ← zpow_natCast, Nat.cast_mul,
          mul_comm]]
    exact pow_mem h1 a
  · rw [show (fun n : ℕ => ((M ^ (-(a : ℤ) * n) : SL(2, K)) : Matrix (Fin 2) (Fin 2) K)) =
      (fun n : ℕ => ((M⁻¹ ^ n : SL(2, K)) : Matrix (Fin 2) (Fin 2) K)) ^ a from funext fun n => by
        rw [Pi.pow_apply, ← SpecialLinearGroup.coe_pow, ← pow_mul, ← zpow_natCast, Nat.cast_mul,
          _root_.inv_zpow', mul_comm, mul_neg]]
    exact pow_mem h2 a

variable {G : Type*} [Group G] {τ : G →* G} {c : G} {S : Set G} {ρ : G →* SL(2, K)} {ev : Kˣ}

/-- At a representation where `c` has eigenvalue `ev`, the iterates of a twist along `c` are
Laurent polynomials in `ev ^ n`. -/
theorem iterate_twist_mem_expPolyMatrices
    (hc : τ c = c) (hS : ∀ g ∈ S, ∃ a b : ℤ, τ g = c ^ a * g * c ^ b)
    (hgen : Subgroup.closure S = ⊤)
    (htr : (ev : K) + (ev⁻¹ : Kˣ) = Matrix.trace (ρ c : Matrix (Fin 2) (Fin 2) K))
    (hne : (ev : K) ≠ (ev⁻¹ : Kˣ)) (w : G) :
    (fun n : ℕ => (ρ (τ^[n] w) : Matrix (Fin 2) (Fin 2) K)) ∈ expPolyMatrices ev := by
  have hit : ∀ g ∈ S, ∀ e : ℤ, e = 1 ∨ e = -1 →
      (fun n : ℕ => (ρ (τ^[n] (g ^ e)) : Matrix (Fin 2) (Fin 2) K)) ∈ expPolyMatrices ev := by
    intro g hg e he
    obtain ⟨a, b, hab⟩ := hS g hg
    have hn : ∀ n : ℕ, τ^[n] g = c ^ (a * n) * g * c ^ (b * n) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, map_mul, map_mul, map_zpow, map_zpow, hc, hab]
        simp only [mul_assoc, ← zpow_add, Nat.cast_succ]
        rw [← mul_assoc (c ^ (a * n)), ← zpow_add]
        ring_nf
    rcases he with rfl | rfl
    · rw [show (fun n : ℕ => (ρ (τ^[n] (g ^ (1 : ℤ))) : Matrix (Fin 2) (Fin 2) K)) =
        (fun n : ℕ => ((ρ c ^ (a * n) : SL(2, K)) : Matrix (Fin 2) (Fin 2) K)) *
          (fun _ => (ρ g : Matrix (Fin 2) (Fin 2) K)) *
          fun n : ℕ => ((ρ c ^ (b * n) : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) from
        funext fun n => by simp [hn, map_mul, map_zpow]]
      exact mul_mem (mul_mem (zpow_mem_expPolyMatrices htr hne a)
        (const_mem_expPolyMatrices ev _)) (zpow_mem_expPolyMatrices htr hne b)
    · rw [show (fun n : ℕ => (ρ (τ^[n] (g ^ (-1 : ℤ))) : Matrix (Fin 2) (Fin 2) K)) =
        (fun n : ℕ => ((ρ c ^ (-b * n) : SL(2, K)) : Matrix (Fin 2) (Fin 2) K)) *
          (fun _ => ((ρ g⁻¹ : SL(2, K)) : Matrix (Fin 2) (Fin 2) K)) *
          fun n : ℕ => ((ρ c ^ (-a * n) : SL(2, K)) : Matrix (Fin 2) (Fin 2) K) from
        funext fun n => by
          rw [zpow_neg_one, iterate_map_inv, hn, _root_.mul_inv_rev, _root_.mul_inv_rev, ← zpow_neg,
            ← zpow_neg]
          simp [map_mul, map_zpow, mul_assoc]]
      exact mul_mem (mul_mem (zpow_mem_expPolyMatrices htr hne (-b))
        (const_mem_expPolyMatrices ev _)) (zpow_mem_expPolyMatrices htr hne (-a))
  induction show w ∈ Subgroup.closure S from hgen ▸ Subgroup.mem_top w
    using Subgroup.closure_induction'' with
  | mem g hg => simpa using hit g hg 1 (.inl rfl)
  | inv_mem g hg => simpa using hit g hg (-1) (.inr rfl)
  | one => simpa [iterate_map_one] using const_mem_expPolyMatrices ev 1
  | mul a b _ _ ha hb =>
    rw [show (fun n : ℕ => (ρ (τ^[n] (a * b)) : Matrix (Fin 2) (Fin 2) K)) =
      (fun n : ℕ => (ρ (τ^[n] a) : Matrix (Fin 2) (Fin 2) K)) *
        fun n : ℕ => (ρ (τ^[n] b) : Matrix (Fin 2) (Fin 2) K) from
      funext fun n => by simp [iterate_map_mul, map_mul]]
    exact mul_mem ha hb

/-- If `α` commutes up to conjugation with the twist along `c`, and `c` has an eigenvalue of
infinite order, then an eigenvalue of `α c` is a power of it, provided the trace at `α x` of a
twisted element `x` does not vanish. -/
theorem exists_zpow_eq_of_twist_commute
    (hc : τ c = c) (hS : ∀ g ∈ S, ∃ a b : ℤ, τ g = c ^ a * g * c ^ b)
    (hgen : Subgroup.closure S = ⊤) {α : G →* G} (hα : ∀ w, IsConj (α (τ w)) (τ (α w)))
    {x : G} (hx : τ x = x * c)
    (htr : (ev : K) + (ev⁻¹ : Kˣ) = Matrix.trace (ρ c : Matrix (Fin 2) (Fin 2) K))
    (hord : ∀ k : ℤ, ev ^ k = 1 → k = 0) {μ : Kˣ}
    (hμ : (μ : K) + (μ⁻¹ : Kˣ) = Matrix.trace (ρ (α c) : Matrix (Fin 2) (Fin 2) K))
    (hμ2 : (μ : K) ≠ (μ⁻¹ : Kˣ))
    (hx0 : Matrix.trace (ρ (α x) : Matrix (Fin 2) (Fin 2) K) ≠ 0) :
    ∃ k : ℤ, μ = ev ^ k := by
  have hne : (ev : K) ≠ (ev⁻¹ : Kˣ) := fun h => by
    have h2 : ev ^ (2 : ℤ) = 1 := by
      rw [zpow_two]
      nth_rewrite 1 [Units.ext h]
      exact inv_mul_cancel ev
    exact absurd (hord 2 h2) (by norm_num)
  obtain ⟨P, hP⟩ := exists_trace_eq_of_mem
    (iterate_twist_mem_expPolyMatrices (ρ := ρ) hc hS hgen htr hne (α x))
  have hconj : ∀ n w, IsConj (α (τ^[n] w)) (τ^[n] (α w)) := fun n => by
    induction n with
    | zero => exact fun w => IsConj.refl _
    | succ n ih =>
      intro w
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hα _).trans (τ.map_isConj (ih w))
  have hxn : ∀ n : ℕ, τ^[n] x = x * c ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_mul, map_pow, hc, hx, mul_assoc,
        ← pow_succ']
  have htrace : ∀ a b : G, IsConj a b → Matrix.trace (ρ a : Matrix (Fin 2) (Fin 2) K) =
      Matrix.trace (ρ b : Matrix (Fin 2) (Fin 2) K) := fun a b h => by
    obtain ⟨u, rfl⟩ := isConj_iff.1 h
    rw [map_mul, map_mul, map_inv, SpecialLinearGroup.coe_mul, trace_mul_comm,
      ← SpecialLinearGroup.coe_mul, inv_mul_cancel_left]
  set R := (ρ (α x) : Matrix (Fin 2) (Fin 2) K)
  set M := (ρ (α c) : Matrix (Fin 2) (Fin 2) K)
  set a := Matrix.trace (R * (M - ((μ⁻¹ : Kˣ) : K) • 1))
  set b := Matrix.trace (R * (M - (μ : K) • 1))
  have heq : ∀ n : ℕ, ((μ : K) - (μ⁻¹ : Kˣ)) * LaurentPolynomial.eval₂ (RingHom.id K) (ev ^ n) P =
      a * (μ : K) ^ n - b * ((μ⁻¹ : Kˣ) : K) ^ n := fun n => by
    rw [← hP, ← htrace _ _ (hconj n x), hxn, map_mul, map_pow, map_mul, map_pow,
      SpecialLinearGroup.coe_mul]
    have h := congrArg (fun A => Matrix.trace (R * A)) (smul_zpow_eq_of_trace hμ n)
    simp only [Matrix.mul_smul, trace_smul, Matrix.mul_sub, trace_sub, smul_eq_mul,
      Units.val_pow_eq_pow_val, ← inv_pow] at h
    rw [h]
    simp only [a, b, Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul]
    ring
  -- distinct bases give independent exponential functions
  let z : ℤ ⊕ Bool → Kˣ := Sum.elim (fun k => ev ^ k) fun i => if i then μ else μ⁻¹
  by_contra hcon
  push Not at hcon
  have hz : Injective z := by
    have hinv : ∀ k : ℤ, μ⁻¹ ≠ ev ^ k := fun k h => hcon (-k) (by rw [zpow_neg, ← h, inv_inv])
    have hμ' : μ ≠ μ⁻¹ := fun h => hμ2 (congrArg Units.val h)
    rintro (k | i) (l | j) h
    · have : ev ^ (k - l) = 1 := by
        rw [_root_.zpow_sub]; exact mul_inv_eq_one.2 h
      rw [sub_eq_zero.1 (hord _ this)]
    · cases j <;> simp only [z, Sum.elim_inl, Sum.elim_inr, if_true, Bool.false_eq_true,
        if_false] at h
      · exact absurd h.symm (hinv k)
      · exact absurd h.symm (hcon k)
    · cases i <;> simp only [z, Sum.elim_inl, Sum.elim_inr, if_true, Bool.false_eq_true,
        if_false] at h
      · exact absurd h (hinv l)
      · exact absurd h (hcon l)
    · cases i <;> cases j <;> simp [z] at h ⊢
      exacts [hμ' h.symm, hμ' h]
  let v : ℤ ⊕ Bool → Multiplicative ℕ → K := fun i m => (z i : K) ^ Multiplicative.toAdd m
  have hv : LinearIndependent K v := by
    refine (linearIndependent_monoidHom (Multiplicative ℕ) K).comp
      (fun i => powersHom K (z i : K)) fun i j h => hz (Units.ext ?_)
    simpa using DFunLike.congr_fun h (Multiplicative.ofAdd 1)
  let E : K[T;T⁻¹] → Multiplicative ℕ → K := fun Q m =>
    LaurentPolynomial.eval₂ (RingHom.id K) (ev ^ Multiplicative.toAdd m) Q
  set u := E P
  have hE : ∀ Q, E Q ∈ Submodule.span K (v '' range Sum.inl) := fun Q => by
    induction Q using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      rw [show E (p + q) = E p + E q from funext fun m => map_add _ p q]
      exact add_mem hp hq
    | C_mul_T k r =>
      have e : E (LaurentPolynomial.C r * LaurentPolynomial.T k) = r • v (.inl k) := by
        funext m
        show LaurentPolynomial.eval₂ (RingHom.id K) _ _ = r * ((ev ^ k : Kˣ) : K) ^ _
        rw [LaurentPolynomial.eval₂_C_mul_T, ← Units.val_pow_eq_pow_val,
          ← zpow_natCast (ev ^ k), ← zpow_natCast ev, ← zpow_mul, ← zpow_mul, mul_comm,
          RingHom.id_apply]
        ring_nf
      rw [e]
      exact Submodule.smul_mem _ r (Submodule.subset_span
        (mem_image_of_mem v (mem_range_self k)))
  have hu : u ∈ Submodule.span K (v '' range Sum.inl) := hE P
  have hw : ((μ : K) - (μ⁻¹ : Kˣ)) • u = a • v (.inr true) - b • v (.inr false) := by
    funext m
    simpa [u, E, v, z] using heq (Multiplicative.toAdd m)
  have hmem : a • v (.inr true) - b • v (.inr false) ∈
      Submodule.span K (v '' range Sum.inl) ⊓ Submodule.span K (v '' range Sum.inr) :=
    ⟨hw ▸ Submodule.smul_mem _ _ hu, sub_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem v (mem_range_self _))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem v (mem_range_self _))))⟩
  rw [(hv.disjoint_span_image isCompl_range_inl_range_inr.disjoint).eq_bot, Submodule.mem_bot,
    sub_eq_add_neg, ← neg_smul] at hmem
  have hzero := Fintype.linearIndependent_iff.1 (hv.comp _ Sum.inr_injective)
    (fun i => if i then a else -b) (by simpa [Fintype.sum_bool] using hmem)
  have ha : a = 0 := hzero true
  have hb : -b = 0 := hzero false
  refine hx0 ((mul_eq_zero.1 (?_ : ((μ : K) - (μ⁻¹ : Kˣ)) * Matrix.trace R = 0)).resolve_left
    (sub_ne_zero.2 hμ2))
  rw [neg_eq_zero] at hb
  have hab : a - b = ((μ : K) - (μ⁻¹ : Kˣ)) * Matrix.trace R := by
    simp only [a, b, Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul, mul_one]
    ring
  rw [← hab, ha, hb, sub_self]

end Canon.CharacterVariety
