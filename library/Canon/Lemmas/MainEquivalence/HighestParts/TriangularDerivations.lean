import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Triangular derivations of a polynomial ring

Let `z₀, …, s₀, …` be coordinates of a polynomial ring over a field of characteristic zero and let
`D₀, …` be derivations that kill the `s`, with `D_a z_a = 1` and `D_a z_b = 0` for `a < b`.  Then
the partial derivatives in the `z` are combinations of the `D`.  So the `z` may be taken
homogeneous if the `D` are; the zeros of an ideal stable under the `D` do not depend on the values
of the `z`; and its dimension drops by the number of the `z` on the locus where they vanish.

## Main results

* `MainEquivalence.exists_weightedHomogeneous_slice`: homogeneous coordinates.
* `MainEquivalence.eval_symm_eq_zero_of_derivation_mem`: the zeros of a stable ideal.
* `MainEquivalence.ringKrullDim_quotient_sup_span_le`: the dimension where the `z` vanish.
-/

open MvPolynomial

namespace MainEquivalence

section

variable {k ι A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- A derivation is a combination of the partial derivatives in given coordinates. -/
theorem derivation_apply_eq_sum [Fintype ι] (D : Derivation k A A) (e : MvPolynomial ι k →ₐ[k] A)
    (f : MvPolynomial ι k) : D (e f) = ∑ i, e (pderiv i f) * D (e (X i)) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C r => simp [← algebraMap_eq]
  | add f g hf hg => simp [hf, hg, add_mul, Finset.sum_add_distrib]
  | mul_X f n hf =>
    simp [hf, pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc,
      apply_ite e]

private theorem coeff_eq_zero_of_coeff_pderiv [CharZero k] {f : MvPolynomial ι A} {m : ι →₀ ℕ}
    {a : ι} (ha : m a ≠ 0) (h : coeff (m - Finsupp.single a 1) (pderiv a f) = 0) :
    coeff m f = 0 := by
  have h1 := tsub_add_cancel_of_le (show Finsupp.single a 1 ≤ m by simpa [Nat.one_le_iff_ne_zero])
  rw [coeff_pderiv, h1, ← Nat.cast_add_one, ← map_natCast (algebraMap k A), mul_comm,
    ← Algebra.smul_def] at h
  exact (smul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))

/-- A map to polynomials that turns operators into the partial derivatives is zero on a set stable
under the operators if its constant coefficients are zero there. -/
theorem eq_zero_of_pderiv_mem [CharZero k] {S : Type*} {φ : S → MvPolynomial ι A} {d : ι → S → S}
    (hφ : ∀ a f, pderiv a (φ f) = φ (d a f)) {I : Set S} (hI : ∀ a, ∀ f ∈ I, d a f ∈ I)
    (h : ∀ f ∈ I, constantCoeff (φ f) = 0) {f : S} (hf : f ∈ I) : φ f = 0 := by
  have key : ∀ (n : ℕ) (m : ι →₀ ℕ), m.degree = n → ∀ f ∈ I, coeff m (φ f) = 0 := by
    intro n
    induction n with
    | zero =>
      intro m hm f hf
      rw [(Finsupp.degree_eq_zero_iff m).1 hm]
      exact h f hf
    | succ n ih =>
      intro m hm f hf
      obtain ⟨a, ha⟩ : ∃ a, m a ≠ 0 := by
        by_contra! h0
        rw [show m = 0 from Finsupp.ext h0] at hm
        simp at hm
      refine coeff_eq_zero_of_coeff_pderiv (k := k) ha ?_
      rw [hφ]
      refine ih _ ?_ _ (hI a f hf)
      have h1 := tsub_add_cancel_of_le
        (show Finsupp.single a 1 ≤ m by simpa [Nat.one_le_iff_ne_zero])
      rw [← h1] at hm
      simpa using hm
  exact MvPolynomial.ext _ _ fun m => (key _ m rfl f hf).trans (coeff_zero m).symm

/-- A homogeneous derivation maps homogeneous components to homogeneous components. -/
theorem derivation_weightedHomogeneousComponent {w : ι → ℤ} {δ : ℤ}
    {D : Derivation k (MvPolynomial ι k) (MvPolynomial ι k)}
    (hD : ∀ f n, IsWeightedHomogeneous w f n → IsWeightedHomogeneous w (D f) (n - δ)) (n : ℤ)
    (f : MvPolynomial ι k) :
    D (weightedHomogeneousComponent w n f) = weightedHomogeneousComponent w (n - δ) (D f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial u r =>
    have h := isWeightedHomogeneous_monomial w u r rfl
    rw [weightedHomogeneousComponent_of_mem h, weightedHomogeneousComponent_of_mem (hD _ _ h)]
    simp [apply_ite D]
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]

/-- The expansion of a polynomial in the first coordinates around a point. -/
private noncomputable def expansion {α β : Type*} (z : α → A) (s : β → A) :
    MvPolynomial (α ⊕ β) k →ₐ[k] MvPolynomial α A :=
  aeval (Sum.elim (fun a => X a + C (z a)) fun i => C (s i))

private theorem pderiv_expansion {α β : Type*} [Finite α] [Finite β] (z : α → A) (s : β → A) (a : α)
    (f : MvPolynomial (α ⊕ β) k) :
    pderiv a (expansion z s f) = expansion z s (pderiv (Sum.inl a) f) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  refine (derivation_apply_eq_sum ((pderiv a).restrictScalars k) (expansion z s) f).trans ?_
  simp [expansion, pderiv_X, Pi.single_apply]

private theorem eval_expansion {α β : Type*} (z : α → A) (s : β → A) (y : α → A)
    (f : MvPolynomial (α ⊕ β) k) :
    eval y (expansion z s f) = aeval (Sum.elim (y + z) s) f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [expansion, algebraMap_apply]
  | add f g hf hg => simp [hf, hg]
  | mul_X f n hf =>
    rw [map_mul, map_mul, map_mul, hf]
    rcases n with n | n <;> simp [expansion]

end

variable {k σ : Type*} [Field k] {d p : ℕ}
  {D : Fin d → Derivation k (MvPolynomial σ k) (MvPolynomial σ k)}
  {e : MvPolynomial (Fin d ⊕ Fin p) k ≃ₐ[k] MvPolynomial σ k}
  (hs : ∀ a i, D a (e (X (Sum.inr i))) = 0) (hz : ∀ a b, a < b → D a (e (X (Sum.inl b))) = 0)
  (h₁ : ∀ a, D a (e (X (Sum.inl a))) = 1)

include hs hz h₁

/-- The partial derivatives of triangular coordinates are combinations of the derivations. -/
theorem pderiv_mem_of_forall_le {J : Ideal (MvPolynomial σ k)} {f : MvPolynomial (Fin d ⊕ Fin p) k}
    {a : Fin d} (h : ∀ c ≤ a, D c (e f) ∈ J) : e (pderiv (Sum.inl a) f) ∈ J := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have h2 : D a (e f) = ∑ i, e (pderiv i f) * D a (e (X i)) :=
      derivation_apply_eq_sum (D a) e.toAlgHom f
    simp only [Fintype.sum_sum_type, hs, mul_zero, Finset.sum_const_zero, add_zero] at h2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), h₁, mul_one] at h2
    rw [← add_sub_cancel_right (e (pderiv (Sum.inl a) f)), ← h2]
    refine J.sub_mem (h a le_rfl) (J.sum_mem fun b hb => ?_)
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hb) with hb | hb
    · exact J.mul_mem_right _ (ih b hb fun c hc => h c (hc.trans hb.le))
    · rw [hz a b hb, mul_zero]
      exact J.zero_mem

variable [CharZero k]

/-- If the derivations are homogeneous, then the first coordinates may be taken homogeneous. -/
theorem exists_weightedHomogeneous_slice (h₀ : ∀ i, constantCoeff (e (X i)) = 0) (w : σ → ℤ)
    {δ : Fin d → ℤ} (hD : ∀ a f n, IsWeightedHomogeneous w f n →
      IsWeightedHomogeneous w (D a f) (n - δ a)) :
    ∃ e' : MvPolynomial (Fin d ⊕ Fin p) k ≃ₐ[k] MvPolynomial σ k,
      (∀ i, constantCoeff (e' (X i)) = 0) ∧ (∀ a i, D a (e' (X (Sum.inr i))) = 0) ∧
      (∀ a b, a < b → D a (e' (X (Sum.inl b))) = 0) ∧ (∀ a, D a (e' (X (Sum.inl a))) = 1) ∧
      ∀ a, IsWeightedHomogeneous w (e' (X (Sum.inl a))) (δ a) := by
  let y : Fin d → MvPolynomial σ k := fun a =>
    weightedHomogeneousComponent w (δ a) (e (X (Sum.inl a)))
  have hy : ∀ a c, D c (y a) =
      weightedHomogeneousComponent w (δ a - δ c) (D c (e (X (Sum.inl a)))) := fun a c =>
    derivation_weightedHomogeneousComponent (hD c) _ _
  have h₁' : ∀ a, D a (y a) = 1 := fun a => by
    rw [hy, sub_self, h₁, weightedHomogeneousComponent_eq_self (isWeightedHomogeneous_one k w)]
  have hz' : ∀ a b, a < b → D a (y b) = 0 := fun a b hab => by rw [hy, hz a b hab, map_zero]
  let x : Fin d ⊕ Fin p → MvPolynomial (Fin d ⊕ Fin p) k :=
    Sum.elim (fun a => e.symm (y a)) fun i => X (Sum.inr i)
  have hx : ∀ i, X i ∈ (aeval (R := k) x).range := by
    have hr : ∀ i, X (Sum.inr i) ∈ (aeval (R := k) x).range := fun i => ⟨X (Sum.inr i), by simp [x]⟩
    rintro (a | i)
    · induction a using WellFoundedGT.induction with
      | ind a ih =>
        have h2 : e.symm (y a) - X (Sum.inl a) ∈ supported k {i | ∀ c ≤ a, i ≠ Sum.inl c} := by
          rw [mem_supported]
          rintro _ hi c hc rfl
          obtain ⟨m, hm, hi⟩ := (mem_vars_iff_mem_support _).1 hi
          refine mem_support_iff.1 hm (coeff_eq_zero_of_coeff_pderiv (k := k)
            (Finsupp.mem_support_iff.1 hi) ?_)
          suffices h3 : e (pderiv (Sum.inl c) (e.symm (y a) - X (Sum.inl a))) ∈ (⊥ : Ideal _) by
            rw [(map_eq_zero_iff e e.injective).1 h3, coeff_zero]
          refine pderiv_mem_of_forall_le hs hz h₁ fun b hb => ?_
          rw [Ideal.mem_bot, map_sub, map_sub, e.apply_symm_apply, sub_eq_zero]
          rcases (hb.trans hc).lt_or_eq with hb | rfl
          · rw [hz' b a hb, hz b a hb]
          · rw [h₁', h₁]
        have h3 : supported k {i | ∀ c ≤ a, i ≠ Sum.inl c} ≤ (aeval (R := k) x).range := by
          refine Algebra.adjoin_le ?_
          rintro _ ⟨b | i, hb, rfl⟩
          · exact ih b (lt_of_not_ge fun h => hb b h rfl)
          · exact hr i
        rw [← sub_sub_cancel (e.symm (y a)) (X (Sum.inl a))]
        exact sub_mem ⟨X (Sum.inl a), by simp [x]⟩ (h3 h2)
    · exact hr i
  have hx' : Function.Surjective (aeval (R := k) x) := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← adjoin_range_X]
    exact Algebra.adjoin_le (Set.range_subset_iff.2 hx)
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) (MvPolynomial (Fin d ⊕ Fin p) k) :=
    ⟨fun f => isAlgebraic_algebraMap (⟨f, by
      rw [Algebra.adjoin_range_eq_range_aeval]; exact hx' f⟩ : Algebra.adjoin k (Set.range x))⟩
  have hx'' : Function.Injective (aeval (R := k) x) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k x (by simp)).1
  let θ := AlgEquiv.ofBijective (aeval (R := k) x) ⟨hx'', hx'⟩
  have hl : ∀ a, e (θ (X (Sum.inl a))) = y a := fun a => by simp [θ, x]
  have hr : ∀ i, e (θ (X (Sum.inr i))) = e (X (Sum.inr i)) := fun i => by simp [θ, x]
  refine ⟨θ.trans e, ?_, fun a i => ?_, fun a b hab => ?_, fun a => ?_, fun a => ?_⟩
  · rintro (a | i)
    · rw [AlgEquiv.trans_apply, hl, constantCoeff_eq, coeff_weightedHomogeneousComponent]
      split_ifs
      exacts [h₀ _, rfl]
    · rw [AlgEquiv.trans_apply, hr, h₀]
  · rw [AlgEquiv.trans_apply, hr, hs]
  · rw [AlgEquiv.trans_apply, hl, hz' a b hab]
  · rw [AlgEquiv.trans_apply, hl, h₁']
  · rw [AlgEquiv.trans_apply, hl]
    exact weightedHomogeneousComponent_isWeightedHomogeneous _ _

variable {I : Ideal (MvPolynomial σ k)} (hI : ∀ a, ∀ f ∈ I, D a f ∈ I)

include hI

/-- The zeros of an ideal stable under triangular derivations do not depend on the values of the
first coordinates. -/
theorem eval_symm_eq_zero_of_derivation_mem {z : Fin d → k} {s : Fin p → k}
    (h : ∀ f ∈ I, eval (Sum.elim z s) (e.symm f) = 0) (z' : Fin d → k) :
    ∀ f ∈ I, eval (Sum.elim z' s) (e.symm f) = 0 := by
  intro f hf
  have h1 : expansion z s (e.symm f) = 0 :=
    eq_zero_of_pderiv_mem (k := k) (I := {g | e g ∈ I}) (pderiv_expansion z s)
      (fun a g hg => pderiv_mem_of_forall_le hs hz h₁ fun c _ => hI c _ hg)
      (fun g hg => by
        rw [← eval_zero, eval_expansion, zero_add]
        simpa [coe_aeval_eq_eval] using h _ hg) (by simpa)
  have h2 := eval_expansion z s (z' - z) (e.symm f)
  rw [h1, map_zero, sub_add_cancel] at h2
  simpa [coe_aeval_eq_eval] using h2.symm

/-- The dimension of an ideal stable under triangular derivations drops by their number where the
first coordinates vanish. -/
theorem ringKrullDim_quotient_sup_span_le [Finite σ]
    (h : ringKrullDim (MvPolynomial σ k ⧸ I) ≤ d) :
    ringKrullDim (MvPolynomial σ k ⧸ I ⊔ Ideal.span (Set.range fun a => e (X (Sum.inl a)))) ≤
      0 := by
  let J := I ⊔ Ideal.span (Set.range fun a => e (X (Sum.inl a)))
  let q : MvPolynomial σ k →ₐ[k] MvPolynomial σ k ⧸ J := Ideal.Quotient.mkₐ k J
  let s : Fin p → MvPolynomial σ k ⧸ J := fun i => q (e (X (Sum.inr i)))
  let φ : MvPolynomial (Fin d ⊕ Fin p) k →ₐ[k] MvPolynomial (Fin d) (MvPolynomial σ k ⧸ J) :=
    expansion 0 s
  have hz₀ : ∀ a, q (e (X (Sum.inl a))) = 0 := fun a =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.subset_span ⟨a, rfl⟩))
  have hq : aeval (Sum.elim 0 s) = q.comp e.toAlgHom := algHom_ext fun i => by
    rcases i with a | i
    · simpa using (hz₀ a).symm
    · simp [s]
  have h0 : ∀ f ∈ I, φ (e.symm f) = 0 := fun f hf =>
    eq_zero_of_pderiv_mem (k := k) (I := {g | e g ∈ I}) (pderiv_expansion 0 s)
      (fun a g hg => pderiv_mem_of_forall_le hs hz h₁ fun c _ => hI c _ hg)
      (fun g hg => by
        rw [← eval_zero, eval_expansion, zero_add, hq]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left hg)) (by simpa)
  have h2 : ∀ f, φ (aeval (Sum.elim 0 fun i => X (Sum.inr i)) f) = C (q (e f)) := fun f => by
    induction f using MvPolynomial.induction_on with
    | C r =>
      rw [← algebraMap_eq, AlgHom.commutes, AlgHom.commutes, AlgEquiv.commutes, AlgHom.commutes]
      rfl
    | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add, map_add]
    | mul_X f n hf =>
      rw [map_mul, map_mul, hf, map_mul, map_mul, map_mul]
      rcases n with a | i
      · simp [hz₀]
      · simp [φ, expansion, s]
  have h3 : Function.Surjective φ := fun f => by
    induction f using MvPolynomial.induction_on with
    | C r =>
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact ⟨_, (h2 (e.symm r)).trans (by rw [e.apply_symm_apply]; rfl)⟩
    | add f g hf hg =>
      obtain ⟨⟨f, rfl⟩, g, rfl⟩ := And.intro hf hg
      exact ⟨f + g, map_add _ _ _⟩
    | mul_X f n hf =>
      obtain ⟨f, rfl⟩ := hf
      exact ⟨f * X (Sum.inl n), by simp [φ, expansion]⟩
  have h4 := (ringKrullDim_le_of_surjective (Ideal.Quotient.lift I
    (φ.comp e.symm.toAlgHom).toRingHom h0)
    (Ideal.Quotient.lift_surjective_of_surjective _ _ (h3.comp e.symm.surjective))).trans h
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, Nat.card_fin] at h4
  exact ENat.WithBot.add_le_add_natCast_right_iff.1 (h4.trans_eq (zero_add _).symm)

end MainEquivalence
