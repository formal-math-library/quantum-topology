/-
The type of a nilpotent operator.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.BlockProd
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.GradedStrings
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# The type of a nilpotent operator

A nilpotent operator has a basis of strings, the product over its blocks is the product over the
strings, and the product of complete functions is a monomial, which gives back the lengths of the
strings.  So it determines the operator up to conjugation.

## Main results

* `SkeinStructure.PlaneCurve.exists_stringBasis`
* `SkeinStructure.PlaneCurve.blockProd_stringBasis`
* `SkeinStructure.PlaneCurve.exists_conj_of_blockProd_eq`
-/

open Set Module
open SymmetricFunction (complete)

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A nilpotent operator shifts the vectors of some basis along strings. -/
theorem exists_stringBasis [FiniteDimensional ℂ V] (a : End ℂ V) (ha : IsNilpotent a) :
    ∃ (m : ℕ) (L : Fin m → ℕ) (b : Basis (Σ i, Fin (L i)) ℂ V), (∀ i, 0 < L i) ∧
      ∀ q : Σ i, Fin (L i), a (b q) =
        if h : (q.2 : ℕ) + 1 < L q.1 then b ⟨q.1, ⟨q.2 + 1, h⟩⟩ else 0 := by
  obtain ⟨m, L, d, g, mk, hs, -⟩ := GradedStrings.exists_isStrings_marks
    (Z := a) (p := fun _ : Unit => (⊤ : Submodule ℂ V)) (σ := id) (r₀ := ()) (η := 0)
    (fun r => by simp [disjoint_iff, Subsingleton.elim _ r]) (iSup_const) ha (fun _ => by simp)
    Function.injective_id (fun r hr => absurd (Subsingleton.elim r ()) hr)
  refine ⟨m, L, Basis.mk hs.linearIndependent hs.span_eq.ge, hs.pos, fun q => ?_⟩
  rw [Basis.mk_apply, ← End.mul_apply, ← pow_succ']
  split_ifs with h
  · rw [Basis.mk_apply]
  · rw [show (q.2 : ℕ) + 1 = L q.1 by omega]
    exact hs.pow_eq_zero q.1

variable {m : ℕ} {L : Fin m → ℕ} {a : End ℂ V}

/-- The powers of an operator move along the strings. -/
theorem pow_apply_stringBasis (b : Basis (Σ i, Fin (L i)) ℂ V)
    (hb : ∀ q : Σ i, Fin (L i), a (b q) =
      if h : (q.2 : ℕ) + 1 < L q.1 then b ⟨q.1, ⟨q.2 + 1, h⟩⟩ else 0)
    (k : ℕ) (q : Σ i, Fin (L i)) :
    (a ^ k) (b q) = if h : (q.2 : ℕ) + k < L q.1 then b ⟨q.1, ⟨q.2 + k, h⟩⟩ else 0 := by
  induction k with
  | zero => simp [show (q.2 : ℕ) < L q.1 from q.2.2]
  | succ k ih =>
    rw [pow_succ', End.mul_apply, ih]
    by_cases h : (q.2 : ℕ) + k < L q.1
    · rw [dif_pos h, hb]
      rfl
    · rw [dif_neg h, map_zero, dif_neg (by omega)]

/-- The dimension of the image of a power. -/
theorem finrank_range_pow_stringBasis (b : Basis (Σ i, Fin (L i)) ℂ V)
    (hb : ∀ q : Σ i, Fin (L i), a (b q) =
      if h : (q.2 : ℕ) + 1 < L q.1 then b ⟨q.1, ⟨q.2 + 1, h⟩⟩ else 0) (k : ℕ) :
    finrank ℂ (LinearMap.range (a ^ k)) = ∑ i, (L i - k) := by
  classical
  let t : (Σ i : Fin m, Fin (L i - k)) → Σ i, Fin (L i) :=
    fun q => ⟨q.1, ⟨q.2 + k, by have := q.2.2; omega⟩⟩
  have ht : Function.Injective t := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
    simpa [Fin.ext_iff] using h2
  have hr : LinearMap.range (a ^ k) = Submodule.span ℂ (range (b ∘ t)) := by
    rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, ← range_comp]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨q, rfl⟩
      rw [Function.comp_apply, pow_apply_stringBasis b hb]
      split_ifs with h
      · exact Submodule.subset_span ⟨⟨q.1, ⟨q.2, by omega⟩⟩, rfl⟩
      · exact Submodule.zero_mem _
    · rintro _ ⟨q, rfl⟩
      refine ⟨⟨q.1, ⟨q.2, by have := q.2.2; omega⟩⟩, ?_⟩
      rw [Function.comp_apply, pow_apply_stringBasis b hb,
        dif_pos (show (q.2 : ℕ) + k < L q.1 by have := q.2.2; omega)]
      rfl
  rw [hr, finrank_span_eq_card (b.linearIndependent.comp t ht)]
  simp

/-- **The product over the blocks is the product over the strings.** -/
theorem blockProd_stringBasis {A : Type*} [CommMonoid A] (g : ℕ → A)
    (hL : ∀ i, 0 < L i) (b : Basis (Σ i, Fin (L i)) ℂ V)
    (hb : ∀ q : Σ i, Fin (L i), a (b q) =
      if h : (q.2 : ℕ) + 1 < L q.1 then b ⟨q.1, ⟨q.2 + 1, h⟩⟩ else 0) :
    blockProd g a = ∏ i, g (L i) := by
  classical
  have := Module.Finite.of_basis b
  have hdim : finrank ℂ V = ∑ i, L i := by simp [finrank_eq_card_basis b]
  have hker : ∀ k, finrank ℂ (LinearMap.ker (a ^ k)) + ∑ i, (L i - k) = ∑ i, L i := fun k => by
    rw [← finrank_range_pow_stringBasis b hb k, ← hdim, add_comm]
    exact (a ^ k).finrank_range_add_finrank_ker
  have hblocks : ∀ k, blocksAtLeast a 0 (k + 1) = (Finset.univ.filter fun i => k < L i).card := by
    intro k
    rw [blocksAtLeast, zero_smul, sub_zero, Nat.add_sub_cancel]
    have h1 := hker k
    have h2 := hker (k + 1)
    have h3 : ∑ i, (L i - k) =
        ∑ i, (L i - (k + 1)) + (Finset.univ.filter fun i => k < L i).card := by
      rw [Finset.card_filter, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> omega
    omega
  have hnil : a ^ finrank ℂ V = 0 := b.ext fun q => by
    rw [pow_apply_stringBasis b hb, dif_neg, LinearMap.zero_apply]
    have := Finset.single_le_sum (fun i _ => Nat.zero_le (L i)) (Finset.mem_univ q.1)
    omega
  have hother : ∀ c : ℂ, c ≠ 0 → ¬a.HasEigenvalue c := by
    intro c hc h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    have h' := hv.pow_apply (finrank ℂ V)
    rw [hnil, LinearMap.zero_apply, eq_comm, smul_eq_zero] at h'
    exact h'.elim (pow_ne_zero _ hc) hv.2
  rw [blockProd, finprod_eq_single _ (0 : ℂ) fun c hc => Finset.prod_eq_one fun j hj => by
    rw [blocksAtLeast_eq_zero_of_not_hasEigenvalue a (hother c hc) (Finset.mem_Icc.1 hj).1,
      Nat.zero_sub, pow_zero]]
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.Icc 1 (finrank ℂ V))
    (g := L) (f := fun i => g (L i)) fun i hi => Finset.mem_Icc.2 ⟨hL i, hdim ▸
      Finset.single_le_sum (fun i _ => Nat.zero_le (L i)) hi⟩]
  refine Finset.prod_congr rfl fun k hk => ?_
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := (Finset.mem_Icc.1 hk).1; omega⟩
  rw [Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.prod_const,
    hblocks, hblocks]
  congr 1
  have : (Finset.univ.filter fun i => j < L i).card =
      (Finset.univ.filter fun i => L i = j + 1).card +
        (Finset.univ.filter fun i => j + 1 < L i).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun i _ h => by omega),
      ← Finset.filter_or]
    congr 1
    exact Finset.filter_congr fun i _ => by omega
  omega

/-- **The type determines a nilpotent operator up to conjugation.** -/
theorem exists_conj_of_blockProd_eq [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {a : End ℂ V} {a' : End ℂ W} (ha : IsNilpotent a) (ha' : IsNilpotent a')
    (h : blockProd (fun k => complete ℤ k) a = blockProd (fun k => complete ℤ k) a') :
    ∃ e : V ≃ₗ[ℂ] W, ∀ v, e (a v) = a' (e v) := by
  classical
  obtain ⟨m, L, b, hL, hb⟩ := exists_stringBasis a ha
  obtain ⟨m', L', b', hL', hb'⟩ := exists_stringBasis a' ha'
  rw [blockProd_stringBasis _ hL b hb, blockProd_stringBasis _ hL' b' hb'] at h
  have hX : ∀ k : ℕ, 0 < k → (complete ℤ (k : ℤ) : MvPolynomial ℕ ℤ) =
      MvPolynomial.monomial (Finsupp.single (k - 1) 1) 1 :=
    fun k hk => by simp [complete, hk.ne', MvPolynomial.X]
  simp only [hX _ (hL _), hX _ (hL' _), ← MvPolynomial.monomial_sum_one] at h
  have h' := MvPolynomial.monomial_left_injective one_ne_zero h
  have hcard : ∀ k, (Finset.univ.filter fun i => L i = k).card =
      (Finset.univ.filter fun i => L' i = k).card := fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [(hL _).ne', (hL' _).ne']
    · have := congrArg (fun f : ℕ →₀ ℕ => f (k - 1)) h'
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply,
        ← Finset.card_filter] at this
      rw [Finset.filter_congr fun i _ => show L i = k ↔ L i - 1 = k - 1 by have := hL i; omega,
        this]
      exact congrArg _ (Finset.filter_congr fun i _ => by have := hL' i; omega)
  let σ : Fin m ≃ Fin m' := Equiv.ofFiberEquiv (f := L) (g := L') fun k =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, hcard k])
  have hσ : ∀ i, L' (σ i) = L i := Equiv.ofFiberEquiv_map _
  let ρ : (Σ i, Fin (L i)) ≃ Σ i, Fin (L' i) :=
    σ.sigmaCongr fun i => finCongr (hσ i).symm
  refine ⟨b.equiv b' ρ, fun v => ?_⟩
  refine LinearMap.congr_fun (b.ext (f₁ := (b.equiv b' ρ).toLinearMap ∘ₗ a)
    (f₂ := a' ∘ₗ (b.equiv b' ρ).toLinearMap) fun q => ?_) v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Basis.equiv_apply, hb, hb']
  obtain ⟨i, t⟩ := q
  have hρ : ((ρ ⟨i, t⟩).2 : ℕ) = t ∧ L' (ρ ⟨i, t⟩).1 = L i := ⟨rfl, hσ i⟩
  by_cases ht : (t : ℕ) + 1 < L i
  · rw [dif_pos ht, dif_pos (by omega), Basis.equiv_apply]
    rfl
  · rw [dif_neg ht, dif_neg (by omega), map_zero]

end SkeinStructure.PlaneCurve

end
