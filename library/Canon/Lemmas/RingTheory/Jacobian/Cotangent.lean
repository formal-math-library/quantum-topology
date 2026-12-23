import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Generators of the maximal ideal at a point where the Jacobian is surjective

For a field `k`, polynomials `F i` in finitely many variables vanishing at a point `x` and with
surjective Jacobian at `x`, the images of the `F i` in the local ring of affine space at `x` are
part of a system of generators of its maximal ideal with at most as many elements as variables
(`MvPolynomial.exists_finset_span_union_eq_maximalIdeal`).

The proof is the first-order Taylor expansion at `x`
(`MvPolynomial.sub_linearFormAt_mem_sq_vanishingIdeal`), the completion of the rows of the
Jacobian by coordinate vectors to a spanning family
(`MvPolynomial.exists_finset_span_range_union_single`) and Nakayama's lemma.
-/

open IsLocalRing

namespace MvPolynomial

variable {k : Type*} [Field k] {σ : Type*}

/-- The affine-linear form at `x` with coefficients `v`: the polynomial
`∑ l, v l * (X l - x l)`, as a linear map in `v`. -/
noncomputable def linearFormAt [Fintype σ] (x : σ → k) : (σ → k) →ₗ[k] MvPolynomial σ k where
  toFun v := ∑ l, C (v l) * (X l - C (x l))
  map_add' v w := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.smul_sum, smul_eq_C_mul, mul_assoc]

theorem linearFormAt_apply [Fintype σ] (x v : σ → k) :
    linearFormAt x v = ∑ l, C (v l) * (X l - C (x l)) :=
  rfl

/-- The linear form at `x` of a coordinate vector is `X l - x l`. -/
theorem linearFormAt_single [Fintype σ] [DecidableEq σ] (x : σ → k) (l : σ) :
    linearFormAt x (Pi.single l 1) = X l - C (x l) := by
  rw [linearFormAt_apply, Finset.sum_eq_single l]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- The polynomials `X l - x l` vanish at `x`. -/
theorem X_sub_C_mem_vanishingIdeal_singleton (x : σ → k) (l : σ) :
    X l - C (x l) ∈ vanishingIdeal k ({x} : Set (σ → k)) := by
  simp

/-- A polynomial minus its value at `x` vanishes at `x`. -/
theorem sub_C_eval_mem_vanishingIdeal_singleton (x : σ → k) (p : MvPolynomial σ k) :
    p - C (eval x p) ∈ vanishingIdeal k ({x} : Set (σ → k)) := by
  simp [aeval_eq_eval]

/-- First-order Taylor expansion at a point `x`: a polynomial minus its value at `x` and minus
the linear form of its gradient at `x` lies in the square of the ideal of `x`. -/
theorem sub_linearFormAt_mem_sq_vanishingIdeal [Fintype σ] (x : σ → k) (p : MvPolynomial σ k) :
    p - C (eval x p) - linearFormAt x (fun l => eval x (pderiv l p)) ∈
      vanishingIdeal k ({x} : Set (σ → k)) * vanishingIdeal k ({x} : Set (σ → k)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [linearFormAt_apply]
  | add p q hp hq =>
    have h : p + q - C (eval x (p + q)) - linearFormAt x (fun l => eval x (pderiv l (p + q))) =
        (p - C (eval x p) - linearFormAt x (fun l => eval x (pderiv l p))) +
          (q - C (eval x q) - linearFormAt x (fun l => eval x (pderiv l q))) := by
      have h' : (fun l => eval x (pderiv l (p + q))) =
          (fun l => eval x (pderiv l p)) + fun l => eval x (pderiv l q) := by
        funext l
        simp
      rw [h', map_add, map_add, map_add]
      ring
    rw [h]
    exact Ideal.add_mem _ hp hq
  | mul_X p n hp =>
    have h : p * X n - C (eval x (p * X n)) -
        linearFormAt x (fun l => eval x (pderiv l (p * X n))) =
        (p - C (eval x p)) * (X n - C (x n)) +
          C (x n) * (p - C (eval x p) - linearFormAt x (fun l => eval x (pderiv l p))) := by
      have h' : (fun l => eval x (pderiv l (p * X n))) =
          eval x p • Pi.single n 1 + x n • fun l => eval x (pderiv l p) := by
        funext l
        simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X,
          Pi.add_apply, Pi.smul_apply]
        by_cases hl : l = n
        · subst hl
          simp
        · rw [Pi.single_eq_of_ne (Ne.symm hl), Pi.single_eq_of_ne hl]
          simp
      rw [h', map_add, map_smul, map_smul, linearFormAt_single, smul_eq_C_mul, smul_eq_C_mul]
      simp only [map_mul, eval_X]
      ring
    rw [h]
    exact Ideal.add_mem _
      (Ideal.mul_mem_mul (sub_C_eval_mem_vanishingIdeal_singleton x p)
        (X_sub_C_mem_vanishingIdeal_singleton x n))
      (Ideal.mul_mem_left _ _ hp)

/-- If the map `v ↦ (∑ j, v j * r i j)_i` is surjective, the rows `r i` are linearly
independent. -/
theorem linearIndependent_of_surjective_sum_mul [Fintype σ] {ι : Type*} [Fintype ι]
    (r : ι → σ → k) (hJ : Function.Surjective fun (v : σ → k) (i : ι) => ∑ j, v j * r i j) :
    LinearIndependent k r := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i₀
  obtain ⟨v, hv⟩ := hJ (Pi.single i₀ 1)
  have h1 : ∑ i, c i * ∑ j, v j * r i j = c i₀ := by
    have : ∀ i, ∑ j, v j * r i j = (Pi.single i₀ 1 : ι → k) i := fun i => congrFun hv i
    simp [this, Pi.single_apply]
  have h2 : ∑ i, c i * ∑ j, v j * r i j = ∑ j, v j * (∑ i, c i • r i) j := by
    simp only [Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [← h1, h2, hc]
  simp

/-- A linearly independent family of vectors of `σ → k` is completed to a spanning family by
coordinate vectors, with at most `card σ` vectors in all. -/
theorem exists_finset_span_range_union_single [Fintype σ] [DecidableEq σ] {ι : Type*}
    [Fintype ι] (r : ι → σ → k) (hr : LinearIndependent k r) :
    ∃ T : Finset σ, Fintype.card ι + T.card ≤ Fintype.card σ ∧
      Submodule.span k (Set.range r ∪ (fun j => (Pi.single j 1 : σ → k)) '' (T : Set σ)) = ⊤ := by
  classical
  let e : σ → σ → k := fun j => Pi.single j 1
  let v : ι ⊕ σ → σ → k := Sum.elim r e
  have hs : LinearIndepOn k v (Set.range Sum.inl) := by
    rw [linearIndepOn_range_iff Sum.inl_injective]
    exact hr
  obtain ⟨b, -, hsb, hspan, hb⟩ := exists_linearIndepOn_extension hs (Set.subset_univ _)
  refine ⟨Finset.univ.filter fun j => Sum.inr j ∈ b, ?_, ?_⟩
  · let f : ι ⊕ {j // j ∈ Finset.univ.filter fun j : σ => Sum.inr j ∈ b} → b :=
      Sum.elim (fun i => ⟨Sum.inl i, hsb (Set.mem_range_self i)⟩)
        fun j => ⟨Sum.inr j.1, (Finset.mem_filter.1 j.2).2⟩
    have hf : Function.Injective f := by
      rintro (i | j) (i' | j') h
      · simpa [f] using h
      · simp [f] at h
      · simp [f] at h
      · have : j.1 = j'.1 := by simpa [f] using h
        exact congrArg Sum.inr (Subtype.ext this)
    have h1 := Fintype.card_le_of_injective f hf
    have h2 : Fintype.card b ≤ Module.finrank k (σ → k) := hb.linearIndependent.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card] at h2
    rw [Fintype.card_sum, Fintype.card_coe] at h1
    exact h1.trans h2
  · have hvb : v '' b ⊆ Set.range r ∪ e '' ((Finset.univ.filter fun j => Sum.inr j ∈ b : Finset σ) :
        Set σ) := by
      rintro _ ⟨i | j, hmem, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨j, by simpa using hmem, rfl⟩
    rw [eq_top_iff, ← (Pi.basisFun k σ).span_eq, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    have hl : e l ∈ Submodule.span k (v '' b) := hspan ⟨Sum.inr l, Set.mem_univ _, rfl⟩
    rw [Pi.basisFun_apply]
    exact Submodule.span_mono hvb hl

/-- At a zero `x` of `F` where the Jacobian of `F` is surjective, `F` is part of a system of
generators of the maximal ideal of the local ring at `x` with at most as many elements as
variables. -/
theorem exists_finset_span_union_eq_maximalIdeal [Fintype σ] {ι : Type*} [Fintype ι]
    (F : ι → MvPolynomial σ k) (x : σ → k) (hx : ∀ i, eval x (F i) = 0)
    (hJ : Function.Surjective fun (v : σ → k) (i : ι) => ∑ j, v j * eval x (pderiv j (F i))) :
    ∃ t : Finset (Localization.AtPrime (vanishingIdeal k ({x} : Set (σ → k)))),
      Ideal.span (Set.range (fun i => algebraMap (MvPolynomial σ k)
          (Localization.AtPrime (vanishingIdeal k ({x} : Set (σ → k)))) (F i)) ∪ (t : Set _)) =
        maximalIdeal (Localization.AtPrime (vanishingIdeal k ({x} : Set (σ → k)))) ∧
      Fintype.card ι + t.card ≤ Fintype.card σ := by
  classical
  obtain ⟨T, hcard, hspan⟩ := exists_finset_span_range_union_single
    (fun i j => eval x (pderiv j (F i))) (linearIndependent_of_surjective_sum_mul _ hJ)
  set m : Ideal (MvPolynomial σ k) := vanishingIdeal k ({x} : Set (σ → k)) with hm
  let G : Set (MvPolynomial σ k) := Set.range F ∪ (fun j => X j - C (x j)) '' (T : Set σ)
  -- the generators lie in the ideal of `x`
  have hG : Ideal.span G ≤ m := by
    rw [Ideal.span_le]
    rintro _ (⟨i, rfl⟩ | ⟨j, -, rfl⟩)
    · simpa [hm, aeval_eq_eval] using hx i
    · exact X_sub_C_mem_vanishingIdeal_singleton x j
  -- every linear form at `x` lies in the ideal of the generators modulo the square
  have hlin : ∀ v : σ → k, linearFormAt x v ∈ Ideal.span G ⊔ m * m := by
    have hle : Submodule.span k (Set.range (fun i j => eval x (pderiv j (F i))) ∪
        (fun j => (Pi.single j 1 : σ → k)) '' (T : Set σ)) ≤
        ((Ideal.span G ⊔ m * m).restrictScalars k).comap (linearFormAt x) := by
      rw [Submodule.span_le]
      rintro _ (⟨i, rfl⟩ | ⟨j, hj, rfl⟩)
      · have h := sub_linearFormAt_mem_sq_vanishingIdeal x (F i)
        rw [hx i, map_zero, sub_zero] at h
        have hF : F i ∈ Ideal.span G ⊔ m * m :=
          Ideal.mem_sup_left (Ideal.subset_span (Or.inl ⟨i, rfl⟩))
        have := Ideal.sub_mem _ hF (Ideal.mem_sup_right h)
        rw [sub_sub_cancel] at this
        exact this
      · have : X j - C (x j) ∈ Ideal.span G ⊔ m * m :=
          Ideal.mem_sup_left (Ideal.subset_span (Or.inr ⟨j, hj, rfl⟩))
        rw [← linearFormAt_single] at this
        exact this
    intro v
    exact hle (hspan ▸ Submodule.mem_top)
  -- the ideal of `x` is generated by the generators modulo its square
  have hle : m ≤ Ideal.span G ⊔ m * m := by
    intro p hp
    have h := sub_linearFormAt_mem_sq_vanishingIdeal x p
    have hp0 : eval x p = 0 := by simpa [hm, aeval_eq_eval] using hp
    rw [hp0, map_zero, sub_zero] at h
    have := Ideal.add_mem _ (Ideal.mem_sup_right h) (hlin fun l => eval x (pderiv l p))
    simpa using this
  refine ⟨T.image fun j => algebraMap _ _ (X j - C (x j)), ?_, ?_⟩
  · have hmap : Ideal.span (Set.range (fun i => algebraMap (MvPolynomial σ k)
          (Localization.AtPrime m) (F i)) ∪
          ((T.image fun j => algebraMap (MvPolynomial σ k) (Localization.AtPrime m)
            (X j - C (x j)) : Finset _) : Set _)) =
        (Ideal.span G).map (algebraMap (MvPolynomial σ k) (Localization.AtPrime m)) := by
      rw [Ideal.map_span, Set.image_union, ← Set.range_comp, Finset.coe_image, Set.image_image]
      rfl
    rw [hmap]
    refine le_antisymm ?_ ?_
    · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m (Localization.AtPrime m)]
      exact Ideal.map_mono hG
    · have hN : IsNoetherianRing (Localization.AtPrime m) :=
        IsLocalization.isNoetherianRing m.primeCompl _ inferInstance
      refine Submodule.le_of_le_smul_of_le_jacobson_bot
        ((isNoetherianRing_iff_ideal_fg _).1 hN _) (maximalIdeal_le_jacobson ⊥) ?_
      calc maximalIdeal (Localization.AtPrime m)
          = m.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime m)) :=
            (IsLocalization.AtPrime.map_eq_maximalIdeal m _).symm
        _ ≤ (Ideal.span G ⊔ m * m).map (algebraMap (MvPolynomial σ k) (Localization.AtPrime m)) :=
            Ideal.map_mono hle
        _ = (Ideal.span G).map (algebraMap (MvPolynomial σ k) (Localization.AtPrime m)) ⊔
            maximalIdeal (Localization.AtPrime m) • maximalIdeal (Localization.AtPrime m) := by
            rw [Ideal.map_sup, Ideal.map_mul, IsLocalization.AtPrime.map_eq_maximalIdeal m,
              smul_eq_mul]
  · exact (Nat.add_le_add_left Finset.card_image_le _).trans hcard

end MvPolynomial
