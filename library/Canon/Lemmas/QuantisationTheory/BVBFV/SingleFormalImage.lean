/-
A vertex series that an operator annihilates, with the vertex variable set to one.
-/
import Canon.FieldTheoryResults.BVBFV.VertexSum
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SquareKernel
import Mathlib.RingTheory.HahnSeries.Addition

/-!
# Images of values at one

Let an operator on vertex series be, up to each order in the vertex variable, a finite combination
of values of its argument.  If it annihilates a vertex series and only finitely many orders and
vertex numbers contribute to each coefficient, the value at one of the series has the formal image
zero.

## Main definitions

* `QuantisationTheory.BVBFV.seriesPart`: one coefficient in the vertex variable, as a series in `ħ`.
* `QuantisationTheory.BVBFV.HasCombinations`: the operator is a finite combination up to each order.

## Main results

* `QuantisationTheory.BVBFV.isFormalImage_zero_of_eq_zero`
* `QuantisationTheory.BVBFV.isFormalImage_smul_zero`

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {W : GradedSpace.{0}}

/-- The coefficient of the power `j` of the vertex variable, as a series in `ħ`. -/
def seriesPart (Φ : List W.Point → StateRing) (j : ℕ) : List W.Point → LaurentSeries ℂ :=
  fun m => HahnSeries.ofFinsupp (PowerSeries.coeff j (Φ m)).coeff

/-- Up to each order in the vertex variable the operator is a finite combination of the values of
its argument. -/
def HasCombinations (T : (List W.Point → StateRing) → List W.Point → StateRing) : Prop :=
  ∀ (K : ℕ) (l : List W.Point), ∃ q : List (StateRing × List W.Point),
    ∀ F, AgreeUpTo K (T F l) (listKernelValue q F)

/-- The coefficient of a product of Laurent polynomials. -/
theorem coeff_mul_eq_finsum (A x : LaurentPolynomial ℂ) (e : ℤ) :
    (A * x).coeff e = ∑ᶠ p : ℤ, A.coeff (e - p) * x.coeff p := by
  induction x using LaurentPolynomial.induction_on' with
  | add x y hx hy =>
    simp only [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy]
    exact (finsum_add_distrib
      (x.coeff.hasFiniteSupport.subset fun p hp hc => hp (by simp [hc]))
      (y.coeff.hasFiniteSupport.subset fun p hp hc => hp (by simp [hc]))).symm
  | C_mul_T n a =>
    rw [← LaurentPolynomial.single_eq_C_mul_T, finsum_eq_single _ n fun p hp => by
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hp, mul_zero],
      AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (e - n) fun m _ => ⟨fun h => by omega,
        fun h => by omega⟩]
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

/-- The coefficient of a combination of values. -/
theorem coeff_coeff_listKernelValue (q : List (StateRing × List W.Point))
    (F : List W.Point → StateRing) (K : ℕ) (e : ℤ) :
    (PowerSeries.coeff K (listKernelValue q F)).coeff e = (q.map fun c =>
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal K, ∑ᶠ p : ℤ,
        (PowerSeries.coeff x.1 c.1).coeff (e - p) * (PowerSeries.coeff x.2 (F c.2)).coeff p).sum := by
  induction q with
  | nil => simp [listKernelValue]
  | cons c q ih =>
    simp only [listKernelValue, List.map_cons, List.sum_cons, map_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply] at ih ⊢
    rw [ih, PowerSeries.coeff_mul]
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, coeff_mul_eq_finsum]

/-- The coefficient of a combination of values of one order. -/
theorem coeff_coeff_listKernelValue_orderPart (q : List (StateRing × List W.Point))
    (g : List W.Point → LaurentSeries ℂ) (i : ℕ) (e p : ℤ) :
    (PowerSeries.coeff i (listKernelValue q (orderPart g p))).coeff e = (q.map fun c =>
      (PowerSeries.coeff i c.1).coeff (e - p) * (g c.2).coeff p).sum := by
  rw [coeff_coeff_listKernelValue]
  refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
  rw [Finset.sum_eq_single (i, 0) _ (by simp), finsum_eq_single _ p]
  · simp [orderPart, constantCoefficient, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T]
  · intro p' hp'
    simp [orderPart, constantCoefficient, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T, hp']
  · rintro ⟨a, b⟩ hab hne
    refine finsum_eq_zero_of_forall_eq_zero fun p' => ?_
    have hb : b ≠ 0 := fun h => hne (by
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
      exact Prod.ext (by omega) h)
    simp [orderPart, constantCoefficient, PowerSeries.coeff_C, hb]

/-- A list sum of finite sums. -/
theorem finsum_list_sum {α β R : Type*} [AddCommMonoid R] (L : List α) (g : α → β → R)
    (h : ∀ a ∈ L, (Function.support (g a)).Finite) :
    (L.map fun a => ∑ᶠ b, g a b).sum = ∑ᶠ b, (L.map fun a => g a b).sum ∧
      (Function.support fun b => (L.map fun a => g a b).sum).Finite := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨h1, h2⟩ := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    have ha := h a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    refine ⟨by rw [h1, finsum_add_distrib ha h2], (ha.union h2).subset fun b hb => ?_⟩
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
    exact hb (by simp [hc.1, hc.2])

/-- A list sum of finite sums over a finite set. -/
theorem list_sum_finset_sum {α β R : Type*} [AddCommMonoid R] (L : List α) (s : Finset β)
    (g : α → β → R) : ∑ b ∈ s, (L.map fun a => g a b).sum = (L.map fun a => ∑ b ∈ s, g a b).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [Finset.sum_add_distrib, ih]

/-- **The value at one of the image of a series is the image of its value at one.** -/
theorem isFormalImage_of_eq
    {T : (List W.Point → StateRing) → List W.Point → StateRing} (hT : HasCombinations T)
    {Φ Φ' : List W.Point → StateRing} {f f' : List W.Point → LaurentSeries ℂ}
    (hf : IsValueAtOne Φ f) (hf' : IsValueAtOne Φ' f') (hΦ : T Φ = Φ')
    (hfin : ∀ (l : List W.Point) (e : ℤ), {x : (ℤ × ℕ) × ℕ |
      (PowerSeries.coeff x.1.2 (T (orderPart (seriesPart Φ x.2) x.1.1) l)).coeff e ≠ 0}.Finite) :
    IsFormalImage T f f' := by
  intro l e
  classical
  set b : (ℤ × ℕ) × ℕ → ℂ := fun x =>
    (PowerSeries.coeff x.1.2 (T (orderPart (seriesPart Φ x.2) x.1.1) l)).coeff e with hb
  have hbfin : (Function.support b).Finite := hfin l e
  have ha : ∀ pi : ℤ × ℕ,
      (PowerSeries.coeff pi.2 (T (orderPart f pi.1) l)).coeff e = ∑ᶠ j, b (pi, j) := by
    rintro ⟨p, i⟩
    obtain ⟨q, hq⟩ := hT i l
    simp only [hb, hq _ i le_rfl, coeff_coeff_listKernelValue_orderPart]
    rw [← (finsum_list_sum q _ fun c _ => ?_).1]
    · refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
      rw [(hf c.2 p).2]
      exact mul_finsum' _ _ (hf c.2 p).1
    · exact (hf c.2 p).1.subset fun j hj hc => hj (mul_eq_zero_of_right _ hc)
  refine ⟨(hbfin.image Prod.fst).subset fun pi hpi => ?_, ?_⟩
  · obtain ⟨j, hj⟩ : ∃ j, b (pi, j) ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hpi (by rw [ha]; exact finsum_eq_zero_of_forall_eq_zero hc)
    exact ⟨_, hj, rfl⟩
  simp only [ha]
  rw [← finsum_curry _ hbfin, finsum_eq_sum _ hbfin, (hf' l e).2,
    finsum_eq_finsetSum_of_support_subset _
      (s := (hbfin.toFinset.image fun x => x.1.2 + x.2) ∪ (hf' l e).1.toFinset)
      fun K hK => Finset.mem_union_right _ ((hf' l e).1.mem_toFinset.2 hK),
    ← Finset.sum_fiberwise_of_maps_to (s := hbfin.toFinset)
      (t := (hbfin.toFinset.image fun x => x.1.2 + x.2) ∪ (hf' l e).1.toFinset)
      (g := fun x => x.1.2 + x.2) fun x hx =>
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)]
  refine (Finset.sum_congr rfl fun K _ => ?_).symm
  obtain ⟨q, hq⟩ := hT K l
  have hzero := congrArg (fun s : StateRing => (PowerSeries.coeff K s).coeff e) (congrFun hΦ l)
  simp only [hq Φ K le_rfl, coeff_coeff_listKernelValue] at hzero
  set P := hbfin.toFinset.image fun x => x.1.1
  have hpair : ∀ y ∈ Finset.HasAntidiagonal.antidiagonal K, ∑ p ∈ P, b ((p, y.1), y.2) = (q.map fun c =>
      ∑ᶠ p : ℤ, (PowerSeries.coeff y.1 c.1).coeff (e - p) *
        (PowerSeries.coeff y.2 (Φ c.2)).coeff p).sum := by
    intro y hy
    rw [← finsum_eq_finsetSum_of_support_subset _ fun p hp => ?_,
      (finsum_list_sum q _ fun c _ => ?_).1]
    · refine finsum_congr fun p => ?_
      simp only [hb, hq _ y.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hy; omega),
        coeff_coeff_listKernelValue_orderPart]
      rfl
    · exact (PowerSeries.coeff y.2 (Φ c.2)).coeff.hasFiniteSupport.subset fun p hp hc =>
        hp (mul_eq_zero_of_right _ hc)
    · exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, hbfin.mem_toFinset.2 hp, rfl⟩)
  refine Eq.trans ?_ hzero
  rw [← list_sum_finset_sum, ← Finset.sum_congr rfl hpair, ← Finset.sum_product']
  refine Finset.sum_bij_ne_zero (fun x _ _ => ((x.1.2, x.2), x.1.1)) (fun x hx _ => ?_)
    (fun x _ _ x' _ _ h => ?_) (fun y hy hne => ?_) fun x _ _ => rfl
  · simp only [Finset.mem_filter] at hx
    exact Finset.mem_product.2 ⟨Finset.HasAntidiagonal.mem_antidiagonal.2 hx.2,
      Finset.mem_image_of_mem _ hx.1⟩
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext h.2 h.1.1) h.1.2
  · obtain ⟨hy1, -⟩ := Finset.mem_product.1 hy
    exact ⟨((y.2, y.1.1), y.1.2), Finset.mem_filter.2 ⟨hbfin.mem_toFinset.2 hne,
      Finset.HasAntidiagonal.mem_antidiagonal.1 hy1⟩, hne, rfl⟩

/-- **The value at one of a series that the operator annihilates has image zero.** -/
theorem isFormalImage_zero_of_eq_zero
    {T : (List W.Point → StateRing) → List W.Point → StateRing} (hT : HasCombinations T)
    {Φ : List W.Point → StateRing} {f : List W.Point → LaurentSeries ℂ}
    (hf : IsValueAtOne Φ f) (hΦ : T Φ = 0)
    (hfin : ∀ (l : List W.Point) (e : ℤ), {x : (ℤ × ℕ) × ℕ |
      (PowerSeries.coeff x.1.2 (T (orderPart (seriesPart Φ x.2) x.1.1) l)).coeff e ≠ 0}.Finite) :
    IsFormalImage T f 0 :=
  isFormalImage_of_eq hT hf (fun l e => by simp) hΦ hfin

/-- An operator with combinations commutes with sums and multiples of its argument. -/
theorem HasCombinations.apply_sum {T : (List W.Point → StateRing) → List W.Point → StateRing}
    (hT : HasCombinations T) {α : Type*} (s : Finset α) (c : α → StateRing)
    (F : α → List W.Point → StateRing) (l : List W.Point) :
    T (∑ a ∈ s, c a • F a) l = ∑ a ∈ s, c a * T (F a) l := by
  refine PowerSeries.ext fun K => ?_
  obtain ⟨q, hq⟩ := hT K l
  rw [hq _ K le_rfl, map_sum, Finset.sum_congr rfl fun a ha =>
    (AgreeUpTo.mul_left (hq (F a)) (c a)) K le_rfl, ← map_sum]
  refine congrArg _ ?_
  simp only [listKernelValue, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← List.sum_map_mul_left]
  rw [list_sum_finset_sum]
  exact congrArg List.sum (List.map_congr_left fun x _ => Finset.sum_congr rfl fun a _ => by ring)

/-- **Multiples by series in `ħ` of a functional with image zero have image zero**, if at each
power of `ħ` only orders bounded above contribute, from lists where the orders are bounded
below. -/
theorem isFormalImage_smul_zero
    {T : (List W.Point → StateRing) → List W.Point → StateRing} (hT : HasCombinations T)
    {f : List W.Point → LaurentSeries ℂ} (hf : IsFormalImage T f 0) (κ : LaurentSeries ℂ)
    (hf' : f ∈ formalFunctionals W (LaurentSeries ℂ))
    (hbound : ∀ l, ∃ (S : Set (List W.Point)) (e₀ : ℤ) (N : ℕ), (∀ m ∈ S, ∀ a < e₀, (f m).coeff a = 0) ∧
      ∀ F ∈ formalFunctionals W (LaurentSeries ℂ), ∀ (p : ℤ) (i : ℕ) (e : ℤ),
        (PowerSeries.coeff i (T (orderPart F p) l)).coeff e ≠ 0 →
          (∃ m ∈ S, (F m).coeff p ≠ 0) ∧ p ≤ e + N) :
    IsFormalImage T (κ • f) 0 := by
  classical
  intro l e
  obtain ⟨S, e₀, N, hlow, hS⟩ := hbound l
  set A := Finset.Icc κ.order (e + N - e₀)
  set κ₁ : LaurentSeries ℂ := ∑ a ∈ A, HahnSeries.single a (κ.coeff a)
  have hκ₂ : ∀ b : ℤ, b ≤ e + N - e₀ → (κ - κ₁).coeff b = 0 := by
    intro b hb
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
    by_cases h : κ.order ≤ b
    · rw [Finset.sum_eq_single b (fun x _ hx => HahnSeries.coeff_single_of_ne hx.symm)
        (fun hb' => absurd (Finset.mem_Icc.2 ⟨h, hb⟩) hb'), HahnSeries.coeff_single_same, sub_self]
    · rw [Finset.sum_eq_zero fun x hx => HahnSeries.coeff_single_of_ne (by
        rintro rfl
        exact h (Finset.mem_Icc.1 hx).1), sub_zero]
      exact HahnSeries.coeff_eq_zero_of_lt_order (not_le.1 h)
  have hzero : ∀ (p : ℤ) (i : ℕ),
      (PowerSeries.coeff i (T (orderPart ((κ - κ₁) • f) p) l)).coeff e = 0 := by
    intro p i
    by_contra hne
    obtain ⟨⟨m, hm, hm'⟩, hp⟩ := hS _ (Submodule.smul_mem _ _ hf') p i e hne
    rw [Pi.smul_apply, smul_eq_mul, HahnSeries.coeff_mul] at hm'
    obtain ⟨x, hx, hx'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm'
    have h1 : x.1 + x.2 = p := (Finset.mem_antidiagonal.1 hx).2.2
    have h2 : e + N - e₀ < x.1 := not_le.1 fun h => left_ne_zero_of_mul hx' (hκ₂ _ h)
    have h3 : e₀ ≤ x.2 := not_lt.1 fun h => right_ne_zero_of_mul hx' (hlow m hm _ h)
    omega
  have hκ : ∀ (p : ℤ) (i : ℕ), (PowerSeries.coeff i (T (orderPart (κ • f) p) l)).coeff e =
      ∑ a ∈ A, κ.coeff a *
        (PowerSeries.coeff i (T (orderPart f (p - a)) l)).coeff (e - a) := by
    intro p i
    have hsplit : orderPart (κ • f) p = ∑ a ∈ A, constantCoefficient (κ.coeff a) a •
        orderPart f (p - a) + orderPart ((κ - κ₁) • f) p := by
      funext m
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, orderPart,
        constantCoefficient, ← map_mul, ← map_sum, ← map_add, hbarMonomial]
      refine congrArg PowerSeries.C ?_
      rw [sub_mul, HahnSeries.coeff_sub, Finset.sum_mul, HahnSeries.coeff_sum]
      simp only [HahnSeries.coeff_single_mul]
      rw [Finset.sum_congr rfl fun x (_ : x ∈ A) =>
        (show LaurentPolynomial.C (κ.coeff x) * LaurentPolynomial.T x *
            (LaurentPolynomial.C ((f m).coeff (p - x)) * LaurentPolynomial.T (p - x)) =
          LaurentPolynomial.C (κ.coeff x * (f m).coeff (p - x)) * LaurentPolynomial.T p by
          rw [mul_mul_mul_comm, ← map_mul, ← LaurentPolynomial.T_add, add_sub_cancel]),
        ← Finset.sum_mul, ← map_sum, ← add_mul, ← map_add, add_sub_cancel]
    have hsum := hT.apply_sum (insert none (A.map Function.Embedding.some))
      (fun o => o.elim 1 fun a => constantCoefficient (κ.coeff a) a)
      (fun o => o.elim (orderPart ((κ - κ₁) • f) p) fun a => orderPart f (p - a)) l
    simp only [Finset.mem_map, Function.Embedding.some_apply, reduceCtorEq, and_false,
      exists_false, not_false_eq_true, Finset.sum_insert, Finset.sum_map, Option.elim, one_smul,
      one_mul] at hsum
    rw [hsplit, add_comm, hsum, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hzero,
      zero_add, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [constantCoefficient, PowerSeries.coeff_C_mul, hbarMonomial,
      ← LaurentPolynomial.single_eq_C_mul_T]
    exact AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (e - a) fun m _ =>
      ⟨fun h => by omega, fun h => by omega⟩
  have hfin : ∀ a ∈ A, (Function.support fun x : ℤ × ℕ => κ.coeff a *
      (PowerSeries.coeff x.2 (T (orderPart f (x.1 - a)) l)).coeff (e - a)).Finite := fun a _ =>
    ((hf l (e - a)).1.preimage (f := fun x : ℤ × ℕ => (x.1 - a, x.2))
      (fun x _ y _ h => by simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) h.2)).subset
        fun x hx => right_ne_zero_of_mul hx
  refine ⟨((Finset.finite_toSet A).biUnion hfin).subset fun x hx => ?_, ?_⟩
  · rw [Set.mem_ofPred_eq, hκ] at hx
    obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact Set.mem_biUnion ha hne
  simp only [Pi.zero_apply, HahnSeries.coeff_zero]
  rw [show (∑ᶠ x : ℤ × ℕ, (PowerSeries.coeff x.2 (T (orderPart (κ • f) x.1) l)).coeff e) =
      ∑ᶠ x : ℤ × ℕ, ∑ a ∈ A, κ.coeff a *
        (PowerSeries.coeff x.2 (T (orderPart f (x.1 - a)) l)).coeff (e - a) from
    finsum_congr fun x => hκ x.1 x.2]
  rw [finsum_sum_comm A (fun (x : ℤ × ℕ) (a : ℤ) => κ.coeff a *
    (PowerSeries.coeff x.2 (T (orderPart f (x.1 - a)) l)).coeff (e - a)) hfin]
  refine (Finset.sum_eq_zero fun a ha => ?_).symm
  set g : ℤ × ℕ → ℂ := fun x =>
    (PowerSeries.coeff x.2 (T (orderPart f x.1) l)).coeff (e - a) with hg
  set τ : ℤ × ℕ ≃ ℤ × ℕ := (Equiv.subRight a).prodCongr (Equiv.refl ℕ) with hτ
  have h0 : ∑ᶠ x, g (τ x) = 0 := (finsum_comp_equiv τ).trans ((hf l (e - a)).2).symm
  show ∑ᶠ x, κ.coeff a * g (τ x) = 0
  rw [← mul_finsum' (fun x => g (τ x)) (κ.coeff a)
    (((hf l (e - a)).1.preimage τ.injective.injOn).subset fun x hx => hx), h0, mul_zero]

end QuantisationTheory.BVBFV
