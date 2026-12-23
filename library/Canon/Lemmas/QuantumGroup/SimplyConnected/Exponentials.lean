/-
Linear independence of the exponentials in the h-adic quantum group.
-/
import Canon.Lemmas.Checks.QuantumGroup.HabiroLe
import Canon.Lemmas.Links3.QuantumGroup.HarishChandra

/-!
# Linear independence of the elements `K_γ`

For a combination `γ` of simple roots with rational coefficients the h-adic quantum group `U_h`
has the element `K_γ = exp(t h H_γ)`. In finite type these elements are linearly independent over
`k⟦h⟧`, and so are the products `F^(m) K_γ E^(n)` with the divided monomials of a longest word.

## Main results

* `simplyConnectedQuantumGroup.linearIndependent_rootK`: the elements `K_γ` are linearly
  independent. The diagonal coefficients of the finite-dimensional representations take them to
  the distinct characters `x ↦ e^{t h (γ, x)}` of the monoid of dominant weights.
* `simplyConnectedQuantumGroup.linearIndependent_mul_rootK_mul`: the products `F^(m) K_γ E^(n)`
  are linearly independent.
-/

noncomputable section

open PowerSeries TensorProduct

namespace QuantumGroup.CartanDatum.simplyConnectedQuantumGroup

open UhB hiding E F K
open Published3.Links.HarishChandra

variable {I : Type*}

section Cartan

variable {k : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧}

/-- The elements `H_γ` are additive in `γ`. -/
theorem rootH_add (γ δ : I →₀ ℚ) : rootH k C t (γ + δ) = rootH k C t γ + rootH k C t δ := by
  rw [Checks.HabiroLe.rootH_eq_sum, Checks.HabiroLe.rootH_eq_sum, Checks.HabiroLe.rootH_eq_sum]
  exact Finsupp.sum_add_index' (fun i => by simp) fun i a b => by
    rw [map_add, map_add, add_smul]

/-- The elements `H_γ` commute with the Cartan generators. -/
theorem commute_rootH_H (γ : I →₀ ℚ) (j : I) : Commute (rootH k C t γ) (UhB.H k C t j) := by
  rw [Checks.HabiroLe.rootH_eq_sum, Finsupp.sum]
  exact Commute.sum_left _ _ _ fun i _ =>
    Commute.smul_left (Commute.smul_left (H_mul_H k C t i j) _) _

/-- The elements `H_γ` commute. -/
theorem commute_rootH (γ δ : I →₀ ℚ) : Commute (rootH k C t γ) (rootH k C t δ) := by
  rw [Checks.HabiroLe.rootH_eq_sum C t δ, Finsupp.sum]
  exact Commute.sum_right _ _ _ fun i _ =>
    Commute.smul_right (Commute.smul_right (commute_rootH_H γ i) _) _

/-- The elements `K_γ` are multiplicative in `γ`. -/
theorem rootK_add (γ δ : I →₀ ℚ) :
    rootK k C t (γ + δ) = rootK k C t γ * rootK k C t δ :=
  Units.ext (by
    rw [Units.val_mul, rootK_eq_cartanEval, rootK_eq_cartanEval, rootK_eq_cartanEval, rootH_add,
      cartanEval_add_exp t (commute_rootH γ δ)])

/-- `K_0 = 1`. -/
theorem rootK_zero : rootK k C t (0 : I →₀ ℚ) = 1 := by
  have h := rootK_add (k := k) (C := C) (t := t) 0 0
  rwa [add_zero, left_eq_mul] at h

/-- On the root lattice the elements `K_γ` with rational and with integral coefficients agree. -/
theorem rootK_intCast (γ : I →₀ ℤ) :
    rootK k C t (γ.mapRange ((↑) : ℤ → ℚ) Int.cast_zero) = rootK k C t γ := by
  ext
  rw [rootK_eq_cartanEval, rootK_eq_cartanEval, Checks.HabiroLe.rootH_eq_sum,
    Checks.HabiroLe.rootH_eq_sum, Finsupp.sum_mapRange_index (by simp)]
  simp

/-- The value of a series at an element of the Cartan piece lies in the Cartan piece. -/
theorem cartanEval_mem {b : UhB k C t} (hb : b ∈ Algebra.adjoin k⟦X⟧ (Set.range (UhB.H k C t)))
    (P : (Polynomial k)⟦X⟧) : cartanEval k b P ∈ triangularPieces.hadic k C t .zero := by
  intro n
  have hC : ∀ p : Polynomial k, cartanEval k b (PowerSeries.C p) ∈
      Algebra.adjoin k⟦X⟧ (Set.range (UhB.H k C t)) := fun p => by
    rw [cartanEval, Hadic.seriesEval_C]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.2 hb)
      (Polynomial.aeval_mem_adjoin_singleton _ _)
  have hX : cartanEval k b (X : (Polynomial k)⟦X⟧) = (X : k⟦X⟧) • (1 : UhB k C t) :=
    Hadic.seriesEval_X _ _
  refine ⟨cartanEval k b (P.trunc n : (Polynomial k)⟦X⟧), ?_,
    cartanEval k b (PowerSeries.mk fun j => coeff (j + n) P), ?_⟩
  · change cartanEval k b (P.trunc n : (Polynomial k)⟦X⟧) ∈
      Algebra.adjoin k⟦X⟧ (Set.range (UhB.H k C t))
    induction P.trunc n using Polynomial.induction_on with
    | C a =>
      rw [Polynomial.coe_C]
      exact hC a
    | add p q hp hq =>
      rw [Polynomial.coe_add, map_add]
      exact add_mem hp hq
    | monomial n a _ =>
      rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, map_mul,
        map_pow, hX, ← Algebra.algebraMap_eq_smul_one]
      exact mul_mem (hC a) (pow_mem (Subalgebra.algebraMap_mem _ _) _)
  · have h := congrArg (cartanEval k b) (eq_X_pow_mul_shift_add_trunc n P)
    rw [map_add, map_mul, map_pow, hX, smul_pow, one_pow, smul_one_mul] at h
    rw [h, add_sub_cancel_right]

/-- The elements `K_γ` lie in the Cartan piece. -/
theorem rootK_mem (γ : I →₀ ℚ) :
    (rootK k C t γ : UhB k C t) ∈ triangularPieces.hadic k C t .zero := by
  rw [rootK_eq_cartanEval]
  refine cartanEval_mem ?_ _
  rw [Checks.HabiroLe.rootH_eq_sum]
  exact Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _
    (Subalgebra.nsmul_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) _) _

end Cartan

section Independence

variable [Fintype I] {k : Type*} [Field k] [Algebra ℚ k]

/-- The values `e^{t h (γ, x)}` of `K_γ` at the dominant weights `x`. -/
def character (C : CartanDatum I) (t : k⟦X⟧) (γ : I →₀ ℚ) : Multiplicative (I → ℕ) →* k⟦X⟧ where
  toFun x := (exp k).subst
    (PowerSeries.C (algebraMap ℚ k (∑ i, γ i * (C.d i * x.toAdd i))) * (X * t))
  map_one' := by simp [exp_subst_zero]
  map_mul' x y := by
    rw [← exp_subst_add_mul _ _ (by simp), ← map_add, ← Finset.sum_add_distrib]
    simp [mul_add]

/-- Distinct `γ` have distinct characters. -/
theorem character_injective (C : CartanDatum I) {t : k⟦X⟧} (ht : constantCoeff t ≠ 0) :
    Function.Injective (character C t) := by
  classical
  have : CharZero k := algebraRat.charZero k
  have key : ∀ (γ : I →₀ ℚ) (i : I),
      coeff 1 (character C t γ (Multiplicative.ofAdd (Pi.single i 1))) =
        algebraMap ℚ k (γ i * C.d i) * constantCoeff t := by
    intro γ i
    have h : ∑ j, γ j * (C.d j * ((Pi.single i 1 : I → ℕ) j : ℚ)) = γ i * C.d i := by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp
    change coeff 1 ((exp k).subst _) = _
    rw [toAdd_ofAdd, h, coeff_one_exp_subst (by simp), coeff_C_mul, ← zero_add 1, coeff_succ_X_mul,
      coeff_zero_eq_constantCoeff_apply]
  intro γ δ h
  ext i
  have h1 := (key γ i).symm.trans ((congrArg (fun χ => coeff 1 (χ (Multiplicative.ofAdd
    (Pi.single i 1)))) h).trans (key δ i))
  have h2 := (algebraMap ℚ k).injective (mul_right_cancel₀ ht h1)
  exact mul_right_cancel₀ (Nat.cast_ne_zero.2 (C.d_pos i).ne') h2

/-- For every dominant weight `x` there is a linear form whose values at the elements `K_γ` are
those of their characters. -/
theorem exists_form [DecidableEq I] {C : CartanDatum I} (hC : C.IsFiniteType) {t : k⟦X⟧}
    (ht : constantCoeff t ≠ 0) (x : I → ℕ) : ∃ ℓ : UhB k C t →ₗ[k⟦X⟧] k⟦X⟧,
      ∀ γ : I →₀ ℚ, ℓ (rootK k C t γ : UhB k C t) = character C t γ (Multiplicative.ofAdd x) := by
  have hq := qFrac_pow_ne_one k t ht
  obtain ⟨d, b, y, ρ, hb, hH, -, -⟩ := exists_latticeRep k C t hC hq x
  obtain ⟨j, hj⟩ : ∃ j, b.repr (simpleVac (qFrac k t) (RootDatum.rootLattice C)
      (C.weight fun i => (x i : ℤ))) j ≠ 0 := by
    by_contra! h
    exact simpleVac_ne_zero _ _ _ (b.repr.map_eq_zero_iff.1 (Finsupp.ext h))
  have h1 : C.weight (y j) = C.weight fun i => (x i : ℤ) := by
    by_contra h
    exact hj (UhB.repr_eq_zero_of_mem_weightSpace b (fun a => C.weight (y a)) hq hb
      (K_smul_simpleVac _ _ _) h)
  have hyj : ∀ i, y j i = x i := by
    intro i
    have h2 := DFunLike.congr_fun h1 (Finsupp.single i 1)
    rw [CartanDatum.weight_single, CartanDatum.weight_single, one_mul, one_mul] at h2
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (C.d_pos i).ne') h2
  refine ⟨(Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ j j).comp ρ.toLinearMap, fun γ => ?_⟩
  have h3 : ρ (rootH k C t γ) = Matrix.diagonal fun a =>
      (PowerSeries.C (algebraMap ℚ k (∑ i, γ i * (C.d i * y a i))) : k⟦X⟧) := by
    rw [Checks.HabiroLe.rootH_eq_sum, Finsupp.sum_fintype _ _ (by simp), map_sum]
    ext a b : 1
    rw [Matrix.sum_apply]
    by_cases hab : a = b
    · subst hab
      rw [Matrix.diagonal_apply_eq, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_nsmul, hH, Matrix.smul_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
        nsmul_eq_mul, smul_eq_mul]
      simp only [map_mul, map_natCast, map_intCast]
    · rw [Matrix.diagonal_apply_ne _ hab]
      exact Finset.sum_eq_zero fun i _ => by
        rw [map_smul, map_nsmul, hH, Matrix.smul_apply, Matrix.smul_apply,
          Matrix.diagonal_apply_ne _ hab, smul_zero, smul_zero]
  change ρ (rootK k C t γ : UhB k C t) j j = _
  rw [rootK_eq_cartanEval, map_cartanEval_of_map_diagonal k C t ρ _ _ h3, Matrix.diagonal_apply_eq,
    map_eval_exp_subst_cartanArg]
  simp [character, hyj]

/-- The elements `K_γ` are linearly independent. -/
theorem linearIndependent_rootK [DecidableEq I] {C : CartanDatum I} (hC : C.IsFiniteType)
    {t : k⟦X⟧} (ht : constantCoeff t ≠ 0) :
    LinearIndependent k⟦X⟧ fun γ : I →₀ ℚ => (rootK k C t γ : UhB k C t) := by
  choose ℓ hℓ using exists_form hC ht
  refine linearIndependent_iff'.2 fun s g hg => ?_
  refine linearIndependent_iff'.1 ((linearIndependent_monoidHom (Multiplicative (I → ℕ))
    k⟦X⟧).comp _ (character_injective C ht)) s g (funext fun x => ?_)
  have h := congrArg (ℓ x.toAdd) hg
  rw [map_zero, map_sum] at h
  simpa [hℓ] using h

omit [Fintype I] in
/-- For every pair of exponents there is a linear map that takes the product of `F^(m) K_m`, an
element `u` of the Cartan piece and `E^(n)` to `u` at this pair and to `0` at the others. -/
theorem exists_coordinate [DecidableEq I] {C : CartanDatum I} {t : k⟦X⟧}
    (ht : constantCoeff t ≠ 0) {w : List I} (hw : C.IsLongestWord w)
    (τ : (Fin w.length → ℕ) × (Fin w.length → ℕ)) :
    ∃ L : UhB k C t →ₗ[k⟦X⟧] UhB k C t, ∀ m n, ∀ u ∈ triangularPieces.hadic k C t .zero,
      L (UhB.negDividedMonomial k C t w m *
        ((rootK k C t (∑ r, m r • C.wordRoot w r) : UhB k C t) * u) *
          UhB.posDividedMonomial k C t w n) = if (m, n) = τ then u else 0 := by
  have he := UhB.isTopologicalBasis_pbwFamily_of_isLongestWord k C t ht hw
  obtain ⟨L, -, hL⟩ := exists_linearMap he fun σ =>
    if (σ.1, σ.2.1) = τ then UhB.cartanMonomial k C t σ.2.2 else 0
  refine ⟨L, fun m n u hu => ?_⟩
  let f : UhB k C t →ₗ[k⟦X⟧] UhB k C t :=
    L ∘ₗ LinearMap.mulRight _ (UhB.posDividedMonomial k C t w n) ∘ₗ
      LinearMap.mulLeft _ (UhB.negDividedMonomial k C t w m) ∘ₗ
        LinearMap.mulLeft _ (rootK k C t (∑ r, m r • C.wordRoot w r) : UhB k C t) -
      if (m, n) = τ then LinearMap.id else 0
  have hf : ∀ u, f u = L (UhB.negDividedMonomial k C t w m *
        ((rootK k C t (∑ r, m r • C.wordRoot w r) : UhB k C t) * u) *
          UhB.posDividedMonomial k C t w n) - if (m, n) = τ then u else 0 := by
    intro u
    split_ifs with h <;> simp [f, h]
  have hs : Submodule.span k⟦X⟧ (Set.range (UhB.cartanMonomial k C t)) ≤ LinearMap.ker f := by
    rw [Submodule.span_le]
    rintro _ ⟨κ, rfl⟩
    have h := hL (m, n, κ)
    rw [pbwFamily_eq] at h
    exact (hf _).trans (sub_eq_zero.2 h)
  refine sub_eq_zero.1 ((hf u).symm.trans ?_)
  refine (Hadic.isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance _ fun j => ?_
  obtain ⟨v, hv, y, hy⟩ := hu j
  refine ⟨f y, ?_⟩
  rw [eq_add_of_sub_eq hy, map_add, map_smul, show f v = 0 from hs (adjoin_H_le_span hv), add_zero]

/-- **Linear independence.**  The products `F^(m) K_γ E^(n)` of a longest word, for `γ` with
rational coefficients, are linearly independent. -/
theorem linearIndependent_mul_rootK_mul [DecidableEq I] {C : CartanDatum I} (hC : C.IsFiniteType)
    {t : k⟦X⟧} (ht : constantCoeff t ≠ 0) {w : List I} (hw : C.IsLongestWord w) :
    LinearIndependent k⟦X⟧
      fun p : (Fin w.length → ℕ) × (I →₀ ℚ) × (Fin w.length → ℕ) =>
        UhB.negDividedMonomial k C t w p.1 * (rootK k C t p.2.1 : UhB k C t) *
          UhB.posDividedMonomial k C t w p.2.2 := by
  refine linearIndependent_iff'.2 fun s g hg p₀ hp₀ => ?_
  obtain ⟨L, hL⟩ := exists_coordinate ht hw (p₀.1, p₀.2.2)
  obtain ⟨wt, hwt⟩ : ∃ wt : (Fin w.length → ℕ) → I →₀ ℚ, ∀ m, wt m =
    (∑ r, m r • C.wordRoot w r).mapRange ((↑) : ℤ → ℚ) Int.cast_zero := ⟨_, fun _ => rfl⟩
  let P : (Fin w.length → ℕ) × (I →₀ ℚ) × (Fin w.length → ℕ) → Prop :=
    fun p => (p.1, p.2.2) = (p₀.1, p₀.2.2)
  have h := congrArg L hg
  rw [map_zero, map_sum] at h
  have h1 : ∀ p, L (g p • (UhB.negDividedMonomial k C t w p.1 * (rootK k C t p.2.1 : UhB k C t) *
      UhB.posDividedMonomial k C t w p.2.2)) =
        if P p then g p • (rootK k C t (p.2.1 - wt p.1) : UhB k C t) else 0 := by
    intro p
    have h2 : (rootK k C t p.2.1 : UhB k C t) = (rootK k C t (∑ r, p.1 r • C.wordRoot w r) :
        UhB k C t) * (rootK k C t (p.2.1 - wt p.1) : UhB k C t) := by
      rw [← rootK_intCast, ← hwt, ← Units.val_mul, ← rootK_add, add_sub_cancel]
    rw [map_smul, h2, hL _ _ _ (rootK_mem _), smul_ite, smul_zero]
  simp only [h1] at h
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter] at h
  refine linearIndependent_iff'.1 ((linearIndependent_rootK hC ht).comp
    (fun p : {p // P p} => p.1.2.1 - wt p.1.1) ?_) (s.subtype P) (fun p => g p) h ⟨p₀, rfl⟩
      (Finset.mem_subtype.2 hp₀)
  rintro ⟨⟨m, γ, n⟩, hp⟩ ⟨⟨m', γ', n'⟩, hp'⟩ h2
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hp
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 hp'
  subst h3 h4
  simpa using h2

end Independence

end QuantumGroup.CartanDatum.simplyConnectedQuantumGroup
