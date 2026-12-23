/-
Cartan elements of the h-adic quantum group in representations with diagonal Cartan generators.
-/
import Canon.QuantumGroup.UhCartan
import Canon.QuantumGroup.WeightModule
import Canon.Lemmas.QuantumGroup.UhSl2Rep

/-!
# Cartan elements in representations with diagonal Cartan generators

Let `ρ` be a representation of `U_h(𝔤)` by matrices over `k⟦X⟧` in which every Cartan generator
`H i` is a diagonal matrix with integer entries `y a i`.  Then the elements `K i`, their
inverses, the elements `K_γ` of the root lattice and the monomials `H^κ` are diagonal too, with
entries the powers of `q = e^{t h}` and the products of integers prescribed by the weights
`y a`.
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)
  {d : Type*} [Fintype d] [DecidableEq d]

/-- The class in `U_h(𝔤)` of a constant series with a scalar coefficient is that scalar. -/
theorem mk_C_algebraMap_eq (c : k) :
    mk k C t (PowerSeries.C (algebraMap k (FreeAlgebra k (I ⊕ I ⊕ I)) c)) =
      algebraMap k⟦X⟧ (UhB k C t) (PowerSeries.C c) := by
  change _ = mk k C t (preScalar k (PowerSeries.C c))
  rw [preScalar, PowerSeries.map_C]

/-- The class of the series obtained by substituting an element `a` of the free algebra for
the variable `T` in every coefficient of a series `P` is the value of `P` at the class of `a`. -/
theorem mk_map_aeval_eq_cartanEval (a : FreeAlgebra k (I ⊕ I ⊕ I)) (P : (Polynomial k)⟦X⟧) :
    mk k C t (PowerSeries.map (Polynomial.aeval a).toRingHom P) =
      cartanEval k (mk k C t (PowerSeries.C a)) P := by
  have key : (mk k C t).comp (PowerSeries.map (Polynomial.aeval a).toRingHom) =
      cartanEval k (mk k C t (PowerSeries.C a)) := by
    refine Hadic.ringHom_ext_of_C_of_isHausdorff (X : k⟦X⟧) _ _ ?_ (Hadic.seriesEval_X _ _)
      fun p => ?_
    · rw [RingHom.comp_apply, map_X, mk_X]
    · rw [cartanEval, Hadic.seriesEval_C]
      have h2 : ((mk k C t).comp (PowerSeries.map (Polynomial.aeval a).toRingHom)).comp
          PowerSeries.C = polyHom k (mk k C t (PowerSeries.C a)) := by
        refine Polynomial.ringHom_ext (fun c => ?_) ?_
        · simp only [RingHom.comp_apply, PowerSeries.map_C, polyHom_C]
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]
          exact mk_C_algebraMap_eq k C t c
        · simp only [RingHom.comp_apply, PowerSeries.map_C, polyHom_X]
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]
      exact congrArg (fun g : Polynomial k →+* UhB k C t => g p) h2
  exact congrArg (fun g : (Polynomial k)⟦X⟧ →+* UhB k C t => g P) key

/-- `K_γ` is the value at `H_γ` of the exponential series in `X T t`: the exponential of
`t h H_γ`. -/
theorem rootK_eq_cartanEval {R : Type*} [CommSemiring R] [Algebra R k] (γ : I →₀ R) :
    (rootK k C t γ : UhB k C t) =
      cartanEval k (rootH k C t γ) ((exp (Polynomial k)).subst (cartanArg k t)) :=
  mk_map_aeval_eq_cartanEval k C t _ _

/-- On the root lattice, `H_γ = ∑ i, (γ i * d i) • H i`. -/
theorem rootH_eq_sum_zsmul_H (γ : I →₀ ℤ) :
    rootH k C t γ = γ.sum fun i n => (n * (C.d i : ℤ)) • H k C t i := by
  unfold rootH preRootH Finsupp.sum
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (algebraMap ℤ k (γ i) * (C.d i : k)) • FreeAlgebra.ι k (Sum3.in₂ i) =
      (γ i * (C.d i : ℤ)) • (FreeAlgebra.ι k (Sum3.in₂ i) : FreeAlgebra k (I ⊕ I ⊕ I)) := by
    rw [eq_intCast, ← Int.cast_natCast (R := k), ← Int.cast_mul, Int.cast_smul_eq_zsmul]
  beta_reduce
  rw [e, map_zsmul, map_zsmul]
  rfl

/-- The value of a series at an element whose image under a matrix representation is a diagonal
matrix with constant entries is computed entrywise in that representation. -/
theorem map_cartanEval_of_map_diagonal (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix d d k⟦X⟧) (b : UhB k C t)
    (c : d → k) (hb : ρ b = Matrix.diagonal fun a => (PowerSeries.C (c a) : k⟦X⟧))
    (P : (Polynomial k)⟦X⟧) :
    ρ (cartanEval k b P) =
      Matrix.diagonal fun a => PowerSeries.map (Polynomial.evalRingHom (c a)) P := by
  rw [map_cartanEval, hb, cartanEval_diagonal]

/-- In a representation in which `H i` is the diagonal matrix with entries `y a i`, the element
`H_γ` of an element `γ` of the root lattice is the diagonal matrix with entries `(γ, y a)`. -/
theorem map_rootH_of_map_H_diagonal (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix d d k⟦X⟧) (y : d → I → ℤ)
    (hH : ∀ i, ρ (H k C t i) = Matrix.diagonal fun a => ((y a i : ℤ) : k⟦X⟧)) (γ : I →₀ ℤ) :
    ρ (rootH k C t γ) =
      Matrix.diagonal fun a => (PowerSeries.C ((C.weight (y a) γ : ℤ) : k) : k⟦X⟧) := by
  rw [rootH_eq_sum_zsmul_H]
  unfold Finsupp.sum
  rw [map_sum]
  ext a b : 1
  rw [Matrix.sum_apply]
  by_cases hab : a = b
  · subst hab
    rw [Matrix.diagonal_apply_eq, CartanDatum.weight, Finsupp.liftAddHom_apply, Finsupp.sum,
      map_intCast, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, hH, Matrix.smul_apply, Matrix.diagonal_apply_eq, zmultiplesHom_apply]
    simp only [smul_eq_mul, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    ring
  · rw [Matrix.diagonal_apply_ne _ hab]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_zsmul, hH, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hab, smul_zero]

/-- In a representation in which `H i` is the diagonal matrix with entries `y a i`, the element
`K_γ` of an element `γ` of the root lattice is the diagonal matrix with entries `q ^ (γ, y a)`,
where `(γ, y a) = ∑ i, γ i * (d i * y a i)` is the value at `γ` of the weight with coordinates
`y a`. -/
theorem map_rootK_of_map_H_diagonal (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix d d k⟦X⟧) (y : d → I → ℤ)
    (hH : ∀ i, ρ (H k C t i) = Matrix.diagonal fun a => ((y a i : ℤ) : k⟦X⟧)) (γ : I →₀ ℤ) :
    ρ (rootK k C t γ : UhB k C t) =
      Matrix.diagonal fun a => ((q k t ^ C.weight (y a) γ : (k⟦X⟧)ˣ) : k⟦X⟧) := by
  rw [rootK_eq_cartanEval, map_cartanEval_of_map_diagonal k C t ρ _ _
    (map_rootH_of_map_H_diagonal k C t ρ y hH γ)]
  refine congrArg _ (funext fun a => ?_)
  rw [map_eval_exp_subst_cartanArg, q_zpow_val]

/-- A product of commuting elements whose images under a matrix representation are diagonal
is sent to the diagonal matrix of the products of the entries. -/
theorem map_noncommProd_of_map_diagonal {ι : Type*} (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix d d k⟦X⟧)
    (s : Finset ι) (f : ι → UhB k C t) (comm : (s : Set ι).Pairwise (Function.onFun Commute f))
    (g : ι → d → k⟦X⟧) (h : ∀ j ∈ s, ρ (f j) = Matrix.diagonal (g j)) :
    ρ (s.noncommProd f comm) = Matrix.diagonal fun a => ∏ j ∈ s, g j a := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons x s hx ih =>
    rw [Finset.noncommProd_cons, map_mul, h x (Finset.mem_cons_self x s),
      ih _ fun j hj => h j (Finset.mem_cons_of_mem hj), Matrix.diagonal_mul_diagonal]
    refine congrArg _ (funext fun a => ?_)
    rw [Finset.prod_cons]

/-- In a representation in which `H i` is the diagonal matrix with entries `y a i`, the monomial
`H^κ` in the Cartan elements `d i • H i` of the simple roots is the diagonal matrix with
entries `∏ i, (d i * y a i) ^ κ i`. -/
theorem map_cartanMonomial_of_map_H_diagonal (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix d d k⟦X⟧)
    (y : d → I → ℤ)
    (hH : ∀ i, ρ (H k C t i) = Matrix.diagonal fun a => ((y a i : ℤ) : k⟦X⟧)) (κ : I →₀ ℕ) :
    ρ (cartanMonomial k C t κ) =
      Matrix.diagonal fun a => κ.prod fun i e => (((C.d i : ℤ) * y a i : ℤ) : k⟦X⟧) ^ e := by
  unfold cartanMonomial
  refine (map_noncommProd_of_map_diagonal k C t ρ κ.support
    (fun j => simpleRootH k C t j ^ κ j) _
    (fun j a => (((C.d j : ℤ) * y a j : ℤ) : k⟦X⟧) ^ κ j) fun j _ => ?_).trans rfl
  rw [map_pow, simpleRootH, map_nsmul, hH, ← Matrix.diagonal_smul, Matrix.diagonal_pow]
  refine congrArg _ (funext fun a => ?_)
  rw [Pi.pow_apply, Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]

/-- In a representation in which `H i` is the diagonal matrix with entries `y a i`, the element
`K i` is the diagonal matrix with entries `q ^ (d i * y a i)`. -/
theorem map_K_of_map_H_diagonal (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix d d k⟦X⟧) (y : d → I → ℤ)
    (hH : ∀ i, ρ (H k C t i) = Matrix.diagonal fun a => ((y a i : ℤ) : k⟦X⟧)) (i : I) :
    ρ (K k C t i : UhB k C t) =
      Matrix.diagonal fun a => ((q k t ^ ((C.d i : ℤ) * y a i) : (k⟦X⟧)ˣ) : k⟦X⟧) := by
  have hH' : ρ (H k C t i) =
      Matrix.diagonal fun a => (PowerSeries.C ((y a i : ℤ) : k) : k⟦X⟧) := by
    rw [hH]
    refine congrArg _ (funext fun a => ?_)
    rw [map_intCast]
  rw [K_eq_cartanEval, map_cartanEval_of_map_diagonal k C t ρ _ _ hH']
  refine congrArg _ (funext fun a => ?_)
  rw [map_eval_exp_subst_cartanArg, q_zpow_val]
  congr 1
  simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, map_mul, map_natCast]
  ring

/-- In a representation in which `H i` is the diagonal matrix with entries `y a i`, the inverse
of `K i` is the diagonal matrix with entries `q ^ (-(d i * y a i))`. -/
theorem map_K_inv_of_map_H_diagonal (ρ : UhB k C t →ₐ[k⟦X⟧] Matrix d d k⟦X⟧) (y : d → I → ℤ)
    (hH : ∀ i, ρ (H k C t i) = Matrix.diagonal fun a => ((y a i : ℤ) : k⟦X⟧)) (i : I) :
    ρ (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
      Matrix.diagonal fun a => ((q k t ^ (-((C.d i : ℤ) * y a i)) : (k⟦X⟧)ˣ) : k⟦X⟧) := by
  have hH' : ρ (H k C t i) =
      Matrix.diagonal fun a => (PowerSeries.C ((y a i : ℤ) : k) : k⟦X⟧) := by
    rw [hH]
    refine congrArg _ (funext fun a => ?_)
    rw [map_intCast]
  rw [K_inv_eq_cartanEval, map_cartanEval_of_map_diagonal k C t ρ _ _ hH']
  refine congrArg _ (funext fun a => ?_)
  have h : (Polynomial.evalRingHom ((y a i : ℤ) : k)).comp Polynomial.C = RingHom.id k := by
    ext c
    simp
  rw [map_exp_subst_neg_cartanArg, h, PowerSeries.map_id, q_zpow_val]
  congr 1
  simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_neg, map_mul, map_natCast,
    map_neg, Polynomial.coe_evalRingHom, Polynomial.eval_X, id_eq]
  ring

end UhB

end QuantumGroup
