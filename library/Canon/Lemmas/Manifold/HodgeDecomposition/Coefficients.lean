/-
The exterior algebra on the coefficients of forms in an orthonormal frame.
-/
import Canon.Lemmas.Analysis.AlternatingExterior
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Fock
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

/-!
# Coefficients of forms in dimension `n`

Forms of all degrees at a point are given by their values on the increasing tuples of a frame,
one number for each set of indices, an element of `FormCoeff.Coeff n`.  The exterior algebra of
the dual of `ℝⁿ` gives these coefficients the product with a one-form, the top coefficient of
the product of two forms, and the pullback along a linear map, which multiplies the top
coefficient by the determinant.  The star is the signed exchange of a set with its complement,
and the top coefficient of `u ∧ star v` is the inner product.

## Main definitions

* `FormCoeff.wedge`, `FormCoeff.contraction`, `FormCoeff.clifford`: the product with a basis
  covector, its adjoint and their difference.
* `FormCoeff.star`, `FormCoeff.starInv`, `FormCoeff.parity`: the star, its inverse and the sign
  of the degree.
* `FormCoeff.wedgeTop`: the top coefficient of a product.
* `FormCoeff.pull`: the pullback along a linear map; `FormCoeff.contDiff_pull`: it is smooth.

## Main results

* `FormCoeff.wedgeTop_wedge_left`: moving a covector to the second factor.
* `FormCoeff.wedgeTop_pull`: the pullback multiplies the top coefficient by the determinant.
* `FormCoeff.contraction_eq`: the contraction is the wedge conjugated by the star.
* `FormCoeff.inner_clifford_add_inner`: the Clifford relations.
-/

open Module Finset
open scoped RealInnerProductSpace

noncomputable section

namespace FormCoeff

variable {n : ℕ}

/-- The coefficients of the forms of all degrees at a point: one for each set of indices. -/
abbrev Coeff (n : ℕ) : Type := EuclideanSpace ℝ (Finset (Fin n))

/-- The sign of putting `a` in its place in `S`, as a real number. -/
def posSign (a : Fin n) (S : Finset (Fin n)) : ℝ := (HodgeRiemann.Coord.placeSign a S : ℝ)

/-- The sign of a place is a power of `-1`. -/
theorem posSign_eq (a : Fin n) (S : Finset (Fin n)) :
    posSign a S = (-1) ^ Finset.card (S.filter (· < a)) := by
  simp [posSign, HodgeRiemann.Coord.placeSign]

/-- The square of the sign of a place is one. -/
theorem posSign_mul_self (a : Fin n) (S : Finset (Fin n)) : posSign a S * posSign a S = 1 := by
  simp [posSign_eq, ← mul_pow]

/-- A linear map of coefficients given on their functions. -/
def ofFunEnd (f : Module.End ℝ (Finset (Fin n) → ℝ)) : Coeff n →L[ℝ] Coeff n :=
  LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℝ (Finset (Fin n) → ℝ)).symm.toLinearMap ∘ₗ f ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Finset (Fin n) → ℝ)).toLinearMap)

/-- The product with the covector of index `a`. -/
def wedge (a : Fin n) : Coeff n →L[ℝ] Coeff n := ofFunEnd (HodgeRiemann.Coord.wedgeOne ℝ a)

/-- The contraction with the vector of index `a`. -/
def contraction (a : Fin n) : Coeff n →L[ℝ] Coeff n :=
  ofFunEnd (HodgeRiemann.Coord.contract ℝ a)

/-- Clifford multiplication by the vector of index `a`: the wedge minus the contraction. -/
def clifford (a : Fin n) : Coeff n →L[ℝ] Coeff n := wedge a - contraction a

/-- The coefficients of a product with a covector. -/
theorem wedge_apply (a : Fin n) (u : Coeff n) (S : Finset (Fin n)) :
    wedge a u S = if a ∈ S then posSign a S * u (S.erase a) else 0 := by
  show HodgeRiemann.Coord.wedgeOne ℝ a u.ofLp S = _
  rw [HodgeRiemann.Coord.wedgeOne_apply]
  simp [posSign, zsmul_eq_mul]

/-- The coefficients of a contraction. -/
theorem contraction_apply (a : Fin n) (u : Coeff n) (S : Finset (Fin n)) :
    contraction a u S = if a ∈ S then 0 else posSign a S * u (insert a S) := by
  show HodgeRiemann.Coord.contract ℝ a u.ofLp S = _
  rw [HodgeRiemann.Coord.contract_apply]
  simp [posSign, zsmul_eq_mul]

/-- The anticommutator of a wedge and a contraction is the Kronecker symbol. -/
theorem wedge_contraction_add (a b : Fin n) (u : Coeff n) :
    wedge a (contraction b u) + contraction b (wedge a u) = if a = b then u else 0 := by
  ext S
  have h := congrFun (LinearMap.congr_fun
    (HodgeRiemann.Coord.wedgeOne_mul_contract (R := ℝ) a b) u.ofLp) S
  by_cases hab : a = b <;> simpa [wedge, contraction, ofFunEnd, hab] using h

/-- Two wedges anticommute. -/
theorem wedge_wedge_add (a b : Fin n) (u : Coeff n) :
    wedge a (wedge b u) + wedge b (wedge a u) = 0 := by
  ext S
  have h := congrFun (LinearMap.congr_fun
    (HodgeRiemann.Coord.wedgeOne_mul_wedgeOne (R := ℝ) a b) u.ofLp) S
  simpa [wedge, ofFunEnd] using h

/-- Two contractions anticommute. -/
theorem contraction_contraction_add (a b : Fin n) (u : Coeff n) :
    contraction a (contraction b u) + contraction b (contraction a u) = 0 := by
  ext S
  have h := congrFun (LinearMap.congr_fun
    (HodgeRiemann.Coord.contract_mul_contract (R := ℝ) a b) u.ofLp) S
  simpa [contraction, ofFunEnd] using h

/-- The contraction is the adjoint of the wedge. -/
theorem inner_wedge_left (a : Fin n) (u v : Coeff n) :
    ⟪wedge a u, v⟫ = ⟪u, contraction a v⟫ := by
  simp only [PiLp.inner_apply, Real.inner_apply, wedge_apply, contraction_apply, mul_ite,
    ite_mul, zero_mul, mul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_ite, Finset.sum_const_zero,
    zero_add]
  refine Finset.sum_bij' (fun S _ => S.erase a) (fun S _ => insert a S) (by simp) (by simp)
    (fun S hS => Finset.insert_erase (by simpa using hS))
    (fun S hS => Finset.erase_insert (by simpa using hS)) fun S hS => ?_
  have ha : a ∈ S := by simpa using hS
  have hp : posSign a (S.erase a) = posSign a S := by
    simp [posSign, HodgeRiemann.Coord.placeSign_erase ha]
  rw [Finset.insert_erase ha, hp]
  ring

/-- Clifford multiplication is skew. -/
theorem inner_clifford_left (a : Fin n) (u v : Coeff n) :
    ⟪clifford a u, v⟫ = -⟪u, clifford a v⟫ := by
  have h : ⟪contraction a u, v⟫ = ⟪u, wedge a v⟫ := by
    rw [real_inner_comm, ← inner_wedge_left, real_inner_comm]
  simp only [clifford, sub_apply, inner_sub_left, inner_sub_right, inner_wedge_left, h]
  ring

/-- **The Clifford relations.** -/
theorem inner_clifford_add_inner (a b : Fin n) (u v : Coeff n) :
    ⟪clifford a u, clifford b v⟫ + ⟪clifford b u, clifford a v⟫ =
      if a = b then 2 * ⟪u, v⟫ else 0 := by
  have h : clifford a (clifford b v) + clifford b (clifford a v) =
      if a = b then (-2 : ℝ) • v else 0 := by
    have h1 := wedge_contraction_add a b v
    have h2 := wedge_contraction_add b a v
    have h3 := wedge_wedge_add a b v
    have h4 := contraction_contraction_add a b v
    simp only [clifford, sub_apply, map_sub]
    by_cases hab : a = b
    · subst hab
      simp only [if_true] at h1 h2 ⊢
      calc _ = (wedge a (wedge a v) + wedge a (wedge a v)) +
            (contraction a (contraction a v) + contraction a (contraction a v)) -
            (wedge a (contraction a v) + contraction a (wedge a v)) -
            (wedge a (contraction a v) + contraction a (wedge a v)) := by abel
        _ = _ := by rw [h1, h3, h4]; module
    · rw [if_neg hab] at h1 ⊢
      rw [if_neg (Ne.symm hab)] at h2
      calc _ = (wedge a (wedge b v) + wedge b (wedge a v)) +
            (contraction a (contraction b v) + contraction b (contraction a v)) -
            (wedge a (contraction b v) + contraction b (wedge a v)) -
            (wedge b (contraction a v) + contraction a (wedge b v)) := by abel
        _ = _ := by rw [h1, h2, h3, h4]; module
  rw [inner_clifford_left, inner_clifford_left b, ← neg_add, ← inner_add_right, h]
  split_ifs <;> simp [real_inner_smul_right]

/-- The sign of the shuffle that sorts `S` followed by a set `T` disjoint from it. -/
def shuffleSign (S T : Finset (Fin n)) : ℝ := ∏ a ∈ S, posSign a T

/-- The sign of a set followed by its complement. -/
def starSign (S : Finset (Fin n)) : ℝ := shuffleSign S Sᶜ

/-- The square of the sign of a set is one. -/
theorem starSign_mul_self (S : Finset (Fin n)) : starSign S * starSign S = 1 := by
  simp [starSign, shuffleSign, ← Finset.prod_mul_distrib, posSign_mul_self]

/-- The two orders of a set and its complement differ by the sign of the product of the degrees. -/
theorem starSign_mul_starSign_compl (S : Finset (Fin n)) :
    starSign S * starSign Sᶜ = (-1) ^ (S.card * Sᶜ.card) := by
  simp only [starSign, shuffleSign, compl_compl, posSign_eq, Finset.prod_pow_eq_pow_sum,
    ← pow_add]
  congr 1
  have h : ∑ a ∈ Sᶜ, Finset.card (S.filter (· < a)) = ∑ a ∈ S, Finset.card (Sᶜ.filter (a < ·)) := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [h, ← Finset.sum_add_distrib, Finset.sum_const_nat fun a ha => ?_]
  have hd : Disjoint (Sᶜ.filter (· < a)) (Sᶜ.filter (a < ·)) :=
    Finset.disjoint_filter.2 fun x _ h1 h2 => lt_asymm h1 h2
  rw [← Finset.card_union_of_disjoint hd, ← Finset.filter_or]
  refine congrArg _ (Finset.filter_true_of_mem fun x hx => ?_)
  exact lt_or_gt_of_ne fun hxa => Finset.mem_compl.1 hx (hxa ▸ ha)

/-- A signed permutation of the coefficients. -/
def signedReindex (σ : Finset (Fin n) → ℝ) (e : Finset (Fin n) → Finset (Fin n)) :
    Coeff n →L[ℝ] Coeff n :=
  ofFunEnd
    { toFun := fun u S => σ S * u (e S)
      map_add' := fun u v => funext fun S => mul_add _ _ _
      map_smul' := fun c u => funext fun S => by simp [mul_left_comm] }

/-- The star of the coefficients. -/
def star : Coeff n →L[ℝ] Coeff n := signedReindex (fun S => starSign Sᶜ) (·ᶜ)

/-- The inverse of the star. -/
def starInv : Coeff n →L[ℝ] Coeff n := signedReindex starSign (·ᶜ)

/-- The sign of the degree. -/
def parity : Coeff n →L[ℝ] Coeff n := signedReindex (fun S => (-1) ^ S.card) id

/-- The coefficients of the star. -/
theorem star_apply (u : Coeff n) (S : Finset (Fin n)) : star u S = starSign Sᶜ * u Sᶜ := rfl

/-- The coefficients of the inverse of the star. -/
theorem starInv_apply (u : Coeff n) (S : Finset (Fin n)) : starInv u S = starSign S * u Sᶜ := rfl

/-- The coefficients of the sign of the degree. -/
theorem parity_apply (u : Coeff n) (S : Finset (Fin n)) : parity u S = (-1) ^ S.card * u S := rfl

/-- The star is inverted by `FormCoeff.starInv`. -/
theorem starInv_star (u : Coeff n) : starInv (star u) = u := by
  ext S
  simp [starInv_apply, star_apply, ← mul_assoc, starSign_mul_self]

/-- The top coefficient of the product of two forms. -/
def wedgeTop (u v : Coeff n) : ℝ := ∑ S, starSign S * (u S * v Sᶜ)

/-- The top coefficient of a product is a pairing with the inverse star. -/
theorem wedgeTop_eq_inner (u v : Coeff n) : wedgeTop u v = ⟪u, starInv v⟫ := by
  simp only [wedgeTop, PiLp.inner_apply, Real.inner_apply, starInv_apply]
  exact Finset.sum_congr rfl fun S _ => by ring

/-- The top coefficient of `u ∧ star v` is the inner product. -/
theorem wedgeTop_star (u v : Coeff n) : wedgeTop u (star v) = ⟪u, v⟫ := by
  rw [wedgeTop_eq_inner, starInv_star]

/-- The sign of the degree is symmetric. -/
theorem inner_parity_left (u v : Coeff n) : ⟪parity u, v⟫ = ⟪u, parity v⟫ := by
  simp only [PiLp.inner_apply, Real.inner_apply, parity_apply]
  exact Finset.sum_congr rfl fun S _ => by ring

/-- The standard basis of `ℝⁿ`. -/
abbrev stdBasis (n : ℕ) : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

/-- The exterior algebra of the dual of `ℝⁿ`. -/
abbrev FormAlgebra (n : ℕ) : Type :=
  _root_.ExteriorAlgebra ℝ (Module.Dual ℝ (EuclideanSpace ℝ (Fin n)))

/-- The standard covector of index `a`. -/
def covector (a : Fin n) : Module.Dual ℝ (EuclideanSpace ℝ (Fin n)) :=
  ExteriorAlgebra.dualWBasis (LinearEquiv.refl ℝ (Module.Dual ℝ (EuclideanSpace ℝ (Fin n))))
      (stdBasis n) a

/-- The monomial of a set of indices. -/
def monomial (S : Finset (Fin n)) : FormAlgebra n :=
  (ExteriorAlgebra.dualWBasis (LinearEquiv.refl ℝ (Module.Dual ℝ (EuclideanSpace ℝ (Fin n))))
      (stdBasis n)).ExteriorAlgebra S

/-- The coefficients of an element of the exterior algebra. -/
def algCoeff : FormAlgebra n →ₗ[ℝ] Coeff n :=
  (WithLp.linearEquiv 2 ℝ (Finset (Fin n) → ℝ)).symm.toLinearMap ∘ₗ
    ((ExteriorAlgebra.dualWBasis (LinearEquiv.refl ℝ (Module.Dual ℝ (EuclideanSpace ℝ (Fin n))))
      (stdBasis n)).ExteriorAlgebra).equivFun.toLinearMap

/-- The element with given coefficients. -/
def ofCoeff : Coeff n →ₗ[ℝ] FormAlgebra n where
  toFun u := ∑ S, u S • monomial S
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c u := by simp [Finset.smul_sum, smul_smul]

/-- The values of an element of the exterior algebra as forms. -/
abbrev forms (w : FormAlgebra n) : (q : ℕ) → (EuclideanSpace ℝ (Fin n)) [⋀^Fin q]→L[ℝ] ℝ :=
  ExteriorAlgebra.toForms (LinearEquiv.refl ℝ (Module.Dual ℝ (EuclideanSpace ℝ (Fin n)))) w

/-- The increasing enumeration of a set of indices. -/
def enum (S : Finset (Fin n)) : Fin S.card → Fin n := S.orderEmbOfFin rfl

/-- The coefficients of a family of forms on `ℝⁿ`. -/
def formCoeff (η : (q : ℕ) → (EuclideanSpace ℝ (Fin n)) [⋀^Fin q]→L[ℝ] ℝ) : Coeff n :=
  WithLp.toLp 2 fun S => η S.card (stdBasis n ∘ enum S)

/-- The enumeration of a set may use any name of its size. -/
theorem apply_enum {V X : Type*} {S : Finset (Fin n)} {k : ℕ} (h : S.card = k)
    (η : (q : ℕ) → (Fin q → X) → V) (b : Fin n → X) :
    η S.card (b ∘ enum S) = η k (b ∘ S.orderEmbOfFin h) := by
  subst h
  rfl

/-- The coefficient of a set in a given degree. -/
theorem formCoeff_apply {S : Finset (Fin n)} {k : ℕ} (h : S.card = k)
    (η : (q : ℕ) → (EuclideanSpace ℝ (Fin n)) [⋀^Fin q]→L[ℝ] ℝ) :
    formCoeff η S = η k (stdBasis n ∘ S.orderEmbOfFin h) :=
  apply_enum h (fun q v => η q v) (stdBasis n)

/-- The monomials have the coefficients of a basis vector. -/
theorem algCoeff_monomial (S : Finset (Fin n)) :
    algCoeff (monomial S) = EuclideanSpace.single S 1 := by
  ext T
  simp [algCoeff, monomial, Finsupp.single_apply, eq_comm]

/-- The coefficients of the element with given coefficients. -/
theorem algCoeff_ofCoeff (u : Coeff n) : algCoeff (ofCoeff u) = u := by
  ext T
  simp [ofCoeff, map_sum, algCoeff_monomial, Pi.single_apply]

/-- The element with the coefficients of a given one. -/
theorem ofCoeff_algCoeff (w : FormAlgebra n) : ofCoeff (algCoeff w) = w :=
  (ExteriorAlgebra.dualWBasis (LinearEquiv.refl ℝ (Module.Dual ℝ (EuclideanSpace ℝ (Fin n))))
    (stdBasis n)).ExteriorAlgebra.sum_repr w

/-- The coefficients of an element are the values of its forms on increasing tuples. -/
theorem formCoeff_forms (w : FormAlgebra n) : formCoeff (forms w) = algCoeff w := by
  set e := LinearEquiv.refl ℝ (Module.Dual ℝ (EuclideanSpace ℝ (Fin n)))
  have h : ExteriorAlgebra.ofForms e (stdBasis n) (forms w) = w :=
    (ExteriorAlgebra.formsEquiv e (stdBasis n)).left_inv w
  have h2 : ofCoeff (formCoeff (forms w)) = ExteriorAlgebra.ofForms e (stdBasis n) (forms w) := by
    simp only [ofCoeff, LinearMap.coe_mk, AddHom.coe_mk, ExteriorAlgebra.ofForms]
    exact Finset.sum_congr rfl fun S _ => rfl
  rw [← algCoeff_ofCoeff (formCoeff (forms w)), h2, h]

/-- The element with the coefficients of a family of forms has these forms. -/
theorem forms_ofCoeff (η : (q : ℕ) → (EuclideanSpace ℝ (Fin n)) [⋀^Fin q]→L[ℝ] ℝ) :
    forms (ofCoeff (formCoeff η)) = η :=
  ExteriorAlgebra.toForms_ofForms (LinearEquiv.refl ℝ (Module.Dual ℝ (EuclideanSpace ℝ (Fin n))))
      (stdBasis n) η

/-- A covector on a basis vector. -/
theorem covector_basis (a b : Fin n) : covector a (stdBasis n b) = if a = b then 1 else 0 :=
  ExteriorAlgebra.apply_dualWBasis (LinearEquiv.refl ℝ (Module.Dual ℝ (EuclideanSpace ℝ (Fin n))))
      (stdBasis n) a b

/-- The number of entries of an increasing enumeration below one of them. -/
theorem card_filter_lt_orderEmbOfFin {S : Finset (Fin n)} {k : ℕ} (h : S.card = k) (p : Fin k) :
    Finset.card (S.filter (· < S.orderEmbOfFin h p)) = p := by
  have he : S.filter (· < S.orderEmbOfFin h p) =
      (Finset.Iio p).map (S.orderEmbOfFin h).toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hx, hlt⟩
      obtain ⟨q, rfl⟩ : x ∈ Set.range (S.orderEmbOfFin h) := by
        rw [Finset.range_orderEmbOfFin]
        exact hx
      exact ⟨q, (S.orderEmbOfFin h).lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨S.orderEmbOfFin_mem h q, (S.orderEmbOfFin h).lt_iff_lt.2 hq⟩
  rw [he, Finset.card_map, Fin.card_Iio]

/-- The alternating sum over the entries of an increasing enumeration as a sum over the set. -/
theorem sum_neg_one_pow_removeNth {S : Finset (Fin n)} {k : ℕ} (h : S.card = k + 1)
    (G : Fin n → (Fin k → Fin n) → ℝ) :
    ∑ p : Fin (k + 1), (-1 : ℝ) ^ (p : ℕ) *
        G (S.orderEmbOfFin h p) (p.removeNth (S.orderEmbOfFin h)) =
      ∑ a, if ha : a ∈ S then posSign a S *
        G a ((S.erase a).orderEmbOfFin (by rw [Finset.card_erase_of_mem ha, h]; rfl)) else 0 := by
  refine Fintype.sum_of_injective _ (S.orderEmbOfFin h).injective _ _ (fun a ha => ?_) fun p => ?_
  · rw [dif_neg]
    intro h'
    exact ha (by rw [Finset.range_orderEmbOfFin]; exact h')
  · rw [dif_pos (S.orderEmbOfFin_mem h p), posSign_eq, card_filter_lt_orderEmbOfFin]
    congr 2
    refine Finset.orderEmbOfFin_unique _ (fun q => Finset.mem_erase.2 ⟨?_, ?_⟩) ?_
    · exact fun he => p.succAbove_ne q ((S.orderEmbOfFin h).injective he)
    · exact S.orderEmbOfFin_mem h _
    · exact (S.orderEmbOfFin h).strictMono.comp p.strictMono_succAbove

/-- Left multiplication by a covector is the wedge on coefficients. -/
theorem algCoeff_covector_mul (a : Fin n) (w : FormAlgebra n) :
    algCoeff (ExteriorAlgebra.ι ℝ (covector a) * w) = wedge a (algCoeff w) := by
  ext S
  rw [← formCoeff_forms, wedge_apply, ← formCoeff_forms]
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · have ha : a ∉ S := by simp [Finset.card_eq_zero.1 h0]
    rw [formCoeff_apply h0, forms, ExteriorAlgebra.toForms_ι_mul_zero, if_neg ha]
    rfl
  · obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 := ⟨S.card - 1, by omega⟩
    rw [formCoeff_apply hk, forms, ExteriorAlgebra.toForms_ι_mul_apply]
    refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) ((sum_neg_one_pow_removeNth hk
      fun i f => covector a (stdBasis n i) * forms w k (stdBasis n ∘ f)).trans ?_)
    · rw [mul_assoc]
      rfl
    rw [Finset.sum_eq_single a (fun b _ hb => by
      simp only [covector_basis, if_neg (Ne.symm hb), zero_mul, mul_zero, dite_eq_ite, ite_self])
      fun h => absurd (Finset.mem_univ a) h]
    split_ifs with ha
    · rw [covector_basis, if_pos rfl, one_mul, formCoeff_apply]
    · rfl

/-- The monomial of a set is the covector of a smaller index times that of the rest. -/
theorem monomial_insert {a : Fin n} {S : Finset (Fin n)} (h : ∀ x ∈ S, a < x) :
    monomial (insert a S) = ExteriorAlgebra.ι ℝ (covector a) * monomial S := by
  have ha : a ∉ S := fun h' => lt_irrefl a (h a h')
  have hp : posSign a (insert a S) = 1 := by
    rw [posSign_eq, Finset.filter_false_of_mem fun x hx => ?_]
    · simp
    · rcases Finset.mem_insert.1 hx with rfl | hx
      exacts [lt_irrefl _, (h x hx).le.not_gt]
  rw [← ofCoeff_algCoeff (ExteriorAlgebra.ι ℝ (covector a) * monomial S), algCoeff_covector_mul,
    algCoeff_monomial]
  have hs : wedge a (EuclideanSpace.single S (1 : ℝ)) = EuclideanSpace.single (insert a S) 1 := by
    ext T
    rw [wedge_apply, PiLp.single_apply, PiLp.single_apply]
    by_cases hT : T = insert a S
    · subst hT
      simp [hp, ha]
    · rw [if_neg hT]
      refine ite_eq_right_iff.2 fun haT => ?_
      rw [if_neg fun he => hT (by rw [← he, Finset.insert_erase haT]), mul_zero]
  rw [hs, ← algCoeff_monomial, ofCoeff_algCoeff]

/-- The monomial of the empty set is one. -/
theorem monomial_empty : monomial (∅ : Finset (Fin n)) = 1 := by
  rw [monomial, ExteriorAlgebra.basis_apply_ofCard _ (Finset.card_empty)]
  exact ExteriorAlgebra.ιMulti_zero_apply _

/-- The coefficients of a monomial times an element. -/
theorem algCoeff_monomial_mul (S : Finset (Fin n)) (w : FormAlgebra n) (U : Finset (Fin n)) :
    algCoeff (monomial S * w) U =
      if S ⊆ U then shuffleSign S (U \ S) * algCoeff w (U \ S) else 0 := by
  induction S using Finset.induction_on_min generalizing U with
  | empty => simp [monomial_empty, shuffleSign]
  | insert a S h ih =>
    have ha : a ∉ S := fun h' => lt_irrefl a (h a h')
    rw [monomial_insert h, mul_assoc, algCoeff_covector_mul, wedge_apply]
    by_cases haU : a ∈ U
    swap
    · rw [if_neg haU, if_neg fun hs => haU (hs (Finset.mem_insert_self a S))]
    rw [if_pos haU, ih (U.erase a)]
    have hiff : S ⊆ U.erase a ↔ insert a S ⊆ U := by
      rw [Finset.subset_erase, Finset.insert_subset_iff]
      exact ⟨fun hh => ⟨haU, hh.1⟩, fun hh => ⟨hh.2, ha⟩⟩
    by_cases hS : insert a S ⊆ U
    · rw [if_pos hS, if_pos (hiff.2 hS)]
      have hd : U.erase a \ S = U \ insert a S := by ext x; simp; tauto
      have hp : posSign a U = posSign a (U \ insert a S) := by
        rw [posSign_eq, posSign_eq]
        refine congrArg _ (congrArg Finset.card ?_)
        ext x
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, not_or]
        exact ⟨fun hx => ⟨⟨hx.1, hx.2.ne, fun hxS => lt_asymm hx.2 (h x hxS)⟩, hx.2⟩,
          fun hx => ⟨hx.1.1, hx.2⟩⟩
      rw [hd, hp, shuffleSign, shuffleSign, Finset.prod_insert ha, mul_assoc]
    · rw [if_neg hS, if_neg fun hh => hS (hiff.1 hh), mul_zero]

/-- The top coefficient of a product in the algebra. -/
theorem algCoeff_mul_univ (u v : Coeff n) :
    algCoeff (ofCoeff u * ofCoeff v) Finset.univ = wedgeTop u v := by
  rw [show ofCoeff u = ∑ S, u S • monomial S from rfl, Finset.sum_mul, map_sum]
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [smul_mul_assoc, map_smul, PiLp.smul_apply, smul_eq_mul, algCoeff_monomial_mul,
    if_pos (Finset.subset_univ _), ← Finset.compl_eq_univ_sdiff, algCoeff_ofCoeff]
  rw [starSign]
  ring

/-- A covector moves past an element at the price of the sign of its degree. -/
theorem ι_mul_eq_involute_mul (c : Module.Dual ℝ (EuclideanSpace ℝ (Fin n))) (w : FormAlgebra n) :
    ExteriorAlgebra.ι ℝ c * w = CliffordAlgebra.involute w * ExteriorAlgebra.ι ℝ c := by
  induction w using CliffordAlgebra.left_induction with
  | algebraMap r => rw [AlgHom.commutes, ← Algebra.commutes]
  | add x y hx hy => rw [map_add, mul_add, add_mul, hx, hy]
  | ι_mul x m hx =>
    have hswap : ExteriorAlgebra.ι ℝ c * ExteriorAlgebra.ι ℝ m =
        -(ExteriorAlgebra.ι ℝ m * ExteriorAlgebra.ι ℝ c) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap c m)
    rw [map_mul, CliffordAlgebra.involute_ι]
    calc ExteriorAlgebra.ι ℝ c * (ExteriorAlgebra.ι ℝ m * x)
        = -(ExteriorAlgebra.ι ℝ m * (ExteriorAlgebra.ι ℝ c * x)) := by
          rw [← mul_assoc, hswap, neg_mul, mul_assoc]
      _ = _ := by rw [hx]; simp [mul_assoc, neg_mul]

/-- The involution multiplies a monomial by the sign of its degree. -/
theorem involute_monomial (S : Finset (Fin n)) :
    CliffordAlgebra.involute (monomial S) = (-1 : ℝ) ^ S.card • monomial S := by
  induction S using Finset.induction_on_min with
  | empty =>
    rw [monomial_empty, Finset.card_empty, pow_zero, one_smul]
    exact map_one CliffordAlgebra.involute
  | insert a S h ih =>
    have ha : a ∉ S := fun h' => lt_irrefl a (h a h')
    rw [monomial_insert h, map_mul, ih, Finset.card_insert_of_notMem ha]
    rw [show CliffordAlgebra.involute (ExteriorAlgebra.ι ℝ (covector a)) =
      -ExteriorAlgebra.ι ℝ (covector a) from CliffordAlgebra.involute_ι _]
    rw [mul_smul_comm, neg_mul, smul_neg, pow_succ, mul_neg_one, neg_smul]

/-- The involution is the sign of the degree on coefficients. -/
theorem ofCoeff_parity (u : Coeff n) :
    ofCoeff (parity u) = CliffordAlgebra.involute (ofCoeff u) := by
  show ∑ S, parity u S • monomial S = CliffordAlgebra.involute (∑ S, u S • monomial S)
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_smul, involute_monomial, parity_apply, smul_smul, mul_comm]

/-- The wedge is the product with a covector. -/
theorem ofCoeff_wedge (a : Fin n) (u : Coeff n) :
    ofCoeff (wedge a u) = ExteriorAlgebra.ι ℝ (covector a) * ofCoeff u := by
  rw [← ofCoeff_algCoeff (ExteriorAlgebra.ι ℝ (covector a) * ofCoeff u), algCoeff_covector_mul,
    algCoeff_ofCoeff]

/-- **A covector moves from one factor of the top coefficient to the other.** -/
theorem wedgeTop_wedge_left (a : Fin n) (u v : Coeff n) :
    wedgeTop (wedge a u) v = wedgeTop (parity u) (wedge a v) := by
  rw [← algCoeff_mul_univ, ← algCoeff_mul_univ, ofCoeff_wedge, ofCoeff_wedge, ofCoeff_parity,
    ι_mul_eq_involute_mul, mul_assoc]

/-- **The contraction is the wedge conjugated by the star.** -/
theorem contraction_eq (a : Fin n) (v : Coeff n) :
    contraction a v = parity (starInv (wedge a (star v))) :=
  ext_inner_left ℝ fun u => by
    rw [← inner_wedge_left, ← wedgeTop_star, wedgeTop_wedge_left, wedgeTop_eq_inner,
      inner_parity_left]

/-- The pullback of coefficients along a linear map. -/
def pull (L : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n))) : Coeff n →L[ℝ] Coeff n
    :=
  LinearMap.toContinuousLinearMap
    (algCoeff ∘ₗ (ExteriorAlgebra.map L.toLinearMap.dualMap).toLinearMap ∘ₗ ofCoeff)

/-- The forms of a pulled back element. -/
theorem forms_map (L : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n))) (w : FormAlgebra
    n) (q : ℕ) :
    forms (ExteriorAlgebra.map L.toLinearMap.dualMap w) q =
      (forms w q).compContinuousLinearMap L :=
  ContinuousAlternatingMap.ext fun v => ExteriorAlgebra.toForms_map_dualMap L w q v

/-- The coefficients of pulled back forms. -/
theorem formCoeff_comp (L : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n))) (η : (q :
    ℕ) → (EuclideanSpace ℝ (Fin n)) [⋀^Fin q]→L[ℝ] ℝ) :
    formCoeff (fun q => (η q).compContinuousLinearMap L) = pull L (formCoeff η) := by
  show _ = algCoeff (ExteriorAlgebra.map L.toLinearMap.dualMap (ofCoeff (formCoeff η)))
  rw [← formCoeff_forms]
  refine congrArg formCoeff (funext fun q => ?_)
  rw [forms_map, forms_ofCoeff]

/-- The pullbacks compose. -/
theorem pull_pull (L L' : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n))) (u : Coeff n)
    : pull L' (pull L u) = pull (L.comp L') u := by
  obtain ⟨η, rfl⟩ : ∃ η, formCoeff η = u :=
    ⟨forms (ofCoeff u), by rw [formCoeff_forms, algCoeff_ofCoeff]⟩
  rw [← formCoeff_comp, ← formCoeff_comp, ← formCoeff_comp]
  rfl

/-- The pullback along the identity. -/
theorem pull_id (u : Coeff n) : pull (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) u = u :=
    by
  obtain ⟨η, rfl⟩ : ∃ η, formCoeff η = u :=
    ⟨forms (ofCoeff u), by rw [formCoeff_forms, algCoeff_ofCoeff]⟩
  rw [← formCoeff_comp]
  rfl

/-- The family of forms with given coefficients has these coefficients. -/
theorem formCoeff_forms_ofCoeff (u : Coeff n) : formCoeff (forms (ofCoeff u)) = u := by
  rw [formCoeff_forms, algCoeff_ofCoeff]

/-- The pullback depends smoothly on the linear map. -/
theorem contDiff_pull : ContDiff ℝ (⊤ : ℕ∞) (pull : ((EuclideanSpace ℝ (Fin n)) →L[ℝ]
    (EuclideanSpace ℝ (Fin n))) → Coeff n →L[ℝ] Coeff n) := by
  refine contDiff_clm_apply_iff.2 fun u => contDiff_euclidean.2 fun S => ?_
  set f := (forms (ofCoeff u) S.card).toContinuousMultilinearMap
  have h : (fun L : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)) => pull L u S) =
      fun L => f fun i => L (stdBasis n (enum S i)) := funext fun L => by
    conv_lhs => rw [← formCoeff_forms_ofCoeff u, ← formCoeff_comp]
    rfl
  rw [h]
  exact f.contDiff.comp (contDiff_pi.2 fun i =>
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) (stdBasis n (enum S i))).contDiff)

/-- The pullback of a covector times a form. -/
theorem pull_wedge (L : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n))) (i : Fin n) (u
    : Coeff n) :
    pull L (wedge i u) = ∑ k, L (stdBasis n k) i • wedge k (pull L u) := by
  have hc : L.toLinearMap.dualMap (covector i) =
      ∑ k, L (stdBasis n k) i • covector k := by
    refine (stdBasis n).ext fun j => ?_
    rw [LinearMap.dualMap_apply]
    conv_lhs => rw [← (stdBasis n).sum_repr (L.toLinearMap (stdBasis n j))]
    simp only [map_sum, map_smul, covector_basis, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp
  show algCoeff (ExteriorAlgebra.map L.toLinearMap.dualMap (ofCoeff (wedge i u))) = _
  rw [ofCoeff_wedge, map_mul, ExteriorAlgebra.map_apply_ι, hc, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_mul_assoc, map_smul]
  refine congrArg _ ((congrArg algCoeff (congrArg (ExteriorAlgebra.ι ℝ (covector k) * ·)
    (ofCoeff_algCoeff _).symm)).trans (algCoeff_covector_mul k _) |>.trans ?_)
  rw [algCoeff_ofCoeff]
  rfl

/-- The pullback keeps the degree. -/
theorem pull_parity (L : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n))) (u : Coeff n)
    :
    pull L (parity u) = parity (pull L u) := by
  set φ := ExteriorAlgebra.map L.toLinearMap.dualMap
  have h : φ.comp CliffordAlgebra.involute = CliffordAlgebra.involute.comp φ :=
    ExteriorAlgebra.hom_ext (LinearMap.ext fun c => by
      have hi : ∀ d : Module.Dual ℝ (EuclideanSpace ℝ (Fin n)),
          CliffordAlgebra.involute (ExteriorAlgebra.ι ℝ d) = -ExteriorAlgebra.ι ℝ d :=
        fun d => CliffordAlgebra.involute_ι d
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, hi, map_neg,
        ExteriorAlgebra.map_apply_ι, φ])
  show algCoeff (φ (ofCoeff (parity u))) = _
  rw [ofCoeff_parity, ← AlgHom.comp_apply φ, h, AlgHom.comp_apply]
  conv_lhs => rw [← ofCoeff_algCoeff (φ (ofCoeff u)), ← ofCoeff_parity, algCoeff_ofCoeff]
  rfl

/-- **A pullback multiplies the top coefficient of a product by the determinant.** -/
theorem wedgeTop_pull (L : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n))) (u v : Coeff
    n) :
    wedgeTop (pull L u) (pull L v) = L.det * wedgeTop u v := by
  set φ := ExteriorAlgebra.map L.toLinearMap.dualMap
  have h : ∀ x : Coeff n, ofCoeff (pull L x) = φ (ofCoeff x) := fun x => ofCoeff_algCoeff _
  rw [← algCoeff_mul_univ, ← algCoeff_mul_univ, h, h, ← map_mul, ← formCoeff_forms,
    ← formCoeff_forms, formCoeff_apply (Finset.card_fin n), formCoeff_apply (Finset.card_fin n),
    forms_map]
  set f := (forms (ofCoeff u * ofCoeff v) n).toAlternatingMap
  have hid : ⇑((Finset.univ : Finset (Fin n)).orderEmbOfFin (Finset.card_fin n)) = id :=
    (Finset.orderEmbOfFin_unique _ (fun x => Finset.mem_univ x) strictMono_id).symm
  rw [hid]
  show f (L.toLinearMap ∘ stdBasis n) = L.det * f (stdBasis n)
  rw [f.eq_smul_basis_det (stdBasis n)]
  simp only [AlternatingMap.smul_apply, smul_eq_mul, Basis.det_comp, Basis.det_self, mul_one]
  exact mul_comm _ _

end FormCoeff
