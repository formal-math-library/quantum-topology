import Canon.Lemmas.Links3.Proofs.QuantumGroup.HalfHom
import Canon.Lemmas.QuantumGroup.WeightForm
import Canon.Other.Proofs.Lemmas.QuantumGroup.HalfAlgebra.Pairing

/-!
# Lusztig's form on the algebra presented by the quantum Serre relations

`lusztigAlgebraEquiv` is the isomorphism of the algebra of the proofs, at the parameter `q` of
`ℚ(q)`, with Lusztig's algebra `f`. Lusztig's form on `f` and the form
`Canon.RootDatum.TriangularModel.Pos.pairing` have skew derivations with inverse twists as their
adjoints of multiplication, so on elements of degree `ν` they agree up to a factor that depends on
`ν` and the reversal of products in one of the variables.

## Main results

* `form_lusztigAlgebraEquiv`: the two forms.
* `map_degreePart_lusztigAlgebraEquiv`: the weight spaces.
* `isNondegenerateAt_generic`: the form of the proofs is nondegenerate in every degree.
-/

noncomputable section

namespace Published3.Links.RootDatum

open _root_.QuantumGroup Canon.RootDatum.TriangularModel Finsupp

variable {I : Type*} (D : Canon.CartanDatum I)

/-- The twist by `-α_i` corresponds to the twist `τ_i` of Lusztig's algebra. -/
private theorem lusztigAlgebraEquiv_twist (i : I) (x : Pos D (genericParameter ℚ)) :
    lusztigAlgebraEquiv D (Or.inl rfl) (Pos.twist D _ (-single i 1) x) =
      LusztigAlgebraB.twist (cartanDatum D) i (lusztigAlgebraEquiv D (Or.inl rfl) x) := by
  refine AlgHom.congr_fun (φ₁ := (lusztigAlgebraEquiv D (Or.inl rfl)).toAlgHom.comp
    (Pos.twist D _ (-single i 1))) (φ₂ := (LusztigAlgebraB.twist (cartanDatum D) i).comp
      (lusztigAlgebraEquiv D (Or.inl rfl)).toAlgHom) (Pos.hom_ext fun l => ?_) x
  change lusztigAlgebraEquiv D (Or.inl rfl) (Pos.twist D _ (-single i 1) (theta D _ l)) =
    LusztigAlgebraB.twist (cartanDatum D) i (lusztigAlgebraEquiv D (Or.inl rfl) (theta D _ l))
  rw [Pos.twist_theta, map_smul, lusztigAlgebraEquiv_theta, LusztigAlgebraB.twist_theta,
    Units.val_zpow_eq_zpow_val]
  simp [Canon.CartanDatum.dot, CartanDatum.pairing]

/-- Lusztig's skew derivation `_i r` is the right skew derivation of the proofs followed by the
twist by `-α_i`. -/
theorem der_lusztigAlgebraEquiv (i : I) (x : Pos D (genericParameter ℚ)) :
    LusztigAlgebraB.der (cartanDatum D) i (lusztigAlgebraEquiv D (Or.inl rfl) x) =
      lusztigAlgebraEquiv D (Or.inl rfl)
        (Pos.twist D _ (-single i 1) (Pos.rightDeriv D _ i x)) := by
  classical
  induction x using Pos.induction with
  | algebraMap r =>
    rw [Pos.rightDeriv_algebraMap, map_zero, map_zero, AlgEquiv.commutes,
      Algebra.algebraMap_eq_smul_one, map_smul, LusztigAlgebraB.der_one, smul_zero]
  | theta l =>
    rw [lusztigAlgebraEquiv_theta, LusztigAlgebraB.der_theta, Pos.rightDeriv_theta]
    split_ifs <;> simp
  | mul a b ha hb =>
    rw [map_mul, LusztigAlgebraB.der_mul, ha, hb, Pos.rightDeriv_mul, map_add, map_add, map_mul,
      map_mul, map_mul, map_mul, Pos.twist_twist, neg_add_cancel, Pos.twist_zero,
      lusztigAlgebraEquiv_twist D i a, add_comm]
  | add a b ha hb => simp only [map_add, ha, hb]

/-! ### Factors that depend on the degree -/

/-- The product of the `a i ^ n i` over a degree `ν = ∑ n i α_i`. -/
def degreePow (a : I → RatFunc ℚ) (ν : I →₀ ℤ) : RatFunc ℚ := ν.prod fun i n => a i ^ n

theorem degreePow_single_add {a : I → RatFunc ℚ} (ha : ∀ i, a i ≠ 0) (i : I) (ν : I →₀ ℤ) :
    degreePow a (single i 1 + ν) = a i * degreePow a ν := by
  classical
  rw [degreePow, Finsupp.prod_add_index (fun j _ => zpow_zero _)
    (fun j _ m n => zpow_add₀ (ha j) m n), Finsupp.prod_single_index (zpow_zero _), zpow_one]
  rfl

/-- Half of the norm `(ν, ν)` of a degree, when a simple root is added. -/
theorem form_single_add_div_two (i : I) (ν : I →₀ ℤ) :
    D.form (single i 1 + ν) (single i 1 + ν) / 2 =
      D.form ν ν / 2 + (D.d i + D.form (single i 1) ν) := by
  have h : D.form (single i 1 + ν) (single i 1 + ν) =
      D.form ν ν + 2 * (D.d i + D.form (single i 1) ν) := by
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, D.form_comm ν (single i 1),
      D.form_single, D.dot_self]
    ring
  rw [h, Int.add_mul_ediv_left _ _ two_ne_zero]

theorem inv_sub_self_ne_zero (i : I) :
    ((RatFunc.X : RatFunc ℚ) ^ D.d i)⁻¹ - RatFunc.X ^ D.d i ≠ 0 := by
  have hX : (RatFunc.X : RatFunc ℚ) ^ D.d i ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  refine fun h0 => LusztigFree.one_sub_sq_ne_zero (cartanDatum D) i ?_
  change 1 - ((RatFunc.X : RatFunc ℚ) ^ D.d i) ^ 2 = 0
  linear_combination (RatFunc.X : RatFunc ℚ) ^ D.d i * h0 - mul_inv_cancel₀ hX

/-- The factor `q ^ (-(ν, ν) / 2) ∏ (q_i⁻¹ - q_i) ^ (-n_i)` between the two forms in degree
`ν = ∑ n_i α_i`. -/
def formScalar (ν : I →₀ ℤ) : RatFunc ℚ :=
  RatFunc.X ^ (-(D.form ν ν / 2)) *
    (degreePow (fun i => ((RatFunc.X : RatFunc ℚ) ^ D.d i)⁻¹ - RatFunc.X ^ D.d i) ν)⁻¹

theorem formScalar_ne_zero (ν : I →₀ ℤ) : formScalar D ν ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ RatFunc.X_ne_zero) (inv_ne_zero
    (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (inv_sub_self_ne_zero D i)))

private theorem formScalar_single_add (i : I) (ν : I →₀ ℤ) :
    formScalar D (single i 1 + ν) = (1 - ((RatFunc.X : RatFunc ℚ) ^ D.d i) ^ 2)⁻¹ *
      (RatFunc.X ^ (-D.form (single i 1) ν) * formScalar D ν) := by
  have h : 1 - ((RatFunc.X : RatFunc ℚ) ^ D.d i) ^ 2 =
      RatFunc.X ^ D.d i * (((RatFunc.X : RatFunc ℚ) ^ D.d i)⁻¹ - RatFunc.X ^ D.d i) := by
    rw [mul_sub, mul_inv_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero), pow_two]
  rw [formScalar, formScalar, form_single_add_div_two,
    degreePow_single_add (inv_sub_self_ne_zero D), h, neg_add, neg_add,
    zpow_add₀ RatFunc.X_ne_zero, zpow_add₀ RatFunc.X_ne_zero, zpow_neg _ (D.d i : ℤ), zpow_natCast,
    mul_inv, mul_inv]
  ring

/-! ### The forms -/

private theorem form_lusztigAlgebraEquiv_word (w : List I) {y : Pos D (genericParameter ℚ)}
    (hy : y ∈ Pos.degreePart D (genericParameter ℚ) (Pos.wordDegree w)) :
    LusztigAlgebraB.form (cartanDatum D)
        (lusztigAlgebraEquiv D (Or.inl rfl) (w.map (theta D (genericParameter ℚ))).prod)
        (lusztigAlgebraEquiv D (Or.inl rfl) y) =
      formScalar D (Pos.wordDegree w) *
        Pos.pairing D _ (Pos.rev D _ (w.map (theta D (genericParameter ℚ))).prod) y := by
  induction w generalizing y with
  | nil =>
    rw [Pos.wordDegree_nil, Pos.degreePart_zero, Submodule.mem_span_singleton] at hy
    obtain ⟨c, rfl⟩ := hy
    simp [formScalar, degreePow, Pos.pairing_one_left]
  | cons i w ih =>
    have hy' : Pos.rightDeriv D (genericParameter ℚ) i y ∈
        Pos.degreePart D (genericParameter ℚ) (Pos.wordDegree w) := by
      have h := Pos.rightDeriv_mem hy i
      rwa [Pos.wordDegree_cons, add_sub_cancel_left] at h
    rw [List.map_cons, List.prod_cons, map_mul, lusztigAlgebraEquiv_theta,
      LusztigAlgebraB.form_theta_mul, der_lusztigAlgebraEquiv, Pos.twist_of_mem hy', map_smul,
      map_smul, ih hy', Pos.rev_mul, Pos.rev_theta, Pos.pairing_mul_theta, Pos.wordDegree_cons,
      formScalar_single_add, map_neg, LinearMap.neg_apply, Units.val_zpow_eq_zpow_val, smul_eq_mul]
    simp only [Units.val_mk0, mul_assoc]
    rfl

/-- **Lusztig's form.** On elements `x` and `y` of degree `ν` it is, up to the factor
`formScalar D ν`, the form of the proofs on `y` and the reversal of `x`. -/
theorem form_lusztigAlgebraEquiv {ν : I →₀ ℤ} {x y : Pos D (genericParameter ℚ)}
    (hx : x ∈ Pos.degreePart D (genericParameter ℚ) ν)
    (hy : y ∈ Pos.degreePart D (genericParameter ℚ) ν) :
    LusztigAlgebraB.form (cartanDatum D) (lusztigAlgebraEquiv D (Or.inl rfl) x)
        (lusztigAlgebraEquiv D (Or.inl rfl) y) =
      formScalar D ν * Pos.pairing D _ (Pos.rev D _ x) y := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    exact form_lusztigAlgebraEquiv_word D w hy
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, mul_add]
  | smul c a _ ha =>
    simp only [map_smul, LinearMap.smul_apply, ha, smul_eq_mul]
    ring

/-! ### The weight spaces -/

/-- The element `∑ n_i α_i` of the root lattice for natural numbers `n_i`. -/
def rootSum (ν : I →₀ ℕ) : I →₀ ℤ := ν.mapRange (↑) Nat.cast_zero

theorem rootSum_injective : Function.Injective (rootSum (I := I)) :=
  Finsupp.mapRange_injective _ Nat.cast_zero Nat.cast_injective

/-- The degree of a word in the two notations. -/
theorem wordDegree_eq_rootSum (w : List I) : Pos.wordDegree w = rootSum (LusztigFree.weight w) := by
  induction w with
  | nil => simp [rootSum, LusztigFree.weight_nil]
  | cons i w ih =>
    rw [Pos.wordDegree_cons, ih, LusztigFree.weight_cons, rootSum, rootSum,
      Finsupp.mapRange_add (fun m n => Nat.cast_add m n), Finsupp.mapRange_single, Nat.cast_one]

private theorem lusztigAlgebraEquiv_word (w : List I) :
    lusztigAlgebraEquiv D (Or.inl rfl) (w.map (theta D (genericParameter ℚ))).prod =
      LusztigAlgebraB.mk (cartanDatum D) (LusztigFree.word w) := by
  induction w with
  | nil => rw [LusztigFree.word_nil, map_one, List.map_nil, List.prod_nil, map_one]
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, lusztigAlgebraEquiv_theta,
      LusztigFree.word_cons, map_mul, LusztigAlgebraB.mk_ι]

/-- **The weight spaces.** The span of the monomials of degree `ν` is the weight space of Lusztig's
algebra. -/
theorem map_degreePart_lusztigAlgebraEquiv (ν : I →₀ ℕ) :
    (Pos.degreePart D (genericParameter ℚ) (rootSum ν)).map
        (lusztigAlgebraEquiv D (Or.inl rfl)).toLinearMap =
      LusztigAlgebraB.weightSpace (cartanDatum D) ν := by
  rw [Pos.degreePart, Submodule.map_span, LusztigAlgebraB.weightSpace]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, rootSum_injective ((wordDegree_eq_rootSum w).symm.trans hw),
      lusztigAlgebraEquiv_word D w⟩
  · rintro ⟨w, rfl, rfl⟩
    exact ⟨_, ⟨w, wordDegree_eq_rootSum w, rfl⟩, lusztigAlgebraEquiv_word D w⟩

/-- Over `ℚ(q)` the form of the proofs is nondegenerate in every degree. -/
theorem isNondegenerateAt_generic (ν : I →₀ ℕ) :
    Pos.IsNondegenerateAt D (genericParameter ℚ) (rootSum ν) := by
  intro x hx h
  refine (lusztigAlgebraEquiv D (Or.inl rfl)).injective ?_
  rw [map_zero]
  refine LusztigAlgebraB.eq_zero_of_form_eq_zero_of_mem_weightSpace (cartanDatum D) (ν := ν) ?_
    fun y hy => ?_
  · rw [← map_degreePart_lusztigAlgebraEquiv]
    exact ⟨x, hx, rfl⟩
  · rw [← map_degreePart_lusztigAlgebraEquiv] at hy
    obtain ⟨y, hy, rfl⟩ := hy
    rw [LusztigAlgebraB.form_symm]
    exact (form_lusztigAlgebraEquiv D hy hx).trans (by rw [h _ (Pos.rev_mem hy), mul_zero])

end Published3.Links.RootDatum
