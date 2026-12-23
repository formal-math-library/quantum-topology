/-
The invariant in the normalisation of the Killing form for `sl₂` and its two-dimensional
representation.
-/
import Canon.Lemmas.QuantumInvariant.BlockRep
import Canon.Lemmas.QuantumInvariant.KillingLinkValue
import Canon.Lemmas.QuantumInvariant.TensorPowerConj
import Canon.Lemmas.QuantumInvariant.Sl2Braiding
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Lemmas.QuantumInvariant.HighestWeightSum
import Canon.Lemmas.QuantumGroup.UhRankOneModule
import Canon.Lemmas.QuantumGroup.UhVectorContract
import Canon.Lemmas.QuantumGroup.WeylModule
import Canon.Lemmas.RootSystem.RankOneWord
import Canon.Lemmas.RootSystem.SmallRank
import Canon.QuantumInvariant.LinkValue

/-!
# The Killing normalised invariant of `sl₂`

For `sl₂` and a faithful representation on a space of dimension two, every value of
`QuantumInvariant.IsKillingWordValue` is the invariant `QuantumInvariant.IsLinkValue` of quantum
`sl₂` at `s = e^{h/16}`, whatever Chevalley generators, Cartan datum and isomorphism with
`U(g)⟦h⟧` define it: the deformation of the representation is conjugate to the vector
representation.

* `QuantumInvariant.isLinkValue_of_isKillingWordValue_sl_two`: the comparison.
-/

open scoped Manifold Kronecker

open PowerSeries

noncomputable section

namespace LieAlgebra.Basis

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Finite ι]
  {𝔥 : LieSubalgebra K (LieAlgebra.SpecialLinear.sl (Fin 2) K)}

/-- A coroot of Chevalley generators of `sl₂` squares to the identity. -/
theorem sl_two_h_mul_self (b : LieAlgebra.Basis ι 𝔥) (i : ι) :
    (b.h i).val * (b.h i).val = 1 := by
  set A := (b.h i).val with hA
  set E := (b.e i).val with hE
  have htA : A.trace = 0 := (b.h i).property
  have htE : E.trace = 0 := (b.e i).property
  have h1 : A * E - E * A = (2 : K) • E := by
    have h := congrArg Subtype.val (b.sl2 i).lie_h_e_nsmul
    simpa [LieRing.of_associative_ring_bracket, two_smul, two_nsmul] using h
  have hE0 : E ≠ 0 := fun h => (b.sl2 i).e_ne_zero (Subtype.ext h)
  have hAA := Matrix.mul_add_mul_eq_trace_smul A A
  have hAE := Matrix.mul_add_mul_eq_trace_smul A E
  simp only [htA, htE, zero_smul, zero_add, zero_mul, sub_zero] at hAA hAE
  set c := (A * E).trace
  set l := (A * A).trace / 2 with hl
  have hl' : A * A = l • 1 := by
    rw [hl, div_eq_inv_mul, mul_smul, ← hAA, ← two_smul K (A * A), smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  have h2 : A * E = E + (c / 2) • 1 := by
    apply smul_right_injective _ (two_ne_zero' K)
    simp only [smul_add, smul_smul, mul_div_cancel₀ c (two_ne_zero' K)]
    rw [← h1, ← hAE, two_smul]
    abel
  have h3 : E * A = -E + (c / 2) • 1 := by
    apply smul_right_injective _ (two_ne_zero' K)
    simp only [smul_add, smul_smul, smul_neg, mul_div_cancel₀ c (two_ne_zero' K)]
    rw [← h1, ← hAE, two_smul]
    abel
  have h4 : l • E = E + (c / 2) • 1 + (c / 2) • A := by
    rw [← one_mul E, ← smul_mul_assoc, ← hl', mul_assoc, one_mul, h2, mul_add, mul_smul_comm,
      mul_one, h2]
  have h5 : l • E = E - (c / 2) • 1 + (c / 2) • A := by
    rw [← mul_one E, ← mul_smul_comm, ← hl', ← mul_assoc, h3, add_mul, neg_mul, h3, smul_mul_assoc,
      one_mul, mul_one]
    abel
  have hc : c / 2 = 0 := by
    have h := congrFun (congrFun (h4.symm.trans h5) 0) 0
    simp at h
    linear_combination h / 2
  rw [hc, zero_smul, zero_smul, add_zero, add_zero] at h4
  have hl1 : l = 1 := by
    by_contra hne
    exact hE0 ((smul_eq_zero.1 (by rw [sub_smul, h4, one_smul, sub_self] :
      (l - 1) • E = 0)).resolve_left (sub_ne_zero.2 hne))
  rw [hl', hl1, one_smul]

/-- Chevalley generators of `sl₂` have rank one. -/
theorem sl_two_subsingleton (b : LieAlgebra.Basis ι 𝔥) : Subsingleton ι := by
  refine ⟨fun i j => ?_⟩
  by_contra hij
  set A := (b.h i).val with hA
  set B := (b.h j).val with hB
  have hc : A * B = B * A := by
    have h := congrArg Subtype.val (b.lie_h_h i j)
    simpa [LieRing.of_associative_ring_bracket, sub_eq_zero] using h
  have hAB := Matrix.mul_add_mul_eq_trace_smul A B
  rw [show A.trace = 0 from (b.h i).property, show B.trace = 0 from (b.h j).property, zero_smul,
    zero_add, zero_smul, zero_add, zero_mul, sub_zero, ← hc, ← two_smul K (A * B)] at hAB
  set c := (A * B).trace
  have hBA : (2 : K) • B = c • A := by
    calc (2 : K) • B = (2 : K) • (A * A * B) := by rw [sl_two_h_mul_self b i, one_mul]
      _ = A * ((2 : K) • (A * B)) := by rw [mul_smul_comm, mul_assoc]
      _ = c • A := by rw [hAB, mul_smul_comm, mul_one]
  have hdep : c • b.h i + (-2 : K) • b.h j = 0 := by
    apply Subtype.ext
    change c • A + (-2 : K) • B = 0
    rw [neg_smul, hBA, add_neg_cancel]
  classical
  have hli := linearIndependent_iff'.1 b.linInd {i, j} (fun x => if x = i then c else -2)
    (by rw [Finset.sum_pair hij, if_pos rfl, if_neg (Ne.symm hij)]; exact hdep) j (by simp)
  rw [if_neg (Ne.symm hij), neg_eq_zero] at hli
  exact two_ne_zero hli

/-- The Killing form of `sl₂` has the value `8` on every coroot. -/
theorem sl_two_killingForm_h (b : LieAlgebra.Basis ι 𝔥) (i : ι) :
    killingForm K (LieAlgebra.SpecialLinear.sl (Fin 2) K) (b.h i) (b.h i) = 8 := by
  rw [Sl2Chevalley.killingForm_eq, LinearMap.smul_apply, LinearMap.smul_apply,
    Sl2Chevalley.traceForm_apply, smul_eq_mul]
  have h := congrFun (congrFun (sl_two_h_mul_self b i) 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h
  linear_combination (8 : K) * h

end LieAlgebra.Basis

namespace QuantumGroup.CartanDatum

/-- The sum of the positive roots of a datum of rank one. -/
theorem twoRho_apply_rank_one (C : CartanDatum (Fin 1)) (i : Fin 1) : C.twoRho i = 1 := by
  have hc : C.cartan = (typeA 1).cartan := by
    ext a b
    rw [Subsingleton.elim a b, C.cartan_diag, (typeA 1).cartan_diag]
  have hp : C.positiveRoots = (typeA 1).positiveRoots := by
    have hr : C.IsSimpleReflection = (typeA 1).IsSimpleReflection := by
      funext β γ
      have h : C.simpleRoot = (typeA 1).simpleRoot := by
        funext a b
        simp only [simpleRoot, hc]
      simp only [IsSimpleReflection, toWeight, h]
    simp only [positiveRoots, roots, hr]
  rw [C.twoRho_apply_of_positiveRoots_eq (hp.trans positiveRoots_typeA1) i, Finset.sum_singleton,
    Subsingleton.elim i 0]
  rfl

end QuantumGroup.CartanDatum

namespace QuantumInvariant

open IsLinkValue

section Reindex

variable {ι κ K : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Field K]
  {n : ℕ} (ε : κ ≃ ι)

/-- Renaming the coordinates of the factor does not change the twisted trace. -/
theorem trace_powOp_mul_wordOp_submatrix (G : Matrix ι ι K) (c : Matrix (ι × ι) (ι × ι) K)
    (w : List (Fin (n - 1) × Bool)) :
    (powOp (G.submatrix ε ε) * wordOp (c.submatrix (Prod.map ε ε) (Prod.map ε ε)) w :
      Matrix (Fin n → κ) (Fin n → κ) K).trace =
      (powOp G * wordOp c w : Matrix (Fin n → ι) (Fin n → ι) K).trace := by
  have hb : Function.Bijective fun g : Fin n → κ => ε ∘ g :=
    (Equiv.piCongrRight fun _ : Fin n => ε).bijective
  rw [← powOp_submatrix, ← wordOp_submatrix (col := fun _ => ()) (wt := ()) ε.injective
    (fun a => iff_of_true (ε.surjective a) rfl) (fun _ _ _ => ⟨rfl, rfl⟩) rfl
    (Matrix.inv_submatrix_equiv c (ε.prodCongr ε) (ε.prodCongr ε)) w,
    ← Matrix.submatrix_mul _ _ _ _ _ hb]
  exact Fintype.sum_bijective _ hb _ _ fun _ => rfl

end Reindex

open QuantumGroup IsKillingWordValue

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Laurent series `e^{h/16}`. -/
def sixteenthExp : (LaurentSeries ℂ)ˣ :=
  Units.map (HahnSeries.ofPowerSeries ℤ ℂ).toMonoidHom (UhB.q ℂ (PowerSeries.C (16⁻¹ : ℂ)))

/-- `e^{h/16}` is the exponential series in `h / 16`. -/
theorem val_sixteenthExp :
    (sixteenthExp : LaurentSeries ℂ) =
      HahnSeries.ofPowerSeries ℤ ℂ (rescale (16⁻¹ : ℂ) (exp ℂ)) := by
  change HahnSeries.ofPowerSeries ℤ ℂ ((exp ℂ).subst (X * PowerSeries.C (16⁻¹ : ℂ))) = _
  congr 1
  rw [rescale_eq_subst, smul_eq_C_mul, mul_comm]

/-- The integral powers of `e^{h/16}`. -/
theorem val_sixteenthExp_zpow (n : ℤ) :
    ((sixteenthExp ^ n : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) =
      HahnSeries.ofPowerSeries ℤ ℂ (rescale ((n : ℂ) / 16) (exp ℂ)) := by
  induction n using Int.induction_on with
  | zero => simp [rescale_zero]
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ih, val_sixteenthExp, ← map_mul, exp_mul_exp_eq_exp_add]
    congr 3
    push_cast
    ring
  | pred n ih =>
    have h : (sixteenthExp : LaurentSeries ℂ) *
        HahnSeries.ofPowerSeries ℤ ℂ (rescale (-(16⁻¹ : ℂ)) (exp ℂ)) = 1 := by
      rw [val_sixteenthExp, ← map_mul, exp_mul_exp_eq_exp_add, add_neg_cancel, rescale_zero]
      simp
    rw [zpow_sub_one, Units.val_mul, ih, Units.inv_eq_of_mul_eq_one_right h, ← map_mul,
      exp_mul_exp_eq_exp_add]
    congr 3
    push_cast
    ring

/-- `e^{h/16}` is not a root of unity. -/
theorem not_isOfFinOrder_sixteenthExp : ¬ IsOfFinOrder sixteenthExp := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, h⟩
  have h1 := congrArg Units.val h
  rw [← zpow_natCast, val_sixteenthExp_zpow, Units.val_one,
    ← map_one (HahnSeries.ofPowerSeries ℤ ℂ)] at h1
  have h2 := congrArg (coeff 1) (HahnSeries.ofPowerSeries_injective h1)
  simp [coeff_rescale, coeff_exp, Nat.pos_iff_ne_zero.1 hn] at h2

/-- The tensor square of a representation composed with a map of matrix algebras. -/
theorem tensorRep_comp {A : Type*} [Ring A] [Algebra ℂ⟦X⟧ A] {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (f : A →ₐ[ℂ⟦X⟧] Matrix ι ι ℂ⟦X⟧)
    (θ : Matrix ι ι ℂ⟦X⟧ →ₐ[ℂ⟦X⟧] Matrix κ κ ℂ⟦X⟧)
    (θ₂ : Matrix (ι × ι) (ι × ι) ℂ⟦X⟧ →ₐ[ℂ⟦X⟧] Matrix (κ × κ) (κ × κ) ℂ⟦X⟧)
    (h : ∀ M N, θ₂ (M ⊗ₖ N) = θ M ⊗ₖ θ N) :
    Hadic.tensorRep ℂ (θ.comp f) (θ.comp f) = θ₂.comp (Hadic.tensorRep ℂ f f) := by
  refine Hadic.completedTensor_algHom_ext ℂ (fun y => ?_) fun y => ?_
  all_goals
    first | rw [Hadic.inl_apply] | rw [Hadic.inr_apply]
    rw [AlgHom.comp_apply, Hadic.tensorRep_tmul, Hadic.tensorRep_tmul, h, AlgHom.comp_apply,
      AlgHom.comp_apply]

/-- Conjugation by a unit of a matrix algebra. -/
def conjAlgHom {ι : Type*} [Fintype ι] [DecidableEq ι] (T : (Matrix ι ι ℂ⟦X⟧)ˣ) :
    Matrix ι ι ℂ⟦X⟧ →ₐ[ℂ⟦X⟧] Matrix ι ι ℂ⟦X⟧ where
  toFun Y := T.val * Y * T.inv
  map_one' := by rw [mul_one, T.val_inv]
  map_mul' Y Z := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T.inv, T.inv_val, Matrix.one_mul]
  map_zero' := by simp
  map_add' Y Z := by simp [Matrix.mul_add, Matrix.add_mul]
  commutes' f := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, T.val_inv]

/-- Conjugation by the tensor square of a unit of a matrix algebra. -/
def conjSquare {ι : Type*} [Fintype ι] [DecidableEq ι] (T : (Matrix ι ι ℂ⟦X⟧)ˣ) :
    Matrix (ι × ι) (ι × ι) ℂ⟦X⟧ →ₐ[ℂ⟦X⟧] Matrix (ι × ι) (ι × ι) ℂ⟦X⟧ :=
  conjAlgHom ⟨T.val ⊗ₖ T.val, T.inv ⊗ₖ T.inv,
    by rw [← Matrix.mul_kronecker_mul, T.val_inv, Matrix.one_kronecker_one],
    by rw [← Matrix.mul_kronecker_mul, T.inv_val, Matrix.one_kronecker_one]⟩

/-- Conjugation by the tensor square on a Kronecker product. -/
theorem conjSquare_kronecker {ι : Type*} [Fintype ι] [DecidableEq ι] (T : (Matrix ι ι ℂ⟦X⟧)ˣ)
    (M N : Matrix ι ι ℂ⟦X⟧) : conjSquare T (M ⊗ₖ N) = conjAlgHom T M ⊗ₖ conjAlgHom T N := by
  change (T.val ⊗ₖ T.val) * (M ⊗ₖ N) * (T.inv ⊗ₖ T.inv) = (T.val * M * T.inv) ⊗ₖ (T.val * N * T.inv)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

/-- Conjugation by a tensor square commutes with the exchange of the factors. -/
theorem conjSquare_submatrix_swap_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : (Matrix ι ι ℂ⟦X⟧)ˣ) (Y : Matrix (ι × ι) (ι × ι) ℂ⟦X⟧) :
    (conjSquare T Y).submatrix Prod.swap id * (T.val ⊗ₖ T.val) =
      (T.val ⊗ₖ T.val) * Y.submatrix Prod.swap id := by
  have hswap : (T.val ⊗ₖ T.val).submatrix Prod.swap Prod.swap = T.val ⊗ₖ T.val := by
    ext p q
    simp [Matrix.kroneckerMap_apply, mul_comm]
  change ((T.val ⊗ₖ T.val) * Y * (T.inv ⊗ₖ T.inv)).submatrix Prod.swap id * _ = _
  rw [Matrix.submatrix_mul _ _ Prod.swap id id Function.bijective_id, Matrix.submatrix_id_id,
    Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, T.inv_val, Matrix.one_kronecker_one,
    Matrix.mul_one, Matrix.submatrix_mul _ _ _ Prod.swap _ Prod.swap_bijective, hswap]

section VectorValues

variable (C : CartanDatum (Fin 1)) {t : ℂ⟦X⟧} (i : Fin 1)
  (hu : t * PowerSeries.C (algebraMap ℚ ℂ (C.d i / 2)) = PowerSeries.C (16⁻¹ : ℂ))

/-- `e^{h/16}` has no finite order, so `v = s ^ 2` has none. -/
theorem sixteenthExp_index_pow_ne_one (k : ℕ) (hk : k ≠ 0) :
    (sixteenthExp ^ (CartanDatum.typeA 1).index) ^ k ≠ 1 := by
  intro h
  exact not_isOfFinOrder_sixteenthExp (IsOfFinOrder.of_pow
    (isOfFinOrder_iff_pow_eq_one.2 ⟨k, Nat.pos_of_ne_zero hk, h⟩)
    (by decide))

/-- The fourth power of `e^{h/16}` is not `1`. -/
theorem sixteenthExp_pow_four_ne_one : (sixteenthExp : LaurentSeries ℂ) ^ 4 ≠ 1 := fun h =>
  not_isOfFinOrder_sixteenthExp (isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num,
    Units.ext (by simpa using h)⟩)

include hu in
/-- The action of `K_{-2ρ}` in the vector representation. -/
theorem map_rankOneRep_rootK :
    (UhB.rankOneRep ℂ C t (UhB.rootK ℂ C t (-C.twoRho) : UhB ℂ C t)).map
        (HahnSeries.ofPowerSeries ℤ ℂ) =
      weylRep sixteenthExp 1 sixteenthExp_pow_four_ne_one
        (Uq.K (LaurentSeries ℂ) (sixteenthExp ^ (CartanDatum.typeA 1).index)
          (RootDatum.rootLattice (CartanDatum.typeA 1)) (-(CartanDatum.typeA 1).twoRho)) := by
  rw [(UhB.rankOneRep_rootK_of_apply_eq_one ℂ C t i (C.twoRho_apply_rank_one i)).2, hu,
    weylRep_one_K]
  ext a a'
  fin_cases a <;> fin_cases a' <;>
    simp [sixteenthExp, CartanDatum.twoRho_apply_rank_one, zpow_neg]

include hu in
/-- The braiding of the vector representation. -/
theorem map_tensorRep_rMatrixOp (hC : C.IsFiniteType) :
    ((Hadic.tensorRep ℂ (UhB.rankOneRep ℂ C t) (UhB.rankOneRep ℂ C t)
        (UhB.rMatrixOp ℂ C t hC [i])).submatrix Prod.swap id).map (HahnSeries.ofPowerSeries ℤ ℂ) =
      braiding (CartanDatum.typeA 1) sixteenthExp
        (weylRep sixteenthExp 1 sixteenthExp_pow_four_ne_one)
        (weylRep sixteenthExp 1 sixteenthExp_pow_four_ne_one) [0] := by
  rw [braiding_typeA_one_singleton (weylRep_one_E _ _ 0) (weylRep_one_F _ _ 0)
    (weylRep_one_K _ _) sixteenthExp_index_pow_ne_one, UhB.tensorRep_rMatrixOp_singleton, hu]
  have hK : HahnSeries.ofPowerSeries ℤ ℂ ((UhB.q ℂ (PowerSeries.C (16⁻¹ : ℂ))) : ℂ⟦X⟧ˣ) =
      (sixteenthExp : LaurentSeries ℂ) := rfl
  have hKi : HahnSeries.ofPowerSeries ℤ ℂ
      (((UhB.q ℂ (PowerSeries.C (16⁻¹ : ℂ)))⁻¹ : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) =
      ((sixteenthExp : LaurentSeries ℂ))⁻¹ := by
    rw [← Units.val_inv_eq_inv_val]
    rfl
  have hs0 : (sixteenthExp : LaurentSeries ℂ) ≠ 0 := Units.ne_zero _
  refine Matrix.ext ?_
  rintro ⟨a, b⟩ ⟨a', b'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [hK, hKi, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.one_apply, zpow_neg]
  field_simp

/-- The braiding of the vector representation is invertible. -/
theorem isUnit_det_braiding_weylRep_sixteenthExp :
    IsUnit (braiding (CartanDatum.typeA 1) sixteenthExp
      (weylRep sixteenthExp 1 sixteenthExp_pow_four_ne_one)
      (weylRep sixteenthExp 1 sixteenthExp_pow_four_ne_one) [0]).det := by
  refine Matrix.isUnit_det_of_right_inverse (B := (braiding (CartanDatum.typeA 1) sixteenthExp
    (weylRep sixteenthExp 1 sixteenthExp_pow_four_ne_one)
    (weylRep sixteenthExp 1 sixteenthExp_pow_four_ne_one) [0])⁻¹) ?_
  rw [braiding_typeA_one_singleton_inv (weylRep_one_E _ _ 0) (weylRep_one_F _ _ 0)
    (weylRep_one_K _ _) sixteenthExp_index_pow_ne_one,
    braiding_typeA_one_singleton (weylRep_one_E _ _ 0) (weylRep_one_F _ _ 0)
      (weylRep_one_K _ _) sixteenthExp_index_pow_ne_one]
  have hs0 : (sixteenthExp : LaurentSeries ℂ) ≠ 0 := Units.ne_zero _
  refine Matrix.ext ?_
  rintro ⟨a, b⟩ ⟨a', b'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  field_simp
  ring

end VectorValues

section Hom

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] {V : Type}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {I : Type} [Fintype I] [DecidableEq I]
  {C : CartanDatum I} {t : ℂ⟦X⟧} (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
  (ψ : UhB ℂ C t ≃ₐ[ℂ⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g))

/-- `seriesMatrix` is linear over the power series. -/
def seriesMatrixHom (κ : Type*) [Fintype κ] [DecidableEq κ] :
    Hadic.FormalSeries (Matrix κ κ ℂ) →ₐ[ℂ⟦X⟧] Matrix κ κ ℂ⟦X⟧ :=
  { seriesMatrix with
    commutes' := fun f => by
      ext a a' d
      change coeff d (seriesMatrix (algebraMap ℂ⟦X⟧ (Hadic.FormalSeries _) f) a a') = _
      rw [coeff_seriesMatrix]
      change coeff d (PowerSeries.map (algebraMap ℂ (Matrix κ κ ℂ)) f) a a' = _
      rw [coeff_map, Matrix.algebraMap_eq_diagonal, Matrix.algebraMap_eq_diagonal]
      by_cases h : a = a' <;> simp [h] }

/-- The action of the quantum group on `V⟦h⟧` by matrices of power series. -/
def actionHom : UhB ℂ C t →ₐ[ℂ⟦X⟧]
    Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ⟦X⟧ :=
  (seriesMatrixHom _).comp ((Hadic.FormalSeries.map (envelopingMatrix ρ)).comp ψ.toAlgHom)

omit [FiniteDimensional ℂ g] [Fintype I] [DecidableEq I] in
/-- The action of the completed tensor square is the tensor square of the action. -/
theorem seriesMatrix_pairMatrix_completedTensorMap
    (R : Hadic.completedTensor ℂ (UhB ℂ C t) (UhB ℂ C t)) :
    seriesMatrix (pairMatrix ρ (Hadic.completedTensorMap ℂ ψ.toAlgHom ψ.toAlgHom R)) =
      Hadic.tensorRep ℂ (actionHom ρ ψ) (actionHom ρ ψ) R := by
  suffices h : (seriesMatrixHom _).comp ((pairMatrix ρ).comp
      (Hadic.completedTensorMap ℂ ψ.toAlgHom ψ.toAlgHom)) =
      Hadic.tensorRep ℂ (actionHom ρ ψ) (actionHom ρ ψ) from AlgHom.congr_fun h R
  refine Hadic.completedTensor_algHom_ext ℂ (fun y => ?_) fun y => ?_
  all_goals
    first | rw [Hadic.inl_apply] | rw [Hadic.inr_apply]
    rw [Hadic.tensorRep_tmul, AlgHom.comp_apply, AlgHom.comp_apply, Hadic.completedTensorMap_tmul,
      pairMatrix]
    erw [Hadic.FormalSeries.tensorLift_tmul]
    rw [map_one, map_one, map_one]
    simp only [mul_one, one_mul]
    ext p q d
    obtain ⟨a, b⟩ := p
    obtain ⟨a', b'⟩ := q
    change coeff d (seriesMatrix _ _ _) = _
    rw [coeff_seriesMatrix, Hadic.FormalSeries.toPowerSeries_map, coeff_map]
    by_cases h1 : a = a' <;> by_cases h2 : b = b' <;>
      simp [h1, h2, actionHom, seriesMatrixHom, coeff_seriesMatrix,
        Hadic.FormalSeries.toPowerSeries_map]

omit [FiniteDimensional ℂ g] [DecidableEq I] in
/-- `E` is not zero modulo `h` in the action, when the Chevalley generator acts by a non-zero
operator. -/
theorem map_actionHom_E_ne_zero {𝔥 : LieSubalgebra ℂ g} {b : LieAlgebra.Basis I 𝔥}
    (hψ : IsKillingLinkValue.IsLift b ψ) (i : I) (he : ρ (b.e i) ≠ 0) :
    (actionHom ρ ψ (UhB.E ℂ C t i)).map constantCoeff ≠ 0 := by
  intro h
  apply he
  change (seriesMatrix (Hadic.FormalSeries.map (envelopingMatrix ρ)
    (ψ (UhB.E ℂ C t i)))).map constantCoeff = 0 at h
  rw [map_constantCoeff_seriesMatrix, Hadic.FormalSeries.toPowerSeries_map,
    ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hψ.1 i,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, envelopingMatrix, AlgHom.comp_apply,
    UniversalEnvelopingAlgebra.lift_ι_apply] at h
  exact (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ V)).map_eq_zero_iff.1 h

omit [FiniteDimensional ℂ g] [Fintype I] [DecidableEq I] in
/-- When the action is conjugate to the vector representation, the trace of a word is that of the
vector representation. -/
theorem trace_eq_of_conj {C : CartanDatum (Fin 1)} {t : ℂ⟦X⟧}
    (ψ : UhB ℂ C t ≃ₐ[ℂ⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra ℂ g))
    (hC : C.IsFiniteType) (i : Fin 1)
    (hu : t * PowerSeries.C (algebraMap ℚ ℂ (C.d i / 2)) = PowerSeries.C (16⁻¹ : ℂ))
    (ε : Fin (Module.finrank ℂ V) ≃ Fin 2) (T : (Matrix (Fin 2) (Fin 2) ℂ⟦X⟧)ˣ)
    (hT : (Matrix.reindexAlgEquiv ℂ⟦X⟧ ℂ⟦X⟧ ε).toAlgHom.comp (actionHom ρ ψ) =
      (conjAlgHom T).comp (UhB.rankOneRep ℂ C t)) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    (powOp (actionMatrix ρ ψ (UhB.rootK ℂ C t (-C.twoRho) : UhB ℂ C t)) *
        wordOp (braidingMatrix ρ ψ (UhB.rMatrixOp ℂ C t hC [i])) w :
      Matrix (Fin n → Fin (Module.finrank ℂ V)) (Fin n → Fin (Module.finrank ℂ V))
        (LaurentSeries ℂ)).trace =
      (powOp (weylRep sixteenthExp 1 sixteenthExp_pow_four_ne_one
          (Uq.K (LaurentSeries ℂ) (sixteenthExp ^ (CartanDatum.typeA 1).index)
            (RootDatum.rootLattice (CartanDatum.typeA 1)) (-(CartanDatum.typeA 1).twoRho))) *
        wordOp (braiding (CartanDatum.typeA 1) sixteenthExp
          (weylRep sixteenthExp 1 sixteenthExp_pow_four_ne_one)
          (weylRep sixteenthExp 1 sixteenthExp_pow_four_ne_one) [0]) w :
      Matrix (Fin n → Fin 2) (Fin n → Fin 2) (LaurentSeries ℂ)).trace := by
  rw [← map_rankOneRep_rootK C i hu, ← map_tensorRep_rMatrixOp C i hu hC]
  set φ := HahnSeries.ofPowerSeries ℤ ℂ
  set R := UhB.rMatrixOp ℂ C t hC [i]
  set K₀ : UhB ℂ C t := ((UhB.rootK ℂ C t (-C.twoRho) : (UhB ℂ C t)ˣ) : UhB ℂ C t)
  have hTinv : T.inv.map φ * T.val.map φ = 1 := by
    rw [← Matrix.map_mul, T.inv_val]
    simp
  have h2 : Hadic.tensorRep ℂ ((conjAlgHom T).comp (UhB.rankOneRep ℂ C t))
      ((conjAlgHom T).comp (UhB.rankOneRep ℂ C t)) =
      (conjSquare T).comp (Hadic.tensorRep ℂ (UhB.rankOneRep ℂ C t) (UhB.rankOneRep ℂ C t)) :=
    tensorRep_comp _ _ _ (conjSquare_kronecker T)
  have h3 := tensorRep_comp (actionHom ρ ψ) (Matrix.reindexAlgEquiv ℂ⟦X⟧ ℂ⟦X⟧ ε).toAlgHom
    (Matrix.reindexAlgEquiv ℂ⟦X⟧ ℂ⟦X⟧ (ε.prodCongr ε)).toAlgHom (fun M N => rfl)
  rw [hT, h2] at h3
  have hb : (braidingMatrix ρ ψ R).submatrix (Prod.map ε.symm ε.symm)
      (Prod.map ε.symm ε.symm) = ((conjSquare T (Hadic.tensorRep ℂ (UhB.rankOneRep ℂ C t)
        (UhB.rankOneRep ℂ C t) R)).submatrix Prod.swap id).map φ := by
    rw [← AlgHom.comp_apply, h3, AlgHom.comp_apply,
      ← seriesMatrix_pairMatrix_completedTensorMap]
    rfl
  have hg : (actionMatrix ρ ψ K₀).submatrix ε.symm ε.symm =
      (conjAlgHom T (UhB.rankOneRep ℂ C t K₀)).map φ := by
    rw [← AlgHom.comp_apply, ← hT]
    rfl
  rw [← trace_powOp_mul_wordOp_submatrix ε.symm, hb, hg]
  refine (trace_powOp_mul_wordOp_conj (T := T.val.map φ) (T' := T.inv.map φ) hTinv ?_ ?_ ?_ w).symm
  · rw [← Matrix.map_mul, ← Matrix.map_mul]
    congr 1
    change _ = T.val * _ * T.inv * T.val
    rw [Matrix.mul_assoc _ T.inv, T.inv_val, Matrix.mul_one]
  · rw [show T.val.map φ ⊗ₖ T.val.map φ = (T.val ⊗ₖ T.val).map φ by
        ext p q; simp [Matrix.kroneckerMap_apply],
      ← Matrix.map_mul, ← Matrix.map_mul]
    exact congrArg (fun M => M.map φ) (conjSquare_submatrix_swap_mul T _).symm
  · rw [map_tensorRep_rMatrixOp C i hu hC]
    exact isUnit_det_braiding_weylRep_sixteenthExp

end Hom

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- **The invariant of `sl₂` in the Killing normalisation is the invariant of quantum `sl₂` at
`s = e^{h/16}`**, for a faithful representation of dimension two. -/
theorem isLinkValue_of_isKillingWordValue_sl_two
    (ρ : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hρ : Function.Injective ρ) (hd : Module.finrank ℂ V = 2) {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {x : ℂ⟦X⟧}
    (hx : IsKillingWordValue ρ L x) :
    IsLinkValue (CartanDatum.typeA 1) sixteenthExp L (fun _ _ => 1)
      (HahnSeries.ofPowerSeries ℤ ℂ x) := by
  obtain ⟨r, 𝔥, b, C, hb, hC, hC', w₀, hw₀, i, ψ, hψ, n, w, ew, hw, hxw⟩ := hx
  have hsub := b.sl_two_subsingleton
  obtain rfl : r = 1 := by
    have h1 : r ≤ 1 := by simpa using Fintype.card_le_one_iff_subsingleton.2 hsub
    have := i.pos
    omega
  obtain rfl := hw₀.eq_singleton i
  have hu : UhB.killingParameter b C i * PowerSeries.C (algebraMap ℚ ℂ (C.d i / 2)) =
      PowerSeries.C (16⁻¹ : ℂ) := by
    rw [UhB.killingParameter, b.sl_two_killingForm_h i, ← map_mul]
    congr 1
    have : (C.d i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
    rw [map_div₀, map_natCast, map_ofNat]
    field_simp
    norm_num
  let ε : Fin (Module.finrank ℂ V) ≃ Fin 2 := finCongr hd
  obtain ⟨T, hT⟩ := UhB.exists_rankOneRep_conj i
    ((Matrix.reindexAlgEquiv ℂ⟦X⟧ ℂ⟦X⟧ ε).toAlgHom.comp (actionHom ρ ψ)) fun h =>
      map_actionHom_E_ne_zero ρ ψ hψ i (fun he =>
        (b.sl2 i).e_ne_zero (hρ (he.trans (map_zero ρ).symm))) (by
          ext a a'
          simpa using congrFun (congrFun h (ε a)) (ε a'))
  refine ⟨not_isOfFinOrder_sixteenthExp, n, w, ew, hw, 2,
    weylRep sixteenthExp 1 sixteenthExp_pow_four_ne_one, fun _ _ => 1,
    isHighestWeightSum_weylRep_one _ _, fun _ => ⟨0, rfl⟩, [0],
    CartanDatum.isLongestWord_typeA_one, ?_⟩
  refine (hxw.trans (trace_eq_of_conj ρ ψ hC i hu ε T (AlgHom.ext hT) w)).trans ?_
  unfold IsLinkValue.braidValue Matrix.trace
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Matrix.diag_apply]
  refine (one_mul _).symm.trans ?_
  congr 1
  refine (Finset.prod_eq_one fun j _ => ?_).symm
  split_ifs
  · obtain ⟨c, hcj⟩ := hw.bijective.2 (ReshetikhinTuraev.Component.mk w j)
    exact if_pos ⟨c, hcj, rfl⟩
  · rfl

end QuantumInvariant

end
