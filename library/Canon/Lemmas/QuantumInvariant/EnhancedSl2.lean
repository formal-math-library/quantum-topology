/-
The enhanced Yang–Baxter operator of the module of dimension two of quantum `sl₂`.
-/
import Canon.Lemmas.Braid.ClosedBraid.SigmaUnknot
import Canon.Lemmas.QuantumInvariant.ColoredJonesValues
import Canon.Lemmas.QuantumInvariant.EnhancedOperator
import Canon.Lemmas.QuantumInvariant.HighestWeightSum
import Canon.Lemmas.QuantumInvariant.Sl2Braiding

/-!
# The enhanced Yang–Baxter operator of quantum `sl₂` on its module of dimension two

For quantum `sl₂` with parameter `v = s ^ 2` and its irreducible module of highest weight `1`,
the enhanced Yang–Baxter operator with `b = 1` has `a = s ^ 3`, and its invariant of every braid
whose closure is the unknot is `v + v⁻¹`.

## Main results

* `QuantumInvariant.enhancedOperator_a_typeA_one`: the first scalar is `s ^ 3`.
* `QuantumInvariant.enhancedOperator_invariant_unknot_typeA_one`: the invariant of the unknot.
* `QuantumInvariant.exists_enhancedOperator_typeA_one`: the operator exists.
* `YangBaxter.EnhancedYangBaxterOperator.exists_inverse`: the inverse `(R⁻¹, μ, a⁻¹, b)` of an
  enhanced Yang–Baxter operator is one.
* `QuantumInvariant.exists_enhancedOperator_inverse_typeA_one`: the invariant of the braid `σ₀³`
  for the inverse operator, the invariant of the mirror image.
* `QuantumInvariant.exists_enhancedOperator_typeA_one_sq`: the invariant of the braid `σ₀²`, whose
  closure is the Hopf link.
-/

open scoped Manifold TensorProduct

namespace YangBaxter

namespace EnhancedYangBaxterOperator

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- **The inverse operator.** If `(R, μ, a, b)` is an enhanced Yang–Baxter operator then so is
`(R⁻¹, μ, a⁻¹, b)`; its invariant of a braid is the invariant of the mirror image. -/
theorem exists_inverse (E : EnhancedYangBaxterOperator V) :
    ∃ E' : EnhancedYangBaxterOperator V,
      E'.R = E.R.symm ∧ E'.μ = E.μ ∧ E'.a = E.a⁻¹ ∧ E'.b = E.b := by
  have hA : LinearMap.rTensor V E.R.symm.toLinearMap ∘ₗ LinearMap.rTensor V E.R.toLinearMap
      = LinearMap.id := by
    rw [← LinearMap.rTensor_comp, LinearEquiv.symm_comp, LinearMap.rTensor_id]
  have hA' : LinearMap.rTensor V E.R.toLinearMap ∘ₗ LinearMap.rTensor V E.R.symm.toLinearMap
      = LinearMap.id := by
    rw [← LinearMap.rTensor_comp, LinearEquiv.comp_symm, LinearMap.rTensor_id]
  have hB : lTensorAssoc ℂ V E.R.symm.toLinearMap ∘ₗ lTensorAssoc ℂ V E.R.toLinearMap
      = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    simp [lTensorAssoc, ← LinearMap.lTensor_comp_apply]
  have hB' : lTensorAssoc ℂ V E.R.toLinearMap ∘ₗ lTensorAssoc ℂ V E.R.symm.toLinearMap
      = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    simp [lTensorAssoc, ← LinearMap.lTensor_comp_apply]
  refine ⟨{
    R := E.R.symm
    μ := E.μ
    a := E.a⁻¹
    b := E.b
    yang_baxter := ?_
    comm := ?_
    trace_R := by
      rw [Units.val_inv_eq_inv_val]
      exact E.trace_R_symm
    trace_R_symm := by
      rw [Units.val_inv_eq_inv_val, inv_inv, LinearEquiv.symm_symm]
      exact E.trace_R }, rfl, rfl, rfl, rfl⟩
  · -- invert both sides of the Yang–Baxter equation
    have h := E.yang_baxter
    set A := LinearMap.rTensor V E.R.toLinearMap
    set B := lTensorAssoc ℂ V E.R.toLinearMap
    set A' := LinearMap.rTensor V E.R.symm.toLinearMap
    set B' := lTensorAssoc ℂ V E.R.symm.toLinearMap
    have hA1 : A' * A = 1 := hA
    have hA2 : A * A' = 1 := hA'
    have hB1 : B' * B = 1 := hB
    have hB2 : B * B' = 1 := hB'
    have h1 : A * B * A = B * A * B := by
      simpa [Module.End.mul_eq_comp, LinearMap.comp_assoc] using h
    change A' * (B' * A') = B' * (A' * B')
    calc A' * (B' * A') = A' * B' * A' * (B * A * B * (B' * A' * B')) := by
          have : B * A * B * (B' * A' * B') = 1 := by
            calc B * A * B * (B' * A' * B') = B * A * (B * B') * A' * B' := by noncomm_ring
              _ = B * (A * A') * B' := by rw [hB2]; noncomm_ring
              _ = 1 := by rw [hA2, mul_one, hB2]
          rw [this, mul_one, mul_assoc]
      _ = A' * B' * A' * (A * B * A * (B' * A' * B')) := by rw [h1]
      _ = A' * B' * (A' * A) * B * A * (B' * A' * B') := by noncomm_ring
      _ = A' * (B' * B) * A * (B' * A' * B') := by rw [hA1]; noncomm_ring
      _ = B' * (A' * B') := by rw [hB1, mul_one, hA1, one_mul, mul_assoc]
  · refine LinearMap.ext fun x => ?_
    have h := LinearMap.congr_fun E.comm (E.R.symm x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h ⊢
    rw [← h, LinearEquiv.symm_apply_apply]

end EnhancedYangBaxterOperator

end YangBaxter

namespace QuantumInvariant

open QuantumGroup QuantumGroup.CartanDatum YangBaxter IsLinkValue

variable (s : ℂˣ)

/-- The unit `2` of the complex numbers is not a root of unity. -/
theorem not_isOfFinOrder_two : ¬ IsOfFinOrder (Units.mk0 (2 : ℂ) two_ne_zero) := by
  intro h
  obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have h2 : (2 : ℂ) ^ n = 1 := by
    have := congrArg Units.val h1
    simpa using this
  have h3 : (2 : ℝ) ^ n = 1 := by
    have := congrArg (fun z : ℂ => ‖z‖) h2
    simpa using this
  have := (pow_eq_one_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hn.ne').1 h3
  norm_num at this

/-- The first scalar of the enhanced Yang–Baxter operator with `b = 1` of the module of
dimension two of quantum `sl₂` is `s ^ 3`, which is `q ^ (3 / 4)` for `q = s ^ 4`. -/
theorem enhancedOperator_a_typeA_one (hs : ¬ IsOfFinOrder s) {N : ℕ} (hN : 0 < N)
    (ρ : Uq ℂ (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[ℂ]
      Matrix (Fin N) (Fin N) ℂ)
    (hρ : IsHighestWeightSum (typeA 1) s ρ fun _ _ => 1) (w₀ : List (Fin 1))
    (hw₀ : (typeA 1).IsLongestWord w₀) (E : EnhancedYangBaxterOperator (Fin N → ℂ))
    (hR : E.R.toLinearMap = ofPairMatrix (braiding (typeA 1) s ρ ρ w₀))
    (hμ : E.μ.toLinearMap = Matrix.toLin'
      (ρ (Uq.K ℂ (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) (-(typeA 1).twoRho))))
    (hb : E.b = 1) : E.a = s ^ (3 : ℤ) := by
  have h := enhancedOperator_a_eq (typeA 1) s
    (pow_index_pow_ne_one (typeA 1) s hw₀.isFiniteType hs) (fun _ => 1) hN ρ hρ w₀ hw₀ E hR hμ hb
  rw [h]
  have h3 := scaledCasimir_typeA_one 1
  norm_num at h3
  rw [h3]

/-- The enhanced Yang–Baxter operator of the module of dimension two of quantum `sl₂`, in the
basis `e_0`, `e_1` of the module: on the trivial braid on one strand its invariant is
`v + v⁻¹` with `v = s ^ 2`. -/
theorem exists_enhancedOperator_typeA_one (hs : ¬ IsOfFinOrder s) :
    ∃ (ρ : Uq ℂ (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[ℂ]
        Matrix (Fin 2) (Fin 2) ℂ) (E : EnhancedYangBaxterOperator (Fin 2 → ℂ)),
      IsHighestWeightSum (typeA 1) s ρ (fun _ _ => 1) ∧
        E.R.toLinearMap = ofPairMatrix (braiding (typeA 1) s ρ ρ [0]) ∧
        E.μ.toLinearMap = Matrix.toLin'
          (ρ (Uq.K ℂ (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
            (-(typeA 1).twoRho))) ∧
        E.a = s ^ (3 : ℤ) ∧ E.b = 1 ∧
        E.invariant (1 : Braid.BraidGroup 1) =
          ((s ^ (2 : ℤ) : ℂˣ) : ℂ) + ((s ^ (-2 : ℤ) : ℂˣ) : ℂ) := by
  have hs4 : (s : ℂ) ^ 4 ≠ 1 := fun h =>
    hs (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by norm_num, Units.ext (by
      rw [Units.val_pow_eq_pow_val, h]
      rfl)⟩)
  have hq := pow_index_pow_ne_one (typeA 1) s isLongestWord_typeA_one.isFiniteType hs
  have hρ := isHighestWeightSum_weylRep_one s hs4
  obtain ⟨E, hR, hμ, -, hb⟩ := exists_enhancedOperator (typeA 1) s hq (fun _ => 1)
    (weylRep s 1 hs4) hρ [0] isLongestWord_typeA_one
  refine ⟨weylRep s 1 hs4, E, hρ, hR, hμ,
    enhancedOperator_a_typeA_one s hs (by norm_num) _ hρ _ isLongestWord_typeA_one E hR hμ hb,
    hb, ?_⟩
  rw [E.invariant_one, hb, hμ, pow_one, Units.val_one, inv_one, one_mul,
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 2)), LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin', weylRep_one_K]
  simp [twoRho_typeA_one, Fin.sum_univ_two, add_comm, Matrix.trace]

/-- **The invariant of the unknot for quantum `sl₂` and its module of dimension two.** The
enhanced Yang–Baxter operator with `b = 1` of any irreducible module of highest weight `1` has
the invariant `v + v⁻¹`, with `v = s ^ 2`, on every braid whose closure is the unknot. -/
theorem enhancedOperator_invariant_unknot_typeA_one (hs : ¬ IsOfFinOrder s) {N : ℕ} (hN : 0 < N)
    (ρ : Uq ℂ (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[ℂ]
      Matrix (Fin N) (Fin N) ℂ)
    (hρ : IsHighestWeightSum (typeA 1) s ρ fun _ _ => 1) (w₀ : List (Fin 1))
    (hw₀ : (typeA 1).IsLongestWord w₀) (E : EnhancedYangBaxterOperator (Fin N → ℂ))
    (hR : E.R.toLinearMap = ofPairMatrix (braiding (typeA 1) s ρ ρ w₀))
    (hμ : E.μ.toLinearMap = Matrix.toLin'
      (ρ (Uq.K ℂ (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) (-(typeA 1).twoRho))))
    (hb : E.b = 1) {n : ℕ} {β : Braid.BraidGroup n} (hβ : Braid.IsClosure β Knot.unknot) :
    E.invariant β = ((s ^ (2 : ℤ) : ℂˣ) : ℂ) + ((s ^ (-2 : ℤ) : ℂˣ) : ℂ) := by
  obtain ⟨ρ', E', hρ', hR', hμ', -, hb', h1⟩ := exists_enhancedOperator_typeA_one s hs
  rw [← h1]
  exact enhancedOperator_invariant_eq (typeA 1) s
    (pow_index_pow_ne_one (typeA 1) s hw₀.isFiniteType hs) (fun _ => 1) hN (by norm_num) ρ ρ'
    hρ hρ' w₀ [0] hw₀ isLongestWord_typeA_one E E' hR hμ hb hR' hμ' hb' hβ
    Braid.ClosedBraid.isClosure_one_unknot (Knot.Link.Equivalent.refl _)

section TwoStrands

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

/-- The trace of the state sum of a braid word on two strands: the trace of `G ⊗ G` times the
product of the matrices of the letters. -/
theorem trace_powOp_mul_wordOp_two_strands (G : Matrix ι ι K) (c : Matrix (ι × ι) (ι × ι) K)
    (w : List (Fin (2 - 1) × Bool)) :
    (powOp G * wordOp c w).trace =
      ∑ a, ∑ b, ∑ a', ∑ b', G a a' * G b b' * twoStrandOp c w (a', b') (a, b) := by
  rw [Matrix.trace, ← (finTwoArrowEquiv ι).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, ← (finTwoArrowEquiv ι).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [wordOp_two_strands]
  simp [powOp, Fin.prod_univ_two]

end TwoStrands

/-- **The mirror image for quantum `sl₂`.** The inverse of the enhanced Yang–Baxter operator of
the module of dimension two of quantum `sl₂`: its inverse `R`-matrix has the matrix of the
braiding, and its invariant of the braid `σ₀³` on two strands is
`s ^ 9 (s ^ (-7) + s ^ (-3) + s - s ^ 9)`, the invariant of `σ₀⁻³` for the operator itself. -/
theorem exists_enhancedOperator_inverse_typeA_one (s : ℂˣ) (hs : ¬ IsOfFinOrder s) :
    ∃ (ρ : Uq ℂ (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[ℂ]
        Matrix (Fin 2) (Fin 2) ℂ) (E : EnhancedYangBaxterOperator (Fin 2 → ℂ)),
      IsHighestWeightSum (typeA 1) s ρ (fun _ _ => 1) ∧
        E.R.symm.toLinearMap = ofPairMatrix (braiding (typeA 1) s ρ ρ [0]) ∧
        E.μ.toLinearMap = Matrix.toLin'
          (ρ (Uq.K ℂ (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
            (-(typeA 1).twoRho))) ∧
        E.b = 1 ∧
        E.invariant (Braid.BraidGroup.mk 2
            (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)])) =
          ((s ^ (9 : ℤ) : ℂˣ) : ℂ) * (((s ^ (-7 : ℤ) : ℂˣ) : ℂ) + ((s ^ (-3 : ℤ) : ℂˣ) : ℂ) +
            (s : ℂ) - ((s ^ (9 : ℤ) : ℂˣ) : ℂ)) := by
  have hs4 : (s : ℂ) ^ 4 ≠ 1 := fun h =>
    hs (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by norm_num, Units.ext (by
      rw [Units.val_pow_eq_pow_val, h]
      rfl)⟩)
  have hq := pow_index_pow_ne_one (typeA 1) s isLongestWord_typeA_one.isFiniteType hs
  have hρ := isHighestWeightSum_weylRep_one s hs4
  obtain ⟨E₀, hR₀, hμ₀, -, hb₀⟩ := exists_enhancedOperator (typeA 1) s hq (fun _ => 1)
    (weylRep s 1 hs4) hρ [0] isLongestWord_typeA_one
  have ha₀ := enhancedOperator_a_typeA_one s hs (by norm_num) _ hρ _ isLongestWord_typeA_one
    E₀ hR₀ hμ₀ hb₀
  obtain ⟨E, hR, hμ, ha, hb⟩ := E₀.exists_inverse
  have hRinv : E.R.toLinearMap =
      ofPairMatrix (braiding (typeA 1) s (weylRep s 1 hs4) (weylRep s 1 hs4) [0])⁻¹ := by
    rw [hR]
    exact E₀.R_symm_toLinearMap hR₀
  have hμ' : E.μ.toLinearMap = Matrix.toLin' (weylRep s 1 hs4
      (Uq.K ℂ (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) (-(typeA 1).twoRho))) := by
    rw [hμ]
    exact hμ₀
  refine ⟨weylRep s 1 hs4, E, hρ, ?_, hμ', hb.trans hb₀, ?_⟩
  · rw [hR, LinearEquiv.symm_symm]
    exact hR₀
  · have hs0 : (s : ℂ) ≠ 0 := s.ne_zero
    have hw : wordWrithe ([((0 : Fin (2 - 1)), true), (0, true), (0, true)]) = 3 := by
      unfold wordWrithe
      rw [Braid.BraidGroup.toAdd_exponentSum_mk]
      simp
    rw [E.invariant_mk_eq hRinv hμ', hw, ha, ha₀, hb, hb₀, List.reverse_cons, List.reverse_cons,
      List.reverse_singleton, trace_powOp_mul_wordOp_two_strands]
    simp only [List.nil_append, List.cons_append, twoStrandOp, if_true, Matrix.one_mul]
    rw [braiding_typeA_one_singleton_inv (weylRep_one_E s hs4 0) (weylRep_one_F s hs4 0)
      (weylRep_one_K s hs4) hq, weylRep_one_K]
    simp [Fin.sum_univ_two, twoRho_typeA_one, Matrix.mul_apply, Fintype.sum_prod_type, zpow_neg]
    field_simp
    ring

/-- The enhanced Yang–Baxter operator of the module of dimension two of quantum `sl₂`, on the
braid `σ₀²` on two strands, whose closure is the Hopf link with positive crossings: the
invariant is `1 + q⁻¹ + q⁻² + q⁻³` with `q = s ^ 4`. -/
theorem exists_enhancedOperator_typeA_one_sq (s : ℂˣ) (hs : ¬ IsOfFinOrder s) :
    ∃ (ρ : Uq ℂ (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[ℂ]
        Matrix (Fin 2) (Fin 2) ℂ) (E : EnhancedYangBaxterOperator (Fin 2 → ℂ)),
      IsHighestWeightSum (typeA 1) s ρ (fun _ _ => 1) ∧
        E.R.toLinearMap = ofPairMatrix (braiding (typeA 1) s ρ ρ [0]) ∧
        E.μ.toLinearMap = Matrix.toLin'
          (ρ (Uq.K ℂ (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
            (-(typeA 1).twoRho))) ∧
        E.b = 1 ∧
        E.invariant (Braid.BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true)])) =
          1 + ((s ^ (-4 : ℤ) : ℂˣ) : ℂ) + ((s ^ (-8 : ℤ) : ℂˣ) : ℂ) +
            ((s ^ (-12 : ℤ) : ℂˣ) : ℂ) := by
  have hs4 : (s : ℂ) ^ 4 ≠ 1 := fun h =>
    hs (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by norm_num, Units.ext (by
      rw [Units.val_pow_eq_pow_val, h]
      rfl)⟩)
  have hq := pow_index_pow_ne_one (typeA 1) s isLongestWord_typeA_one.isFiniteType hs
  have hρ := isHighestWeightSum_weylRep_one s hs4
  obtain ⟨E, hR, hμ, -, hb⟩ := exists_enhancedOperator (typeA 1) s hq (fun _ => 1)
    (weylRep s 1 hs4) hρ [0] isLongestWord_typeA_one
  have ha := enhancedOperator_a_typeA_one s hs (by norm_num) _ hρ _ isLongestWord_typeA_one
    E hR hμ hb
  refine ⟨weylRep s 1 hs4, E, hρ, hR, hμ, hb, ?_⟩
  have hs0 : (s : ℂ) ≠ 0 := s.ne_zero
  have hw : wordWrithe ([((0 : Fin (2 - 1)), true), (0, true)]) = 2 := by
    unfold wordWrithe
    rw [Braid.BraidGroup.toAdd_exponentSum_mk]
    simp
  rw [E.invariant_mk_eq hR hμ, hw, ha, hb, List.reverse_cons, List.reverse_singleton,
    trace_powOp_mul_wordOp_two_strands]
  simp only [List.nil_append, List.cons_append, twoStrandOp, if_true, Matrix.one_mul]
  rw [braiding_typeA_one_singleton (weylRep_one_E s hs4 0) (weylRep_one_F s hs4 0)
    (weylRep_one_K s hs4) hq, weylRep_one_K]
  simp [Fin.sum_univ_two, twoRho_typeA_one, Matrix.mul_apply, Fintype.sum_prod_type, zpow_neg]
  field_simp
  ring

end QuantumInvariant
