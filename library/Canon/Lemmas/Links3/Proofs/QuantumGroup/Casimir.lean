import Canon.Lemmas.Links3.Proofs.QuantumGroup.CanonicalSum
import Canon.Lemmas.Links3.QuantumGroup.Casimir
import Canon.Lemmas.Links3.QuantumGroup.Specialisation.DualPair
import Canon.Lemmas.Links3.QuantumGroup.Specialisation.Uq
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RMatrix.TwistedComultiplication
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.Casimir

/-!
# The quantum Casimir operator

`Canon.QuantumGroup.casimir` is defined over any field and at any parameter `q`, on the modules of
the quantum group of the root lattice that satisfy `Canon.QuantumGroup.IsPositivelyBounded`. The
official operator `Published3.QuantumGroup.quantumCasimir` is Lusztig's, the sum of the elements
`Ω_ν` of the quantum group over `ℚ(q)` and at his parameter `v = q⁻¹`. The quantum group at `q` is
the one at `q⁻¹` with the `K γ` inverted, and under this identification each operator determines the
other:

* over any field and for every `q` that is not a root of unity, the operator of the proofs is the
  sum of the values of the official elements `Ω_ν` at `q`;
* for the parameter `q` of `ℚ(q)` itself the two operators are the same.

At a root of unity `q` with `q_i ^ 2 ≠ 1` the form is degenerate, so there are no dual bases to
define such an operator with, and the terms of the proofs rest on arbitrary vectors. The proofs
establish the properties of their operator only for `q` that are not roots of unity.

## Main definitions and results

* `inverseEquiv`: the isomorphism of the quantum groups at `q` and `q⁻¹`.
* `isPositivelyBounded_iff`: the condition on the modules.
* `specialise_casimirTerm`, `casimir_eq`: the terms of the operators and the operators, over any
  field and for every `q` that is not a root of unity.
* `inverseEquiv_casimirTerm`, `casimir_eq_quantumCasimir`: the terms and the operators over `ℚ(q)`.
* `not_isNondegenerateAt`: the form at a root of unity.
-/

noncomputable section

namespace Published3.Links.Casimir

open _root_.QuantumGroup Canon.RootDatum.TriangularModel RootDatum Finsupp

section Inverse

variable {I X : Type*} [AddCommGroup X] {D : Canon.CartanDatum I} (R : Canon.RootDatum D X)
  {k : Type*} [Field k] (q : kˣ)

/-- The isomorphism from the quantum group at `q` to the official quantum group at `q⁻¹` with
`E i ↦ E i`, `F i ↦ F i` and `K γ ↦ K (-γ)`. -/
def inverseEquiv : Canon.QuantumGroup R q ≃ₐ[k] Uq k q⁻¹ (latticeDatum R) :=
  (AlgEquiv.ofAlgHom (Canon.QuantumGroup.invParameter R q q⁻¹ rfl)
    (Canon.QuantumGroup.invParameter R q⁻¹ q (inv_inv q).symm)
    (Canon.QuantumGroup.algHom_ext (by simp) (by simp) (by simp))
    (Canon.QuantumGroup.algHom_ext (by simp) (by simp) (by simp))).trans (quantumGroupEquiv R q⁻¹)

/-- The value of the isomorphism on the generators `E i`. -/
@[simp]
theorem inverseEquiv_E (i : I) :
    inverseEquiv R q (Canon.QuantumGroup.E i) = Uq.E k q⁻¹ (latticeDatum R) i := by
  simp [inverseEquiv]

/-- The value of the isomorphism on the generators `F i`. -/
@[simp]
theorem inverseEquiv_F (i : I) :
    inverseEquiv R q (Canon.QuantumGroup.F i) = Uq.F k q⁻¹ (latticeDatum R) i := by
  simp [inverseEquiv]

/-- The value of the isomorphism on the elements `K γ`. -/
@[simp]
theorem inverseEquiv_K (γ : X) :
    inverseEquiv R q (Canon.QuantumGroup.K γ) = Uq.K k q⁻¹ (latticeDatum R) (-γ) := by
  simp [inverseEquiv]

end Inverse

variable {I : Type*} (D : Canon.CartanDatum I)

/-- The upper halves correspond. -/
private theorem inverseEquiv_posHom (x : Pos D (genericParameter ℚ)) :
    inverseEquiv D.rootLattice (genericParameter ℚ) (Canon.QuantumGroup.posHom D _ x) =
      Published.QuantumGroup.plusHom (Or.inr rfl) _ (lusztigAlgebraEquiv D (Or.inl rfl) x) := by
  refine AlgHom.congr_fun (φ₁ := (inverseEquiv D.rootLattice _).toAlgHom.comp
    (Canon.QuantumGroup.posHom D _)) (φ₂ := (Published.QuantumGroup.plusHom (Or.inr rfl) _).comp
      (lusztigAlgebraEquiv D (Or.inl rfl)).toAlgHom) (Pos.hom_ext fun i => ?_) x
  change inverseEquiv D.rootLattice _ (Canon.QuantumGroup.posHom D _ (theta D _ i)) =
    Published.QuantumGroup.plusHom (Or.inr rfl) _ (lusztigAlgebraEquiv D (Or.inl rfl) (theta D _ i))
  rw [lusztigAlgebraEquiv_theta, Published.QuantumGroup.plusHom_theta,
    Canon.QuantumGroup.posHom_theta, inverseEquiv_E]

/-- The lower halves correspond. -/
private theorem inverseEquiv_negHom (x : Pos D (genericParameter ℚ)) :
    inverseEquiv D.rootLattice (genericParameter ℚ) (Canon.QuantumGroup.negHom D _ x) =
      Published.QuantumGroup.minusHom (Or.inr rfl) _ (lusztigAlgebraEquiv D (Or.inl rfl) x) := by
  refine AlgHom.congr_fun (φ₁ := (inverseEquiv D.rootLattice _).toAlgHom.comp
    (Canon.QuantumGroup.negHom D _)) (φ₂ := (Published.QuantumGroup.minusHom (Or.inr rfl) _).comp
      (lusztigAlgebraEquiv D (Or.inl rfl)).toAlgHom) (Pos.hom_ext fun i => ?_) x
  change inverseEquiv D.rootLattice _ (Canon.QuantumGroup.negHom D _ (theta D _ i)) =
    Published.QuantumGroup.minusHom (Or.inr rfl) _ (lusztigAlgebraEquiv D (Or.inl rfl) (theta D _ i))
  rw [lusztigAlgebraEquiv_theta, Published.QuantumGroup.minusHom_theta,
    Canon.QuantumGroup.negHom_theta, inverseEquiv_F]

/-! ### The antipode on the lower half -/

/-- The factor `(-1) ^ |ν| q ^ ((ν, ν) / 2) ∏ q_i ^ (-n_i)` in the value of the antipode on the part
of degree `-ν` of the lower half, for `ν = ∑ n_i α_i`. -/
private def antipodeScalar (ν : I →₀ ℤ) : RatFunc ℚ :=
  RatFunc.X ^ (D.form ν ν / 2) * degreePow (fun i => -((RatFunc.X : RatFunc ℚ) ^ D.d i)⁻¹) ν

/-- The factor when a simple root is added. -/
private theorem antipodeScalar_single_add (i : I) (ν : I →₀ ℤ) :
    antipodeScalar D (single i 1 + ν) =
      -(RatFunc.X ^ (D.form (single i 1) ν) * antipodeScalar D ν) := by
  have hX : (RatFunc.X : RatFunc ℚ) ^ D.d i ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  rw [antipodeScalar, antipodeScalar, form_single_add_div_two, degreePow_single_add
    (fun j => neg_ne_zero.2 (inv_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero))),
    zpow_add₀ RatFunc.X_ne_zero, zpow_add₀ RatFunc.X_ne_zero, zpow_natCast]
  field_simp

/-- The antipode on a monomial in the `F i`. -/
private theorem antipodeCop_word (w : List I) :
    Uq.antipodeCop _ _ _ (inverseEquiv D.rootLattice (genericParameter ℚ)
        (Canon.QuantumGroup.negHom D _ (w.map (theta D (genericParameter ℚ))).prod)) =
      antipodeScalar D (Pos.wordDegree w) • inverseEquiv D.rootLattice (genericParameter ℚ)
        (Canon.QuantumGroup.negHom D _ (Pos.rev D _ (w.map (theta D _)).prod) *
          Canon.QuantumGroup.K (-Pos.wordDegree w)) := by
  induction w with
  | nil =>
    simp [antipodeScalar, degreePow, QuantumGroup.antipodeCop_one, Canon.QuantumGroup.K_zero]
  | cons i w ih =>
    have hK : (Canon.QuantumGroup.K (-Pos.wordDegree w) :
        Canon.QuantumGroup D.rootLattice (genericParameter ℚ)) * Canon.QuantumGroup.F i =
        (RatFunc.X : RatFunc ℚ) ^ (D.form (single i 1) (Pos.wordDegree w)) •
          (Canon.QuantumGroup.F i * Canon.QuantumGroup.K (-Pos.wordDegree w)) := by
      rw [← Canon.QuantumGroup.negHom_theta, Canon.QuantumGroup.K_mul_negHom, neg_neg,
        Pos.twist_theta, map_smul, smul_mul_assoc, D.form_comm, Units.val_zpow_eq_zpow_val]
      rfl
    have hS : Uq.antipodeCop _ _ _ (inverseEquiv D.rootLattice (genericParameter ℚ)
        (Canon.QuantumGroup.F i)) = -inverseEquiv D.rootLattice (genericParameter ℚ)
          (Canon.QuantumGroup.F i * Canon.QuantumGroup.K (-single i 1)) := by
      rw [map_mul, inverseEquiv_F, inverseEquiv_K, neg_neg]
      exact QuantumGroup.antipodeCop_F _ i
    rw [List.map_cons, List.prod_cons, map_mul, map_mul, QuantumGroup.antipodeCop_mul, ih,
      Canon.QuantumGroup.negHom_theta, hS, Pos.wordDegree_cons, antipodeScalar_single_add,
      Pos.rev_mul, Pos.rev_theta, map_mul (Canon.QuantumGroup.negHom D _),
      Canon.QuantumGroup.negHom_theta, mul_neg, neg_smul, smul_mul_assoc, ← map_mul, mul_assoc,
      ← mul_assoc (Canon.QuantumGroup.K _), hK, smul_mul_assoc, mul_smul_comm, map_smul, smul_smul,
      mul_assoc, Canon.QuantumGroup.K_mul_K, mul_comm (antipodeScalar D _), neg_add_rev, mul_assoc]

/-- The antipode on the lower half reverses products, up to a factor and an element `K`. -/
private theorem antipodeCop_negHom {ν : I →₀ ℤ} {x : Pos D (genericParameter ℚ)}
    (hx : x ∈ Pos.degreePart D (genericParameter ℚ) ν) :
    Uq.antipodeCop _ _ _ (inverseEquiv D.rootLattice (genericParameter ℚ)
        (Canon.QuantumGroup.negHom D _ x)) =
      antipodeScalar D ν • inverseEquiv D.rootLattice (genericParameter ℚ)
        (Canon.QuantumGroup.negHom D _ (Pos.rev D _ x) * Canon.QuantumGroup.K (-ν)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    exact antipodeCop_word D w
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, ha, hb, add_mul, smul_add]
  | smul c a _ ha => simp only [map_smul, ha, smul_mul_assoc, smul_comm c]

/-! ### The terms -/

/-- The canonical element of Lusztig's form, in terms of the dual bases of the proofs. -/
private theorem canonicalElement_eq (ν : I →₀ ℕ) :
    LusztigAlgebraB.canonicalElement (cartanDatum D) ν =
      (formScalar D (rootSum ν))⁻¹ •
        ∑ b, lusztigAlgebraEquiv D (Or.inl rfl) (Pos.rev D _
            (Pos.partBasis D (genericParameter ℚ) (rootSum ν) b : Pos D _)) ⊗ₜ[RatFunc ℚ]
          lusztigAlgebraEquiv D (Or.inl rfl)
            (Pos.dualVec D (genericParameter ℚ) (rootSum ν) b : Pos D _) := by
  have hmem {x : Pos D (genericParameter ℚ)}
      (hx : x ∈ Pos.degreePart D (genericParameter ℚ) (rootSum ν)) :
      lusztigAlgebraEquiv D (Or.inl rfl) x ∈ LusztigAlgebraB.weightSpace (cartanDatum D) ν := by
    rw [← map_degreePart_lusztigAlgebraEquiv]
    exact ⟨x, hx, rfl⟩
  refine Eq.symm (LusztigAlgebraB.eq_canonicalElement (cartanDatum D) ?_ fun x hx => ?_)
  · exact Submodule.smul_mem _ _ (sum_mem fun b _ =>
      ⟨⟨_, hmem (Pos.rev_mem (Pos.partBasis D _ _ b).2)⟩ ⊗ₜ ⟨_, hmem (Pos.dualVec D _ _ b).2⟩, rfl⟩)
  rw [← map_degreePart_lusztigAlgebraEquiv] at hx
  obtain ⟨x, hx, rfl⟩ := hx
  change TensorProduct.lid _ _ (TensorProduct.map (LusztigAlgebraB.form (cartanDatum D)
    (lusztigAlgebraEquiv D (Or.inl rfl) x)) _ _) = lusztigAlgebraEquiv D (Or.inl rfl) x
  rw [map_smul, map_smul, map_sum, map_sum, inv_smul_eq_iff₀ (formScalar_ne_zero D _)]
  conv_rhs => rw [← Pos.sum_pairing_smul_dualVec (isNondegenerateAt_generic D ν) hx, map_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [TensorProduct.map_tmul, TensorProduct.lid_tmul, LusztigAlgebraB.form_symm,
    form_lusztigAlgebraEquiv D (Pos.rev_mem (Pos.partBasis D _ _ b).2) hx, Pos.rev_rev, map_smul,
    smul_smul, LinearMap.id_apply]

/-- The norms of the elements of the root lattice are even. -/
private theorem even_form (ν : I →₀ ℤ) : Even (D.form ν ν) := by
  induction ν using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    have h : D.form (a + b) (a + b) = D.form a a + D.form b b + 2 * D.form a b := by
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, D.form_comm b a]
      ring
    exact h ▸ (ha.add hb).add (even_two_mul _)
  | single i n =>
    rw [D.form_single, D.dot_self]
    exact ((even_two_mul _).mul_left _).mul_left _

/-- The factors `degreePow` are multiplicative. -/
private theorem degreePow_mul (a b : I → RatFunc ℚ) (ν : I →₀ ℤ) :
    degreePow a ν * degreePow b ν = degreePow (fun i => a i * b i) ν := by
  simp only [degreePow, mul_zpow]
  exact (Finsupp.prod_mul ..).symm

/-- The official coefficient `(-1) ^ |ν| v_ν`. -/
private theorem casimirCoeff_official (ν : I →₀ ℕ) :
    QuantumGroup.casimirCoeff (cartanDatum D) ν =
      degreePow (fun i => -((RatFunc.X : RatFunc ℚ) ^ D.d i)⁻¹) (rootSum ν) := by
  rw [QuantumGroup.casimirCoeff, degreePow, rootSum,
    Finsupp.prod_mapRange_index fun _ => zpow_zero _, Finsupp.sum, Finsupp.sum,
    Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_comm (ν i), pow_mul, inv_pow, ← mul_pow, neg_one_mul]
  exact (zpow_natCast _ _).symm

/-- The coefficient of the proofs is the product of the factors that occur. -/
private theorem casimirCoeff_eq (ν : I →₀ ℤ) :
    Canon.QuantumGroup.casimirCoeff D (genericParameter ℚ) ν =
      degreePow (fun i => -((RatFunc.X : RatFunc ℚ) ^ D.d i)⁻¹) ν * (formScalar D ν)⁻¹ *
        antipodeScalar D ν * RatFunc.X ^ (-D.form ν ν) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h2 : (RatFunc.X : RatFunc ℚ) ^ (-D.form ν ν) =
      RatFunc.X ^ (-(D.form ν ν / 2)) * RatFunc.X ^ (-(D.form ν ν / 2)) := by
    rw [← zpow_add₀ hX, ← neg_add, ← two_mul, Int.two_mul_ediv_two_of_even (even_form D ν)]
  have h3 : (RatFunc.X : RatFunc ℚ) ^ (-(D.form ν ν / 2)) * RatFunc.X ^ (D.form ν ν / 2) = 1 := by
    rw [← zpow_add₀ hX, neg_add_cancel, zpow_zero]
  have h4 : (RatFunc.X : RatFunc ℚ) ^ (-(D.form ν ν / 2)) ≠ 0 := zpow_ne_zero _ hX
  calc Canon.QuantumGroup.casimirCoeff D (genericParameter ℚ) ν =
      degreePow (fun i => -((RatFunc.X : RatFunc ℚ) ^ D.d i)⁻¹ *
        (((RatFunc.X : RatFunc ℚ) ^ D.d i)⁻¹ - RatFunc.X ^ D.d i) *
          -((RatFunc.X : RatFunc ℚ) ^ D.d i)⁻¹) ν := by
        refine Finset.prod_congr rfl fun i _ => congrArg (· ^ _) ?_
        have h5 : (RatFunc.X : RatFunc ℚ) ^ (-(2 * (D.d i : ℤ))) =
            ((RatFunc.X : RatFunc ℚ) ^ D.d i)⁻¹ * ((RatFunc.X : RatFunc ℚ) ^ D.d i)⁻¹ := by
          rw [two_mul, neg_add, zpow_add₀ hX, zpow_neg, zpow_natCast]
        rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, h5, Units.val_inv_eq_inv_val,
          Units.val_pow_eq_pow_val, Units.val_mk0]
        ring
    _ = _ := by
      rw [← degreePow_mul, ← degreePow_mul, h2, formScalar, antipodeScalar, mul_inv, inv_inv]
      generalize degreePow _ ν = a, degreePow _ ν = b
      field_simp
      linear_combination (-b ^ 2 * a) * h3

/-- **The terms.** The isomorphism `inverseEquiv` carries the terms of the operator of the proofs to
the terms `Ω_ν` of the official operator. -/
theorem inverseEquiv_casimirTerm (ν : I →₀ ℕ) :
    inverseEquiv D.rootLattice (genericParameter ℚ)
        (Canon.QuantumGroup.casimirTerm D (genericParameter ℚ) (rootSum ν)) =
      QuantumGroup.casimirTerm (latticeDatum D.rootLattice) ν := by
  rw [QuantumGroup.casimirTerm_eq, canonicalElement_eq, map_smul, map_sum, casimirCoeff_official,
    Canon.QuantumGroup.casimirTerm, casimirCoeff_eq, mul_assoc, map_smul, mul_smul, mul_smul,
    Pos.canonicalSum, Finset.sum_mul, map_sum]
  congr 2
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [QuantumGroup.sandwich_tmul, mul_one, ← inverseEquiv_posHom, ← inverseEquiv_negHom,
    antipodeCop_negHom D (Pos.rev_mem (Pos.partBasis D _ _ b).2), Pos.rev_rev, smul_mul_assoc,
    ← map_mul, mul_assoc, Canon.QuantumGroup.K_mul_posHom,
    Pos.twist_of_mem (Pos.dualVec D _ _ b).2, map_smul, smul_mul_assoc, mul_smul_comm, map_smul,
    smul_smul, map_neg, LinearMap.neg_apply, Units.val_zpow_eq_zpow_val, ← mul_assoc]
  rfl

/-! ### The modules and the operators -/

variable {D}

/-- **The condition on the modules.** For a module over the quantum group of the root lattice and
over an official quantum group, at any parameters, with the same action of the `E i`, the two
conditions are equivalent. -/
theorem isPositivelyBounded_iff {k : Type*} [Field k] {q q' : kˣ} {Λ : Type*} [AddCommGroup Λ]
    {R : LatticeDatum (cartanDatum D) Λ} {V : Type*} [AddCommGroup V] [Module k V]
    [Module (Canon.QuantumGroup D.rootLattice q) V]
    [IsScalarTower k (Canon.QuantumGroup D.rootLattice q) V] [Module (Uq k q' R) V]
    (hE : ∀ i (m : V),
      (Canon.QuantumGroup.E i : Canon.QuantumGroup D.rootLattice q) • m = Uq.E k q' R i • m) :
    Canon.QuantumGroup.IsPositivelyBounded D q V ↔ QuantumGroup.IsPositivelyBounded q' R V := by
  have hw (w : List I) (m : V) : Canon.QuantumGroup.posHom D q (w.map (theta D q)).prod • m =
      (w.map (Uq.E k q' R)).prod • m := by
    induction w with
    | nil => simp
    | cons i w ih =>
      rw [List.map_cons, List.prod_cons, map_mul, mul_smul, ih, Canon.QuantumGroup.posHom_theta, hE,
        List.map_cons, List.prod_cons, mul_smul]
  refine forall_congr' fun m => ?_
  rw [← Set.finite_image_iff (rootSum_injective (I := I)).injOn]
  refine iff_of_eq (congrArg _ (Set.ext fun ν => ⟨?_, ?_⟩))
  · rintro ⟨x, hx, hxm⟩
    by_contra h
    refine hxm ?_
    clear hxm
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, rfl, rfl⟩ := hx
      rw [hw]
      by_contra h0
      exact h ⟨_, ⟨w, rfl, h0⟩, (wordDegree_eq_rootSum w).symm⟩
    | zero => rw [map_zero, zero_smul]
    | add a b _ _ ha hb => rw [map_add, add_smul, ha, hb, add_zero]
    | smul c a _ ha => rw [map_smul, smul_assoc, ha, smul_zero]
  · rintro ⟨_, ⟨w, rfl, hwm⟩, rfl⟩
    exact ⟨_, wordDegree_eq_rootSum w ▸ Pos.word_mem_degreePart w, (hw w m).trans_ne hwm⟩

/-- The operator of the proofs as a sum over the degrees `∑ n_i α_i` for natural numbers `n_i`. -/
private theorem casimir_apply_eq_finsum {k : Type*} [Field k] {q : kˣ} {V : Type*} [AddCommGroup V]
    [Module k V] [Module (Canon.QuantumGroup D.rootLattice q) V]
    [IsScalarTower k (Canon.QuantumGroup D.rootLattice q) V]
    (hV : Canon.QuantumGroup.IsPositivelyBounded D q V) (m : V) :
    Canon.QuantumGroup.casimir hV m =
      ∑ᶠ ν : I →₀ ℕ, Canon.QuantumGroup.casimirTerm D q (rootSum ν) • m := by
  have h0 (ν : I →₀ ℤ) (hν : ν ∉ Set.range rootSum) :
      Canon.QuantumGroup.casimirTerm D q ν • m = 0 := by
    refine Canon.QuantumGroup.casimirTerm_smul_eq_zero fun x hx => ?_
    have hbot : Pos.degreePart D q ν = ⊥ := by
      rw [Pos.degreePart, Submodule.span_eq_bot]
      rintro _ ⟨w, rfl, rfl⟩
      exact absurd ⟨_, (wordDegree_eq_rootSum w).symm⟩ hν
    rw [hbot, Submodule.mem_bot] at hx
    rw [hx, map_zero, zero_smul]
  rw [Canon.QuantumGroup.casimir_apply, ← finsum_mem_univ,
    finsum_mem_inter_support_eq' _ Set.univ (Set.range rootSum) fun ν hν =>
      ⟨fun _ => by_contra fun h1 => hν (h0 ν h1), fun _ => Set.mem_univ ν⟩,
    finsum_mem_range rootSum_injective]

/-- **The quantum Casimir operator over `ℚ(q)`.** On a module over the official quantum group of the
root lattice at `v = q⁻¹`, regarded as a module over the quantum group of the proofs at `q` by the
isomorphism `inverseEquiv`, the operator of the proofs is the official one. -/
theorem casimir_eq_quantumCasimir {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]
    [Module (Canon.QuantumGroup D.rootLattice (genericParameter ℚ)) V]
    [IsScalarTower (RatFunc ℚ) (Canon.QuantumGroup D.rootLattice (genericParameter ℚ)) V]
    [Module (Uq (RatFunc ℚ) (genericParameter ℚ)⁻¹ (latticeDatum D.rootLattice)) V]
    [IsScalarTower (RatFunc ℚ)
      (Uq (RatFunc ℚ) (genericParameter ℚ)⁻¹ (latticeDatum D.rootLattice)) V]
    (h : ∀ (x : Canon.QuantumGroup D.rootLattice (genericParameter ℚ)) (m : V),
      x • m = inverseEquiv D.rootLattice (genericParameter ℚ) x • m)
    (hV : Canon.QuantumGroup.IsPositivelyBounded D (genericParameter ℚ) V)
    (hM : QuantumGroup.IsPositivelyBounded (genericParameter ℚ)⁻¹ (latticeDatum D.rootLattice) V) :
    Canon.QuantumGroup.casimir hV =
      QuantumGroup.quantumCasimir (latticeDatum D.rootLattice) hM :=
  LinearMap.ext fun m => (casimir_apply_eq_finsum hV m).trans <| finsum_congr fun ν =>
    (h _ m).trans (congrArg (· • m) (inverseEquiv_casimirTerm D ν))

/-! ### Other fields and parameters -/

section Value

variable {k : Type*} [Field k] {q : kˣ}

/-- The value of the isomorphism on combinations of words in the `F i`. -/
private theorem inverseEquiv_negHom_eval (x : List I →₀ k) :
    inverseEquiv D.rootLattice q (Canon.QuantumGroup.negHom D q (Words.eval (theta D q) x)) =
      Words.eval (Uq.F k q⁻¹ (latticeDatum D.rootLattice)) x := by
  rw [← AlgEquiv.coe_toAlgHom, Words.map_eval, Words.map_eval]
  simp

/-- The value of the isomorphism on combinations of words in the `E i`. -/
private theorem inverseEquiv_posHom_eval (x : List I →₀ k) :
    inverseEquiv D.rootLattice q (Canon.QuantumGroup.posHom D q (Words.eval (theta D q) x)) =
      Words.eval (Uq.E k q⁻¹ (latticeDatum D.rootLattice)) x := by
  rw [← AlgEquiv.coe_toAlgHom, Words.map_eval, Words.map_eval]
  simp

/-- The terms of the operator of the proofs in terms of dual families of words. -/
private theorem inverseEquiv_casimirTerm_eq [DecidableEq I] (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ν : I →₀ ℕ) {n : ℕ} {b b' : Fin n → List I →₀ k}
    (h : Words.IsDualPair q (cartanDatum D) (Finsupp.toMultiset ν) b b') :
    inverseEquiv D.rootLattice q (Canon.QuantumGroup.casimirTerm D q (rootSum ν)) =
      (Canon.QuantumGroup.casimirCoeff D q (rootSum ν) * wordScalar D q (Finsupp.toMultiset ν) *
        ((q ^ D.form (rootSum ν) (rootSum ν) : kˣ) : k)) •
      ∑ s, Words.eval (Uq.F k q⁻¹ (latticeDatum D.rootLattice)) (b s) *
        Uq.K k q⁻¹ (latticeDatum D.rootLattice) (rootSum ν) *
          Words.eval (Uq.E k q⁻¹ (latticeDatum D.rootLattice)) (b' s) := by
  have hν := Canon.QuantumGroup.isNondegenerateAt (D := D) (fun n hn => hq n hn.ne') (rootSum ν)
  rw [Canon.QuantumGroup.casimirTerm, canonicalSum_eq hq hν h, smul_mul_assoc, smul_smul, map_smul,
    mul_smul _ ((q ^ _ : kˣ) : k), Finset.sum_mul, map_sum, Finset.smul_sum, Finset.smul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => congrArg _ ?_
  have hb : Words.eval (theta D q) (b' s) ∈ Pos.degreePart D q (rootSum ν) :=
    eval_mem_degreePart (h.mem' s)
  have hK : Canon.QuantumGroup.posHom D q (Words.eval (theta D q) (b' s)) *
      Canon.QuantumGroup.K (-rootSum ν) = ((q ^ D.form (rootSum ν) (rootSum ν) : kˣ) : k) •
        (Canon.QuantumGroup.K (-rootSum ν) *
          Canon.QuantumGroup.posHom D q (Words.eval (theta D q) (b' s))) := by
    rw [Canon.QuantumGroup.K_mul_posHom, Pos.twist_of_mem hb, map_smul, smul_mul_assoc, smul_smul,
      ← Units.val_mul, ← zpow_add, map_neg, LinearMap.neg_apply, add_neg_cancel, zpow_zero,
      Units.val_one, one_smul]
  rw [Canon.QuantumGroup.halvesMul, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, mul_assoc, hK, mul_smul_comm, map_smul,
    map_mul, map_mul, inverseEquiv_K, neg_neg, inverseEquiv_negHom_eval, inverseEquiv_posHom_eval,
    mul_assoc]

/-- The coefficient of the term of degree `∑ n_i α_i` for natural numbers `n_i`. -/
private theorem casimirCoeff_rootSum (q : kˣ) (ν : I →₀ ℕ) :
    Canon.QuantumGroup.casimirCoeff D q (rootSum ν) =
      ∏ i ∈ ν.support, (-(((q ^ (D.d i : ℤ) : kˣ) : k) - ((q ^ (-(D.d i : ℤ)) : kˣ) : k)) *
        ((q ^ (-(2 * (D.d i : ℤ))) : kˣ) : k)) ^ ν i := by
  rw [Canon.QuantumGroup.casimirCoeff, rootSum, Finsupp.prod_mapRange_index fun _ => zpow_zero _,
    Finsupp.prod]
  simp only [zpow_natCast, zpow_neg]

/-- The coefficients of the terms have values. -/
private theorem casimirCoeff_mem_valueGraph {F : Type*} [Field F] {x v : Fˣ} {q p : kˣ}
    (hvp : ∀ n : ℤ, (((v ^ n : Fˣ) : F), ((p ^ n : kˣ) : k)) ∈ valueGraph x q) (ν : I →₀ ℕ) :
    (Canon.QuantumGroup.casimirCoeff D v (rootSum ν),
      Canon.QuantumGroup.casimirCoeff D p (rootSum ν)) ∈ valueGraph x q := by
  have h := prod_mem (t := ν.support) fun i _ => pow_mem (mul_mem (neg_mem (sub_mem (hvp (D.d i))
    (hvp (-(D.d i : ℤ))))) (hvp (-(2 * (D.d i : ℤ))))) (ν i)
  rw [casimirCoeff_rootSum, casimirCoeff_rootSum]
  convert h using 1
  exact Prod.ext (by rw [Prod.fst_prod]; rfl) (by rw [Prod.snd_prod]; rfl)

/-- The factors between the two forms have values. -/
private theorem wordScalar_mem_valueGraph {F : Type*} [Field F] {x v : Fˣ} {q p : kˣ}
    (hx : Transcendental ℤ (x : F))
    (hvp : ∀ n : ℤ, (((v ^ n : Fˣ) : F), ((p ^ n : kˣ) : k)) ∈ valueGraph x q)
    (hp : ∀ n : ℕ, n ≠ 0 → p ^ n ≠ 1) (ν : Multiset I) :
    (wordScalar D v ν, wordScalar D p ν) ∈ valueGraph x q := by
  induction ν using Multiset.induction_on with
  | empty => exact one_mem _
  | cons i ν ih =>
    rw [wordScalar, wordScalar, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.prod_cons]
    exact mul_mem (cst_mem_valueGraph hvp hx (Words.cst_ne_zero hp i)) ih

/-- Lusztig's parameter `v = q⁻¹` is transcendental over `ℤ`. -/
private theorem transcendental_genericParameter_inv : @Transcendental ℤ (RatFunc ℚ) _ _
    (Ring.toIntAlgebra _) (((genericParameter ℚ)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) :=
  transcendental_inv (x := genericParameter ℚ) (by
    convert transcendental_int_ratFunc_X; exacts [Subsingleton.elim _ _, rfl])

/-- The terms of the operator of the proofs are the values of the official terms `Ω_ν`. -/
private theorem casimirTerm_mem_valueGraph (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (ν : I →₀ ℕ) :
    (QuantumGroup.casimirTerm (latticeDatum D.rootLattice) ν,
      inverseEquiv D.rootLattice q (Canon.QuantumGroup.casimirTerm D q (rootSum ν))) ∈
        Uq.valueGraph (genericParameter ℚ)⁻¹ q⁻¹ (latticeDatum D.rootLattice) := by
  classical
  have hx := transcendental_genericParameter_inv
  have hvp (n : ℤ) : (((genericParameter ℚ ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ), ((q ^ n : kˣ) : k)) ∈
      valueGraph (genericParameter ℚ)⁻¹ q⁻¹ := by
    have h := zpow_mem_valueGraph (x := (genericParameter ℚ)⁻¹) (q := q⁻¹) (-n)
    rwa [inv_zpow', inv_zpow', neg_neg] at h
  have hX := hvp 1
  rw [zpow_one, zpow_one] at hX
  obtain ⟨n, b, b', hb, hb', h, h'⟩ :=
    exists_isDualPair_of_mem_valueGraph (C := cartanDatum D) hx hvp hq (Finsupp.toMultiset ν)
  rw [← inverseEquiv_casimirTerm,
    inverseEquiv_casimirTerm_eq (pow_ne_one_of_mem_valueGraph hx hX hq) ν h,
    inverseEquiv_casimirTerm_eq hq ν h']
  have h1 := Uq.smul_mem_valueGraph (mul_mem (mul_mem (casimirCoeff_mem_valueGraph (D := D) hvp ν)
    (wordScalar_mem_valueGraph (D := D) hx hvp hq (Finsupp.toMultiset ν)))
      (hvp (D.form (rootSum ν) (rootSum ν)))) (sum_mem (t := Finset.univ) fun s _ =>
    Uq.eval_mul_K_mul_eval_mem_valueGraph (R := latticeDatum D.rootLattice) (hb s) (hb' s)
      (rootSum ν))
  rw [Prod.fst_sum, Prod.snd_sum] at h1
  exact h1

/-- The official elements `Ω_ν` have a value at every `q` that is not a root of unity. -/
theorem casimirTerm_mem_domain (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (ν : I →₀ ℕ) :
    QuantumGroup.casimirTerm (latticeDatum D.rootLattice) ν ∈
      (Uq.valueAt (genericParameter ℚ)⁻¹ q⁻¹ (latticeDatum D.rootLattice)).domain :=
  ⟨_, casimirTerm_mem_valueGraph hq ν, rfl⟩

/-- **The terms.** Over any field and for every `q` that is not a root of unity, the isomorphism
`inverseEquiv` carries the terms of the operator of the proofs to the values at `q` of the official
elements `Ω_ν`. -/
theorem specialise_casimirTerm (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (ν : I →₀ ℕ) :
    Uq.valueAt (genericParameter ℚ)⁻¹ q⁻¹ (latticeDatum D.rootLattice)
        ⟨QuantumGroup.casimirTerm (latticeDatum D.rootLattice) ν, casimirTerm_mem_domain hq ν⟩ =
      inverseEquiv D.rootLattice q (Canon.QuantumGroup.casimirTerm D q (rootSum ν)) := by
  refine ((LinearPMap.image_iff _).2 ((Uq.mem_graph_valueAt transcendental_genericParameter_inv
    fun n hn h => hq n hn ?_).2 (casimirTerm_mem_valueGraph hq ν))).symm
  rwa [inv_pow, inv_eq_one] at h

/-- **The quantum Casimir operator.** Over any field and for every `q` that is not a root of unity,
on a module over the official quantum group of the root lattice at `q⁻¹`, regarded as a module over
the quantum group of the proofs at `q` by the isomorphism `inverseEquiv`, the operator of the proofs
is `∑ Ω_ν(q)`, where `Ω_ν(q)` is the value at `q` of the term `Ω_ν` of the official operator. -/
theorem casimir_eq (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {V : Type*} [AddCommGroup V] [Module k V]
    [Module (Canon.QuantumGroup D.rootLattice q) V]
    [IsScalarTower k (Canon.QuantumGroup D.rootLattice q) V]
    [Module (Uq k q⁻¹ (latticeDatum D.rootLattice)) V]
    (h : ∀ (x : Canon.QuantumGroup D.rootLattice q) (m : V),
      x • m = inverseEquiv D.rootLattice q x • m)
    (hV : Canon.QuantumGroup.IsPositivelyBounded D q V) (m : V) :
    Canon.QuantumGroup.casimir hV m =
      ∑ᶠ ν : I →₀ ℕ, Uq.valueAt (genericParameter ℚ)⁻¹ q⁻¹ (latticeDatum D.rootLattice)
        ⟨QuantumGroup.casimirTerm _ ν, casimirTerm_mem_domain hq ν⟩ • m :=
  (casimir_apply_eq_finsum hV m).trans <| finsum_congr fun ν =>
    (h _ m).trans (congrArg (· • m) (specialise_casimirTerm hq ν).symm)

/-! ### Roots of unity -/

/-- The skew derivation of a power of a generator. -/
private theorem leftDeriv_theta_pow (i : I) (n : ℕ) :
    Pos.leftDeriv D q i (theta D q i ^ (n + 1)) =
      (∑ m ∈ Finset.range (n + 1), ((q ^ (2 * D.d i) : kˣ) : k) ^ m) • theta D q i ^ n := by
  classical
  induction n with
  | zero => simp [Pos.leftDeriv_theta]
  | succ n ih =>
    rw [pow_succ', Pos.leftDeriv_mul, ih, Pos.leftDeriv_theta, if_pos rfl, Pos.twist_theta,
      one_mul, Finset.sum_range_succ' _ (n + 1), add_comm, add_smul, pow_zero, one_smul,
      smul_mul_smul_comm, ← pow_succ', Finset.mul_sum, D.form_single, D.dot_self]
    have h : ((q ^ (1 * (1 * (2 * (D.d i : ℤ)))) : kˣ) : k) = ((q ^ (2 * D.d i) : kˣ) : k) := by
      rw [one_mul, one_mul]
      norm_cast
    simp only [h, ← pow_succ']

/-- The powers of the generators are not zero. -/
private theorem theta_pow_ne_zero (i : I) (n : ℕ) : (theta D q i : Pos D q) ^ n ≠ 0 := by
  classical
  let f : Pos D q →ₐ[k] Polynomial k := Pos.lift (fun l => if l = i then Polynomial.X else 0)
    fun a b h => by
      refine Finset.sum_eq_zero fun s hs => smul_eq_zero_of_right _ ?_
      have := D.a_nonpos h
      dsimp only
      by_cases hb : b = i
      · rw [if_neg (hb ▸ h)]
        rcases s with _ | s
        · rw [zero_pow (by omega), zero_mul, zero_mul]
        · rw [zero_pow s.succ_ne_zero, mul_zero]
      · rw [if_neg hb, mul_zero, zero_mul]
  intro h
  have h1 := congrArg f h
  rw [map_pow, map_zero, show f (theta D q i) = Polynomial.X from
    (Pos.lift_theta _ _ i).trans (if_pos rfl)] at h1
  exact pow_ne_zero n Polynomial.X_ne_zero h1

/-- **Roots of unity.** If `q_i ^ 2 ≠ 1` is a root of unity, with `(q_i ^ 2) ^ n = 1`, the form of
the proofs is degenerate in degree `n α_i`: there are no dual bases. -/
theorem not_isNondegenerateAt {i : I} {n : ℕ} (hn : n ≠ 0) (h : (q ^ (2 * D.d i)) ^ n = 1)
    (h1 : q ^ (2 * D.d i) ≠ 1) : ¬Pos.IsNondegenerateAt D q (rootSum (single i n)) := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h2 : ∑ m ∈ Finset.range (n + 1), ((q ^ (2 * D.d i) : kˣ) : k) ^ m = 0 := by
    rw [geom_sum_eq (fun h2 => h1 (Units.ext h2)), ← Units.val_pow_eq_pow_val, h, Units.val_one,
      sub_self, zero_div]
  have h0 (j : I) : Pos.leftDeriv D q j (theta D q i ^ (n + 1)) = 0 := by
    by_cases hj : i = j
    · rw [← hj, leftDeriv_theta_pow, h2, zero_smul]
    · clear hn h h2
      induction n with
      | zero => rw [zero_add, pow_one, Pos.leftDeriv_theta, if_neg hj]
      | succ n ih =>
        rw [pow_succ', Pos.leftDeriv_mul, ih, Pos.leftDeriv_theta, if_neg hj, zero_mul, mul_zero,
          add_zero]
  have h3 : Pos.wordDegree (List.replicate (n + 1) i) = rootSum (single i (n + 1)) := by
    rw [Pos.wordDegree, List.map_replicate, List.sum_replicate, rootSum, mapRange_single]
    simp
  rw [← h3]
  refine fun hN => theta_pow_ne_zero i (n + 1) (hN _ ?_ fun y hy => ?_)
  · simpa using Pos.word_mem_degreePart (D := D) (q := q) (List.replicate (n + 1) i)
  · induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, hw, rfl⟩ := hy
      cases w with
      | nil =>
        have h4 := DFunLike.congr_fun (hw.trans h3) i
        simp [rootSum] at h4
        omega
      | cons j w =>
        rw [List.map_cons, List.prod_cons, Pos.pairing_theta_mul, h0, map_zero]
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
    | smul c a _ ha => rw [map_smul, LinearMap.smul_apply, ha, smul_zero]

end Value

end Published3.Links.Casimir
