/-
The functions on the group of order three with the R-matrix of a bicharacter.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.CyclicThreeCompletion
import Canon.Lemmas.QuantumGroup.QuantumDModule.FunctionModule

/-!
# The functions on `ℤ/3` with a bicharacter R-matrix

For the completion of the bicharacter R-matrix on `ℤ/3`, the matrices `A` of functions and `B`
of pushed monodromy satisfy `ν² B A⁻¹ B⁻¹ A = 1` on every module (`commutator_functions`), and
the monodromy at the character `g ↦ ζ` is `1 ⊗ g²` (`monodromy_characterModule`).
-/

noncomputable section

open TensorProduct

namespace Hopf.RibbonCompletion.CyclicThree

open Hopf.CyclicThree OfRibbonElement

variable {k : Type*} [Field k] [Invertible (3 : k)] {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0)

omit [Invertible (3 : k)] in
/-- An element of `End χ ⊗ X` is its scalar part. -/
theorem eq_one_tmul {X : Type*} [AddCommGroup X] [Module k X]
    (t : Module.End k (characterModule hζ).V ⊗[k] X) :
    t = 1 ⊗ₜ[k] TensorProduct.lid k X ((scalar hζ).rTensor X t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, tmul_add, ← ha, ← hb]
  | tmul f x =>
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, ← smul_tmul]
    refine congrArg (· ⊗ₜ[k] x) ?_
    exact LinearMap.ext_ring ((mul_one (M := k) (f (1 : k))).symm)

/-- `(χ ⊗ id)(R₂₁ R) = 1 ⊗ g²`. -/
theorem monodromy_characterModule :
    (completion hζ).monodromy (characterModule hζ) trivial = 1 ⊗ₜ[k] (gen k ^ 2) :=
  (eq_one_tmul hζ _).trans
    (congrArg (fun y => (1 : Module.End k (characterModule hζ).V) ⊗ₜ[k] y)
      (lid_rTensor_monodromy hζ))

/-- The double braiding of the character `g ↦ ζ` with itself is `ζ²`. -/
theorem rMatrixSwap_mul_rMatrix_characterModule
    (h : (completion hζ).category (characterModule hζ)) :
    ((completion hζ).rMatrixSwap _ _ h h).val * ((completion hζ).rMatrix _ _ h h).val =
      ζ ^ 2 • 1 := by
  rw [← LOperators.actOn_lMinus, ← LOperators.actOn_lPlus, ← map_mul]
  refine (congrArg (actOn k _ _ (characterModule hζ).ρ) (monodromy_characterModule hζ)).trans ?_
  refine TensorProduct.ext' fun (x y : k) => ?_
  change x ⊗ₜ[k] (MonoidAlgebra.lift k k _ (character hζ) (gen k ^ 2) * y) = _
  rw [(lift_character_gen hζ).2, ← smul_eq_mul, TensorProduct.tmul_smul]
  rfl

variable (k) in
/-- The group algebra of `ℤ/3`. -/
private abbrev GroupAlg := MonoidAlgebra k (Multiplicative (ZMod 3))

omit [Invertible (3 : k)] in
/-- The substitution `g^a ⊗ g^b ↦ g^(a - b) ⊗ g^b`. -/
private def shear : GroupAlg k ⊗[k] GroupAlg k →ₐ[k] GroupAlg k ⊗[k] GroupAlg k :=
  Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
    (MonoidAlgebra.lift k (GroupAlg k ⊗[k] GroupAlg k) (Multiplicative (ZMod 3))
      { toFun := fun h => MonoidAlgebra.of k _ h⁻¹ ⊗ₜ[k] MonoidAlgebra.of k _ h
        map_one' := by rw [inv_one, map_one, Algebra.TensorProduct.one_def]
        map_mul' := fun a b => by
          rw [Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, ← map_mul, mul_inv] })
    fun _ _ => Commute.all _ _

/-- The Drinfeld element of the bicharacter R-matrix has order three. -/
private theorem drinfeldElement_pow_three (hζ : ζ ^ 2 + ζ + 1 = 0) :
    drinfeldElement k (Hopf.CyclicThree.rMatrix k ζ (gen k)) ^ 3 = 1 := by
  have hz := algebraMap_rel (B := MonoidAlgebra k (Multiplicative (ZMod 3))) hζ
  have hg := gen_pow_three k
  have h27 : (1 : GroupAlg k) = (⅟3 : k) ^ 3 • 27 := by
    rw [Algebra.smul_def, map_pow,
      show (27 : GroupAlg k) = algebraMap k (GroupAlg k) 3 ^ 3 by rw [map_ofNat]; norm_num,
      ← mul_pow, ← map_mul, invOf_mul_self, map_one, one_pow]
  rw [drinfeldElement_rMatrix ζ (isGroupLikeElem_gen k) hg, smul_pow]
  conv_rhs => rw [h27]
  refine congrArg ((⅟3 : k) ^ 3 • ·) ?_
  simp only [Algebra.smul_def, map_add, map_mul, map_pow, map_one, map_ofNat]
  generalize algebraMap k (GroupAlg k) ζ = z at hz
  generalize gen k = p at hg
  linear_combination (40 + 36 * p + 24 * p ^ 2 + 8 * p ^ 3 + 48 * z + 48 * z * p + 36 * z * p ^ 2 +
    12 * z * p ^ 3 + 66 * z ^ 2 + 45 * z ^ 2 * p + 18 * z ^ 2 * p ^ 2 + 6 * z ^ 2 * p ^ 3 +
    50 * z ^ 3 + 27 * z ^ 3 * p + 3 * z ^ 3 * p ^ 2 + 1 * z ^ 3 * p ^ 3 + 12 * z ^ 4 +
    6 * z ^ 4 * p) * hg + (14 + 42 * p + 42 * p ^ 2 + 34 * z + 9 * z * p + 9 * z * p ^ 2 +
    24 * z ^ 2 + 18 * z ^ 2 * p + 18 * z ^ 2 * p ^ 2 + (-8 * z ^ 3) + 12 * z ^ 3 * p +
    12 * z ^ 3 * p ^ 2 + 8 * z ^ 4) * hz

/-- The sheared R-matrix is `(v ⊗ 1) R`. -/
private theorem shear_rMatrix (hζ : ζ ^ 2 + ζ + 1 = 0) :
    shear (k := k) (Hopf.CyclicThree.rMatrix k ζ (gen k)) =
      (drinfeldElement k (Hopf.CyclicThree.rMatrix k ζ (gen k)) ⊗ₜ[k] (1 : GroupAlg k)) *
        Hopf.CyclicThree.rMatrix k ζ (gen k) := by
  have hp := tmul_one_pow_three (k := k) (gen_pow_three k)
  have e₁ : shear (k := k) (gen k ⊗ₜ[k] (1 : GroupAlg k)) = gen k ⊗ₜ[k] (1 : GroupAlg k) := by
    simp [shear]
  have e₂ : shear (k := k) ((1 : GroupAlg k) ⊗ₜ[k] gen k) =
      ((gen k ^ 2) ⊗ₜ[k] (1 : GroupAlg k)) * ((1 : GroupAlg k) ⊗ₜ[k] gen k) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, gen, ← map_pow,
      show (Multiplicative.ofAdd (1 : ZMod 3)) ^ 2 = (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ by
        decide]
    simp [shear]
  have key : 3 * poly k ζ (gen k ⊗ₜ[k] (1 : GroupAlg k)) (((gen k ^ 2) ⊗ₜ[k] (1 : GroupAlg k)) *
      ((1 : GroupAlg k) ⊗ₜ[k] gen k)) =
      poly k ζ (gen k ⊗ₜ[k] (1 : GroupAlg k)) ((gen k ^ 2) ⊗ₜ[k] (1 : GroupAlg k)) *
        poly k ζ (gen k ⊗ₜ[k] (1 : GroupAlg k)) ((1 : GroupAlg k) ⊗ₜ[k] gen k) := by
    rw [poly_comm ζ (gen k ⊗ₜ[k] (1 : GroupAlg k)), poly_comm ζ (gen k ⊗ₜ[k] (1 : GroupAlg k)),
      poly_comm ζ (gen k ⊗ₜ[k] (1 : GroupAlg k))]
    exact (poly_mul_poly hζ _ _ hp).symm
  have e₃ : (⅟3 : k) •
      poly k ζ (gen k ⊗ₜ[k] (1 : GroupAlg k)) ((gen k ^ 2) ⊗ₜ[k] (1 : GroupAlg k)) =
      drinfeldElement k (Hopf.CyclicThree.rMatrix k ζ (gen k)) ⊗ₜ[k] (1 : GroupAlg k) := by
    rw [drinfeldElement_rMatrix ζ (isGroupLikeElem_gen k) (gen_pow_three k),
      ← poly_self_sq ζ (gen_pow_three k), ← smul_tmul']
    exact congrArg _ (map_poly
      (Algebra.TensorProduct.includeLeft : GroupAlg k →ₐ[k] GroupAlg k ⊗[k] GroupAlg k) ζ _ _).symm
  rw [Hopf.CyclicThree.rMatrix, tensor, map_smul, map_poly, e₁, e₂, invOf_three_smul_eq_mul key,
    e₃]
  rfl

/-- On every module the matrices of functions and of pushed monodromy have
`ν² B A⁻¹ B⁻¹ A = 1`. -/
theorem commutator_functions (W : FDRep k (MonoidAlgebra k (Multiplicative (ZMod 3)))) :
    let a := functionMatrix W
    let b := Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V))
      (translation k (Multiplicative (ZMod 3))) ((completion hζ).monodromy W trivial)
    let ν : Module.End k W.V := ((completion hζ).ribbon W trivial : Module.End k W.V)
    (ν * ν) ⊗ₜ[k] 1 * (b * Ring.inverse a * Ring.inverse b * a) = 1 := by
  intro a b ν
  let Φ : GroupAlg k ⊗[k] GroupAlg k →ₐ[k]
      Module.End k W.V ⊗[k] Module.End k (Multiplicative (ZMod 3) → k) :=
    Algebra.TensorProduct.map W.ρ (translation k (Multiplicative (ZMod 3)))
  set R := Hopf.CyclicThree.rMatrix k ζ (gen k) with hR
  set v := drinfeldElement k R with hv
  have hshear : ∀ t, Φ t * a = a * Φ (shear (k := k) t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_mul, mul_add, hx, hy]
    | tmul c d =>
      induction d using MonoidAlgebra.induction_on with
      | of h =>
        have hd := diagonal_functionMatrix W (MonoidAlgebra.of k _ h)
        rw [(MonoidAlgebra.isGroupLikeElem_of h).comul_eq_tmul_self,
          Algebra.TensorProduct.map_tmul] at hd
        have hc : ∀ u : GroupAlg k,
            (W.ρ u ⊗ₜ[k] (1 : Module.End k (Multiplicative (ZMod 3) → k))) * a =
            a * (W.ρ u ⊗ₜ[k] 1) := fun u => by
          simp only [a, functionMatrix, Finset.mul_sum, Finset.sum_mul,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← map_mul, mul_comm u]
        have hsplit : c ⊗ₜ[k] MonoidAlgebra.of k _ h =
            ((c * MonoidAlgebra.of k _ h⁻¹) ⊗ₜ[k] (1 : GroupAlg k)) *
            (MonoidAlgebra.of k _ h ⊗ₜ[k] MonoidAlgebra.of k _ h) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_assoc, ← map_mul, inv_mul_cancel,
            map_one, mul_one]
        conv_lhs => rw [hsplit, map_mul]
        simp only [Φ, Algebra.TensorProduct.map_tmul, map_one]
        rw [mul_assoc, hd, ← mul_assoc, hc, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one,
          one_mul]
        simp [shear]
      | add x y hx hy => simp only [tmul_add, map_add, add_mul, mul_add, hx, hy]
      | smul r x hx => simp only [tmul_smul, map_smul, smul_mul_assoc, mul_smul_comm, hx]
  have hQ : TensorProduct.comm k (GroupAlg k) (GroupAlg k) R * R =
      Hopf.CyclicThree.rMatrix k (ζ ^ 2) (gen k) :=
    comm_rMatrix_mul_rMatrix hζ (gen_pow_three k)
  have hb : b = Φ (Hopf.CyclicThree.rMatrix k (ζ ^ 2) (gen k)) := by
    have e : (completion hζ).monodromy W trivial =
        leg W (TensorProduct.comm k (GroupAlg k) (GroupAlg k) R * R) :=
      (map_mul (leg W) _ _).symm
    simp only [b, e, hQ]
    generalize Hopf.CyclicThree.rMatrix k (ζ ^ 2) (gen k) = r
    induction r using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => rfl
  have h₁ : R * Hopf.CyclicThree.rMatrix k (ζ ^ 2) (gen k) = 1 :=
    rMatrix_mul_rMatrix_sq hζ (gen_pow_three k)
  have hbinv : Ring.inverse b = Φ R := by
    rw [hb]
    exact Ring.inverse_unit ⟨Φ (Hopf.CyclicThree.rMatrix k (ζ ^ 2) (gen k)), Φ R,
      by rw [← map_mul, mul_comm, h₁, map_one], by rw [← map_mul, h₁, map_one]⟩
  obtain ⟨u, hu⟩ := (isFusionFamily_functionMatrix
    ((isUniversalRMatrix_rMatrix hζ (isGroupLikeElem_gen k)
      (gen_pow_three k)).isRibbonElement_drinfeldElement (fun _ => mul_comm _ _)
      (antipode_drinfeldElement_rMatrix ζ (isGroupLikeElem_gen k) (gen_pow_three k)))).isUnit
    W trivial
  have hu' : (u : Module.End k W.V ⊗[k] _) = a := hu
  have hνν : (ν * ν) ⊗ₜ[k] (1 : Module.End k (Multiplicative (ZMod 3) → k)) =
      Φ ((v * v) ⊗ₜ[k] 1) := by
    show (W.ρ v * W.ρ v) ⊗ₜ[k] (1 : Module.End k _) = _
    simp [Φ]
  rw [mul_assoc (b * Ring.inverse a), hbinv, hshear, ← hu', Ring.inverse_unit,
    mul_assoc b, Units.inv_mul_cancel_left, hνν, hb, ← map_mul, ← map_mul,
    show shear (k := k) R = _ from shear_rMatrix hζ,
    mul_left_comm (Hopf.CyclicThree.rMatrix k (ζ ^ 2) _),
    mul_comm (Hopf.CyclicThree.rMatrix k (ζ ^ 2) _), h₁, mul_one,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← hv, ← pow_two, ← pow_succ,
    drinfeldElement_pow_three hζ, ← Algebra.TensorProduct.one_def, map_one]

end Hopf.RibbonCompletion.CyclicThree

end
