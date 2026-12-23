/-
The tensor evaluation weighted by the charge, on planar algebras given by generators and
relations.
-/
import Canon.PlanarAlgebra.Presented
import Canon.Lemmas.PlanarAlgebra.Charge
import Canon.Lemmas.PlanarAlgebra.TensorOperations
import Canon.Lemmas.PlanarAlgebra.PresentationBasics

/-!
# The tensor evaluation weighted by the charge

The tensor evaluation of a tangle, multiplied by a unit `u` of the ground ring raised to the
charge of the tangle, is still multiplicative for stacking, and surrounding by an annular tangle
still acts linearly on it.  So a set of relations that it kills is killed inside every annular
tangle, and the algebras presented by these relations map to the matrix algebras on colourings.
In this model a closed string with unshaded outer region is `u` times the number of colours,
and one with shaded outer region is `u⁻¹` times that number.

## Main results

* `PlanarAlgebraB.Presented.mk_eq_zero_of_mem`: a relation vanishes in the presented algebra.
* `PlanarAlgebraB.Presented.exists_algHom_chargeTensor`: the homomorphisms from the presented
  algebras to matrices, when the weighted tensor evaluation kills the relations.
* `PlanarAlgebraB.Tensor.chargeToFun_of_box`, `PlanarAlgebraB.Tensor.chargeToFun_of_closeRight_box`,
  `PlanarAlgebraB.Tensor.chargeToFun_of_capLeft_box`: the values of a box, and of the two closed
  strings that carry a box on one string.
* `PlanarAlgebraB.Tensor.chargeToFun_of_closeRight_one`,
  `PlanarAlgebraB.Tensor.chargeToFun_of_capLeft_one`: the values of the two closed strings.
-/

universe u w

namespace PlanarAlgebraB

variable {L : ℕ → Type u}

namespace Tensor

open WordCalc

variable {K : Type*} [CommRing K] {I : Type*} [Fintype I] [DecidableEq I]

variable (c : Kˣ) (τ : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K)

/-- The tensor evaluation of a tangle times the unit `c` raised to its charge, as a
homomorphism from the monoid of tangles with `k` end points on both edges. -/
noncomputable def chargeEvalHom (k : ℕ) :
    TangleB L false k k →* Matrix (Fin k → I) (Fin k → I) K where
  toFun T := ((c ^ T.charge : Kˣ) : K) • eval τ T
  map_one' := by rw [TangleB.charge_one, zpow_zero, Units.val_one, one_smul, eval_one]
  map_mul' T T' := by
    rw [TangleB.charge_mul, zpow_add, Units.val_mul, eval_mul, smul_mul_smul_comm]

/-- The weighted tensor evaluation extended linearly to formal combinations of tangles. -/
noncomputable def chargeToFun (k : ℕ) :
    MonoidAlgebra K (TangleB L false k k) →ₐ[K] Matrix (Fin k → I) (Fin k → I) K :=
  MonoidAlgebra.lift K (Matrix (Fin k → I) (Fin k → I) K) (TangleB L false k k)
    (chargeEvalHom c τ k)

/-- On the multiple `a` of a tangle `T`, the weighted tensor evaluation is `a` times the unit
raised to the charge of `T` times the evaluation of `T`. -/
theorem chargeToFun_single (k : ℕ) (T : TangleB L false k k) (a : K) :
    chargeToFun c τ k (MonoidAlgebra.single T a) = a • ((c ^ T.charge : Kˣ) : K) • eval τ T :=
  MonoidAlgebra.lift_single _ _ _

/-- On a tangle, the weighted tensor evaluation is the unit raised to its charge times its
evaluation. -/
theorem chargeToFun_of (k : ℕ) (T : TangleB L false k k) :
    chargeToFun c τ k (MonoidAlgebra.of K _ T) = ((c ^ T.charge : Kˣ) : K) • eval τ T :=
  MonoidAlgebra.lift_of _ _

/-- Surrounding a formal combination of tangles by an annular tangle applies to its weighted
tensor evaluation a scalar multiple of the linear map of the annular tangle. -/
theorem chargeToFun_mapDomain_act {j k : ℕ} (A : AnnularTangle L j k) :
    ∃ a : K, ∀ x : MonoidAlgebra K (TangleB L false j j),
      chargeToFun c τ k (MonoidAlgebra.mapDomain A.act x) =
        a • annular τ A (chargeToFun c τ j x) := by
  obtain ⟨n, hn⟩ := A.exists_charge_act
  refine ⟨((c ^ n : Kˣ) : K), fun x => ?_⟩
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add f g hf hg =>
    rw [MonoidAlgebra.mapDomain_add, map_add, map_add, map_add, hf, hg, smul_add]
  | single T a =>
    rw [MonoidAlgebra.mapDomain_single, chargeToFun_single, chargeToFun_single, hn, zpow_add,
      Units.val_mul, eval_act, map_smul, map_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    ring

/-- The kernels of the weighted tensor evaluation are stable under surrounding by annular
tangles. -/
theorem chargeToFun_annular {j k : ℕ} (A : AnnularTangle L j k)
    (x : MonoidAlgebra K (TangleB L false j j)) (h : chargeToFun c τ j x = 0) :
    chargeToFun c τ k (MonoidAlgebra.mapDomain A.act x) = 0 := by
  obtain ⟨a, ha⟩ := chargeToFun_mapDomain_act c τ A
  rw [ha, h, map_zero, smul_zero]

/-- A single box has charge zero. -/
theorem charge_box {k : ℕ} (x : L k) : (TangleB.box x).charge = 0 :=
  rfl

/-- A single box has the matrix of its label as its weighted tensor evaluation. -/
theorem chargeToFun_of_box {k : ℕ} (x : L k) :
    chargeToFun c τ k (MonoidAlgebra.of K _ (TangleB.box x)) = τ k x := by
  rw [chargeToFun_of, charge_box, zpow_zero, Units.val_one, one_smul, eval_box]

omit [DecidableEq I] in
/-- The partial trace of a matrix on the colourings of one point is its trace. -/
theorem partialTrace_one_point (M : Matrix (Fin 1 → I) (Fin 1 → I) K) (α β : Fin 0 → I) :
    partialTrace M α β = Matrix.trace M := by
  rw [← trace_partialTrace, Matrix.trace, Fintype.sum_unique, Matrix.diag_apply,
    Subsingleton.elim α default, Subsingleton.elim β default]

/-- The closed string with one box, in an unshaded region: the weighted tensor evaluation is
the unit times the trace of the matrix of the label. -/
theorem chargeToFun_of_closeRight_box (x : L 1) :
    chargeToFun c τ 0 (MonoidAlgebra.of K _ (TangleB.box x).closeRight) =
      algebraMap K _ ((c : K) * Matrix.trace (τ 1 x)) := by
  rw [chargeToFun_of, TangleB.charge_closeRight, charge_box, if_neg Bool.false_ne_true, zero_add,
    zpow_one, eval_closeRight, eval_box, Algebra.algebraMap_eq_smul_one, mul_smul]
  congr 1
  ext α β
  rw [partialTrace_one_point, Matrix.smul_apply, Matrix.one_apply, if_pos (Subsingleton.elim α β),
    smul_eq_mul, mul_one]

/-- The closed string with one box, in a shaded region on the right of a straight string: the
weighted tensor evaluation is the inverse of the unit times the trace of the matrix of the
label. -/
theorem chargeToFun_of_capLeft_box (x : L 1) :
    chargeToFun c τ 1 (MonoidAlgebra.of K _ (TangleB.box x).capLeft) =
      algebraMap K _ (((c⁻¹ : Kˣ) : K) * Matrix.trace (τ 1 x)) := by
  rw [chargeToFun_of, eval_capLeft, TangleB.capLeft_eq_addStrandLeft_closeLeft,
    TangleB.charge_addStrandLeft, TangleB.charge_closeLeft, charge_box,
    if_neg Bool.false_ne_true, zero_add, zpow_neg_one, eval_box, addStrandLeftMat_eq_smul_one,
    ← partialTrace_eq_partialTraceLeft, partialTrace_one_point, Algebra.algebraMap_eq_smul_one,
    mul_smul]

/-- The closed string in an unshaded region: the weighted tensor evaluation is the unit times
the number of colours. -/
theorem chargeToFun_of_closeRight_one :
    chargeToFun c τ 0 (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB L false 1 1))) =
      algebraMap K _ ((c : K) * (Fintype.card I : K)) := by
  rw [chargeToFun_of, TangleB.charge_closeRight, TangleB.charge_one, if_neg Bool.false_ne_true,
    zero_add, zpow_one, eval_closeRight_one, Algebra.algebraMap_eq_smul_one, mul_smul]

/-- The closed string in a shaded region on the right of a straight string: the weighted tensor
evaluation is the inverse of the unit times the number of colours. -/
theorem chargeToFun_of_capLeft_one :
    chargeToFun c τ 1 (MonoidAlgebra.of K _ (TangleB.capLeft (1 : TangleB L false 1 1))) =
      algebraMap K _ (((c⁻¹ : Kˣ) : K) * (Fintype.card I : K)) := by
  rw [chargeToFun_of, eval_capLeft, TangleB.capLeft_eq_addStrandLeft_closeLeft,
    TangleB.charge_addStrandLeft, TangleB.charge_closeLeft, TangleB.charge_one,
    if_neg Bool.false_ne_true, zero_add, zpow_neg_one, eval_one, addStrandLeftMat_eq_smul_one,
    ← partialTrace_eq_partialTraceLeft, partialTrace_one_point, Algebra.algebraMap_eq_smul_one,
    mul_smul, Matrix.trace_one, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, pow_one]

end Tensor

namespace Presented

variable (K : Type w) [CommRing K]
  (R : Set (Σ j : ℕ, MonoidAlgebra K (TangleB L false j j)))

/-- A relation vanishes in the algebra given by generators and relations. -/
theorem mk_eq_zero_of_mem {k : ℕ} {r : MonoidAlgebra K (TangleB L false k k)}
    (hr : (⟨k, r⟩ : Σ j : ℕ, MonoidAlgebra K (TangleB L false j j)) ∈ R) : mk K R k r = 0 := by
  obtain ⟨A, hA⟩ := AnnularTangle.exists_act_eq_self (L := L) k
  have e : MonoidAlgebra.mapDomain A.act r = r := by
    rw [show A.act = id from funext hA]
    ext
    simp
  exact (mk_eq_zero_iff K R k r).2 (Submodule.subset_span ⟨k, r, A, hr, e.symm⟩)

/-- A tensor model weighted by the charge in which the relations hold gives homomorphisms from
the algebras given by generators and relations to the matrices on colourings. -/
theorem exists_algHom_chargeTensor {I : Type*} [Fintype I] [DecidableEq I] (c : Kˣ)
    (τ : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K)
    (h : ∀ (j : ℕ) (r : MonoidAlgebra K (TangleB L false j j)),
      (⟨j, r⟩ : Σ j : ℕ, MonoidAlgebra K (TangleB L false j j)) ∈ R →
        Tensor.chargeToFun c τ j r = 0) (k : ℕ) :
    ∃ g : Presented K R k →ₐ[K] Matrix (Fin k → I) (Fin k → I) K,
      ∀ x, g (mk K R k x) = Tensor.chargeToFun c τ k x := by
  have hs : relationSpan K R k ≤ LinearMap.ker (Tensor.chargeToFun c τ k).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro y ⟨j, r, A, hr, rfl⟩
    exact Tensor.chargeToFun_annular c τ A r (h j r hr)
  have h' : (relationIdeal K R k).ringCon ≤ RingCon.ker (Tensor.chargeToFun c τ k).toRingHom := by
    intro x y hxy
    have hm : x - y ∈ relationSpan K R k :=
      (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).1 ((TwoSidedIdeal.rel_iff _ x y).1 hxy)
    have h0 := hs hm
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h0
    exact h0
  exact ⟨RingCon.liftₐ _ (Tensor.chargeToFun c τ k) h', fun x => RingCon.liftₐ_mk _ _ h' x⟩

end Presented

end PlanarAlgebraB
