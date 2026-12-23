/-
Fredholm operators of finite-dimensional spaces, relatively compact images, and the action of
`Pin(2)` on the quaternions, for the tests of the approximated Seiberg-Witten map.
-/
import Canon.RepresentationTheory.Pin2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# Lemmas for the approximated Seiberg-Witten map

* `SeibergWitten.isFredholm_of_finiteDimensional`: every continuous linear map between
  finite-dimensional real normed spaces is a Fredholm operator.
* `SeibergWitten.isFredholm_id`: the identity of a real normed space is a Fredholm operator.
* `SeibergWitten.isCompact_closure_image_of_continuous`: in proper spaces a continuous map sends
  bounded sets to relatively compact sets.
* `SeibergWitten.pin2LeftMul`: the action of `Pin(2)` on the quaternions by left
  multiplication, by linear isometries.
* `SeibergWitten.pin2SignIsometry`: the sign representation of `Pin(2)` on the real line, by
  linear isometries.
-/

open Quaternion Metric
open scoped LinearMap.FiniteRangeSetoid

noncomputable section

namespace SeibergWitten

/-- Every continuous linear map between finite-dimensional real normed spaces is a Fredholm
operator: the zero map is a quasi-inverse. -/
theorem isFredholm_of_finiteDimensional {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (u : E →L[ℝ] F) : u.IsFredholm := by
  refine ContinuousLinearMap.IsFredholm.of_isQuasiInverse (v := 0) (And.intro ?_ ?_)
  · exact LinearMap.FiniteRangeSetoid.equiv_of_eqOn_coFG (A := ⊥) Submodule.CoFG.of_finite
      fun x hx => by simp [(Submodule.mem_bot ℝ).1 hx]
  · exact LinearMap.FiniteRangeSetoid.equiv_of_eqOn_coFG (A := ⊥) Submodule.CoFG.of_finite
      fun x hx => by simp [(Submodule.mem_bot ℝ).1 hx]

/-- The identity of a real normed space is a Fredholm operator. -/
theorem isFredholm_id (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (ContinuousLinearMap.id ℝ E).IsFredholm := by
  refine ContinuousLinearMap.IsFredholm.of_isQuasiInverse (v := ContinuousLinearMap.id ℝ E)
    (And.intro ?_ ?_) <;> exact Setoid.refl _

/-- In proper spaces a continuous map sends every bounded set to a set with compact closure. -/
theorem isCompact_closure_image_of_continuous {E F : Type*} [PseudoMetricSpace E] [ProperSpace E]
    [TopologicalSpace F] [T2Space F] {C : E → F} (hC : Continuous C) (s : Set E)
    (hs : Bornology.IsBounded s) : IsCompact (closure (C '' s)) :=
  (hs.isCompact_closure.image hC).closure_of_subset (Set.image_mono subset_closure)

/-- Left multiplication by an element of `Pin(2)`, a linear isometry of the quaternions. -/
def pin2LeftMulEquiv (g : pin2) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] where
  toFun x := ((g : unitary ℍ[ℝ]) : ℍ[ℝ]) * x
  invFun x := (((g⁻¹ : pin2) : unitary ℍ[ℝ]) : ℍ[ℝ]) * x
  map_add' x y := mul_add _ x y
  map_smul' c x := mul_smul_comm c _ x
  left_inv x := by
    show (((g⁻¹ : pin2) : unitary ℍ[ℝ]) : ℍ[ℝ]) * (((g : unitary ℍ[ℝ]) : ℍ[ℝ]) * x) = x
    rw [← mul_assoc, ← Submonoid.coe_mul, ← Subgroup.coe_mul, inv_mul_cancel]
    simp
  right_inv x := by
    show ((g : unitary ℍ[ℝ]) : ℍ[ℝ]) * ((((g⁻¹ : pin2) : unitary ℍ[ℝ]) : ℍ[ℝ]) * x) = x
    rw [← mul_assoc, ← Submonoid.coe_mul, ← Subgroup.coe_mul, mul_inv_cancel]
    simp
  norm_map' x := by
    show ‖((g : unitary ℍ[ℝ]) : ℍ[ℝ]) * x‖ = ‖x‖
    rw [norm_mul, CStarRing.norm_of_mem_unitary (g : unitary ℍ[ℝ]).2, one_mul]

/-- The action of `Pin(2)` on the quaternions by left multiplication. -/
def pin2LeftMul : pin2 →* (ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) where
  toFun := pin2LeftMulEquiv
  map_one' := LinearIsometryEquiv.ext fun x => by
    show ((1 : pin2) : ℍ[ℝ]) * x = x
    simp
  map_mul' g h := LinearIsometryEquiv.ext fun x => by
    show ((g * h : pin2) : ℍ[ℝ]) * x =
      ((g : unitary ℍ[ℝ]) : ℍ[ℝ]) * (((h : unitary ℍ[ℝ]) : ℍ[ℝ]) * x)
    rw [← mul_assoc]
    rfl

/-- The action of `Pin(2)` on the quaternions by left multiplication, evaluated. -/
theorem pin2LeftMul_apply (g : pin2) (x : ℍ[ℝ]) :
    pin2LeftMul g x = ((g : unitary ℍ[ℝ]) : ℍ[ℝ]) * x :=
  rfl

/-- The quaternion `i`. -/
def quaternionI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- The quaternion `i` as an element of `Pin(2)`. -/
def pin2I : pin2 :=
  ⟨⟨quaternionI, by
    have a1 : quaternionI.re = 0 := rfl
    have a2 : quaternionI.imI = 1 := rfl
    have a3 : quaternionI.imJ = 0 := rfl
    have a4 : quaternionI.imK = 0 := rfl
    exact Unitary.mem_iff.2
      ⟨by ext <;> simp [re_mul, imI_mul, imJ_mul, imK_mul, a1, a2, a3, a4],
        by ext <;> simp [re_mul, imI_mul, imJ_mul, imK_mul, a1, a2, a3, a4]⟩⟩,
    Or.inl ⟨rfl, rfl⟩⟩

/-- The element `i` of `Pin(2)` is the quaternion `i`. -/
theorem coe_pin2I : ((pin2I : unitary ℍ[ℝ]) : ℍ[ℝ]) = quaternionI :=
  rfl

/-- The quaternion `j`. -/
def quaternionJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

/-- The quaternion `j` as an element of `Pin(2)`. -/
def pin2J : pin2 :=
  ⟨⟨quaternionJ, by
    have a1 : quaternionJ.re = 0 := rfl
    have a2 : quaternionJ.imI = 0 := rfl
    have a3 : quaternionJ.imJ = 1 := rfl
    have a4 : quaternionJ.imK = 0 := rfl
    exact Unitary.mem_iff.2
      ⟨by ext <;> simp [re_mul, imI_mul, imJ_mul, imK_mul, a1, a2, a3, a4],
        by ext <;> simp [re_mul, imI_mul, imJ_mul, imK_mul, a1, a2, a3, a4]⟩⟩,
    Or.inr ⟨rfl, rfl⟩⟩

/-- The sign of an element of `Pin(2)`: `1` on the circle `{e^{iθ}}` and `-1` on its coset
`{j e^{iθ}}`. -/
def pin2SignValue (g : pin2) : ℝ :=
  ((g : unitary ℍ[ℝ]) : ℍ[ℝ]).re ^ 2 + ((g : unitary ℍ[ℝ]) : ℍ[ℝ]).imI ^ 2 -
    ((g : unitary ℍ[ℝ]) : ℍ[ℝ]).imJ ^ 2 - ((g : unitary ℍ[ℝ]) : ℍ[ℝ]).imK ^ 2

/-- The sign is multiplicative. -/
theorem pin2SignValue_mul (a b : pin2) :
    pin2SignValue (a * b) = pin2SignValue a * pin2SignValue b := by
  unfold pin2SignValue
  rcases mem_pin2.1 a.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases mem_pin2.1 b.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    simp only [Subgroup.coe_mul, Submonoid.coe_mul, re_mul, imI_mul, imJ_mul, imK_mul,
      h1, h2, h3, h4] <;> ring

/-- The sign of the unit element is `1`. -/
theorem pin2SignValue_one : pin2SignValue 1 = 1 := by
  simp [pin2SignValue]

/-- The sign of `j` is `-1`. -/
theorem pin2SignValue_pin2J : pin2SignValue pin2J = -1 := by
  have a1 : quaternionJ.re = 0 := rfl
  have a2 : quaternionJ.imI = 0 := rfl
  have a3 : quaternionJ.imJ = 1 := rfl
  have a4 : quaternionJ.imK = 0 := rfl
  show quaternionJ.re ^ 2 + quaternionJ.imI ^ 2 - quaternionJ.imJ ^ 2 - quaternionJ.imK ^ 2 = -1
  rw [a1, a2, a3, a4]
  norm_num

/-- The sign is `1` or `-1`: its square is `1`. -/
theorem pin2SignValue_mul_self (g : pin2) : pin2SignValue g * pin2SignValue g = 1 := by
  have h := pin2SignValue_mul g g⁻¹
  rw [mul_inv_cancel, pin2SignValue_one] at h
  have hinv : pin2SignValue g⁻¹ = pin2SignValue g := by
    unfold pin2SignValue
    simp [← Unitary.star_eq_inv]
  rw [hinv] at h
  exact h.symm

/-- The sign representation of `Pin(2)` on the real line, by linear isometries: the circle
`{e^{iθ}}` acts trivially and `j` by `-1`. -/
def pin2SignIsometry : pin2 →* (ℝ ≃ₗᵢ[ℝ] ℝ) where
  toFun g :=
    { toFun := fun x => pin2SignValue g * x
      invFun := fun x => pin2SignValue g * x
      map_add' := mul_add _
      map_smul' := fun c x => by simp [mul_left_comm]
      left_inv := fun x => by
        show pin2SignValue g * (pin2SignValue g * x) = x
        rw [← mul_assoc, pin2SignValue_mul_self, one_mul]
      right_inv := fun x => by
        show pin2SignValue g * (pin2SignValue g * x) = x
        rw [← mul_assoc, pin2SignValue_mul_self, one_mul]
      norm_map' := fun x => by
        show ‖pin2SignValue g * x‖ = ‖x‖
        have h : ‖pin2SignValue g‖ = 1 := by
          have h1 := congrArg norm (pin2SignValue_mul_self g)
          rw [norm_mul, norm_one] at h1
          nlinarith [norm_nonneg (pin2SignValue g)]
        rw [norm_mul, h, one_mul] }
  map_one' := LinearIsometryEquiv.ext fun x => by
    show pin2SignValue 1 * x = x
    rw [pin2SignValue_one, one_mul]
  map_mul' a b := LinearIsometryEquiv.ext fun x => by
    show pin2SignValue (a * b) * x = pin2SignValue a * (pin2SignValue b * x)
    rw [pin2SignValue_mul, mul_assoc]

/-- The sign representation, evaluated. -/
theorem pin2SignIsometry_apply (g : pin2) (x : ℝ) :
    pin2SignIsometry g x = pin2SignValue g * x :=
  rfl

end SeibergWitten
