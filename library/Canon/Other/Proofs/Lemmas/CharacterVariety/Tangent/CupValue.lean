import Canon.Other.Proofs.Lemmas.CharacterVariety.Tangent.Cocycle
import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Standard

/-!
# The cup product of two cocycles along a word

For cocycles `u`, `v` of a representation of a free group the cup product, contracted by the
trace, has a unique primitive that vanishes at the generators: the function `cupValue` with
`cupValue (x y) = cupValue x + cupValue y + trace (u x * x · v y)`. It is read off a group
extension. Its value at the surface relator is Goldman's pairing over `ℂ`.

## Main results

* `eq_cupValue_add`: any primitive differs from `cupValue` by a homomorphism to `ℂ`;
* `cupValue_coboundary_left`, `cupValue_coboundary_right`: coboundaries pair through the values at
  the word.
-/

noncomputable section

open Matrix
open scoped MatrixGroups commutatorElement

namespace Canon.CharacterVariety.Tangent

/-- A matrix of determinant one, two tangent vectors at it and a number: the elements of the
extension of `SL(2, ℂ) ⋉ (sl₂ × sl₂)` by the cup product. -/
@[ext]
structure CupLift where
  /-- the matrix -/
  mat : SL(2, ℂ)
  /-- the left vector -/
  left : M₂
  /-- the right vector -/
  right : M₂
  /-- the value -/
  value : ℂ

namespace CupLift

instance : One CupLift := ⟨⟨1, 0, 0, 0⟩⟩

instance : Mul CupLift :=
  ⟨fun p q => ⟨p.mat * q.mat, p.left + adjointAction p.mat q.left,
    p.right + adjointAction p.mat q.right,
    p.value + q.value + (p.left * adjointAction p.mat q.right).trace⟩⟩

instance : Inv CupLift :=
  ⟨fun p => ⟨p.mat⁻¹, -adjointAction p.mat⁻¹ p.left, -adjointAction p.mat⁻¹ p.right,
    -p.value + (p.left * p.right).trace⟩⟩

theorem mul_def (p q : CupLift) :
    p * q = ⟨p.mat * q.mat, p.left + adjointAction p.mat q.left,
      p.right + adjointAction p.mat q.right,
      p.value + q.value + (p.left * adjointAction p.mat q.right).trace⟩ :=
  rfl

theorem one_def : (1 : CupLift) = ⟨1, 0, 0, 0⟩ := rfl

theorem inv_def (p : CupLift) :
    p⁻¹ = ⟨p.mat⁻¹, -adjointAction p.mat⁻¹ p.left, -adjointAction p.mat⁻¹ p.right,
      -p.value + (p.left * p.right).trace⟩ :=
  rfl

instance : Group CupLift where
  mul_assoc p q r := by
    simp only [mul_def, CupLift.mk.injEq]
    refine ⟨mul_assoc _ _ _, ?_, ?_, ?_⟩
    · simp [adjointAction_mul, add_assoc]
    · simp [adjointAction_mul, add_assoc]
    · simp only [adjointAction_mul, map_add, add_mul, mul_add, trace_add, trace_adjointAction_mul]
      ring
  one_mul p := by simp [mul_def, one_def]
  mul_one p := by simp [mul_def, one_def]
  inv_mul_cancel p := by
    simp [mul_def, one_def, inv_def, trace_adjointAction_mul]

end CupLift

variable {ι : Type*} {σ : FreeGroup ι →* SL(2, ℂ)}

/-- The free cocycle with given values at the generators. -/
def freeCocycle (σ : FreeGroup ι →* SL(2, ℂ)) (U : ι → M₂) (z : FreeGroup ι) : M₂ :=
  (FreeGroup.lift (fun x => (⟨σ (FreeGroup.of x), U x, 0, 0⟩ : CupLift)) z).left

@[simp]
theorem freeCocycle_of (σ : FreeGroup ι →* SL(2, ℂ)) (U : ι → M₂) (x : ι) :
    freeCocycle σ U (FreeGroup.of x) = U x := by
  simp [freeCocycle]

theorem freeCocycle_mem {U : ι → M₂} (hU : ∀ x, (U x).trace = 0) :
    freeCocycle σ U ∈ cocycles σ := by
  set L := FreeGroup.lift (fun x => (⟨σ (FreeGroup.of x), U x, 0, 0⟩ : CupLift))
  have h : ∀ z, (L z).mat = σ z ∧ (L z).left.trace = 0 := fun z => by
    induction z using FreeGroup.induction_on with
    | C1 => simp [CupLift.one_def]
    | of x => simp [L, hU]
    | inv_of x h => simp [CupLift.inv_def, h.1, trace_adjointAction, h.2]
    | mul x y hx hy =>
      simp [CupLift.mul_def, hx.1, hy.1, trace_add, trace_adjointAction, hx.2, hy.2]
  refine ⟨fun z => (h z).2, fun x y => ?_⟩
  show (L (x * y)).left = (L x).left + adjointAction (σ x) (L y).left
  rw [map_mul, ← (h x).1]
  rfl

/-- Cocycles of a free group that agree at the generators are equal. -/
theorem cocycle_ext {u v : FreeGroup ι → M₂} (hu : u ∈ cocycles σ) (hv : v ∈ cocycles σ)
    (h : ∀ x, u (FreeGroup.of x) = v (FreeGroup.of x)) : u = v := by
  funext z
  induction z using FreeGroup.induction_on with
  | C1 => rw [map_one_of_mem hu, map_one_of_mem hv]
  | of x => exact h x
  | inv_of x _ => rw [map_inv_of_mem hu, map_inv_of_mem hv, h x]
  | mul x y hx hy => rw [hu.2, hv.2, hx, hy]

/-- The primitive of the cup product of `u` and `v` that vanishes at the generators. -/
def cupValue (σ : FreeGroup ι →* SL(2, ℂ)) (u v : FreeGroup ι → M₂) (z : FreeGroup ι) : ℂ :=
  (FreeGroup.lift
    (fun x => (⟨σ (FreeGroup.of x), u (FreeGroup.of x), v (FreeGroup.of x), 0⟩ : CupLift)) z).value

variable {u v : FreeGroup ι → M₂}

@[simp]
theorem cupValue_of (x : ι) : cupValue σ u v (FreeGroup.of x) = 0 := by
  simp [cupValue]

theorem lift_eq (hu : u ∈ cocycles σ) (hv : v ∈ cocycles σ) (z : FreeGroup ι) :
    FreeGroup.lift
        (fun x => (⟨σ (FreeGroup.of x), u (FreeGroup.of x), v (FreeGroup.of x), 0⟩ : CupLift)) z =
      ⟨σ z, u z, v z, cupValue σ u v z⟩ := by
  induction z using FreeGroup.induction_on with
  | C1 => ext : 1 <;> simp [cupValue, CupLift.one_def, map_one_of_mem hu, map_one_of_mem hv]
  | of x => simp [cupValue]
  | inv_of x h =>
    have e : cupValue σ u v (FreeGroup.of x)⁻¹ =
      (FreeGroup.lift (fun x => (⟨σ (FreeGroup.of x), u (FreeGroup.of x), v (FreeGroup.of x), 0⟩ :
        CupLift)) (FreeGroup.of x)⁻¹).value := rfl
    ext : 1
    · simp [CupLift.inv_def]
    · simp [CupLift.inv_def, map_inv_of_mem hu]
    · simp [CupLift.inv_def, map_inv_of_mem hv]
    · exact e.symm
  | mul x y hx hy =>
    ext : 1
    · simp [map_mul, hx, hy, CupLift.mul_def]
    · simp [map_mul, hx, hy, CupLift.mul_def, hu.2]
    · simp [map_mul, hx, hy, CupLift.mul_def, hv.2]
    · rfl

theorem cupValue_mul (hu : u ∈ cocycles σ) (hv : v ∈ cocycles σ) (x y : FreeGroup ι) :
    cupValue σ u v (x * y) = cupValue σ u v x + cupValue σ u v y +
      (u x * adjointAction (σ x) (v y)).trace := by
  conv_lhs => rw [cupValue, map_mul, lift_eq hu hv, lift_eq hu hv]
  rfl

theorem cupValue_one (hu : u ∈ cocycles σ) (hv : v ∈ cocycles σ) : cupValue σ u v 1 = 0 := by
  simpa [map_one_of_mem hu] using cupValue_mul hu hv 1 1

theorem cupValue_inv (hu : u ∈ cocycles σ) (hv : v ∈ cocycles σ) (x : FreeGroup ι) :
    cupValue σ u v x⁻¹ = -cupValue σ u v x + (u x * v x).trace := by
  have h := cupValue_mul hu hv x x⁻¹
  rw [mul_inv_cancel, cupValue_one hu hv, map_inv_of_mem hv, map_neg, ← adjointAction_mul,
    mul_inv_cancel, adjointAction_one, mul_neg, trace_neg] at h
  linear_combination -h

/-- The homomorphism to `ℂ` with given values at the generators. -/
def additiveExtend (c : ι → ℂ) (z : FreeGroup ι) : ℂ :=
  Multiplicative.toAdd (FreeGroup.lift (fun x => Multiplicative.ofAdd (c x)) z)

/-- A primitive of the cup product is `cupValue` up to a homomorphism. -/
theorem eq_cupValue_add (hu : u ∈ cocycles σ) (hv : v ∈ cocycles σ) {φ : FreeGroup ι → ℂ}
    (hφ : ∀ x y, φ (x * y) = φ x + φ y + (u x * adjointAction (σ x) (v y)).trace)
    (z : FreeGroup ι) :
    φ z = cupValue σ u v z + additiveExtend (fun x => φ (FreeGroup.of x)) z := by
  let f : FreeGroup ι →* Multiplicative ℂ :=
    { toFun := fun z => Multiplicative.ofAdd (φ z - cupValue σ u v z)
      map_one' := by
        have h := hφ 1 1
        rw [mul_one, map_one_of_mem hu, zero_mul, trace_zero, add_zero] at h
        rw [cupValue_one hu hv, sub_zero, show φ 1 = 0 by linear_combination -h, ofAdd_zero]
      map_mul' := fun x y => by
        rw [← ofAdd_add, hφ, cupValue_mul hu hv]
        congr 1
        ring }
  have hf : f = FreeGroup.lift fun x => Multiplicative.ofAdd (φ (FreeGroup.of x)) :=
    FreeGroup.ext_hom _ _ fun x => by simp [f]
  have := congrArg Multiplicative.toAdd (DFunLike.congr_fun hf z)
  simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at this
  rw [additiveExtend, ← this]
  ring

theorem additiveExtend_zero (z : FreeGroup ι) : additiveExtend (fun _ : ι => (0 : ℂ)) z = 0 := by
  rw [additiveExtend, show FreeGroup.lift (fun _ : ι => Multiplicative.ofAdd (0 : ℂ)) = 1 from
    FreeGroup.ext_hom _ _ fun x => by simp, MonoidHom.one_apply, toAdd_one]

/-- A homomorphism to `ℂ` kills the surface relator. -/
theorem additiveExtend_orientableWord {g : ℕ} (c : Fin g × Fin 2 → ℂ) :
    additiveExtend c (SurfaceWord.orientableWord g) = 0 := by
  rw [additiveExtend, SurfaceWord.orientableWord, map_list_prod, List.map_ofFn,
    List.prod_eq_one fun z hz => ?_, toAdd_one]
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hz
  simp only [Function.comp_apply, map_commutatorElement]
  exact commutatorElement_eq_one_iff_commute.2 (Commute.all _ _)

/-- `cupValue` is linear in the right cocycle. -/
theorem cupValue_add_smul_right (hu : u ∈ cocycles σ) (hv : v ∈ cocycles σ)
    {w : FreeGroup ι → M₂} (hw : w ∈ cocycles σ) (c : ℂ) (z : FreeGroup ι) :
    cupValue σ u (v + c • w) z = cupValue σ u v z + c * cupValue σ u w z := by
  have h := eq_cupValue_add hu (add_mem hv (Submodule.smul_mem _ c hw))
    (φ := fun z => cupValue σ u v z + c * cupValue σ u w z) (fun x y => by
      simp only [cupValue_mul hu hv, cupValue_mul hu hw, Pi.add_apply, Pi.smul_apply, map_add,
        map_smul, mul_add, mul_smul_comm, trace_add, trace_smul, smul_eq_mul]
      ring) z
  simp only [cupValue_of, mul_zero, add_zero] at h
  rw [h, additiveExtend_zero, add_zero]

/-- `cupValue` is linear in the left cocycle. -/
theorem cupValue_add_smul_left (hu : u ∈ cocycles σ) (hv : v ∈ cocycles σ)
    {w : FreeGroup ι → M₂} (hw : w ∈ cocycles σ) (c : ℂ) (z : FreeGroup ι) :
    cupValue σ (u + c • w) v z = cupValue σ u v z + c * cupValue σ w v z := by
  have h := eq_cupValue_add (add_mem hu (Submodule.smul_mem _ c hw)) hv
    (φ := fun z => cupValue σ u v z + c * cupValue σ w v z) (fun x y => by
      simp only [cupValue_mul hu hv, cupValue_mul hw hv, Pi.add_apply, Pi.smul_apply,
        add_mul, smul_mul_assoc, trace_add, trace_smul, smul_eq_mul]
      ring) z
  simp only [cupValue_of, mul_zero, add_zero] at h
  rw [h, additiveExtend_zero, add_zero]

/-- A coboundary on the left pairs with a cocycle to its value at the relator. -/
theorem cupValue_coboundary_left {g : ℕ} {σ : FreeGroup (Fin g × Fin 2) →* SL(2, ℂ)}
    {v : FreeGroup (Fin g × Fin 2) → M₂} (hv : v ∈ cocycles σ) (X : M₂) :
    cupValue σ (coboundary σ X) v (SurfaceWord.orientableWord g) =
      -(X * v (SurfaceWord.orientableWord g)).trace := by
  have h := eq_cupValue_add (coboundary_mem σ X) hv (φ := fun z => -(X * v z).trace)
    (fun x y => by
      simp only [hv.2, coboundary_apply, mul_add, sub_mul, trace_add, trace_sub,
        trace_adjointAction_mul]
      ring) (SurfaceWord.orientableWord g)
  rwa [additiveExtend_orientableWord, add_zero, eq_comm] at h

/-- A coboundary on the right pairs with a cocycle to its value at the relator. -/
theorem cupValue_coboundary_right {g : ℕ} {σ : FreeGroup (Fin g × Fin 2) →* SL(2, ℂ)}
    {u : FreeGroup (Fin g × Fin 2) → M₂} (hu : u ∈ cocycles σ) (Y : M₂) :
    cupValue σ u (coboundary σ Y) (SurfaceWord.orientableWord g) =
      (u (SurfaceWord.orientableWord g) *
        adjointAction (σ (SurfaceWord.orientableWord g)) Y).trace := by
  have h := eq_cupValue_add hu (coboundary_mem σ Y)
    (φ := fun z => (u z * adjointAction (σ z) Y).trace)
    (fun x y => by
      simp only [hu.2, coboundary_apply, map_mul, map_sub, adjointAction_mul, mul_sub, add_mul,
        trace_add, trace_sub, trace_adjointAction_mul]
      ring) (SurfaceWord.orientableWord g)
  rwa [additiveExtend_orientableWord, add_zero, eq_comm] at h

/-- Along an endomorphism of the free group the cup product changes by a homomorphism. -/
theorem cupValue_comp {κ : Type*} (φ : FreeGroup κ →* FreeGroup ι) (hu : u ∈ cocycles σ)
    (hv : v ∈ cocycles σ) (z : FreeGroup κ) :
    cupValue σ u v (φ z) = cupValue (σ.comp φ) (u ∘ φ) (v ∘ φ) z +
      additiveExtend (fun x => cupValue σ u v (φ (FreeGroup.of x))) z :=
  eq_cupValue_add (φ := fun z => cupValue σ u v (φ z))
    ⟨fun x => hu.1 _, fun x y => by simp [map_mul, hu.2]⟩
    ⟨fun x => hv.1 _, fun x y => by simp [map_mul, hv.2]⟩
    (fun x y => by simp [map_mul, cupValue_mul hu hv]) z

/-- At a conjugate of a word killed by `σ`, `u` and `v` the cup product is unchanged. -/
theorem cupValue_conj (hu : u ∈ cocycles σ) (hv : v ∈ cocycles σ) {z : FreeGroup ι}
    (hσz : σ z = 1) (huz : u z = 0) (hvz : v z = 0) (x : FreeGroup ι) :
    cupValue σ u v (x * z * x⁻¹) = cupValue σ u v z := by
  rw [mul_assoc, cupValue_mul hu hv, cupValue_mul hu hv, cupValue_inv hu hv, hv.2, hσz, huz, hvz,
    adjointAction_one, zero_add, map_inv_of_mem hv, map_neg, ← adjointAction_mul, mul_inv_cancel,
    adjointAction_one, zero_mul]
  simp only [mul_neg, trace_neg, trace_zero]
  ring

end Canon.CharacterVariety.Tangent
