/-
The derivations attached to protected handles.
-/
import Canon.Lemmas.Alexander.FoxCalculus
import Canon.Lemmas.StableMappingClass.Boundaries.Groups
import Canon.Lemmas.StableMappingClass.FreeModel.BoundaryDerivation

/-!
# The derivations of protected handles

For the free group on `a i`, `b i`, `i < g`, and a handle `i` there is one derivation `F → ℤ[F]`
sending the relator to `a i - 1`.  It is given on the generators by `-(x - 1) (a i - 1)` below the
handle, `a i - 1` and `b i` at it, and `0` above it.  Being unique, it commutes with every
automorphism fixing the relator and `a i`.

## Main results

* `StableMappingClass.Closing.handleDeriv`: the derivation.
* `StableMappingClass.Closing.handleDeriv_surfaceRelator`: its value at the relator.
* `StableMappingClass.Closing.handleDeriv_map`: it commutes with the stabiliser of `a i`.
-/

open MonoidAlgebra Surface Surface.Johnson
open StableMappingClass.FreeModel (handlePrefix eq_zero_of_map_surfaceRelator)

noncomputable section

namespace StableMappingClass.Closing

section Affine

variable {α : Type*}

/-- The affine map `d ↦ v + a d` of the group ring that defines a derivation with value `v`. -/
def derivPerm (v : α → MonoidAlgebra ℤ (FreeGroup α)) (a : α) :
    Equiv.Perm (MonoidAlgebra ℤ (FreeGroup α)) :=
  (Units.mulLeft (Units.map (MonoidAlgebra.of ℤ (FreeGroup α))
    (toUnits (FreeGroup.of a)))).trans (Equiv.addLeft (v a))

/-- The derivation with values `v` on the generators. -/
def freeDeriv (v : α → MonoidAlgebra ℤ (FreeGroup α)) (w : FreeGroup α) :
    MonoidAlgebra ℤ (FreeGroup α) :=
  FreeGroup.lift (derivPerm v) w 0

/-- The affine map of a word in terms of the derivation. -/
theorem lift_derivPerm_apply (v : α → MonoidAlgebra ℤ (FreeGroup α)) (w : FreeGroup α)
    (d : MonoidAlgebra ℤ (FreeGroup α)) :
    FreeGroup.lift (derivPerm v) w d = freeDeriv v w + single w 1 * d := by
  induction w using FreeGroup.induction_on generalizing d with
  | C1 => simp [freeDeriv, ← MonoidAlgebra.one_def]
  | of a => simp [freeDeriv, derivPerm, MonoidAlgebra.of_apply]
  | inv_of a ih =>
    have h := ih (FreeGroup.lift (derivPerm v) (FreeGroup.of a)⁻¹ d)
    have h₀ := ih (FreeGroup.lift (derivPerm v) (FreeGroup.of a)⁻¹ 0)
    simp only [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Equiv.Perm.one_apply] at h h₀
    have h1 : single (FreeGroup.of a)⁻¹ (1 : ℤ) * single (FreeGroup.of a) 1 = 1 := by
      simp [MonoidAlgebra.one_def]
    have key : ∀ p q s : MonoidAlgebra ℤ (FreeGroup α),
        p = s + single (FreeGroup.of a) 1 * q → q = single (FreeGroup.of a)⁻¹ 1 * (p - s) :=
      fun p q s e => by rw [e, add_sub_cancel_left, ← mul_assoc, h1, one_mul]
    have e := key _ _ _ h
    have e₀ := key _ _ _ h₀
    change _ = FreeGroup.lift (derivPerm v) (FreeGroup.of a)⁻¹ 0 + _
    rw [e, e₀, mul_sub, mul_sub, mul_zero]
    abel
  | mul u w hu hw =>
    rw [map_mul, Equiv.Perm.mul_apply, hu, hw d]
    conv_rhs => rw [freeDeriv, map_mul, Equiv.Perm.mul_apply, hu, hw]
    simp [mul_add, ← mul_assoc, add_assoc]

variable (v : α → MonoidAlgebra ℤ (FreeGroup α))

/-- The product rule. -/
theorem freeDeriv_mul (u w : FreeGroup α) :
    freeDeriv v (u * w) = freeDeriv v u + single u 1 * freeDeriv v w := by
  conv_lhs => rw [freeDeriv, map_mul, Equiv.Perm.mul_apply, lift_derivPerm_apply]
  rfl

/-- The value on a generator. -/
@[simp]
theorem freeDeriv_of (a : α) : freeDeriv v (FreeGroup.of a) = v a := by
  simp [freeDeriv, derivPerm]

/-- The value at `1`. -/
@[simp]
theorem freeDeriv_one : freeDeriv v 1 = 0 := by simp [freeDeriv]

/-- The value at an inverse. -/
theorem freeDeriv_inv (u : FreeGroup α) :
    freeDeriv v u⁻¹ = -(single u⁻¹ 1 * freeDeriv v u) := by
  have h := freeDeriv_mul v u⁻¹ u
  rw [inv_mul_cancel, freeDeriv_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- A derivation that agrees with `- (x - 1) t` on two elements does so on their product. -/
theorem freeDeriv_mul_eq_neg {u w : FreeGroup α} {t : MonoidAlgebra ℤ (FreeGroup α)}
    (hu : freeDeriv v u = -((single u 1 - 1) * t))
    (hw : freeDeriv v w = -((single w 1 - 1) * t)) :
    freeDeriv v (u * w) = -((single (u * w) 1 - 1) * t) := by
  rw [freeDeriv_mul, hu, hw]
  simp [sub_mul, mul_sub, ← mul_assoc]

/-- A derivation that agrees with `- (x - 1) t` on an element does so on its inverse. -/
theorem freeDeriv_inv_eq_neg {u : FreeGroup α} {t : MonoidAlgebra ℤ (FreeGroup α)}
    (hu : freeDeriv v u = -((single u 1 - 1) * t)) :
    freeDeriv v u⁻¹ = -((single u⁻¹ 1 - 1) * t) := by
  rw [freeDeriv_inv, hu]
  simp [sub_mul, mul_sub, ← mul_assoc, ← MonoidAlgebra.one_def]

/-- The derivation is the combination of the Fox derivatives with its values as coefficients. -/
theorem freeDeriv_eq_sum_foxDerivative [Fintype α] [DecidableEq α] (w : FreeGroup α) :
    freeDeriv v w =
      ∑ j, FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) w) * v j := by
  simpa using FreeGroup.crossedHom_eq_sum_foxDerivative (freeDeriv v)
    (fun a b => by simpa [MonoidAlgebra.of_apply] using freeDeriv_mul v a b) w

end Affine

variable {g : ℕ} (i : Fin g)

/-- The values of the derivation of the handle `i` on the generators. -/
def handleValue : Fin g ⊕ Fin g → MonoidAlgebra ℤ (FreeGroup (Fin g ⊕ Fin g)) :=
  Sum.elim
    (fun j => if j < i then -((single (genA j) 1 - 1) * (single (genA i) 1 - 1))
      else if j = i then single (genA i) 1 - 1 else 0)
    (fun j => if j < i then -((single (genB j) 1 - 1) * (single (genA i) 1 - 1))
      else if j = i then single (genB i) 1 else 0)

/-- The derivation of the handle `i`, with value `a i - 1` at the relator. -/
def handleDeriv (w : FreeGroup (Fin g ⊕ Fin g)) : MonoidAlgebra ℤ (FreeGroup (Fin g ⊕ Fin g)) :=
  freeDeriv (handleValue i) w

/-- The product rule. -/
theorem handleDeriv_mul (u w : FreeGroup (Fin g ⊕ Fin g)) :
    handleDeriv i (u * w) = handleDeriv i u + single u 1 * handleDeriv i w :=
  freeDeriv_mul _ u w

/-- The value at `1`. -/
@[simp]
theorem handleDeriv_one : handleDeriv i 1 = 0 := freeDeriv_one _

/-- The value at an inverse. -/
theorem handleDeriv_inv (u : FreeGroup (Fin g ⊕ Fin g)) :
    handleDeriv i u⁻¹ = -(single u⁻¹ 1 * handleDeriv i u) :=
  freeDeriv_inv _ u

variable {i} {j : Fin g}

/-- Below the handle, on `a j`. -/
theorem handleDeriv_genA_of_lt (h : j < i) :
    handleDeriv i (genA j) = -((single (genA j) 1 - 1) * (single (genA i) 1 - 1)) := by
  simp [handleDeriv, handleValue, h]

/-- Below the handle, on `b j`. -/
theorem handleDeriv_genB_of_lt (h : j < i) :
    handleDeriv i (genB j) = -((single (genB j) 1 - 1) * (single (genA i) 1 - 1)) := by
  simp [handleDeriv, handleValue, h]

/-- Above the handle, on `a j`. -/
theorem handleDeriv_genA_of_gt (h : i < j) : handleDeriv i (genA j) = 0 := by
  simp [handleDeriv, handleValue, h.not_gt, h.ne']

/-- Above the handle, on `b j`. -/
theorem handleDeriv_genB_of_gt (h : i < j) : handleDeriv i (genB j) = 0 := by
  simp [handleDeriv, handleValue, h.not_gt, h.ne']

variable (i)

/-- At the handle, on `a i`. -/
@[simp]
theorem handleDeriv_genA_self : handleDeriv i (genA i) = single (genA i) 1 - 1 := by
  simp [handleDeriv, handleValue]

/-- At the handle, on `b i`. -/
@[simp]
theorem handleDeriv_genB_self : handleDeriv i (genB i) = single (genB i) 1 := by
  simp [handleDeriv, handleValue]

/-- On the product of the commutators of the first `m` handles. -/
theorem handleDeriv_handlePrefix (m : Fin (g + 1)) :
    handleDeriv i (handlePrefix g m) = if i.1 < m.1 then single (genA i) 1 - 1
      else -((single (handlePrefix g m) 1 - 1) * (single (genA i) 1 - 1)) := by
  induction m using Fin.induction with
  | zero => simp [handlePrefix, ← MonoidAlgebra.one_def]
  | succ m ih =>
    rw [handlePrefix, Fin.partialProd_succ]
    change handleDeriv i (handlePrefix g m.castSucc * _) = _
    rcases lt_trichotomy m i with h | h | h
    · rw [if_neg (by simp only [Fin.val_succ]; have := Fin.lt_def.1 h; omega), handleDeriv]
      rw [if_neg (by simp only [Fin.val_castSucc]; have := Fin.lt_def.1 h; omega)] at ih
      exact freeDeriv_mul_eq_neg _ ih (freeDeriv_mul_eq_neg _
        (freeDeriv_mul_eq_neg _ (freeDeriv_mul_eq_neg _ (handleDeriv_genA_of_lt h)
          (handleDeriv_genB_of_lt h)) (freeDeriv_inv_eq_neg _ (handleDeriv_genA_of_lt h)))
        (freeDeriv_inv_eq_neg _ (handleDeriv_genB_of_lt h)))
    · subst h
      rw [if_pos (by simp)]
      rw [if_neg (by simp)] at ih
      simp only [handleDeriv_mul, handleDeriv_inv, handleDeriv_genA_self, handleDeriv_genB_self,
        ih]
      simp [mul_sub, sub_mul, ← MonoidAlgebra.one_def]
      abel
    · rw [if_pos (by simp only [Fin.val_succ]; exact Nat.lt_succ_of_lt h)]
      rw [if_pos (by simpa using h)] at ih
      simp [handleDeriv_mul, handleDeriv_inv, ih, handleDeriv_genA_of_gt h,
        handleDeriv_genB_of_gt h]

/-- The value at the relator is `a i - 1`. -/
theorem handleDeriv_surfaceRelator :
    handleDeriv i (surfaceRelator g) = single (genA i) 1 - 1 := by
  have h : handlePrefix g (Fin.last g) = surfaceRelator g := by
    simp [handlePrefix, Fin.partialProd, surfaceRelator, List.take_of_length_le]
  rw [← h, handleDeriv_handlePrefix, if_pos (by simp)]

/-- An automorphism fixing the relator and `a i` commutes with the derivation of the handle. -/
theorem handleDeriv_map {θ : MulAut (FreeGroup (Fin g ⊕ Fin g))} (hθ : θ ∈ wordStabilizer g)
    (ha : θ (genA i) = genA i) (w : FreeGroup (Fin g ⊕ Fin g)) :
    handleDeriv i (θ w) = MonoidAlgebra.mapDomainRingEquiv ℤ θ (handleDeriv i w) := by
  have hR : θ (surfaceRelator g) = surfaceRelator g := by
    simpa [MulAction.mem_stabilizer_iff, MulAut.smul_def] using hθ
  let Φ := MonoidAlgebra.mapDomainRingEquiv ℤ θ
  have hΦ : ∀ u, Φ (single u 1) = single (θ u) 1 := fun u => by simp [Φ]
  have h := eq_zero_of_map_surfaceRelator
    (fun u => Φ.symm (handleDeriv i (θ u)) - handleDeriv i u) (fun u v => by
      have e : Φ.symm (single (θ u) 1) = single u 1 := by
        rw [RingEquiv.symm_apply_eq, hΦ]
      simp only [map_mul, handleDeriv_mul, map_add, e, mul_sub]
      abel) (by
      rw [hR, handleDeriv_surfaceRelator, sub_eq_zero, RingEquiv.symm_apply_eq, map_sub, map_one,
        hΦ, ha]) w
  rw [← RingEquiv.symm_apply_eq]
  exact sub_eq_zero.1 h

end StableMappingClass.Closing
