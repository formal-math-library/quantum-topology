import Canon.Other.Proofs.Lemmas.Analysis.EquivariantZeroCount.Frame
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Independent.System

/-!
# Conjugation of the unknowns and equations of a meeting

Conjugation of a quaternion keeps the real part and moves the imaginary part by the adjoint
action. As every element of `SU(2)` is a square, every representation of it by real matrices has
positive determinant. So conjugation acts on the unknowns and on the equations of a meeting by
orthogonal matrices of positive determinant, with the commutators with the units as tangents of
the orbits.

## Main definitions

* `Canon.CassonHeegaard.systemAction`

## Main results

* `Canon.CassonHeegaard.rotateQuaternion_mul_apply`,
  `Canon.CassonHeegaard.imCoords_rotateQuaternion`
* `Canon.CassonHeegaard.det_pos_of_monoidHom`
-/

noncomputable section

open Matrix Quaternion
open scoped Quaternion

namespace Canon.CassonHeegaard

open CharacterVariety (ofCoords toCoords)

variable {g : ℕ}

/-- Every element of `SU(2)` is a square. -/
theorem exists_mul_self_eq (k : SUTwoGroup) : ∃ l, l * l = k := by
  obtain ⟨θ, n, -, h0, hn, hq⟩ := exists_axis (norm_toQuaternion k)
  obtain ⟨l, hl⟩ := exists_toQuaternion_eq (norm_cos_add_sin h0 hn (θ / 2))
  refine ⟨l, toQuaternion_injective ?_⟩
  rw [map_mul, hl, hq]
  have e1 := congrArg QuaternionAlgebra.re hn
  simp [h0] at e1
  have hc := Real.cos_two_mul' (θ / 2)
  have hs := Real.sin_two_mul (θ / 2)
  rw [mul_div_cancel₀ θ two_ne_zero] at hc hs
  rw [sq, sq] at hc
  simp only [hc, hs]
  ext <;> simp [h0] <;> nlinarith

/-- A representation of `SU(2)` by real matrices has positive determinant. -/
theorem det_pos_of_monoidHom {n : Type*} [Fintype n] [DecidableEq n]
    (φ : SUTwoGroup →* Matrix n n ℝ) (k : SUTwoGroup) : 0 < (φ k).det := by
  obtain ⟨l, rfl⟩ := exists_mul_self_eq k
  rw [map_mul, det_mul]
  refine mul_self_pos.2 fun h => ?_
  have := congrArg det (map_mul φ l l⁻¹)
  rw [mul_inv_cancel, map_one, det_one, det_mul, h, zero_mul] at this
  exact one_ne_zero this

theorem toQuaternion_mul_star (k : SUTwoGroup) : toQuaternion k * star (toQuaternion k) = 1 := by
  rw [Quaternion.self_mul_star, normSq_eq_norm_mul_self, norm_toQuaternion, one_mul, coe_one]

theorem star_mul_toQuaternion (k : SUTwoGroup) : star (toQuaternion k) * toQuaternion k = 1 := by
  rw [Quaternion.star_mul_self, normSq_eq_norm_mul_self, norm_toQuaternion, one_mul, coe_one]

theorem rotateQuaternion_one (p : ℍ[ℝ]) : rotateQuaternion 1 p = p := by
  simp [rotateQuaternion_apply]

theorem rotateQuaternion_mul (k l : SUTwoGroup) (p : ℍ[ℝ]) :
    rotateQuaternion (k * l) p = rotateQuaternion k (rotateQuaternion l p) := by
  simp [rotateQuaternion_apply, map_mul, star_mul, mul_assoc]

/-- Conjugation is multiplicative. -/
theorem rotateQuaternion_mul_apply (k : SUTwoGroup) (p q : ℍ[ℝ]) :
    rotateQuaternion k (p * q) = rotateQuaternion k p * rotateQuaternion k q := by
  simp only [rotateQuaternion_apply, mul_assoc]
  rw [← mul_assoc (star (toQuaternion k)) (toQuaternion k), star_mul_toQuaternion, one_mul]

/-- Conjugation fixes the real quaternions. -/
theorem rotateQuaternion_coe (k : SUTwoGroup) (r : ℝ) :
    rotateQuaternion k (r : ℍ[ℝ]) = (r : ℍ[ℝ]) := by
  rw [rotateQuaternion_apply, ← Quaternion.coe_commutes r (toQuaternion k), mul_assoc,
    toQuaternion_mul_star, mul_one]

theorem rotateQuaternion_injective (k : SUTwoGroup) : Function.Injective (rotateQuaternion k) :=
  fun p q h => by
    simpa [← rotateQuaternion_mul, rotateQuaternion_one] using congrArg (rotateQuaternion k⁻¹) h

/-- Conjugation keeps the norm. -/
theorem normSq_rotateQuaternion (k : SUTwoGroup) (p : ℍ[ℝ]) :
    normSq (rotateQuaternion k p) = normSq p := by
  rw [rotateQuaternion_apply, map_mul, map_mul, normSq_star, normSq_eq_norm_mul_self
    (toQuaternion k), norm_toQuaternion, one_mul, one_mul, mul_one]

/-- Conjugation moves imaginary quaternions by the adjoint action. -/
theorem rotateQuaternion_imQuaternion (k : SUTwoGroup) (v : Fin 3 → ℝ) :
    rotateQuaternion k (imQuaternion v) = imQuaternion (adMatrix k *ᵥ v) := by
  rw [imQuaternion_adMatrix, rotateQuaternion_apply]

/-- Conjugation of a quaternion in its real and imaginary parts. -/
theorem rotateQuaternion_eq (k : SUTwoGroup) (p : ℍ[ℝ]) :
    rotateQuaternion k p = (p.re : ℍ[ℝ]) + imQuaternion (adMatrix k *ᵥ imCoords p) := by
  conv_lhs => rw [← re_add_imQuaternion p]
  rw [map_add, rotateQuaternion_coe, rotateQuaternion_imQuaternion]

/-- The imaginary part of a conjugated quaternion. -/
theorem imCoords_rotateQuaternion (k : SUTwoGroup) (p : ℍ[ℝ]) :
    imCoords (rotateQuaternion k p) = adMatrix k *ᵥ imCoords p := by
  rw [rotateQuaternion_eq, map_add, imCoords_imQuaternion]
  ext i; fin_cases i <;> simp [imCoords]

theorem quatCoords_eq_cons (p : ℍ[ℝ]) : quatCoords p = Fin.cons p.re (imCoords p) := by
  ext i; fin_cases i <;> rfl

theorem rotateMatrix_mulVec_cons (k : SUTwoGroup) (c : ℝ) (v : Fin 3 → ℝ) :
    rotateMatrix k *ᵥ Fin.cons c v = Fin.cons c (adMatrix k *ᵥ v) := by
  have h : quatCoords.symm (Fin.cons c v) = (c : ℍ[ℝ]) + imQuaternion v := by
    ext <;> simp [quatCoords] <;> rfl
  rw [← quatCoords.apply_symm_apply (Fin.cons c v), rotateMatrix_mulVec, h, map_add,
    rotateQuaternion_coe, rotateQuaternion_imQuaternion, quatCoords_eq_cons,
    map_add, imCoords_imQuaternion,
    show imCoords (c : ℍ[ℝ]) = 0 by ext i; fin_cases i <;> simp [imCoords], zero_add]
  simp

theorem rotateMatrix_mul (k l : SUTwoGroup) :
    rotateMatrix (k * l) = rotateMatrix k * rotateMatrix l :=
  Matrix.toLin'.injective <| LinearMap.ext fun v => by
    obtain ⟨q, rfl⟩ := quatCoords.surjective v
    simp only [toLin'_apply, ← mulVec_mulVec, rotateMatrix_mulVec, rotateQuaternion_mul]

theorem rotateMatrix_one : rotateMatrix 1 = 1 :=
  Matrix.toLin'.injective <| LinearMap.ext fun v => by
    obtain ⟨q, rfl⟩ := quatCoords.surjective v
    simp [rotateMatrix_mulVec, rotateQuaternion_one]

/-- Conjugation in four coordinates is orthogonal. -/
theorem rotateMatrix_transpose (k : SUTwoGroup) : (rotateMatrix k)ᵀ = rotateMatrix k⁻¹ := by
  have h : ∀ (k : SUTwoGroup) (i j : Fin 4), rotateMatrix k i j =
      Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun a => Fin.cases 0 (adMatrix k a) j) i := by
    intro k i j
    rw [show rotateMatrix k i j = (rotateMatrix k *ᵥ Pi.single j 1) i by simp]
    refine Fin.cases ?_ (fun b => ?_) j
    · rw [show (Pi.single 0 1 : Fin 4 → ℝ) = Fin.cons 1 0 by
        ext m; refine Fin.cases ?_ (fun n => ?_) m <;> simp, rotateMatrix_mulVec_cons, mulVec_zero]
      refine Fin.cases ?_ (fun a => ?_) i <;> simp
    · rw [show (Pi.single b.succ 1 : Fin 4 → ℝ) = Fin.cons 0 (Pi.single b 1) by
        ext m; refine Fin.cases ?_ (fun n => ?_) m <;>
          simp [Pi.single_apply, (Fin.succ_ne_zero b).symm], rotateMatrix_mulVec_cons,
        mulVec_single_one]
      refine Fin.cases ?_ (fun a => ?_) i <;> simp
  ext i j
  rw [transpose_apply, h, h]
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;> try simp
  rw [← adMatrix_transpose, transpose_apply]

theorem repeatBlock_one {ι m : Type*} [DecidableEq ι] [DecidableEq m] :
    repeatBlock ι (1 : Matrix m m ℝ) = 1 := by
  ext ⟨i, r⟩ ⟨j, s⟩
  by_cases h : i = j <;> simp [repeatBlock, h, one_apply]

theorem repeatBlock_mul {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
    (A B : Matrix m m ℝ) : repeatBlock ι (A * B) = repeatBlock ι A * repeatBlock ι B := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp only [Matrix.mul_apply, repeatBlock, of_apply, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single i (fun n _ hn => by simp [hn.symm]) (by simp)]
  by_cases h : i = j <;> simp [h]

theorem repeatBlock_transpose {ι m : Type*} [DecidableEq ι] (A : Matrix m m ℝ) :
    (repeatBlock ι A)ᵀ = repeatBlock ι Aᵀ := by
  ext ⟨i, r⟩ ⟨j, s⟩
  by_cases h : i = j <;> simp [repeatBlock, h, Ne.symm]

/-- Conjugation of the unknowns, as a representation. -/
def systemActHom (g : ℕ) : SUTwoGroup →* Matrix (Unknown g) (Unknown g) ℝ where
  toFun := systemAct g
  map_one' := by simp [systemAct, rotateMatrix_one, repeatBlock_one, adMatrix_one, fromBlocks_one]
  map_mul' k l := by
    simp [systemAct, rotateMatrix_mul, repeatBlock_mul, adMatrix_mul, fromBlocks_multiply]

/-- Conjugation of the equations, as a representation. -/
def systemEqActHom (g : ℕ) : SUTwoGroup →* Matrix (Equation g) (Equation g) ℝ where
  toFun := systemEqAct g
  map_one' := by simp [systemEqAct, rotateMatrix_one, repeatBlock_one, fromBlocks_one]
  map_mul' k l := by simp [systemEqAct, rotateMatrix_mul, repeatBlock_mul, fromBlocks_multiply]

/-- The adjoint action, as a representation. -/
def adMatrixHom : SUTwoGroup →* Matrix (Fin 3) (Fin 3) ℝ where
  toFun := adMatrix
  map_one' := adMatrix_one
  map_mul' := adMatrix_mul

theorem quatCoords_member (i : Fin g ⊕ Fin g) (z : Unknown g → ℝ) :
    quatCoords (member i z) = fun r => z (Sum.inl (i, r)) :=
  quatCoords.apply_symm_apply _

/-- Conjugated unknowns have conjugated members. -/
theorem member_systemAct_eq (k : SUTwoGroup) (i : Fin g ⊕ Fin g) (z : Unknown g → ℝ) :
    member i (systemAct g k *ᵥ z) = rotateQuaternion k (member i z) := by
  rw [member_systemAct, rotateQuaternion_apply]

/-- Unknowns with the same members, scalars and multiplier are equal. -/
theorem unknown_ext {z z' : Unknown g → ℝ} (hm : ∀ i, member i z = member i z')
    (hs : ∀ j, scale z j = scale z' j) (hl : multiplier z = multiplier z') : z = z' := by
  funext i
  rcases i with ⟨i, r⟩ | j | m
  · simpa [quatCoords_member] using congrFun (congrArg quatCoords (hm i)) r
  · exact hs j
  · exact congrFun hl m

/-- The tangent of an orbit in a direction. -/
theorem systemOrbit_mulVec (z : Unknown g → ℝ) (s : Fin 3 → ℝ) (i : Unknown g) :
    (systemOrbit z *ᵥ s) i =
      match i with
      | Sum.inl (i, r) =>
        quatCoords (imQuaternion s * member i z - member i z * imQuaternion s) r
      | Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr m) => imCoords (imQuaternion s * imQuaternion (multiplier z) -
          imQuaternion (multiplier z) * imQuaternion s) m := by
  have hs : imQuaternion s = ∑ l, s l • imQuaternion (Pi.single l 1) := by
    conv_lhs => rw [pi_eq_sum_univ' s]
    simp [map_sum, map_smul]
  rcases i with ⟨i, r⟩ | j | m <;>
    simp [mulVec, dotProduct, systemOrbit, hs, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, map_sum, ← smul_sub, map_smul, Finset.sum_apply, mul_comm]

/-- The members of a tangent of an orbit. -/
theorem member_systemOrbit_mulVec (z : Unknown g → ℝ) (s : Fin 3 → ℝ) (i : Fin g ⊕ Fin g) :
    member i (systemOrbit z *ᵥ s) = imQuaternion s * member i z - member i z * imQuaternion s := by
  refine quatCoords.injective ?_
  rw [quatCoords_member]
  exact funext fun r => systemOrbit_mulVec z s (Sum.inl (i, r))

/-- The multiplier of a tangent of an orbit. -/
theorem multiplier_systemOrbit_mulVec (z : Unknown g → ℝ) (s : Fin 3 → ℝ) :
    multiplier (systemOrbit z *ᵥ s) = imCoords (imQuaternion s * imQuaternion (multiplier z) -
      imQuaternion (multiplier z) * imQuaternion s) :=
  funext fun m => systemOrbit_mulVec z s (Sum.inr (Sum.inr m))

/-- A tangent of an orbit moves no scalar. -/
theorem scale_systemOrbit_mulVec (z : Unknown g → ℝ) (s : Fin 3 → ℝ) (j : Fin g × Fin 2) :
    scale (systemOrbit z *ᵥ s) j = 0 :=
  systemOrbit_mulVec z s (Sum.inr (Sum.inl j))

/-- Conjugation as an action with orbits of dimension three. -/
def systemAction (g : ℕ) : OrbitAction SUTwoGroup (Unknown g) (Equation g) (Fin 3) where
  act := systemActHom g
  actEq := systemEqActHom g
  actOrbit := adMatrixHom
  orbit := systemOrbit
  frame := systemFrame g
  act_orth k := by
    show (systemAct g k)ᵀ = systemAct g k⁻¹
    simp [systemAct, fromBlocks_transpose, repeatBlock_transpose, rotateMatrix_transpose,
      adMatrix_transpose]
  det_act_pos := det_pos_of_monoidHom _
  det_actEq_pos := det_pos_of_monoidHom _
  det_actOrbit_pos := det_pos_of_monoidHom _
  actOrbit_orth := adMatrix_transpose
  orbit_act k z := Matrix.toLin'.injective <| LinearMap.ext fun s => by
    simp only [toLin'_apply, ← mulVec_mulVec]
    show systemOrbit (systemAct g k *ᵥ z) *ᵥ (adMatrix k *ᵥ s) =
      systemAct g k *ᵥ (systemOrbit z *ᵥ s)
    refine unknown_ext (fun i => ?_) (fun j => ?_) ?_
    · rw [member_systemOrbit_mulVec, member_systemAct_eq, member_systemAct_eq,
        member_systemOrbit_mulVec,
        ← rotateQuaternion_imQuaternion, map_sub, rotateQuaternion_mul_apply,
        rotateQuaternion_mul_apply]
    · rw [scale_systemOrbit_mulVec, scale_systemAct, scale_systemOrbit_mulVec]
    · rw [multiplier_systemOrbit_mulVec, multiplier_systemAct, multiplier_systemAct,
        multiplier_systemOrbit_mulVec, ← rotateQuaternion_imQuaternion,
        ← rotateQuaternion_imQuaternion, ← rotateQuaternion_mul_apply,
        ← rotateQuaternion_mul_apply, ← map_sub, imCoords_rotateQuaternion]
  orbit_velocity z l := by
    refine ⟨oneParameter l, oneParameter_zero l, hasDerivAt_pi.2 fun i => ?_⟩
    set e : ℍ[ℝ] := imQuaternion (Pi.single l 1) with he
    have hq : HasDerivAt (fun t => toQuaternion (oneParameter l t)) e 0 := by
      have h := (hasTangent_oneParameter l).hasDerivAt_toQuaternion
      rwa [oneParameter_zero, map_one, one_mul, OneMemClass.coe_one, star_one, one_mul,
        suTwoUnit_eq_ofCoords, CharacterVariety.toCoords_ofCoords] at h
    have hrot : ∀ p : ℍ[ℝ],
        HasDerivAt (fun t => rotateQuaternion (oneParameter l t) p) (e * p - p * e) 0 := fun p => by
      let T : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap
        { toFun := star, map_add' := star_add, map_smul' := fun c x => Quaternion.star_smul c x }
      have hs : HasDerivAt (fun t => star (toQuaternion (oneParameter l t))) (star e) 0 :=
        T.hasFDerivAt.comp_hasDerivAt 0 hq
      simp only [rotateQuaternion_apply]
      refine ((hq.mul_const p).mul hs).congr_deriv ?_
      rw [oneParameter_zero, map_one, star_one, mul_one, one_mul,
        Quaternion.star_eq_neg.2 (re_imQuaternion _), mul_neg, sub_eq_add_neg]
    show HasDerivAt (fun t => (systemAct g (oneParameter l t) *ᵥ z) i) (systemOrbit z i l) 0
    rcases i with ⟨i, r⟩ | j | m
    · have h := ((LinearMap.proj r).comp quatCoords.toLinearMap).toContinuousLinearMap
        |>.hasFDerivAt.comp_hasDerivAt 0 (hrot (member i z))
      refine h.congr_of_eventuallyEq (.of_eq (funext fun t => ?_))
      show _ = quatCoords (rotateQuaternion (oneParameter l t) (member i z)) r
      rw [← member_systemAct_eq, quatCoords_member]
    · refine (hasDerivAt_const (0 : ℝ) (scale z j)).congr_of_eventuallyEq
        (.of_eq (funext fun t => ?_))
      exact congrFun (scale_systemAct _ z) j
    · have h := ((LinearMap.proj m).comp imCoords).toContinuousLinearMap
        |>.hasFDerivAt.comp_hasDerivAt 0 (hrot (imQuaternion (multiplier z)))
      refine h.congr_of_eventuallyEq (.of_eq (funext fun t => ?_))
      show _ = imCoords (rotateQuaternion (oneParameter l t) (imQuaternion (multiplier z))) m
      rw [rotateQuaternion_imQuaternion, imCoords_imQuaternion, ← multiplier_systemAct]
      rfl

theorem systemAction_act (g : ℕ) (k : SUTwoGroup) : (systemAction g).act k = systemAct g k := rfl

theorem systemAction_orbit (g : ℕ) (z : Unknown g → ℝ) :
    (systemAction g).orbit z = systemOrbit z := rfl

end Canon.CassonHeegaard

end
