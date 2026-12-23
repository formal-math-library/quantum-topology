import Canon.Other.Proofs.Lemmas.Analysis.EquivariantZeroCount.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Independent.Action

/-!
# Slices for conjugation of the unknowns of a meeting

Where two members `a`, `b` of the first tuple do not commute, one point of each orbit has the
imaginary part of `a` on the positive first axis and that of `b` in the upper half of the plane of
the first two axes. There the orbit is positive in the three coordinates that vanish.

## Main definitions

* `Canon.CassonHeegaard.SystemPatch`, `Canon.CassonHeegaard.systemAtlas`

-/

noncomputable section

open Matrix Quaternion Set
open scoped ContDiff Quaternion

namespace Canon.CassonHeegaard

variable {g : ℕ}

/-- An ordered pair of two members of the first tuple. -/
abbrev SystemPatch (g : ℕ) : Type := {p : Fin g × Fin g // p.1 ≠ p.2}

/-- The first member of a patch. -/
def patchFirst (p : SystemPatch g) : (Unknown g → ℝ) →ₗ[ℝ] ℍ[ℝ] := member (Sum.inl p.1.1)

/-- The second member of a patch. -/
def patchSecond (p : SystemPatch g) : (Unknown g → ℝ) →ₗ[ℝ] ℍ[ℝ] := member (Sum.inl p.1.2)

/-- The square of the norm of the commutator of the two members of a patch. -/
def patchWeight (p : SystemPatch g) (z : Unknown g → ℝ) : ℝ :=
  normSq (patchFirst p z * patchSecond p z - patchSecond p z * patchFirst p z)

theorem patchWeight_pos_iff (p : SystemPatch g) (z : Unknown g → ℝ) :
    0 < patchWeight p z ↔ patchFirst p z * patchSecond p z ≠ patchSecond p z * patchFirst p z := by
  rw [patchWeight, (normSq_nonneg (R := ℝ)).lt_iff_ne, ne_comm, normSq_ne_zero, sub_ne_zero]

/-- The side of a slice. -/
def patchSide (p : SystemPatch g) : Set (Unknown g → ℝ) :=
  {z | 0 < (patchFirst p z).imI ∧ 0 < (patchSecond p z).imJ}

/-- The coordinates which vanish on a slice. -/
def patchTarget (p : SystemPatch g) : Fin 3 → Unknown g :=
  ![Sum.inl (Sum.inl p.1.1, 2), Sum.inl (Sum.inl p.1.1, 3), Sum.inl (Sum.inl p.1.2, 3)]

/-- The exchange of the multiplier with the coordinates which vanish on a slice. -/
def patchPerm (p : SystemPatch g) : Equiv.Perm (Unknown g) :=
  Equiv.swap (Sum.inr (Sum.inr 0)) (patchTarget p 0) *
    Equiv.swap (Sum.inr (Sum.inr 1)) (patchTarget p 1) *
    Equiv.swap (Sum.inr (Sum.inr 2)) (patchTarget p 2)

/-- The coordinates of a slice, followed by those which vanish on it. -/
def patchCoord (p : SystemPatch g) : Equation g ⊕ Fin 3 ≃ Unknown g :=
  (systemFrame g).trans (patchPerm p)

theorem patchCoord_inr (p : SystemPatch g) (l : Fin 3) :
    patchCoord p (Sum.inr l) = patchTarget p l := by
  have h : systemFrame g (Sum.inr l) = Sum.inr (Sum.inr l) := rfl
  have hne := p.2
  rw [patchCoord, Equiv.trans_apply, h]
  fin_cases l <;>
    simp [patchPerm, patchTarget, Equiv.swap_apply_of_ne_of_ne, Equiv.swap_apply_left,
      Ne.symm hne]

/-- On a slice the first member is on the first axis and the second in the plane of the first
two. -/
theorem forall_coord_eq_zero_iff (p : SystemPatch g) (z : Unknown g → ℝ) :
    (∀ l, z (patchCoord p (Sum.inr l)) = 0) ↔
      (patchFirst p z).imJ = 0 ∧ (patchFirst p z).imK = 0 ∧ (patchSecond p z).imK = 0 := by
  simp only [patchCoord_inr, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  rfl

/-- A non-zero quaternion carries one quaternion to another as conjugation by a member of
`SU(2)`. -/
theorem exists_rotate_of_mul_eq {q : ℍ[ℝ]} (hq : q ≠ 0) :
    ∃ k : SUTwoGroup, ∀ x y : ℍ[ℝ], q * x = y * q → rotateQuaternion k x = y := by
  obtain ⟨k, hk⟩ := exists_toQuaternion_eq (q := ‖q‖⁻¹ • q) (norm_smul_inv_norm hq)
  refine ⟨k, fun x y h => ?_⟩
  rw [rotateQuaternion_apply, show toQuaternion k * x = y * toQuaternion k by
    rw [hk, smul_mul_assoc, h, mul_smul_comm], mul_assoc, toQuaternion_mul_star, mul_one]

/-- An imaginary part can be turned to the positive first axis. -/
theorem exists_rotate_to_imI (a : ℍ[ℝ]) (h : a.imI ≠ 0 ∨ a.imJ ≠ 0 ∨ a.imK ≠ 0) :
    ∃ k, 0 < (rotateQuaternion k a).imI ∧ (rotateQuaternion k a).imJ = 0 ∧
      (rotateQuaternion k a).imK = 0 := by
  set r := Real.sqrt (a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2) with hr
  have hpos : 0 < a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 := by rcases h with h | h | h <;> positivity
  have hr0 : 0 < r := Real.sqrt_pos.2 hpos
  have hr2 : r * r = a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 := Real.mul_self_sqrt hpos.le
  obtain ⟨y, y0, y1, y2, y3⟩ : ∃ y : ℍ[ℝ], y.re = a.re ∧ y.imI = r ∧ y.imJ = 0 ∧ y.imK = 0 :=
    ⟨⟨a.re, r, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  have key : ∀ q : ℍ[ℝ], q ≠ 0 → q * a = y * q →
      ∃ k, 0 < (rotateQuaternion k a).imI ∧ (rotateQuaternion k a).imJ = 0 ∧
        (rotateQuaternion k a).imK = 0 := fun q hq he => by
    obtain ⟨k, hk⟩ := exists_rotate_of_mul_eq hq
    exact ⟨k, by rw [hk _ _ he]; exact ⟨by rwa [y1], y2, y3⟩⟩
  by_cases hd : r + a.imI = 0 ∧ a.imJ = 0 ∧ a.imK = 0
  · obtain ⟨q, q0, q1, q2, q3⟩ : ∃ q : ℍ[ℝ], q.re = 0 ∧ q.imI = 0 ∧ q.imJ = 1 ∧ q.imK = 0 :=
      ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
    refine key q (fun e => by simp [e] at q2) ?_
    ext <;> simp [y0, y1, y2, y3, q0, q1, q2, q3, hd.2.1, hd.2.2]
    linarith [hd.1]
  · obtain ⟨q, q0, q1, q2, q3⟩ : ∃ q : ℍ[ℝ],
        q.re = 0 ∧ q.imI = r + a.imI ∧ q.imJ = a.imJ ∧ q.imK = a.imK :=
      ⟨⟨0, r + a.imI, a.imJ, a.imK⟩, rfl, rfl, rfl, rfl⟩
    refine key q (fun e => hd ⟨by rw [← q1, e, imI_zero], by rw [← q2, e, imJ_zero],
      by rw [← q3, e, imK_zero]⟩) ?_
    ext <;> simp [y0, y1, y2, y3, q0, q1, q2, q3] <;> linarith [hr2]

/-- An imaginary part off the first axis can be turned about it to the upper half of the plane of
the first two axes. -/
theorem exists_rotate_to_imJ (b : ℍ[ℝ]) (h : b.imJ ≠ 0 ∨ b.imK ≠ 0) :
    ∃ k, 0 < (rotateQuaternion k b).imJ ∧ (rotateQuaternion k b).imK = 0 ∧
      ∀ c : ℍ[ℝ], c.imJ = 0 → c.imK = 0 → rotateQuaternion k c = c := by
  set r := Real.sqrt (b.imJ ^ 2 + b.imK ^ 2) with hr
  have hpos : 0 < b.imJ ^ 2 + b.imK ^ 2 := by rcases h with h | h <;> positivity
  have hr0 : 0 < r := Real.sqrt_pos.2 hpos
  have hr2 : r * r = b.imJ ^ 2 + b.imK ^ 2 := Real.mul_self_sqrt hpos.le
  obtain ⟨y, y0, y1, y2, y3⟩ : ∃ y : ℍ[ℝ],
      y.re = b.re ∧ y.imI = b.imI ∧ y.imJ = r ∧ y.imK = 0 :=
    ⟨⟨b.re, b.imI, r, 0⟩, rfl, rfl, rfl, rfl⟩
  have key : ∀ q : ℍ[ℝ], q ≠ 0 → q.imJ = 0 → q.imK = 0 → q * b = y * q →
      ∃ k, 0 < (rotateQuaternion k b).imJ ∧ (rotateQuaternion k b).imK = 0 ∧
        ∀ c : ℍ[ℝ], c.imJ = 0 → c.imK = 0 → rotateQuaternion k c = c := fun q hq hJ hK he => by
    obtain ⟨k, hk⟩ := exists_rotate_of_mul_eq hq
    refine ⟨k, by rw [hk _ _ he, y2]; exact hr0, by rw [hk _ _ he, y3], fun c h1 h2 => hk c c ?_⟩
    ext <;> simp [hJ, hK, h1, h2] <;> ring
  by_cases hd : r + b.imJ = 0 ∧ b.imK = 0
  · obtain ⟨q, q0, q1, q2, q3⟩ : ∃ q : ℍ[ℝ], q.re = 0 ∧ q.imI = 1 ∧ q.imJ = 0 ∧ q.imK = 0 :=
      ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
    refine key q (fun e => by simp [e] at q1) q2 q3 ?_
    ext <;> simp [y0, y1, y2, y3, q0, q1, q2, q3, hd.2]
    linarith [hd.1]
  · obtain ⟨q, q0, q1, q2, q3⟩ : ∃ q : ℍ[ℝ],
        q.re = r + b.imJ ∧ q.imI = -b.imK ∧ q.imJ = 0 ∧ q.imK = 0 :=
      ⟨⟨r + b.imJ, -b.imK, 0, 0⟩, rfl, rfl, rfl, rfl⟩
    refine key q (fun e => hd ⟨by rw [← q0, e, re_zero],
      neg_eq_zero.1 (by rw [← q1, e, imI_zero])⟩) q2 q3 ?_
    ext <;> simp [y0, y1, y2, y3, q0, q1, q2, q3] <;> linarith [hr2]

/-- Slices for conjugation of the unknowns. -/
def systemAtlas (g : ℕ) : OrbitAtlas (systemAction g) (SystemPatch g) (systemDomain g) where
  isOpen_domain := isOpen_systemDomain
  act_mem k _ hz := systemDomain_act k hz
  weight := patchWeight
  contDiffOn_weight p := by
    have h : patchWeight p =
        fun z => ‖patchFirst p z * patchSecond p z - patchSecond p z * patchFirst p z‖ ^ 2 :=
      funext fun z => by rw [patchWeight, normSq_eq_norm_mul_self, sq]
    rw [h]
    have h1 : ContDiff ℝ ∞ fun z => patchFirst p z :=
      (patchFirst p).toContinuousLinearMap.contDiff
    have h2 : ContDiff ℝ ∞ fun z => patchSecond p z :=
      (patchSecond p).toContinuousLinearMap.contDiff
    exact (((h1.mul h2).sub (h2.mul h1)).norm_sq ℝ).contDiffOn
  weight_act p k z _ := by
    show patchWeight p (systemAct g k *ᵥ z) = patchWeight p z
    simp only [patchWeight, patchFirst, patchSecond, member_systemAct_eq,
      ← rotateQuaternion_mul_apply, ← map_sub, normSq_rotateQuaternion]
  weight_nonneg _ _ _ := normSq_nonneg
  exists_weight_pos z hz := by
    obtain ⟨-, ⟨i, j, hij⟩, -⟩ := hz
    exact ⟨⟨(i, j), fun e => hij (by rw [show i = j from e])⟩, (patchWeight_pos_iff _ z).2 hij⟩
  coord := patchCoord
  side := patchSide
  isOpen_side p := by
    have h : ∀ (f : (Unknown g → ℝ) →ₗ[ℝ] ℍ[ℝ]),
        Continuous (fun z => (f z).imI) ∧ Continuous (fun z => (f z).imJ) := fun f =>
      ⟨(imCoords ∘ₗ f).continuous_of_finiteDimensional |> (continuous_apply 0).comp,
        (imCoords ∘ₗ f).continuous_of_finiteDimensional |> (continuous_apply 1).comp⟩
    exact (isOpen_lt continuous_const (h _).1).inter (isOpen_lt continuous_const (h _).2)
  mem_side p z _ hw hzero hcl := by
    obtain ⟨hJ, hK, hbK⟩ := (forall_coord_eq_zero_iff p z).1 hzero
    have h1 : Continuous fun z => (patchFirst p z).imI :=
      (continuous_apply 0).comp (imCoords ∘ₗ patchFirst p).continuous_of_finiteDimensional
    have h2 : Continuous fun z => (patchSecond p z).imJ :=
      (continuous_apply 1).comp (imCoords ∘ₗ patchSecond p).continuous_of_finiteDimensional
    obtain ⟨ha, hb⟩ := closure_minimal (t := {z | 0 ≤ (patchFirst p z).imI ∧
        0 ≤ (patchSecond p z).imJ}) (fun x hx => ⟨hx.1.le, hx.2.le⟩)
      ((isClosed_le continuous_const h1).inter (isClosed_le continuous_const h2)) hcl
    have hne := (patchWeight_pos_iff p z).1 hw
    refine ⟨ha.lt_of_ne fun e => hne ?_, hb.lt_of_ne fun e => hne ?_⟩ <;>
      ext <;> simp [hJ, hK, hbK, ← e] <;> ring
  exists_mem_side p z _ hw := by
    have hne := (patchWeight_pos_iff p z).1 hw
    obtain ⟨k₁, hI, hJ, hK⟩ := exists_rotate_to_imI (patchFirst p z) (by
      by_contra! h
      exact hne (by ext <;> simp [h.1, h.2.1, h.2.2] <;> ring))
    obtain ⟨k₂, hJ', hK', hfix⟩ := exists_rotate_to_imJ (rotateQuaternion k₁ (patchSecond p z)) (by
      by_contra! h
      refine hne (rotateQuaternion_injective k₁ ?_)
      rw [rotateQuaternion_mul_apply, rotateQuaternion_mul_apply]
      ext <;> simp [hJ, hK, h.1, h.2] <;> ring)
    have hA : patchFirst p (systemAct g (k₂ * k₁) *ᵥ z) = rotateQuaternion k₁ (patchFirst p z) := by
      rw [patchFirst, member_systemAct_eq, rotateQuaternion_mul]
      exact hfix _ hJ hK
    have hB : patchSecond p (systemAct g (k₂ * k₁) *ᵥ z) =
        rotateQuaternion k₂ (rotateQuaternion k₁ (patchSecond p z)) := by
      rw [patchSecond, member_systemAct_eq, rotateQuaternion_mul]
    refine ⟨k₂ * k₁, ⟨?_, ?_⟩, (forall_coord_eq_zero_iff p _).2 ⟨?_, ?_, ?_⟩⟩ <;>
      simp only [systemAction_act, hA, hB] <;> assumption
  act_eq_self p k z _ _ hz hz' hzero hzero' := by
    obtain ⟨hJ, hK, hbK⟩ := (forall_coord_eq_zero_iff p z).1 hzero
    obtain ⟨hJ', hK', hbK'⟩ := (forall_coord_eq_zero_iff p _).1 hzero'
    obtain ⟨hs', hy'⟩ := hz'
    simp only [systemAction_act, patchFirst, patchSecond, member_systemAct_eq]
      at hs' hy' hJ' hK' hbK'
    set q := toQuaternion k with hq
    set a := member (Sum.inl p.1.1) z with ha
    set b := member (Sum.inl p.1.2) z with hb
    set a' := rotateQuaternion k a with ha'
    set b' := rotateQuaternion k b with hb'
    have hs : 0 < a.imI := hz.1
    have hy : 0 < b.imJ := hz.2
    have hJ : a.imJ = 0 := hJ
    have hK : a.imK = 0 := hK
    have hbK : b.imK = 0 := hbK
    have hqa : q * a = a' * q := by
      rw [ha', rotateQuaternion_apply, mul_assoc, star_mul_toQuaternion, mul_one, hq]
    have hqb : q * b = b' * q := by
      rw [hb', rotateQuaternion_apply, mul_assoc, star_mul_toQuaternion, mul_one, hq]
    have eJ := congrArg QuaternionAlgebra.imJ hqa
    have eK := congrArg QuaternionAlgebra.imK hqa
    simp [hJ, hK, hJ', hK'] at eJ eK
    have h0 : (a.imI + a'.imI) * (q.imJ * q.imJ + q.imK * q.imK) = 0 := by
      linear_combination q.imK * eJ - q.imJ * eK
    have h0' := (mul_eq_zero.1 h0).resolve_left (by positivity)
    have hqJ : q.imJ = 0 := by nlinarith
    have hqK : q.imK = 0 := by nlinarith
    have eBK := congrArg QuaternionAlgebra.imK hqb
    simp [hqJ, hqK, hbK, hbK'] at eBK
    have hqI : q.imI = 0 := by
      refine (mul_eq_zero.1 (show q.imI * (b.imJ + b'.imJ) = 0 by linear_combination eBK)
        ).resolve_right (by positivity)
    have hqc : q = (q.re : ℍ[ℝ]) := by ext <;> simp [hqI, hqJ, hqK]
    have hid : ∀ x, rotateQuaternion k x = x := fun x => by
      have h1 := toQuaternion_mul_star k
      rw [← hq, hqc, Quaternion.star_coe] at h1
      rw [rotateQuaternion_apply, ← hq, hqc, Quaternion.star_coe, Quaternion.coe_commutes,
        mul_assoc, h1, mul_one]
    show systemAct g k *ᵥ z = z
    refine unknown_ext (fun i => by rw [member_systemAct_eq, hid]) (fun j => congrFun
      (scale_systemAct k z) j) ?_
    rw [multiplier_systemAct, ← imCoords_imQuaternion (adMatrix k *ᵥ multiplier z),
      ← rotateQuaternion_imQuaternion, hid, imCoords_imQuaternion]
  det_orbit_pos p z _ _ hz hzero := by
    obtain ⟨hJ, hK, hbK⟩ := (forall_coord_eq_zero_iff p z).1 hzero
    have hdet : ((systemOrbit z).submatrix (patchCoord p ∘ Sum.inr) id).det =
        8 * (patchFirst p z).imI ^ 2 * (patchSecond p z).imJ := by
      have hentry : ∀ i n l, systemOrbit z (Sum.inl (i, n)) l =
          quatCoords (imQuaternion (Pi.single l 1) * member i z -
            member i z * imQuaternion (Pi.single l 1)) n := fun _ _ _ => rfl
      simp only [det_fin_three, submatrix_apply, Function.comp_apply, id, patchCoord_inr,
        patchTarget, cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons, hentry]
      simp only [patchFirst, patchSecond] at hJ hK hbK ⊢
      generalize member (Sum.inl p.1.1) z = x at *
      generalize member (Sum.inl p.1.2) z = y at *
      have h2 : ∀ q : ℍ[ℝ], quatCoords q 2 = q.imJ := fun _ => rfl
      have h3 : ∀ q : ℍ[ℝ], quatCoords q 3 = q.imK := fun _ => rfl
      simp [h2, h3, hJ, hK, hbK]
      ring
    rw [systemAction_orbit, hdet]
    obtain ⟨hs, hy⟩ := hz
    positivity

end Canon.CassonHeegaard

end
