/-
The elliptic involution of the torus with one puncture, as a symmetry of its Farey set.
-/
import Canon.Lemmas.QuantumTeichmuller.FareyRigidity
import Canon.Lemmas.FareySet.PuncturedTorus

/-!
# The elliptic involution of the torus with one puncture

The fundamental group of the torus with one puncture is a normal subgroup of the modular group,
so that every matrix of the modular group acts on the cusps by a symmetry of the Farey set of
the torus.  The rotation of order four, which acts on the cusps as `x ↦ -1 / x`, is a lift of
the elliptic involution of the torus: it does not act as an element of the fundamental group,
and it carries every edge of the Farey triangulation to an edge with the same index, so that
it fixes the Farey triangulation of the torus with its indexed edges.

## Main results

* `FareySet.Modular.normal_torusGroup`: the fundamental group of the torus with one puncture is
  normal in the modular group.
* `FareySet.Modular.eq_or_eq_neg_of_forall_smul_eq`: two matrices of the modular group with the
  same action on the cusps are equal up to the sign.
* `FareySet.Modular.not_exists_torusGroup_smul_eq_rotation`: the rotation of order four does
  not act on the cusps as an element of the fundamental group of the torus.
* `FareySet.Modular.map_rotation_puncturedTorus`: the rotation of order four fixes the Farey
  triangulation of the torus with one puncture.
* `FareySet.Modular.smul_puncturedTorus_eq_iff`: the symmetries that fix this triangulation act
  as an element of the fundamental group, or as the rotation followed by such an element.
-/

namespace FareySet

namespace Modular

open scoped MatrixGroups

open IdealTriangulation

/-! ### The fundamental group of the torus is normal -/

set_option maxRecDepth 100000 in
/-- The condition modulo `3` is stable under conjugation by the matrices of determinant one. -/
theorem isQuaternion_conj : ∀ a b c d p q r s : ZMod 3, p * s - q * r = 1 →
    IsQuaternion a b c d →
    IsQuaternion ((p * a + q * c) * s - (p * b + q * d) * r)
      ((p * b + q * d) * p - (p * a + q * c) * q) ((r * a + s * c) * s - (r * b + s * d) * r)
      ((r * b + s * d) * p - (r * a + s * c) * q) := by
  decide

/-- The condition modulo `4` is stable under conjugation by the matrices of determinant one. -/
theorem isAlternating_conj : ∀ a b c d p q r s : ZMod 4, a * d - b * c = 1 →
    p * s - q * r = 1 → IsAlternating a b c d →
    IsAlternating ((p * a + q * c) * s - (p * b + q * d) * r)
      ((p * b + q * d) * p - (p * a + q * c) * q) ((r * a + s * c) * s - (r * b + s * d) * r)
      ((r * b + s * d) * p - (r * a + s * c) * q) := by
  decide +kernel

/-- The entries of the conjugate of a matrix of the modular group by another one. -/
theorem conj_apply (k g : SL(2, ℤ)) :
    (k * g * k⁻¹) 0 0 = (k 0 0 * g 0 0 + k 0 1 * g 1 0) * k 1 1 -
        (k 0 0 * g 0 1 + k 0 1 * g 1 1) * k 1 0 ∧
      (k * g * k⁻¹) 0 1 = (k 0 0 * g 0 1 + k 0 1 * g 1 1) * k 0 0 -
        (k 0 0 * g 0 0 + k 0 1 * g 1 0) * k 0 1 ∧
      (k * g * k⁻¹) 1 0 = (k 1 0 * g 0 0 + k 1 1 * g 1 0) * k 1 1 -
        (k 1 0 * g 0 1 + k 1 1 * g 1 1) * k 1 0 ∧
      (k * g * k⁻¹) 1 1 = (k 1 0 * g 0 1 + k 1 1 * g 1 1) * k 0 0 -
        (k 1 0 * g 0 0 + k 1 1 * g 1 0) * k 0 1 := by
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The fundamental group of the torus with one puncture is a normal subgroup of the modular
group. -/
instance normal_torusGroup : torusGroup.Normal where
  conj_mem g hg k := by
    obtain ⟨h3, h4⟩ := mem_torusGroup.mp hg
    have e3 := isQuaternion_conj _ _ _ _ _ _ _ _ (det_intCast k 3) h3
    have e4 := isAlternating_conj _ _ _ _ _ _ _ _ (det_intCast g 4) (det_intCast k 4) h4
    obtain ⟨c00, c01, c10, c11⟩ := conj_apply k g
    rw [mem_torusGroup, c00, c01, c10, c11]
    push_cast
    exact ⟨e3, e4⟩

/-! ### Matrices with the same action on the cusps -/

/-- Two matrices of the modular group with the same action on the cusps are equal up to the
sign. -/
theorem eq_or_eq_neg_of_forall_smul_eq {g h : SL(2, ℤ)} (H : ∀ x : Cusp, g • x = h • x) :
    (∀ i j, g i j = h i j) ∨ ∀ i j, g i j = -h i j := by
  have hk : ∀ x : Cusp, (h⁻¹ * g) • x = x := fun x => by rw [mul_smul, H, inv_smul_smul]
  have hne : infty ≠ ofRat 0 := (ofRat_ne_infty 0).symm
  obtain ⟨hd, h01, h10⟩ := eq_one_or_eq_neg_one_of_smul_eq (h⁻¹ * g) hne (hk _) (hk _)
  have hg : g = h * (h⁻¹ * g) := by rw [mul_inv_cancel_left]
  have key : ∀ i j, g i j = h i 0 * (h⁻¹ * g) 0 j + h i 1 * (h⁻¹ * g) 1 j := by
    intro i j
    conv_lhs => rw [hg]
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rcases hd with ⟨h00, h11⟩ | ⟨h00, h11⟩
  · left
    intro i j
    rw [key]
    fin_cases j <;> simp [h00, h11, h01, h10]
  · right
    intro i j
    rw [key]
    fin_cases j <;> simp [h00, h11, h01, h10]

/-- The rotation of order four and its inverse are the only matrices of the modular group that
act on the cusps as `x ↦ -1 / x`. -/
theorem eq_rotation_or_eq_inv_of_forall_smul_eq {h : SL(2, ℤ)}
    (H : ∀ x : Cusp, rotation • x = h • x) : h = rotation ∨ h = rotation⁻¹ := by
  rcases eq_or_eq_neg_of_forall_smul_eq H with h1 | h1
  · left
    ext i j
    rw [← h1]
  · right
    have hinv : ∀ i j, (rotation⁻¹ : SL(2, ℤ)) i j = -rotation i j := by
      intro i j
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      fin_cases i <;> fin_cases j <;> simp [rotation]
    ext i j
    rw [hinv, h1, neg_neg]

/-! ### The elliptic involution -/

/-- The rotation of order four is not in the fundamental group of the torus with one
puncture. -/
theorem rotation_not_mem_torusGroup : rotation ∉ torusGroup := by
  rw [mem_torusGroup]
  simp only [rotation, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  decide

/-- The rotation of order four does not act on the cusps as an element of the fundamental group
of the torus with one puncture: its class is a mapping class of the torus other than the
identity. -/
theorem not_exists_torusGroup_smul_eq_rotation :
    ¬ ∃ g : torusGroup, ∀ x : Cusp, rotation • x = g • x := by
  rintro ⟨g, hg⟩
  rcases eq_rotation_or_eq_inv_of_forall_smul_eq (h := (g : SL(2, ℤ))) hg with h | h
  · exact rotation_not_mem_torusGroup (h ▸ g.2)
  · exact rotation_not_mem_torusGroup (inv_inv rotation ▸ torusGroup.inv_mem (h ▸ g.2))

/-- The index modulo `3` does not change when both vectors are turned by a quarter. -/
theorem index_rotation (u₁ u₂ v₁ v₂ : ZMod 3) : index (-u₂) u₁ (-v₂) v₁ = index u₁ u₂ v₁ v₂ := by
  unfold index
  ring

/-- The image of an integer vector under the rotation of order four. -/
theorem act_rotation (u : ℤ × ℤ) : act rotation u = (-u.2, u.1) := by
  simp [act, rotation]

/-- The rotation of order four preserves the index of two integer vectors. -/
theorem torusIndex_act_rotation (u v : ℤ × ℤ) :
    torusIndex (act rotation u) (act rotation v) = torusIndex u v := by
  simp only [torusIndex, act_rotation, Int.cast_neg]
  exact index_rotation _ _ _ _

/-- The rotation of order four carries every edge of the Farey triangulation to a lift of the
same edge of the torus with one puncture. -/
theorem torusLabel_rotation_smul (x y : Cusp) :
    torusLabel (rotation • x) (rotation • y) = torusLabel x y := by
  have h1 := abs_det_vec_smul rotation x y
  simp only [torusLabel, h1]
  split_ifs with h
  · congr 1
    rcases vec_smul rotation x with hx | hx <;> rcases vec_smul rotation y with hy | hy <;>
      simp only [hx, hy, torusIndex_neg_left, torusIndex_neg_right, torusIndex_act_rotation]
  · rfl

/-- The rotation of order four, a lift of the elliptic involution, fixes the Farey triangulation
of the torus with one puncture with its indexed edges. -/
theorem map_rotation_puncturedTorus
    (h : MulAction.toPerm rotation ∈ orderNormalizer torusGroup Cusp) :
    IdealTriangulation.map ⟨MulAction.toPerm rotation, h⟩ puncturedTorus = puncturedTorus := by
  apply ext_label
  funext s
  induction s using Sym2.ind with
  | _ x y =>
    change torusLabel (rotation⁻¹ • x) (rotation⁻¹ • y) = torusLabel x y
    have h1 := torusLabel_rotation_smul (rotation⁻¹ • x) (rotation⁻¹ • y)
    rwa [smul_inv_smul, smul_inv_smul, eq_comm] at h1

/-! ### The symmetries that fix the Farey triangulation of the torus -/

/-- The rotation of order four sends the cusp at infinity to the cusp `0`. -/
theorem rotation_smul_infty : rotation • infty = ofRat 0 := by
  rw [smul_infty]
  simp [rotation, ofVec]

/-- The rotation of order four sends the cusp `0` to the cusp at infinity. -/
theorem rotation_smul_zero : rotation • ofRat 0 = infty := by
  rw [smul_ofRat_zero]
  simp [rotation, ofVec]

/-- A symmetry of the Farey set that fixes the Farey triangulation of the torus with one
puncture preserves the indices of the pairs of cusps. -/
theorem torusLabel_apply_of_smul_eq {φ : orderNormalizer torusGroup Cusp}
    (h : φ • puncturedTorus = puncturedTorus) (x y : Cusp) :
    torusLabel ((φ : Equiv.Perm Cusp) x) ((φ : Equiv.Perm Cusp) y) = torusLabel x y := by
  have h1 := congrArg
    (fun T : ModelTriangulation torusGroup Cusp (Fin 3) =>
      T.label s((φ : Equiv.Perm Cusp) x, (φ : Equiv.Perm Cusp) y)) h
  simp only [smul_label, Sym2.map_mk, puncturedTorus_label] at h1
  rw [← h1]
  simp

/-- A symmetry of the Farey set of a subgroup of the modular group that maps edges of the Farey
triangulation to edges and agrees with a matrix of the modular group at the cusps `∞` and `0`
acts on the cusps as this matrix. -/
theorem apply_eq_smul_of_abs_det {Γ : Subgroup SL(2, ℤ)} (φ : orderNormalizer Γ Cusp)
    (hφ : ∀ x y, |det (vec x) (vec y)| = 1 →
      |det (vec ((φ : Equiv.Perm Cusp) x)) (vec ((φ : Equiv.Perm Cusp) y))| = 1)
    (m : SL(2, ℤ)) (hm1 : m • infty = (φ : Equiv.Perm Cusp) infty)
    (hm2 : m • ofRat 0 = (φ : Equiv.Perm Cusp) (ofRat 0)) (x : Cusp) :
    (φ : Equiv.Perm Cusp) x = m • x := by
  let ψ : Equiv.Perm Cusp := (MulAction.toPerm m)⁻¹ * (φ : Equiv.Perm Cusp)
  have hψ_apply : ∀ x, ψ x = m⁻¹ • (φ : Equiv.Perm Cusp) x := fun x => rfl
  have hψ : ∀ x y, |det (vec x) (vec y)| = 1 → |det (vec (ψ x)) (vec (ψ y))| = 1 := by
    intro x y hxy
    rw [hψ_apply, hψ_apply, abs_det_vec_smul]
    exact hφ x y hxy
  have hinf : ψ infty = infty := by rw [hψ_apply, ← hm1, inv_smul_smul]
  have h0 : ψ (ofRat 0) = ofRat 0 := by rw [hψ_apply, ← hm2, inv_smul_smul]
  have einf : ofVec (1, 0) = infty := ofVec_of_eq_zero rfl
  have e0 : ofVec (0, 1) = ofRat 0 := by
    rw [ofVec_of_ne_zero (by norm_num)]
    norm_num
  have h1 : ψ (ofRat 1) = ofRat 1 := by
    have ha := hψ infty (ofRat 1) (by rw [vec_infty, vec_ofRat]; decide)
    have hb := hψ (ofRat 0) (ofRat 1) (by rw [vec_ofRat, vec_ofRat]; decide)
    rw [hinf, ← einf] at ha
    rw [h0, ← e0] at hb
    rcases eq_ofVec_add_or_sub (u := (1, 0)) (v := (0, 1)) (by simp [det]) ha hb with h | h
    · rw [h, ofVec_of_ne_zero (by norm_num)]
      norm_num
    · exfalso
      have hs : sbtw (ψ infty) (ψ (ofRat 0)) (ψ (ofRat 1)) := by
        rw [hψ_apply, hψ_apply, hψ_apply, sbtw_smul_iff, orderNormalizer.sbtw_apply_iff]
        exact sbtw_infty_ofRat zero_lt_one
      rw [hinf, h0, h, ← einf, ← e0, sbtw_ofVec_iff (by decide) (by decide) (by decide)] at hs
      simp [det] at hs
  have h2 := eq_self_of_abs_det hψ hinf h0 h1 x
  rw [hψ_apply, inv_smul_eq_iff] at h2
  exact h2

/-- A symmetry of the Farey set of the torus with one puncture that fixes the Farey
triangulation, with its indexed edges, acts on the cusps as an element of the fundamental group
or as the rotation of order four followed by such an element: the mapping classes that fix this
triangulation are the identity and the elliptic involution. -/
theorem exists_apply_eq_of_smul_puncturedTorus (φ : orderNormalizer torusGroup Cusp)
    (h : φ • puncturedTorus = puncturedTorus) :
    ∃ g ∈ torusGroup, (∀ x : Cusp, (φ : Equiv.Perm Cusp) x = g • x) ∨
      ∀ x : Cusp, (φ : Equiv.Perm Cusp) x = g • rotation • x := by
  have hlab := torusLabel_apply_of_smul_eq h
  have hφ : ∀ x y, |det (vec x) (vec y)| = 1 →
      |det (vec ((φ : Equiv.Perm Cusp) x)) (vec ((φ : Equiv.Perm Cusp) y))| = 1 := by
    intro x y hxy
    rw [← torusLabel_isSome] at hxy ⊢
    rwa [hlab x y]
  obtain ⟨g, hg⟩ := torusLabel_orbit _ _ _ _ 0 torusLabel_infty_zero
    ((hlab infty (ofRat 0)).trans torusLabel_infty_zero)
  rcases Sym2.eq_iff.mp hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨g, g.2, Or.inl (apply_eq_smul_of_abs_det φ hφ g h1 h2)⟩
  · refine ⟨g, g.2, Or.inr fun x => ?_⟩
    rw [apply_eq_smul_of_abs_det φ hφ ((g : SL(2, ℤ)) * rotation)
      (by rw [mul_smul, rotation_smul_infty]; exact h2)
      (by rw [mul_smul, rotation_smul_zero]; exact h1) x, mul_smul]

/-- The symmetries of the Farey set of the torus with one puncture that fix the Farey
triangulation, with its indexed edges, are those that act on the cusps as an element of the
fundamental group or as the rotation of order four followed by such an element. -/
theorem smul_puncturedTorus_eq_iff (φ : orderNormalizer torusGroup Cusp) :
    φ • puncturedTorus = puncturedTorus ↔ ∃ g ∈ torusGroup,
      (∀ x : Cusp, (φ : Equiv.Perm Cusp) x = g • x) ∨
        ∀ x : Cusp, (φ : Equiv.Perm Cusp) x = g • rotation • x := by
  refine ⟨exists_apply_eq_of_smul_puncturedTorus φ, ?_⟩
  rintro ⟨g, hg, h | h⟩
  · have e : φ = smulPerm (⟨g, hg⟩ : torusGroup) := Subtype.ext (Equiv.ext h)
    rw [e]
    exact smulPerm_smul _ _
  · have hr := toPerm_mem_orderNormalizer_of_normal torusGroup rotation
    have e : φ = smulPerm (⟨g, hg⟩ : torusGroup) * ⟨MulAction.toPerm rotation, hr⟩ :=
      Subtype.ext (Equiv.ext h)
    have e2 : (⟨MulAction.toPerm rotation, hr⟩ : orderNormalizer torusGroup Cusp) •
        puncturedTorus = puncturedTorus := map_rotation_puncturedTorus hr
    rw [e, mul_smul, e2]
    exact smulPerm_smul _ _

end Modular

end FareySet
