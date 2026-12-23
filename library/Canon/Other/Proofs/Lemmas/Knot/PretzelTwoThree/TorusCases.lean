import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.Group
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.TorusKnotComplement
import Canon.Other.Proofs.Manifold.Hyperbolic.Knot
import Mathlib.Algebra.Group.Commute.Basic

/-!
# The pretzel knots `(-2, 3, 1)`, `(-2, 3, 3)` and `(-2, 3, 5)` are not hyperbolic

Their groups `⟨a, w | w ^ n E = F w ^ n⟩`, `n = 0, 1, 2`, are those of torus knots: two elements
`X`, `Y` generate and `X ^ 5 = Y ^ 2`, `X ^ 4 = Y ^ 3`, `X ^ 5 = Y ^ 3`. So the centre meets
the complement of the commutator subgroup, and the complement has no hyperbolic volume.

## Main results

* `Canon.PretzelTwoThree.exists_center_zpow_notMem_commutator`
* `Canon.Knot.IsPretzel.not_isHyperbolicKnot_of_small`
* `Canon.Knot.IsPretzel.two_le_abs_sub_one`
-/

noncomputable section

namespace Canon

namespace PretzelTwoThree

variable {G : Type*} [_root_.Group G] {a w : G}

/-- For `n = 0` a power of `a w a w⁻¹` commutes with both generators. -/
theorem Relation.commute_zero (h : Relation 0 a w) :
    Commute ((a * w * a * w⁻¹) ^ 5) a ∧ Commute ((a * w * a * w⁻¹) ^ 5) w := by
  rw [Relation, zpow_zero, one_mul, mul_one] at h
  have hX : (a * w * a * w⁻¹) ^ 2 = w * a * a := by
    have := congrArg (fun t => w * a * t * (a * w * a) * w⁻¹) h
    simp only [wordE, wordF, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
      mul_inv_cancel, mul_one] at this
    simpa [pow_succ, mul_assoc] using this.symm
  set X := a * w * a * w⁻¹ with hXd
  have hY : (X ^ 2 * a) * (X ^ 2 * a) = X ^ 5 := by
    rw [show (5 : ℕ) = 2 + (1 + 2) from rfl, pow_add, pow_add, pow_one, hX, hXd]
    group
  have hcY : Commute (X ^ 5) (X ^ 2 * a) :=
    hY ▸ (Commute.refl (X ^ 2 * a)).mul_left (Commute.refl _)
  have hcX : Commute (X ^ 5) (X ^ 2) := (Commute.refl X).pow_pow _ _
  have hca : Commute (X ^ 5) a := by
    have := hcX.inv_right.mul_right hcY
    rwa [inv_mul_cancel_left] at this
  refine ⟨hca, ?_⟩
  have := hcX.mul_right (hca.mul_right hca).inv_right
  rwa [hX, mul_assoc w, mul_inv_cancel_right] at this

/-- For `n = 1` a power of `w a` commutes with both generators. -/
theorem Relation.commute_one (h : Relation 1 a w) :
    Commute ((w * a) ^ 4) a ∧ Commute ((w * a) ^ 4) w := by
  rw [Relation, zpow_one] at h
  have h3 : (w * a) ^ 3 = a * (w * a * a) * (w * a * a) := by
    have := congrArg (fun t => w * a * t * (a * w * a) * a) h
    simp only [wordE, wordF, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left] at this
    simpa [pow_succ, mul_assoc] using this
  have hv : (w * a * a) * (w * a * a) * (w * a * a) = (w * a) ^ 4 := by
    rw [pow_succ' _ 3, h3]
    group
  have hcv : Commute ((w * a) ^ 4) (w * a * a) :=
    hv ▸ ((Commute.refl (w * a * a)).mul_left (Commute.refl _)).mul_left (Commute.refl _)
  have hcu : Commute ((w * a) ^ 4) (w * a) := (Commute.refl _).pow_left _
  have hca : Commute ((w * a) ^ 4) a := by
    have := hcu.inv_right.mul_right hcv
    rwa [inv_mul_cancel_left] at this
  refine ⟨hca, ?_⟩
  have := hcu.mul_right hca.inv_right
  rwa [mul_inv_cancel_right] at this

/-- For `n = 2` a power of `a w` commutes with both generators. -/
theorem Relation.commute_two (h : Relation 2 a w) :
    Commute ((a * w) ^ 5) a ∧ Commute ((a * w) ^ 5) w := by
  rw [Relation, show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one] at h
  have h2 : w * a * w * (w * a * w) = (a * w) ^ 3 * a := by
    have := congrArg (fun t => w * a * t * (a * w * a)) h
    simp only [wordE, wordF, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left] at this
    simpa [pow_succ, mul_assoc] using this
  have hB : w * a * w * (w * a * w) * (w * a * w) = (a * w) ^ 5 := by
    rw [h2]
    simp [pow_succ, mul_assoc]
  have hcB : Commute ((a * w) ^ 5) (w * a * w) :=
    hB ▸ ((Commute.refl (w * a * w)).mul_left (Commute.refl _)).mul_left (Commute.refl _)
  have hcX : Commute ((a * w) ^ 5) (a * w) := (Commute.refl _).pow_left _
  have hcw : Commute ((a * w) ^ 5) w := by
    have := hcB.mul_right hcX.inv_right
    rwa [mul_assoc w a w, mul_inv_cancel_right] at this
  refine ⟨?_, hcw⟩
  have := hcX.mul_right hcw.inv_right
  rwa [mul_inv_cancel_right] at this

/-- The degree of a word: the meridian `a` has degree one, `w` degree two. -/
def Group.degree (n : ℤ) : Group n →* Multiplicative ℤ :=
  Group.lift (a := Multiplicative.ofAdd 1) (w := Multiplicative.ofAdd 2) <| by
    simp only [Relation, wordE, wordF]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_inv, toAdd_zpow, toAdd_ofAdd, smul_eq_mul]
    ring

/-- The groups for `n = 0, 1, 2` have a central element no power of which is a product of
commutators. -/
theorem exists_center_zpow_notMem_commutator {n : ℤ} (hn : n = 0 ∨ n = 1 ∨ n = 2) :
    ∃ z ∈ Subgroup.center (Group n), ∀ k : ℤ, k ≠ 0 → z ^ k ∉ commutator (Group n) := by
  obtain ⟨z, ⟨hza, hzw⟩, hdeg⟩ : ∃ z : Group n,
      (Commute z (Group.a n) ∧ Commute z (Group.w n)) ∧
        Multiplicative.toAdd (Group.degree n z) ≠ 0 := by
    rcases hn with rfl | rfl | rfl
    · exact ⟨_, (Group.relation 0).commute_zero, by simp [Group.degree]⟩
    · exact ⟨_, (Group.relation 1).commute_one, by simp [Group.degree]⟩
    · exact ⟨_, (Group.relation 2).commute_two, by simp [Group.degree]⟩
  refine ⟨z, ?_, fun k hk hmem => ?_⟩
  · have hconj : (MulAut.conj z).toMonoidHom = MonoidHom.id (Group n) :=
      Group.hom_ext (by simp [hza.eq]) (by simp [hzw.eq])
    refine Subgroup.mem_center_iff.2 fun g => ?_
    have h := DFunLike.congr_fun hconj g
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply,
      MonoidHom.id_apply, mul_inv_eq_iff_eq_mul] at h
    exact h.symm
  · have h1 := Abelianization.commutator_subset_ker (Group.degree n) hmem
    rw [MonoidHom.mem_ker, map_zpow] at h1
    have h2 := congrArg Multiplicative.toAdd h1
    rw [toAdd_zpow, toAdd_one, smul_eq_zero] at h2
    exact h2.elim hk hdeg

end PretzelTwoThree

namespace Knot

variable {K : Knot} {n : ℤ}

/-- The pretzel knots `(-2, 3, 1)`, `(-2, 3, 3)` and `(-2, 3, 5)` are not hyperbolic. -/
theorem IsPretzel.not_isHyperbolicKnot_of_small (hK : K.IsPretzel [-2, 3, 2 * n + 1])
    (hn : n = 0 ∨ n = 1 ∨ n = 2) : ¬IsHyperbolicKnot K.1.sphereImage := by
  rintro ⟨-, v, hv⟩
  set x : ↥(K.1.sphereImage)ᶜ :=
    ⟨SphereThree.northPole, Link.northPole_notMem_sphereImage _⟩
  obtain ⟨e⟩ := hK.nonempty_knotGroup_mulEquiv x
  obtain ⟨z, hz, hzn⟩ := PretzelTwoThree.exists_center_zpow_notMem_commutator hn
  refine not_hasHyperbolicVolume_of_center x ⟨e.symm z, ?_, fun k hk hmem => hzn k hk ?_⟩ v hv
  · exact Subgroup.mem_center_iff.2 fun g => e.injective <| by
      rw [map_mul, map_mul, e.apply_symm_apply]
      exact Subgroup.mem_center_iff.1 hz (e g)
  · have hle : (commutator (knotGroup K.1.sphereImage x)).map e.toMonoidHom ≤
        commutator (PretzelTwoThree.Group n) := by
      rw [commutator_def, Subgroup.map_commutator, commutator_def]
      exact Subgroup.commutator_mono le_top le_top
    have := hle ⟨_, hmem, rfl⟩
    simpa using this

/-- A hyperbolic pretzel knot `(-2, 3, 2n + 1)` has `n` outside `0, 1, 2`. -/
theorem IsPretzel.two_le_abs_sub_one (hK : K.IsPretzel [-2, 3, 2 * n + 1])
    (hhyp : IsHyperbolicKnot K.1.sphereImage) : 2 ≤ |n - 1| := by
  by_contra h
  rw [not_le, abs_lt] at h
  exact hK.not_isHyperbolicKnot_of_small (by omega) hhyp

end Knot

end Canon

end
