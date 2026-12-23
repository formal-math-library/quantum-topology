/-
Real projective three-space as a quotient of the unit quaternions.
-/
import Canon.Lemmas.Manifold3.SphereQuotient
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.FundamentalGroup.Abelianization

/-!
# Homology of quotients of the unit quaternions; real projective three-space

The orbit space `Manifold3.SphereQuotient G` of the unit quaternions under a finite subgroup `G`
has fundamental group `G`. By the Hurewicz theorem its first rational homology vanishes, and its
first integral homology vanishes exactly when `G` is perfect.

For the subgroup `{1, -1}` the orbit space is real projective three-space: the sphere modulo the
antipodal map. Its fundamental group has two elements, so it is a closed three-manifold whose
first rational homology vanishes while its first integral homology does not.

## Main definitions

* `Quaternion.signSubgroup`: the subgroup `{1, -1}` of the group of unit quaternions.

## Main results

* `Manifold3.SphereQuotient.subsingleton_abelianization_iff`: the abelianised fundamental group
  of `SphereQuotient G` is trivial exactly when `G` is perfect.
* `Manifold3.SphereQuotient.subsingleton_homology_one_rat`: the first rational homology of
  `SphereQuotient G` is trivial.
* `Manifold3.SphereQuotient.mk_signSubgroup_eq_mk_iff`: two unit quaternions have the same image
  in `SphereQuotient Quaternion.signSubgroup` exactly when they are equal or opposite.
* `Manifold3.SphereQuotient.not_subsingleton_abelianization_signSubgroup`: the abelianised
  fundamental group of real projective three-space is not trivial.
-/

open Metric Set
open scoped Quaternion

noncomputable section

namespace Quaternion

/-- The subgroup `{1, -1}` of the group of unit quaternions. -/
def signSubgroup : Subgroup (sphere (0 : ℍ[ℝ]) 1) :=
  Subgroup.zpowers (-1)

/-- The unit quaternion `-1` differs from `1`. -/
theorem neg_one_ne_one_sphere : (-1 : sphere (0 : ℍ[ℝ]) 1) ≠ 1 := by
  intro h
  have h1 : ((-1 : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) = ((1 : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) :=
    congrArg Subtype.val h
  have h2 : (-1 : ℍ[ℝ]) = 1 := h1
  have h3 : (-1 : ℍ[ℝ]).re = (1 : ℍ[ℝ]).re := by rw [h2]
  rw [Quaternion.re_neg, Quaternion.re_one] at h3
  norm_num at h3

/-- The unit quaternion `-1` has order two. -/
theorem orderOf_neg_one_sphere : orderOf (-1 : sphere (0 : ℍ[ℝ]) 1) = 2 := by
  refine orderOf_eq_prime ?_ neg_one_ne_one_sphere
  rw [neg_one_sq]

/-- The subgroup `{1, -1}` has two elements. -/
theorem card_signSubgroup : Nat.card signSubgroup = 2 := by
  unfold signSubgroup
  rw [Nat.card_zpowers, orderOf_neg_one_sphere]

/-- The subgroup `{1, -1}` is finite. -/
instance finite_signSubgroup : Finite signSubgroup :=
  Nat.finite_of_card_ne_zero (by rw [card_signSubgroup]; norm_num)

/-- A unit quaternion lies in the subgroup `{1, -1}` exactly when it is `1` or `-1`. -/
theorem mem_signSubgroup_iff {g : sphere (0 : ℍ[ℝ]) 1} :
    g ∈ signSubgroup ↔ g = 1 ∨ g = -1 := by
  unfold signSubgroup
  constructor
  · rintro ⟨k, rfl⟩
    rcases Int.even_or_odd k with hk | hk
    · left
      exact hk.neg_one_zpow
    · right
      exact hk.neg_one_zpow
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _

/-- The subgroup `{1, -1}` is not trivial. -/
instance nontrivial_signSubgroup : Nontrivial signSubgroup :=
  (Finite.one_lt_card_iff_nontrivial).1 (by rw [card_signSubgroup]; norm_num)

/-- The subgroup `{1, -1}` is commutative, so its abelianisation is not trivial. -/
theorem not_subsingleton_abelianization_signSubgroup :
    ¬ Subsingleton (Abelianization signSubgroup) := by
  intro h
  have hc : ∀ a b : signSubgroup, a * b = b * a := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    apply Subtype.ext
    rcases mem_signSubgroup_iff.1 ha with rfl | rfl <;>
      rcases mem_signSubgroup_iff.1 hb with rfl | rfl
    · rfl
    · change (1 : sphere (0 : ℍ[ℝ]) 1) * -1 = -1 * 1
      rw [one_mul, mul_one]
    · change (-1 : sphere (0 : ℍ[ℝ]) 1) * 1 = 1 * -1
      rw [one_mul, mul_one]
    · rfl
  let _ : CommGroup signSubgroup := { (inferInstance : Group signSubgroup) with mul_comm := hc }
  exact not_subsingleton_iff_nontrivial.2 nontrivial_signSubgroup
    (Abelianization.subsingleton_iff_of_commGroup.1 h)

/-- The subgroup `{1, -1}` is not perfect. -/
theorem commutator_signSubgroup_ne_top : commutator signSubgroup ≠ ⊤ := fun h =>
  not_subsingleton_abelianization_signSubgroup
    (Abelianization.subsingleton_iff_commutator_eq_top.2 h)

end Quaternion

namespace Manifold3.SphereQuotient

variable (G : Subgroup (sphere (0 : ℍ[ℝ]) 1)) [Finite G]

/-- The abelianised fundamental group of the orbit space of a finite subgroup of the unit
quaternions is trivial exactly when the subgroup is perfect. -/
theorem subsingleton_abelianization_iff (P : SphereQuotient G) :
    Subsingleton (Abelianization (FundamentalGroup (SphereQuotient G) P)) ↔
      commutator G = ⊤ := by
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulEquiv G P
  rw [Abelianization.subsingleton_congr e, Abelianization.subsingleton_iff_commutator_eq_top]

/-- The fundamental group of the orbit space of a finite subgroup of the unit quaternions is
finite. -/
theorem finite_fundamentalGroup (P : SphereQuotient G) :
    Finite (FundamentalGroup (SphereQuotient G) P) := by
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulEquiv G P
  exact Finite.of_equiv _ e.symm.toEquiv

/-- The first rational singular homology of the orbit space of a finite subgroup of the unit
quaternions is trivial. -/
theorem subsingleton_homology_one_rat {A₀ : ModuleCat.{0} ℚ} (φ : A₀ ≃ₗ[ℚ] ℚ) :
    Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj
      A₀).obj (TopCat.of (SphereQuotient G))) := by
  have := finite_fundamentalGroup G (mk G 1)
  exact Hurewicz.subsingleton_homology_one_rat_of_finite φ (mk G 1)

/-- Two unit quaternions have the same image in the orbit space of the subgroup `{1, -1}`
exactly when they are equal or opposite: that orbit space is real projective three-space. -/
theorem mk_signSubgroup_eq_mk_iff {x y : sphere (0 : ℍ[ℝ]) 1} :
    mk Quaternion.signSubgroup x = mk Quaternion.signSubgroup y ↔ y = x ∨ y = -x := by
  rw [mk_eq_mk_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    rcases Quaternion.mem_signSubgroup_iff.1 hg with rfl | rfl
    · left
      rw [one_mul]
    · right
      rw [neg_one_mul]
  · rintro (rfl | rfl)
    · refine ⟨1, Subgroup.one_mem _, ?_⟩
      rw [one_mul]
    · refine ⟨-1, Quaternion.mem_signSubgroup_iff.2 (Or.inr rfl), ?_⟩
      rw [neg_one_mul]

/-- The abelianised fundamental group of real projective three-space, the orbit space of the
subgroup `{1, -1}` of the unit quaternions, is not trivial. -/
theorem not_subsingleton_abelianization_signSubgroup
    (P : SphereQuotient Quaternion.signSubgroup) :
    ¬ Subsingleton (Abelianization
      (FundamentalGroup (SphereQuotient Quaternion.signSubgroup) P)) := fun h =>
  Quaternion.commutator_signSubgroup_ne_top
    ((subsingleton_abelianization_iff Quaternion.signSubgroup P).1 h)

/-- The fundamental group of real projective three-space has two elements. -/
theorem card_fundamentalGroup_signSubgroup (P : SphereQuotient Quaternion.signSubgroup) :
    Nat.card (FundamentalGroup (SphereQuotient Quaternion.signSubgroup) P) = 2 :=
  (card_fundamentalGroup Quaternion.signSubgroup P).trans Quaternion.card_signSubgroup

end Manifold3.SphereQuotient

end
