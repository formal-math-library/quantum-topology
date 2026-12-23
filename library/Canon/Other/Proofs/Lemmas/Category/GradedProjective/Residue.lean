import Canon.Other.Proofs.Lemmas.Category.GradedProjective.Indecomposable

/-!
# The residue of an endomorphism

An endomorphism of an absolutely local module is a scalar plus a nilpotent one. The scalar is
unique, and it is linear and multiplicative in the endomorphism.

## Main definitions

* `Canon.GradedProjective.residue`: the scalar.
-/

noncomputable section

namespace Canon.GradedProjective

open CategoryTheory

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [SetLike.GradedMonoid 𝒜] {Y : GradedProjective 𝒜}

lemma IsAbsolutelyLocal.isNilpotent_add (hY : IsAbsolutelyLocal Y) {f g : End Y}
    (hf : IsNilpotent f) (hg : IsNilpotent g) : IsNilpotent (f + g) := by
  have := hY.isLocalRing
  exact (hY.isUnit_or_isNilpotent _).resolve_left
    (IsLocalRing.nonunits_add hf.not_isUnit hg.not_isUnit)

lemma IsAbsolutelyLocal.isNilpotent_mul_left (hY : IsAbsolutelyLocal Y) {f : End Y}
    (hf : IsNilpotent f) (g : End Y) : IsNilpotent (g * f) := by
  have := hY.isLocalRing
  exact (hY.isUnit_or_isNilpotent _).resolve_left (not_isUnit_mul_of_isNilpotent hf g)

lemma IsAbsolutelyLocal.eq_zero_of_isNilpotent_algebraMap (hY : IsAbsolutelyLocal Y) {c : k}
    (h : IsNilpotent (algebraMap k (End Y) c)) : c = 0 := by
  have := hY.isLocalRing
  by_contra hc
  exact h.not_isUnit ((Ne.isUnit hc).map _)

/-- The scalar from which an endomorphism differs by a nilpotent one. -/
def residue (hY : IsAbsolutelyLocal Y) : End Y →ₗ[k] k where
  toFun f := (hY.2 f).choose
  map_add' f g := by
    have h := hY.isNilpotent_add (hY.isNilpotent_add (hY.2 f).choose_spec (hY.2 g).choose_spec)
      (hY.2 (f + g)).choose_spec.neg
    refine sub_eq_zero.1 (hY.eq_zero_of_isNilpotent_algebraMap ?_)
    convert h using 1
    rw [map_sub, map_add]
    abel
  map_smul' c f := by
    have h := hY.isNilpotent_add ((hY.2 f).choose_spec.smul c)
      (hY.2 (c • f)).choose_spec.neg
    refine sub_eq_zero.1 (hY.eq_zero_of_isNilpotent_algebraMap ?_)
    convert h using 1
    rw [RingHom.id_apply, smul_eq_mul, map_sub, map_mul, ← Algebra.smul_def, smul_sub]
    abel

variable (hY : IsAbsolutelyLocal Y)

lemma isNilpotent_sub_residue (f : End Y) :
    IsNilpotent (f - algebraMap k (End Y) (residue hY f)) :=
  (hY.2 f).choose_spec

lemma residue_eq {f : End Y} {c : k} (h : IsNilpotent (f - algebraMap k (End Y) c)) :
    residue hY f = c := by
  refine sub_eq_zero.1 (hY.eq_zero_of_isNilpotent_algebraMap ?_)
  convert hY.isNilpotent_add h (isNilpotent_sub_residue hY f).neg using 1
  rw [map_sub]
  abel

lemma residue_one : residue hY 1 = 1 := residue_eq hY (by simp)

lemma residue_eq_zero {f : End Y} (hf : ¬IsUnit f) : residue hY f = 0 :=
  residue_eq hY (by simpa using (hY.isUnit_or_isNilpotent f).resolve_left hf)

lemma residue_mul (f g : End Y) : residue hY (f * g) = residue hY f * residue hY g := by
  refine residue_eq hY ?_
  convert hY.isNilpotent_add (hY.isNilpotent_mul_left (isNilpotent_sub_residue hY g) f)
    ((isNilpotent_sub_residue hY f).smul (residue hY g)) using 1
  simp only [Algebra.algebraMap_eq_smul_one, mul_sub, smul_sub, mul_smul_comm, mul_one, smul_smul]
  rw [mul_comm (residue hY g)]
  abel

/-- The residue of a composite. -/
lemma residue_comp (f g : Y ⟶ Y) : residue hY (f ≫ g) = residue hY f * residue hY g :=
  (residue_mul hY g f).trans (mul_comm _ _)

end Canon.GradedProjective

end
