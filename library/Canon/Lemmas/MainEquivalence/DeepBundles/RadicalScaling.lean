import Canon.Lemmas.MainEquivalence.DeepBundles.LeviCentre
import Canon.Lemmas.MainEquivalence.DeepBundles.Logarithm
import Canon.Lemmas.MainEquivalence.DeepBundles.RadicalPoints

/-!
# Scaling of a twisted unipotent radical

Let `l` be a cocharacter of a torus in an affine group and `M` its centraliser. The points of `l`
are central in `M`, so they act on the unipotent radical twisted by a torsor under `M`. The action
scales the coordinates of logarithms with the levels of `l`.

## Main definitions

* `MainEquivalence.centralTorusPoint`: a point of `l` as a point of `M`.

## Main results

* `MainEquivalence.unipotentPart_eq_act`: conjugation by a point of `l` is the action of the torus.
* `MainEquivalence.log_act`: the torus scales logarithms.
-/

noncomputable section

universe u

open HopfAlgebra LanglandsSpectral PositiveGradedBialgebra SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {R : Type u} [CommRing R] [Algebra k R]

section Torus

open Polynomial

variable (T : CharacterAction k H X)

/-- The action of a torus on a function of given degree. -/
theorem pointHom_act_of_mem (t : Multiplicative X →* R) (g : Points k H R) {x : X} {a : H}
    (ha : a ∈ T.grading x) :
    pointHom (T.act t g) a = pointHom g a * t (Multiplicative.ofAdd x) := by
  rw [T.pointHom_act_apply, T.mem_grading.1 ha, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp)]

/-- **A torus scales the coordinates of logarithms.** -/
theorem log_act [CharZero k] [DecidableEq X] {deg : X →+ ℤ} (hA : IsPositiveGrading deg T.grading)
    (χ : Multiplicative X →* R) (u : Points k H R) {x : X} {a : H} (ha : a ∈ T.grading x) :
    (hA.log (T.act χ u) : H →ₗ[k] R) a =
      (hA.log u : H →ₗ[k] R) a * χ (Multiplicative.ofAdd x) := by
  obtain ⟨γ, hγ⟩ := hA.exists_flow u
  let A : Points k H R →* Points k H R := MonoidHom.mk' (T.act χ) (T.act_mul χ)
  have hC (m : ℕ) : (evalNat k R m : R[X] →* R).comp ((C : R →+* R[X]) : R →* R[X]) =
      MonoidHom.id R := MonoidHom.ext fun a ↦ by
    change evalNat k R m (C a) = a
    rw [evalNat_apply, eval_C]
  rw [hA.log_apply hγ, hA.log_apply (γ := T.act (((C : R →+* R[X]) : R →* R[X]).comp χ) γ)
    fun m ↦ ?_, pointHom_act_of_mem T _ _ ha]
  · exact coeff_mul_C _ _ _
  · rw [T.map_act, hγ, ← MonoidHom.comp_assoc, hC, MonoidHom.id_comp]
    exact map_pow A u m

end Torus

/-- The values of the characters at a point of a one-parameter group. -/
def characterValue (l : X →+ ℤ) (t : Rˣ) : Multiplicative X →* R :=
  (Units.coeHom R).comp ((zpowersHom Rˣ t).comp (AddMonoidHom.toMultiplicative l))

/-- The value of a character at a point of a one-parameter group. -/
theorem characterValue_apply (l : X →+ ℤ) (t : Rˣ) (x : X) :
    characterValue l t (Multiplicative.ofAdd x) = ↑(t ^ l x) :=
  rfl

/-- The values of the characters are natural. -/
theorem comp_characterValue {R' : Type u} [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R') (l : X →+ ℤ)
    (t : Rˣ) : (f : R →* R').comp (characterValue l t) =
      characterValue l (Units.map (f : R →* R') t) :=
  MonoidHom.ext fun x ↦ by
    change f ↑(t ^ l x.toAdd) = ↑(Units.map (f : R →* R') t ^ l x.toAdd)
    rw [← map_zpow]
    rfl

variable (φ : H →ₐc[k] AddMonoidAlgebra k X) (l : X →+ ℤ)

/-- A point of a one-parameter group, as a point of its centraliser. -/
def centralTorusPoint (t : Rˣ) : Points k (H ⧸ fixedIdeal (innerAction φ) l) R :=
  torusPoint (leviTorus φ l : _ →ₐ[k] AddMonoidAlgebra k X) (characterValue l t)

/-- The points of a one-parameter group are natural. -/
theorem pointsMap_centralTorusPoint {R' : Type u} [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R')
    (t : Rˣ) : pointsMap k _ f (centralTorusPoint φ l t) =
      centralTorusPoint φ l (Units.map (f : R →* R') t) := by
  rw [centralTorusPoint, pointsMap_torusPoint, comp_characterValue]
  rfl

/-- A point of a one-parameter group, as a point of the group. -/
theorem subgroupPoints_centralTorusPoint (t : Rˣ) :
    subgroupPoints (fixedIdeal (innerAction φ) l) (centralTorusPoint φ l t) =
      torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) (characterValue l t) :=
  rfl

/-- The points of a one-parameter group are central in its centraliser. -/
theorem isCentralPoint_centralTorusPoint (t : Rˣ) : IsCentralPoint (centralTorusPoint φ l t) := by
  let ψ : LaurentPolynomial R →ₐ[k] R :=
    { LaurentPolynomial.eval₂ (RingHom.id R) t with
      commutes' c := LaurentPolynomial.eval₂_C (RingHom.id R) t (algebraMap k R c) }
  have h : pointsMap k _ ψ (torusPoint (leviTorus φ l : _ →ₐ[k] AddMonoidAlgebra k X)
      (cocharacterPoint l R)) = centralTorusPoint φ l t := by
    rw [pointsMap_torusPoint]
    exact congrArg _ (MonoidHom.ext fun x ↦ LaurentPolynomial.eval₂_T _ _ _)
  intro B _ _ f g
  rw [← h, pointsMap_pointsMap_apply]
  exact isCentralPoint_torusPoint φ l R B _ g

/-- Conjugation by a point of a one-parameter group is its action. -/
theorem act_eq_conj (t : Rˣ) (g : Points k H R) :
    (innerAction φ).act (characterValue l t) g =
      (subgroupPoints _ (centralTorusPoint φ l t⁻¹))⁻¹ * g *
        subgroupPoints _ (centralTorusPoint φ l t⁻¹) := by
  have h : torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) (characterValue l t) *
      torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) (characterValue l t⁻¹) = 1 := by
    rw [← torusPoint_mul, ← torusPoint_one φ]
    refine congrArg _ (MonoidHom.ext fun x ↦ ?_)
    change (↑(t ^ l x.toAdd) : R) * ↑(t⁻¹ ^ l x.toAdd) = 1
    rw [← Units.val_mul, inv_zpow, mul_inv_cancel, Units.val_one]
  rw [subgroupPoints_centralTorusPoint, ← eq_inv_of_mul_eq_one_left h,
    eq_inv_of_mul_eq_one_right h]
  rfl

variable {φ l} {A : Type u} [CommRing A] [Algebra k A]
  {V : AffineTorsor k (H ⧸ fixedIdeal (innerAction φ) l) A}

/-- Points of the twisted radical that differ by conjugation with a point of the one-parameter group
differ by the action of the torus. -/
theorem unipotentPart_eq_act (t : (V : Type u)ˣ) {g g' : radicalPoints V}
    (h : Points.comap (inclusionHom (k := k) (attractorIdeal_le_fixedIdeal (innerAction φ) l))
      (centralTorusPoint φ l t⁻¹) * g' = g * Points.comap (inclusionHom (k := k)
        (attractorIdeal_le_fixedIdeal (innerAction φ) l)) (centralTorusPoint φ l t⁻¹)) :
    unipotentPart g' = (restrictAction (isStable_unipotentIdeal (innerAction φ) l)).act
      (characterValue l t) (unipotentPart g) := by
  have hg (g : radicalPoints V) : subgroupPoints (unipotentIdeal (innerAction φ) l)
      (unipotentPart g) = subgroupPoints (attractorIdeal (innerAction φ) l) g := by
    rw [← comap_unipotentPart, subgroupPoints_comap_inclusionHom]
  have h' := subgroupPoints_restrictPoint (isStable_unipotentIdeal (innerAction φ) l)
    (characterValue l t) (unipotentPart g)
  rw [act_eq_conj φ l t, hg, mul_assoc, ← subgroupPoints_comap_inclusionHom
    (attractorIdeal_le_fixedIdeal (innerAction φ) l), ← map_mul, ← h, map_mul,
    inv_mul_cancel_left, ← hg] at h'
  exact (subgroupPoints_injective _ h').symm

end MainEquivalence
