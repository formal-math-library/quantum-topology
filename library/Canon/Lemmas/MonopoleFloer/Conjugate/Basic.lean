/-
Data of monopole Floer theory for two fields which give the same spin-c structure.
-/
import Canon.Lemmas.MonopoleFloer.ConjugateGradient
import Canon.MonopoleFloer.CriticalPoint
import Canon.MonopoleFloer.Perturbation

/-!
# Conjugate data

A map `g` to the unit quaternions may conjugate the direction of a field `u` into that of a field
`u'`.  Then right multiplication of the spinors by `g` carries the pairs for `u` to those for `u'`,
and so it carries perturbations, points of the blow-up and their variations.

## Main definitions

* `MonopoleFloer.AreConjugate he g u u' q q'`: fields and perturbations which correspond.
* `MonopoleFloer.conjugatePoint`, `MonopoleFloer.conjugateTangent`: points of the blow-up and their
  variations.
-/

open Manifold Quaternion SeibergWitten Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace MonopoleFloer

variable {Y : Type*}

/-- The variation of the conjugate point: the spinor is multiplied by `g` on the right. -/
def conjugateTangent (g : Y → ℍ[ℝ]) (v : Tangent Y) : Tangent Y :=
  (v.1, v.2.1, fun y => v.2.2 y * g y)

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (g : Y → ℍ[ℝ])
  (u u' : (y : Y) → TangentSpace (𝓡 3) y)

/-- The point `c` of the blow-up for the field `u` as a point for the conjugate field. -/
def conjugatePoint (c : BlownUp Y) : BlownUp Y :=
  ⟨(conjugateField he u g (c.form, c.spinor)).1, c.radius,
    (conjugateField he u g (c.form, c.spinor)).2⟩

/-- The fields `u` and `u'` and the perturbations `q` and `q'` are *conjugate* by the map `g` to the
unit quaternions. -/
structure AreConjugate (q q' : Field Y → Field Y) : Prop where
  contMDiff_direction : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)
  field_ne_zero (y : Y) : u y ≠ 0
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g
  normSq_eq_one (y : Y) : normSq (g y) = 1
  imQ_direction (y : Y) : imQ (direction he u' y) = star (g y) * imQ (direction he u y) * g y
  perturbation (x : Field Y) : q' (conjugateField he u g x) = conjugateVariation g (q x)

variable {he g u u'} {q q' : Field Y → Field Y}

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The variation of the conjugate pair, carried back. -/
theorem conjugateVariation_star (hg : ∀ y, normSq (g y) = 1) (x : Field Y) :
    conjugateVariation (fun y => star (g y)) (conjugateVariation g x) = x :=
  Prod.ext rfl (funext fun y => by
    simp only [conjugateVariation, mul_assoc, self_mul_star, hg, coe_one, mul_one])

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The variation of the conjugate point, carried back. -/
theorem conjugateTangent_star (hg : ∀ y, normSq (g y) = 1) (v : Tangent Y) :
    conjugateTangent (fun y => star (g y)) (conjugateTangent g v) = v :=
  Prod.ext rfl (Prod.ext rfl (funext fun y => by
    simp only [conjugateTangent, mul_assoc, self_mul_star, hg, coe_one, mul_one]))

/-- Conjugates of smooth families. -/
theorem IsSmoothFamily.conjugateField {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) {x : P → Field Y} (hx : IsSmoothFamily x) :
    IsSmoothFamily fun p => conjugateField he u g (x p) :=
  ⟨hx.1.add ((contMDiff_conjugationForm hn hg).comp contMDiff_snd),
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hx.2 (hg.comp contMDiff_snd)⟩

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Conjugates of smooth families of variations. -/
theorem IsSmoothFamily.conjugateVariation {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) {x : P → Field Y} (hx : IsSmoothFamily x) :
    IsSmoothFamily fun p => conjugateVariation g (x p) :=
  ⟨hx.1, contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hx.2 (hg.comp contMDiff_snd)⟩

namespace AreConjugate

variable (h : AreConjugate he g u u' q q')
include h

/-- The relation is symmetric. -/
theorem symm : AreConjugate he (fun y => star (g y)) u' u q' q where
  contMDiff_direction := contMDiff_direction_conj h.contMDiff_direction h.contMDiff h.imQ_direction
  field_ne_zero y hy := by
    have h1 : direction he u' y = 0 := by simp [direction, hy]
    have h2 := imQ_direction_eq_star h.normSq_eq_one h.imQ_direction y
    rw [h1, show imQ 0 = 0 from map_zero imQCLM, mul_zero, zero_mul] at h2
    have h3 := dotProduct_direction_self he u (h.field_ne_zero y)
    rw [← imVec_imQ (direction he u y), h2, show imVec 0 = 0 from map_zero imVecCLM,
      dotProduct_zero] at h3
    exact zero_ne_one h3
  contMDiff := contMDiff_star_quaternion h.contMDiff
  normSq_eq_one y := by rw [normSq_star, h.normSq_eq_one]
  imQ_direction := imQ_direction_eq_star h.normSq_eq_one h.imQ_direction
  perturbation x := by
    have h1 := conjugateField_star (u := u') (u' := u) (contMDiff_star_quaternion h.contMDiff)
      (fun y => (normSq_star (a := g y)).trans (h.normSq_eq_one y))
      (imQ_direction_eq_star h.normSq_eq_one h.imQ_direction) x
    simp only [star_star] at h1
    rw [← conjugateVariation_star h.normSq_eq_one (q _), ← h.perturbation, h1]

/-- The conjugate pair, carried back. -/
theorem conjugateField_conjugateField (x : Field Y) :
    conjugateField he u' (fun y => star (g y)) (conjugateField he u g x) = x :=
  conjugateField_star h.contMDiff h.normSq_eq_one h.imQ_direction x

/-- The conjugate point, carried back. -/
theorem conjugatePoint_conjugatePoint (c : BlownUp Y) :
    conjugatePoint he (fun y => star (g y)) u' (conjugatePoint he g u c) = c := by
  have h1 := h.conjugateField_conjugateField (c.form, c.spinor)
  exact BlownUp.ext (congrArg Prod.fst h1) rfl (congrArg Prod.snd h1)

end AreConjugate

end MonopoleFloer
