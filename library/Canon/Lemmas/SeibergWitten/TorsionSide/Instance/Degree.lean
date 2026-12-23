/-
The degree of a monopole does not depend on its representative up to conjugation.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Horizontal
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Degree.Conjugation

/-!
# The degree of the zeros of a datum

The fields of conjugate monopoles of a datum have the same degrees against its coordinate maps:
the one-forms of the two monopoles differ from the reference by square integrable forms, so the
one-form of the conjugation is square integrable.  Hence the degree and the class of a zero are
those of each of its representatives.

A conjugation of arbitrary configurations can change the degree: on an end it is a map to the
circle fixing the field, and its periods pair with those of the coordinate maps.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.degree_eq_integral`: the degree as an integral.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.degree_eq_of_memLp`: conjugate fields.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.degree_eq_of_isConjugate`: conjugate monopoles.
* `SeibergWitten.TorsionSide.TorusManifold.Data.degree_zeroField`,
  `SeibergWitten.TorsionSide.TorusManifold.Data.relClass_mk`: zeros.
-/

open scoped Manifold ContDiff Quaternion Real
open Set Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H}

namespace PreData

variable (d : P.PreData b)

/-- The field of a structure is tangent to the tori far out on the ends. -/
theorem exists_isCompact_direction_two {u : P.Field} (hu : IsEndField d.isFrame d.endField u) :
    ∃ K, IsCompact K ∧ ∀ x ∉ K, direction d.isFrame u x 2 = 0 := by
  obtain ⟨K, hK, hKu⟩ := hu.exists_compact
  refine ⟨K ∪ {x | d.exhaustion x ≤ 0}, hK.union (d.isCompact_le 0), fun x hx => ?_⟩
  rw [hKu x fun h => hx (Or.inl h)]
  exact d.direction_two x (not_le.1 fun h => hx (Or.inr h))

/-- The degree of a field of a structure is an integral for the volume of the frame. -/
theorem degree_eq_integral {u : P.Field} (hu : IsEndField d.isFrame d.endField u) (j : Fin n) :
    IsTuraevClass.degree P.orientation d.isFrame (d.circleMap j) u =
      (4 * π)⁻¹ * ∫ x, ∑ k, d.angularComponent j k x *
      areaComponent d.frame (direction d.isFrame u) (k + 1) (k + 2) x ∂frameVolume d.frame := by
  obtain ⟨K, hK, hK2⟩ := d.exists_isCompact_direction_two hu
  exact degree_eq_integral_of_horizontal P.orientation d.isFrame d.orientation_eq d.isFrame
    (d.contMDiff_circleMap j) hu.contMDiff hu.ne_zero hK hK2

/-- The integrand of the degree is integrable. -/
theorem integrable_degree_integrand {u : P.Field} (hu : IsEndField d.isFrame d.endField u)
    (j : Fin n) :
    Integrable (fun x => ∑ k, d.angularComponent j k x *
      areaComponent d.frame (direction d.isFrame u) (k + 1) (k + 2) x) (frameVolume d.frame) := by
  obtain ⟨K, hK, hK2⟩ := d.exists_isCompact_direction_two hu
  exact integrable_sum_mul_areaComponent d.isFrame (d.contMDiff_angularComponent j)
    (contMDiff_direction d.isFrame u hu.contMDiff hu.ne_zero) hK hK2

/-- **Conjugation by a map with square integrable form keeps the degree.** -/
theorem degree_eq_of_memLp {u u' : P.Field} (hu : IsEndField d.isFrame d.endField u)
    (hu' : IsEndField d.isFrame d.endField u') {g : P.carrier → ℍ[ℝ]}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ x, normSq (g x) = 1)
    (h : ∀ x, imQ (direction d.isFrame u' x) =
      star (g x) * imQ (direction d.isFrame u x) * g x)
    (hθ : MemLp (conjugationForm d.isFrame u g) 2 (frameVolume d.frame)) (j : Fin n) :
    IsTuraevClass.degree P.orientation d.isFrame (d.circleMap j) u =
      IsTuraevClass.degree P.orientation d.isFrame (d.circleMap j) u' := by
  have h0 := d.integral_areaComponent_sub_eq_zero hu hu' hg hg1 h hθ j
  simp only [mul_sub, Finset.sum_sub_distrib] at h0
  rw [integral_sub (d.integrable_degree_integrand hu' j) (d.integrable_degree_integrand hu j),
    sub_eq_zero] at h0
  rw [d.degree_eq_integral hu, d.degree_eq_integral hu', h0]

/-- **Conjugate monopoles have fields of one degree.** -/
theorem degree_eq_of_isConjugate {p q : EndSolution d.isFrame d.endField d.form d.reference}
    (h : IsConjugate d.isFrame p.1 q.1) (j : Fin n) :
    IsTuraevClass.degree P.orientation d.isFrame (d.circleMap j) p.1.1 =
      IsTuraevClass.degree P.orientation d.isFrame (d.circleMap j) q.1.1 := by
  obtain ⟨g, hg, hg1, hdir, hf⟩ := h
  refine d.degree_eq_of_memLp p.2.1 q.2.1 hg hg1 hdir ?_ j
  have hsub := ((q.2.2.memLp_sub).sub p.2.2.memLp_sub).snd
  refine hsub.ae_eq (ae_of_all _ fun x => ?_)
  simp [hf x]

end PreData

namespace Data

variable (d : P.Data b)

/-- **The degree of a zero is that of any representative.** -/
theorem degree_zeroField (p : EndSolution d.isFrame d.endField d.form d.reference) (j : Fin n) :
    d.degree (d.zeroField (Quot.mk _ p)) j = d.degree p.1.1 j := by
  exact congrArg
    (Quot.lift (fun q : EndSolution d.isFrame d.endField d.form d.reference => d.degree q.1.1 j)
      fun _ _ hq => d.degree_eq_of_isConjugate hq j)
    (Quot.out_eq (Quot.mk (fun p q : EndSolution d.isFrame d.endField d.form d.reference =>
      IsConjugate d.isFrame p.1 q.1) p))

/-- **The class of a zero is that of the field of any representative.** -/
theorem relClass_mk (m : P.H) (p : EndSolution d.isFrame d.endField d.form d.reference) :
    d.relClass m (Quot.mk _ p) = d.fieldClass m p.1.1 := by
  simp only [relClass, fieldClass, d.degree_zeroField p]

end Data

end SeibergWitten.TorsionSide.TorusManifold

end
