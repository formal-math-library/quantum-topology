import Canon.Knot.Standard
import Canon.Lemmas.SharedLemmasB.LinkComplement
import Canon.Lemmas.Knot.OrientedComplement.KnotType
import Canon.Lemmas.Knot.StandardSymmetries

/-!
# Reverses, mirror images and unknots with period one and with period `2π`

The rescaling of the parameter that turns a link of period one in `ℝ³` into a link of period `2π`
carries reverses to reverses, mirror images to mirror images and unknots to unknots.
-/

open Real
open scoped Manifold ContDiff

namespace SharedLemmasB.LinkOperations

open LinkComplement

/-- The reverse of a link of period one is the reverse of the link of period `2π`. -/
theorem linkEquiv_reverse (L : Port.Link) :
    linkEquiv L.reverse = ⟨L.numComponents, (linkEquiv L).2.reverse⟩ :=
  Sigma.ext rfl (heq_of_eq (Knot.Link.ext fun i t => congrArg (L.curve i) (mul_neg _ t).symm))

/-- The mirror image of a link of period one is the mirror image of the link of period `2π`. -/
theorem linkEquiv_mirror (L : Port.Link) :
    linkEquiv L.mirror = ⟨L.numComponents, (linkEquiv L).2.mirror⟩ :=
  rfl

/-- A knot of period `2π` is an unknot exactly when the knot of period one is an unknot. -/
theorem isUnknot_linkEquiv_symm_iff
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    (linkEquiv.symm ⟨1, K⟩).IsUnknot ↔ K.IsUnknot := by
  have hK : linkEquiv.symm ⟨1, K⟩ = K.unitPeriodKnot.1 :=
    Port.Link.mk_congr (fun i t => congrArg (K · (2 * π * t)) (Subsingleton.elim i 0)) ..
  have hu : Port.Link.unlink 1 = Knot.unknot.unitPeriodKnot.1 :=
    Port.Link.mk_congr (fun i t => by
      change Port.Link.unitCircleAt (i : ℕ) t = Knot.unknotCurve (2 * π * t)
      simp [Port.Link.unitCircleAt, Knot.unknotCurve]) ..
  rw [Port.Link.IsUnknot, hK, hu]
  constructor
  · rintro ⟨r, h⟩
    rw [show r = fun _ => r (0 : Fin 1) from
      funext fun i => congrArg r (Subsingleton.elim (α := Fin 1) i 0)] at h
    cases hr : r (0 : Fin 1) <;> rw [hr] at h
    · rw [Port.Link.reverseComponents_false] at h
      exact Knot.Link.isotopicB_of_unitPeriodKnot h
    · have h' : K.reverse.unitPeriodKnot.1.IsIsotopic Knot.unknot.unitPeriodKnot.1 :=
        K.unitPeriodKnot_reverse ▸ h
      have h'' := (Knot.Link.isotopicB_of_unitPeriodKnot h').reverse
      rw [Knot.Link.reverse_reverse] at h''
      exact h''.trans Knot.unknot_isotopic_reverse.symm
  · rintro ⟨F, hF, rfl, h1⟩
    rw [← h1]
    refine Port.Link.IsIsotopic.isIsotopicUnoriented (Port.Link.isIsotopic_of_family (n := 1)
      (H := fun _ u t => F u 0 (2 * π * t)) (a := 0) (b := 1) (fun _ => ?_)
      (fun u _ => ⟨(F u).unitPeriodKnot.1, Equiv.refl _, fun _ => rfl⟩)
      (Equiv.refl _) (fun _ => rfl) (Equiv.refl _) fun _ => rfl)
    have h := hF 0
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiff.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))

end SharedLemmasB.LinkOperations
