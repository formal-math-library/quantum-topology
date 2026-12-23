/-
The periodic domains of a diagram of `S² × S¹`.
-/
import Canon.Lemmas.FurtherTheory.OrientationSystems.Classes
import Canon.Lemmas.FloerAnalysis.Diag.AdmissiblePullback
import Canon.Lemmas.FloerAnalysis.SpinClass.JoinedGenerators
import Canon.Models.FurtherTheory.SpinClass.FingerGradientCompatible
import Canon.Models.FloerAnalysis.SineBigonGrading
import Canon.Models.FloerAnalysis.SphereCircleFingerAdmissible
import Canon.Models.FloerAnalysis.SphereCircleFingerData

/-!
# Periodic domains of a diagram of `S² × S¹`

On the diagram of genus one of `S² × S¹` with two crossings the periodic domains are the multiples
of the difference of the bigons, less its value at the basepoint, and its two generators belong to
one `Spin^c` structure and are joined by disks.  The basepoint may be any point off the curves.

## Main results

* `FurtherTheory.OrientationSystems.SphereCircle.isPeriodicBasis`: the periodic domains.
* `FurtherTheory.OrientationSystems.SphereCircle.exists_spinGenerators_eq_univ`: the generators.
-/

open scoped Manifold ContDiff Topology Real
open Set hiding inclusion
open Function HeegaardFloer FloerAnalysis FloerAnalysis.Orientation Manifold3.SphereCircle
open HeegaardFloer.SphereCircleModel (Space)
open SphereCircleFinger (bigons offCircles inclusion lowerCurve upperCurve)

noncomputable section

namespace FurtherTheory.OrientationSystems.SphereCircle

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

variable {z : AngleTorus} (hz : inclusion z ∈ offCircles)

/-- The diagram of genus one of `S² × S¹` with two crossings and the basepoint `z`. -/
abbrev diagram : AnalyticDiagram SphereCircleModel.orientation :=
  SphereCircleFinger.diagram hz

/-- Its genus is positive. -/
theorem genus_pos : 0 < (diagram hz).genus := one_pos

/-- The curves of the diagram on the torus go to its circles. -/
theorem inclusion_comp_curves :
    (fun i => (diagram hz).inclusion ∘ (diagram hz).lower i) = SphereCircleFinger.lowerCircle ∧
      (fun i => (diagram hz).inclusion ∘ (diagram hz).upper i) = SphereCircleFinger.upperCircle :=
  ⟨funext SphereCircleFinger.inclusion_comp_lowerCurve,
    funext SphereCircleFinger.inclusion_comp_upperCurve⟩

/-- The surface off the circles is the image of the torus off the curves. -/
theorem offCircles_eq_image : offCircles = (diagram hz).inclusion '' offDiagram (diagram hz) := by
  have hC := (diagram hz).isDiagram.complexStructure
  rw [offDiagram, offCurves_eq_diff, Manifold3.image_sdiff_union hC.isEmbedding.injective,
    image_univ, hC.range_eq, ← Manifold3.circleSet_comp, ← Manifold3.circleSet_comp,
    (inclusion_comp_curves hz).1, (inclusion_comp_curves hz).2]
  rfl

/-- The difference of the bigons, less its value at the basepoint, as a domain on the torus. -/
def domain (p : (diagram hz).Surface) : ℤ := bigons (inclusion p) - bigons (inclusion z)

/-- Its multiples are periodic. -/
theorem isPeriodic_mul (m : ℤ) : IsPeriodic (diagram hz) fun p => m * domain hz p := by
  refine Manifold3.IsPeriodicDomain.comp (φ := fun y => m * (bigons y - bigons (inclusion z)))
    (diagram hz).isDiagram.complexStructure.isEmbedding ?_
  rw [image_univ, (diagram hz).isDiagram.complexStructure.range_eq, image_singleton,
    ← Manifold3.circleSet_comp, ← Manifold3.circleSet_comp, (inclusion_comp_curves hz).1,
    (inclusion_comp_curves hz).2,
    show (fun y => m * (bigons y - bigons (inclusion z))) =
      fun y => -(m * bigons (inclusion z)) + m * bigons y from funext fun y => by ring]
  exact SphereCircleFinger.isPeriodicDomain_add_mul _ m (z := inclusion z) (by ring)

/-- **The difference of the bigons is a basis of the periodic domains.** -/
theorem isPeriodicBasis : IsPeriodicBasis (diagram hz) fun _ : Fin 1 => domain hz := by
  have hι := (diagram hz).isDiagram.complexStructure.isEmbedding
  refine ⟨fun _ => by simpa only [one_mul] using isPeriodic_mul hz 1, fun f hf => ?_⟩
  have he : extend (diagram hz).inclusion f 0 ∘ (diagram hz).inclusion = f :=
    funext fun p => hι.injective.extend_apply f 0 p
  have h := Diag.isPeriodicDomain_image hι (φ := extend (diagram hz).inclusion f 0)
    (by rw [he]; exact hf)
  rw [image_univ, (diagram hz).isDiagram.complexStructure.range_eq, ← Manifold3.circleSet_comp,
    ← Manifold3.circleSet_comp, (inclusion_comp_curves hz).1, (inclusion_comp_curves hz).2] at h
  obtain ⟨a, m, hm⟩ := SphereCircleFinger.exists_eq_of_isPeriodicDomain h
  have hm' : ∀ p, inclusion p ∈ offCircles → f p = a + m * bigons (inclusion p) := fun p hp =>
    (congrFun he p).symm.trans (hm _ hp)
  have ha : a = -(m * bigons (inclusion z)) := by
    linarith [hm' z hz, hf.2.1 z rfl]
  have hoff : ∀ p ∈ offDiagram (diagram hz), inclusion p ∈ offCircles := fun p hp =>
    offCircles_eq_image hz ▸ mem_image_of_mem _ hp
  refine ⟨fun _ => m, fun p hp => ?_, fun n hn => funext fun i => ?_⟩
  · rw [hm' p (hoff p hp), ha, Fin.sum_univ_one]
    show _ = m * (bigons (inclusion p) - _)
    ring
  · have key : ∀ y ∈ offCircles, (m - n i) * (bigons y - bigons (inclusion z)) = 0 := fun y hy => by
      obtain ⟨p, hp, rfl⟩ := offCircles_eq_image hz ▸ hy
      have h1 := (hm' p (hoff p hp)).symm.trans (hn p hp)
      rw [ha, Fin.sum_univ_one, Subsingleton.elim 0 i] at h1
      replace h1 : _ = n i * (bigons (inclusion p) - bigons (inclusion z)) := h1
      show (m - n i) * (bigons (inclusion p) - _) = 0
      linarith
    have h1 := key _ SphereCircleFinger.bigons_bigonPoint.1
    have h2 := key _ SphereCircleFinger.bigons_outerPoint.1
    rw [SphereCircleFinger.bigons_bigonPoint.2] at h1
    rw [SphereCircleFinger.bigons_outerPoint.2] at h2
    linarith

/-- The curves of the diagram are the meridian and the sine wave. -/
theorem range_curves : range ∘ lowerCurve = range ∘ TorusSlopes.flat ∧
    range ∘ upperCurve = range ∘ SineBigon.wave 1 :=
  ⟨funext fun k => (Equiv.mulRight SphereCircleFinger.half).surjective.range_comp
      (TorusSlopes.flat k),
    funext fun k => (Equiv.mulRight SphereCircleFinger.half).surjective.range_comp
      (SineBigon.wave 1 k)⟩

/-- There is a generator, and a disk joins every two generators. -/
theorem nonempty_generator_and_diskClass : Nonempty (diagram hz).Generator ∧
    ∀ x y : (diagram hz).Generator, Nonempty (DiskClass (diagram hz) x y) := by
  have key : ∀ a b : Fin 1 → Set AngleTorus, a = range ∘ TorusSlopes.flat →
      b = range ∘ SineBigon.wave 1 → Nonempty ↥(torus a ∩ torus b) ∧
        ∀ x y : ↥(torus a ∩ torus b), Nonempty (WhitneyClass (torus a) (torus b) x.1 y.1) := by
    rintro _ _ rfl rfl
    exact ⟨⟨SineBigon.upperGen⟩, fun x y => ⟨(SineBigon.exists_class_outerPoint x y).choose⟩⟩
  exact key _ _ range_curves.1 range_curves.2

/-- The generators are those of one `Spin^c` structure. -/
theorem exists_spinGenerators_eq_univ : ∃ s, (diagram hz).spinGenerators s = univ := by
  obtain ⟨⟨x⟩, h⟩ := nonempty_generator_and_diskClass hz
  have hw : IsGeneratorSpinClass.IsCompatibleField (diagram hz).lowerBody (diagram hz).upperBody
      (fun i => (diagram hz).inclusion ∘ (diagram hz).lower i)
      (fun i => (diagram hz).inclusion ∘ (diagram hz).upper i)
      FurtherTheory.FingerGradient.field := by
    rw [(inclusion_comp_curves hz).1, (inclusion_comp_curves hz).2]
    exact FurtherTheory.FingerGradient.isCompatibleField
  obtain ⟨s, hs⟩ := SpinClass.exists_mem_spinGenerators (diagram hz) hw x
  exact ⟨s, eq_univ_of_forall fun y => SpinClass.mem_spinGenerators_of_whitneyClass (diagram hz)
    SphereCircleModel.isLocalFrameOn_frame hs (h x y).some⟩

end FurtherTheory.OrientationSystems.SphereCircle
