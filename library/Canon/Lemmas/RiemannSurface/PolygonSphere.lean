/-
The polygon model of genus zero is the Riemann sphere.
-/
import Canon.Skein.Surfaces
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The polygon model of the sphere

The polygon model of the closed surface of genus zero is a disc with its circle collapsed to a
point, hence `OnePoint ℂ` (`Canon.Models.RiemannSphereOnePoint.surfaceZeroHomeomorph`).
-/

noncomputable section

namespace Canon.Models.RiemannSphereOnePoint

open Set Topology Filter TopologicalSpace OnePoint OpenPartialHomeomorph

/-- The open disc as the plane, the circle as `∞`. -/
def discToSphere (z : ℂ) : OnePoint ℂ :=
  if ‖z‖ < 1 then ((univUnitBall.symm z : ℂ) : OnePoint ℂ) else (∞ : OnePoint ℂ)

/-- The map of the disc to the sphere is continuous. -/
theorem continuous_discToSphere : Continuous discToSphere := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases lt_trichotomy ‖z‖ 1 with hz | hz | hz
  · have hz' : z ∈ (univUnitBall (E := ℂ)).target := mem_ball_zero_iff.2 hz
    refine (continuous_coe.continuousAt.comp (univUnitBall.continuousAt_symm hz')).congr ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
    simp [discToSphere, show ‖w‖ < 1 from hw]
  · show Tendsto discToSphere (𝓝 z) (𝓝 (discToSphere z))
    rw [show discToSphere z = (∞ : OnePoint ℂ) by simp [discToSphere, hz],
      OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro s ⟨-, hs⟩
    have hT : IsCompact (univUnitBall '' s) :=
      hs.image_of_continuousOn (univUnitBall.continuousOn.mono (subset_univ _))
    have hzT : z ∉ univUnitBall '' s := by
      rintro ⟨w, -, rfl⟩
      exact hz.not_lt (mem_ball_zero_iff.1 (univUnitBall.map_source (mem_univ w)))
    filter_upwards [hT.isClosed.isOpen_compl.mem_nhds hzT] with w hw
    by_cases hw1 : ‖w‖ < 1
    · refine Or.inl ⟨univUnitBall.symm w, fun hws => hw ⟨_, hws, ?_⟩, by simp [discToSphere, hw1]⟩
      exact univUnitBall.right_inv (mem_ball_zero_iff.2 hw1)
    · exact Or.inr (by simp [discToSphere, hw1])
  · refine (continuousAt_const : ContinuousAt (fun _ : ℂ => (∞ : OnePoint ℂ)) z).congr ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
    simp [discToSphere, not_lt.2 hw.le]

/-- The induced map of the polygon model of genus zero. -/
def surfaceZeroToSphere : Canon.Skein.ClosedSurface 0 → OnePoint ℂ :=
  Quotient.lift (fun x : Canon.Skein.Disc => discToSphere x) fun a b (h : _ = _) => by
    simp only [Canon.Skein.polygonCode] at h
    by_cases ha : ‖(a : ℂ)‖ < 1 <;> by_cases hb : ‖(b : ℂ)‖ < 1 <;>
      simp only [ha, hb, if_true, if_false, Sum.inl.injEq, reduceCtorEq] at h
    · simp [discToSphere, hb, h]
    · simp [discToSphere, ha, hb]

/-- The induced map is bijective. -/
theorem bijective_surfaceZeroToSphere : Function.Bijective surfaceZeroToSphere := by
  constructor
  · intro p q
    induction p using Quotient.inductionOn with | _ a => ?_
    induction q using Quotient.inductionOn with | _ b => ?_
    intro h
    apply Quotient.sound
    change discToSphere a = discToSphere b at h
    change Canon.Skein.polygonCode 0 a = Canon.Skein.polygonCode 0 b
    have hc (z : ℂ) : Canon.Skein.polygonEdgeCode 0 z = none := by
      simp [Canon.Skein.polygonEdgeCode]
    simp only [Canon.Skein.polygonCode, hc]
    by_cases ha : ‖(a : ℂ)‖ < 1 <;> by_cases hb : ‖(b : ℂ)‖ < 1 <;>
      simp only [discToSphere, ha, hb, if_true, if_false] at h ⊢
    · rw [univUnitBall.symm.injOn (mem_ball_zero_iff.2 ha) (mem_ball_zero_iff.2 hb)
        (OnePoint.coe_injective h)]
    · exact absurd h (OnePoint.coe_ne_infty _)
    · exact absurd h.symm (OnePoint.coe_ne_infty _)
  · intro y
    induction y using OnePoint.rec with
    | infty => exact ⟨Quotient.mk _ ⟨1, by simp⟩, by simp [surfaceZeroToSphere, discToSphere]⟩
    | coe w =>
      have hw := mem_ball_zero_iff.1 (univUnitBall.map_source (mem_univ w))
      refine ⟨Quotient.mk _ ⟨univUnitBall w, mem_closedBall_zero_iff.2 hw.le⟩, ?_⟩
      simp [surfaceZeroToSphere, discToSphere, hw, univUnitBall.left_inv (mem_univ w)]

/-- The polygon model of genus zero is the sphere. -/
def surfaceZeroHomeomorph : Canon.Skein.ClosedSurface 0 ≃ₜ OnePoint ℂ :=
  haveI : CompactSpace Canon.Skein.Disc := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  haveI : CompactSpace (Canon.Skein.ClosedSurface 0) := Quotient.compactSpace
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bijective_surfaceZeroToSphere)
    (isQuotientMap_quotient_mk'.continuous_iff.2
      (continuous_discToSphere.comp continuous_subtype_val))

/-- The sphere without holes. -/
def sphereBordered : Canon.Skein.BorderedSurface where
  genus := 0
  holes := 0
  hole i := i.elim0
  isEmbedding_hole i := i.elim0
  pairwise_disjoint_hole i := i.elim0

/-- Its carrier is the polygon model. -/
def sphereBorderedHomeomorph : sphereBordered.Carrier ≃ₜ Canon.Skein.ClosedSurface 0 where
  toFun x := x.1
  invFun x := ⟨x, fun i => i.elim0⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

end Canon.Models.RiemannSphereOnePoint

end
