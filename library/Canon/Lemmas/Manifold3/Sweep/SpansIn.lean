import Canon.Lemmas.Jordan.PlaneSchoenflies
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Separation.Hausdorff

/-!
# Loops that span singular discs in a set

A map of the plane, read on the unit circle, spans in `S` when it agrees there with a continuous
map of the closed unit disc into `S`.  This depends on the image of an injective loop alone, is
kept by homotopies of loops in `S` and by continuous maps into another set.

## Main results

* `Manifold3.Sweep.SpansIn.of_image_subset`: a reparametrised loop spans.
* `Manifold3.Sweep.SpansIn.of_homotopy`: a loop homotopic in `S` to one that spans, spans.
-/

open Set Metric Function
open scoped Topology

namespace Manifold3.Sweep

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S T : Set X} {u v : ℂ → X}

/-- The loop `u` on the unit circle bounds a singular disc in `S`. -/
def SpansIn (u : ℂ → X) (S : Set X) : Prop :=
  ∃ F : ℂ → X, ContinuousOn F (closedBall 0 1) ∧ MapsTo F (closedBall 0 1) S ∧
    EqOn F u (sphere 0 1)

/-- A disc in a set is one in a larger set. -/
theorem SpansIn.mono (h : SpansIn u S) (hST : S ⊆ T) : SpansIn u T :=
  let ⟨F, hF, hFS, hFu⟩ := h
  ⟨F, hF, hFS.mono_right hST, hFu⟩

/-- Only the values on the circle matter. -/
theorem SpansIn.congr (h : SpansIn u S) (huv : EqOn u v (sphere 0 1)) : SpansIn v S :=
  let ⟨F, hF, hFS, hFu⟩ := h
  ⟨F, hF, hFS, hFu.trans huv⟩

/-- Continuous maps carry spanning discs along. -/
theorem SpansIn.map {g : X → Y} {U : Set Y} (h : SpansIn u S) (hg : ContinuousOn g S)
    (hgS : MapsTo g S U) : SpansIn (g ∘ u) U :=
  let ⟨F, hF, hFS, hFu⟩ := h
  ⟨g ∘ F, hg.comp hF hFS, hgS.comp hFS, fun _ hz => congrArg g (hFu hz)⟩

/-- A loop running in an injective loop that spans, spans. -/
theorem SpansIn.of_image_subset [T2Space X] (h : SpansIn u S) (hu : ContinuousOn u (sphere 0 1))
    (hi : InjOn u (sphere 0 1)) (hv : ContinuousOn v (sphere 0 1))
    (hsub : v '' sphere 0 1 ⊆ u '' sphere 0 1) : SpansIn v S := by
  obtain ⟨F, hF, hFS, hFu⟩ := h
  have hm : MapsTo v (sphere 0 1) (u '' sphere 0 1) := mapsTo_iff_image_subset.2 hsub
  set k := fun z => invFunOn u (sphere 0 1) (v z)
  have hk : MapsTo k (sphere 0 1) (sphere 0 1) := fun z hz => invFunOn_mem (hm hz)
  have hkc : ContinuousOn k (sphere 0 1) :=
    (Jordan.continuousOn_invFunOn (isCompact_sphere _ _) hu hi).comp hv hm
  have hcone : MapsTo (Jordan.circleCone k) (closedBall 0 1) (closedBall 0 1) := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rwa [Jordan.norm_circleCone hk]
  refine ⟨F ∘ Jordan.circleCone k,
    hF.comp (Jordan.continuous_circleCone hkc hk).continuousOn hcone, hFS.comp hcone,
    fun z hz => ?_⟩
  rw [comp_apply, Jordan.circleCone_of_mem_sphere k hz, hFu (hk hz)]
  exact invFunOn_eq (hm hz)

/-- A loop homotopic in a set to one that spans in it, spans in it. -/
theorem SpansIn.of_homotopy {H : ℝ × ℂ → X} (h : SpansIn u S)
    (hH : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ sphere 0 1))
    (hHS : MapsTo H (Icc (0 : ℝ) 1 ×ˢ sphere 0 1) S) (hu : ∀ z ∈ sphere (0 : ℂ) 1, H (0, z) = u z)
    (hv : ∀ z ∈ sphere (0 : ℂ) 1, H (1, z) = v z) : SpansIn v S := by
  classical
  obtain ⟨F, hF, hFS, hFu⟩ := h
  have houter : ∀ z ∈ {z : ℂ | ‖z‖ ∈ Icc (1 / 2 : ℝ) 1},
      ((2 * ‖z‖ - 1, z / (‖z‖ : ℂ)) : ℝ × ℂ) ∈ Icc (0 : ℝ) 1 ×ˢ sphere 0 1 := fun z hz => by
    refine ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, Jordan.div_norm_mem_sphere fun h0 => ?_⟩
    rw [h0, mem_ofPred_eq, norm_zero] at hz
    linarith [hz.1]
  have hinner : ∀ z ∈ {z : ℂ | ‖z‖ ≤ 1 / 2}, 2 * z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_two]
    linarith [show ‖z‖ ≤ 1 / 2 from hz]
  have hcov : closedBall (0 : ℂ) 1 ⊆ {z : ℂ | ‖z‖ ≤ 1 / 2} ∪ {z : ℂ | ‖z‖ ∈ Icc (1 / 2 : ℝ) 1} :=
    fun z hz => (le_or_gt ‖z‖ (1 / 2)).imp id
      fun h => ⟨h.le, mem_closedBall_zero_iff.1 hz⟩
  set Φ : ℂ → X := fun z => if ‖z‖ ≤ 1 / 2 then F (2 * z) else H (2 * ‖z‖ - 1, z / (‖z‖ : ℂ))
  have hmid : ∀ z : ℂ, ‖z‖ = 1 / 2 → Φ z = H (2 * ‖z‖ - 1, z / (‖z‖ : ℂ)) := fun z hz => by
    have h2 : 2 * z ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_two, hz]
      norm_num
    have hz2 : z / (‖z‖ : ℂ) = 2 * z := by
      rw [hz]
      push_cast
      ring
    simp only [Φ, hz.le, if_true]
    rw [hFu h2, hz2, hz, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, hu _ h2]
  refine ⟨Φ, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · refine ContinuousOn.mono (ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_le continuous_norm continuous_const) (isClosed_Icc.preimage continuous_norm)) hcov
    · exact (hF.comp (continuous_const.mul continuous_id).continuousOn hinner).congr
        fun z hz => if_pos hz
    · refine (hH.comp (((continuous_const.mul continuous_norm).sub continuous_const).continuousOn.prodMk
        (continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
          fun z hz => ?_)) houter).congr fun z hz => ?_
      · simp only [comp_apply, ne_eq, Complex.ofReal_eq_zero]
        intro h0
        change ‖z‖ ∈ Icc (1 / 2 : ℝ) 1 at hz
        rw [h0] at hz
        linarith [hz.1]
      · rcases hz.1.lt_or_eq with h | h
        · exact if_neg h.not_ge
        · exact hmid z h.symm
  · by_cases h : ‖z‖ ≤ 1 / 2
    · simp only [Φ, h, if_true]
      exact hFS (hinner z h)
    · simp only [Φ, h, if_false]
      exact hHS (houter z ⟨(not_le.1 h).le, mem_closedBall_zero_iff.1 hz⟩)
  · have h1 := mem_sphere_zero_iff_norm.1 hz
    simp only [Φ, h1, show ¬(1 : ℝ) ≤ 1 / 2 by norm_num, if_false, Complex.ofReal_one, div_one,
      show (2 : ℝ) * 1 - 1 = 1 by norm_num]
    exact hv z hz

/-- An embedded circle is the image of the unit circle under an injective loop. -/
theorem exists_loop_of_circle (γ : C(Circle, X)) (hγ : Injective γ) :
    ∃ u : ℂ → X, ContinuousOn u (sphere 0 1) ∧ InjOn u (sphere 0 1) ∧
      u '' sphere 0 1 = range γ := by
  classical
  set u : ℂ → X := fun z => if h : z ∈ sphere (0 : ℂ) 1 then γ ⟨z, h⟩ else γ 1
  have hu : ∀ z : Circle, u (z : ℂ) = γ z := fun z => by
    simp only [u, show (z : ℂ) ∈ sphere (0 : ℂ) 1 from z.2, dite_true]
    rfl
  refine ⟨u, ?_, fun z hz w hw e => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (γ.continuous.comp (g := γ) (continuous_id (X := Circle))).congr fun z => (hu z).symm
  · exact congrArg Subtype.val (hγ (((hu ⟨z, hz⟩).symm.trans e).trans (hu ⟨w, hw⟩)))
  · ext y
    exact ⟨fun ⟨z, hz, e⟩ => ⟨⟨z, hz⟩, (hu ⟨z, hz⟩).symm.trans e⟩,
      fun ⟨z, e⟩ => ⟨z, z.2, (hu z).trans e⟩⟩

end Manifold3.Sweep
