/-
Data for a potential are linked to flat data.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Nested.Joined
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.FloerShift
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.DataExist
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.PathLinks
import Canon.Lemmas.SymplecticKhovanov.Potential.ImageLinks

/-!
# Flat data for data of a potential

Data of a braid for an asymptotically homogeneous potential have flat data over the same points from
which links lead to both of their graded Lagrangian submanifolds.

## Main definition and result

* `SymplecticKhovanov.InvariantData.shift`: flat data with shifted gradings.
* `KahlerPotential.InvariantData.exists_linkedAlong`
-/

open Braid EmbeddedKahler Function Set SymplecticKhovanov SeidelSmith SeidelSmith.Transport
open FurtherTheory.SymplecticKhovanov KhovanovStudies.SymplecticKhovanov FurtherProofs.SeidelSmith
open scoped ContDiff

noncomputable section

/-- Flat data with an integer added to all gradings. -/
def SymplecticKhovanov.InvariantData.shift {n : ℕ} {β : BraidGroup n}
    (D : SymplecticKhovanov.InvariantData n β) (m : ℤ) : SymplecticKhovanov.InvariantData n β :=
  { D with
    grading := fun y => D.grading y + m
    isGrading := isGrading_add_intCast D.isGrading m
    transportedGrading := fun y s => D.transportedGrading y s + m
    continuousOn_transportedGrading := D.continuousOn_transportedGrading.add continuousOn_const
    transportedGrading_zero := fun y hy => by rw [D.transportedGrading_zero y hy]
    hasSquaredPhase := fun y hy s hs => by
      rw [exp_two_pi_add_intCast]
      exact D.hasSquaredPhase y hy s hs
    imageGrading := fun y => D.imageGrading y + m
    imageGrading_eq := fun y hy => by rw [D.imageGrading_eq y hy]
    floer := shiftFloer D.floer m }

namespace KahlerPotential.InvariantData

/-- **Data for a potential are linked to flat data** over the same points. -/
theorem exists_linkedAlong {n : ℕ} (hn : 1 ≤ n) {α : ℝ} {φ : ℕ → ℂ → ℝ}
    (hφ : IsSlicePotential n α φ) {β : BraidGroup n} (D : KahlerPotential.InvariantData φ n β) :
    ∃ (D₀ : SymplecticKhovanov.InvariantData n β) (x : UnorderedConfigurationSpace (Fin (2 * n)) ℂ)
      (p : Path x x), D₀.points = D.points ∧ HasTrace D₀.loop p ∧
        LinkedAlong (.refl x) D₀.lagrangian D₀.grading D.lagrangian D.grading ∧
        LinkedAlong p D₀.lagrangian D₀.grading
          ((fun x => D.transport x (1 + D.rescaling)) '' D.lagrangian) D.imageGrading := by
  obtain ⟨x, hx⟩ : ∃ x, IsConfigurationOf (fun k => (D.points k : ℂ)) x :=
    ⟨_, isConfigurationOf_real D.strictMono⟩
  obtain ⟨D₁, h₁⟩ := SeidelSmith.exists_invariantData hn D.strictMono D.sum_eq_zero β
  have hL := h₁ ▸ D₁.isNestedMatchingLagrangian
  obtain ⟨f, hf, hfL⟩ := hφ.exists_isPotentialPath_of_isNested hL D.isNestedMatchingLagrangian
  -- the Lagrangian for the potential is linked to the flat one
  obtain ⟨a, ha⟩ : ∃ a, LinkedAlong (.refl x) D₁.lagrangian a D.lagrangian D.grading := by
    obtain ⟨f', hf', hff⟩ := hf.exists_reverse
    simp only [← level_fibreEquation hn, hfL] at hf'
    have hs : ContDiff ℝ ∞ (uncurry fun r => slicePotential n fun i =>
        summandPath (α / (i + 1)) (φ i) (1 - r)) := (hφ.contDiff_summandPath hn).comp
      (f := fun q : ℝ × Slice n => (1 - q.1, q.2)) (by fun_prop)
    obtain ⟨Ψ, hΨ, hΨf⟩ := hf'.exists_isPotentialFamily (contDiff_fibreEquation n).continuous
      (c := fun _ k => (D.points k : ℂ)) continuous_const hs fun r _ z v hv => by
        have h1 := (hφ.isKahlerPotential_summandPath hn (1 - r)).levi_pos z hv
        exact h1
    simp only [level_fibreEquation hn] at hΨf
    obtain ⟨θ, a, -, -, -, h⟩ := hΨf.exists_linkedAlong hn contDiff_const (p := .refl x)
      (fun _ => hx) hΨ D.isGrading
    have h2 : f' 1 '' D.lagrangian = D₁.lagrangian := by
      rw [← hfL, image_image]
      exact (image_congr fun y hy => by rw [hff 1 y hy, sub_self, hf.zero y hy]).trans (image_id' _)
    rw [h2] at h
    exact ⟨a, by simpa only [Path.refl_symm] using h.symm⟩
  -- its gradings differ by integers
  have he := isExactPath_of_isNested hL
  have := (simplyConnected_of_isSpherePower
    (FurtherTheory.SymplecticKhovanov.isSpherePower_of_isNested hL)).1
  rw [← level_fibreEquation hn] at he
  obtain ⟨m, hm⟩ := he.exists_areJoined (isTameFamily_fibreEquation hn)
    (isVolumeFamily_fibreEquation hn) (fun _ _ => hx.1)
    (isPreconnected_iff_preconnectedSpace.2 inferInstance) ha.symm.isGrading (a' := D₁.grading)
    (by simpa only [id_eq, image_id'] using D₁.isGrading)
  simp only [id_eq, image_id', level_fibreEquation hn] at hm
  have h₂ : LinkedAlong (.refl x) D₁.lagrangian a (D₁.shift m).lagrangian (D₁.shift m).grading :=
    JoinedAlong.linkedAlong ⟨_, .refl x, contDiff_const, fun _ => hx, .refl _, hm⟩
  have h₃ := (h₂.symm.trans ha).of_homotopic (q := .refl x)
    (by
      rw [Path.refl_symm]
      exact ⟨.transRefl _⟩)
  obtain ⟨p, hp⟩ := exists_hasTrace_loop D.isBraidLoop.1 hx
  have hβ := D₁.isBraidLoop
  rw [h₁] at hβ
  obtain ⟨p', hp'⟩ := exists_hasTrace_loop hβ.1 hx
  have h₄ := (h₃.trans (D.linkedAlong_image hn hφ hp)).of_homotopic
    (.trans ⟨.reflTrans p⟩ (homotopic_of_isBraidLoop D.strictMono D.isBraidLoop hβ hp hp'))
  exact ⟨D₁.shift m, x, p', h₁, hp', h₃, h₄⟩

end KahlerPotential.InvariantData
