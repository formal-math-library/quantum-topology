/-
Paths of pairs with nearby spinors are near the same generator.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SteadyOn
import Canon.Lemmas.SeibergWitten.LargeField.NearbySections

/-!
# Paths with nearby spinors

The generators of the Floer complex of a Heegaard diagram near which a path of pairs lies are seen
from the zeros of its spinors. So paths with nearby spinors are near the same generators.

## Main result

* `SeibergWitten.HeegaardPlug.IsNearLabel.of_norm_sub_le`
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric Set SymmetricProductSpace Topology
open SeibergWitten.LargeField (alphaPart alphaPath)
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L ε s s' : ℝ}
  {F : PlugField o ι a b c thin T L} {P P' : PathSequence o} {y : SymmetricProductSpace S g}
  {k m n : ℕ}

/-- **Paths with nearby spinors** are near the same generator. -/
theorem IsNearLabel.of_norm_sub_le (h : IsNearLabel P F ε y k n s) (hD : IsPlugDiagram a b c T)
    (hε : F.IsFine ε) (hy : ∀ p ∈ points y, p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b)
    (hF : ∀ᶠ z in 𝓝ˢ F.screen, (∀ j, (P'.field m).frame j z = (P.field n).frame j z) ∧
      (P'.field m).field z = (P.field n).field z ∧ (P.field n).field z ⬝ᵥ (P.field n).field z = 1)
    (hd : P'.direction = P.direction) (hP : MonopoleFloer.IsSmoothFamily (P.path n))
    (hP' : MonopoleFloer.IsSmoothFamily (P'.path m))
    (hα : ∀ t, |t| ≤ 1 → ∀ z ∈ F.screen, ε ≤ ‖F.winding z‖ →
      (∀ p ∈ points y, ∀ q ∈ chartDisc p ε, ∀ t' ∈ Ioo 1 2, z ≠ F.page (q, t')) →
        7 / 8 ≤ ‖alphaPath (P.field n).isFrame (fun z => (P.field n).vector (P.direction z) z)
          (P.field n).field (P.path n) (s + t) z‖ ^ 2)
    (hs : ∀ t, |t| ≤ 1 → ∀ z ∈ F.screen,
      ‖(P'.path m (s' + t)).2 z - (P.path n (s + t)).2 z‖ ≤ 1 / 16) :
    IsNearLabel P' F ε y k m s' := by
  obtain ⟨U, hU, hFU, hU1⟩ := eventually_nhdsSet_iff_exists.1 hF
  -- the parts `α` off the lines
  have key (t : ℝ) (ht : |t| ≤ 1) (z : M) (hz : z ∈ F.screen) (h0 : ε ≤ ‖F.winding z‖)
      (hx : ∀ p ∈ points y, ∀ q ∈ chartDisc p ε, ∀ t' ∈ Ioo 1 2, z ≠ F.page (q, t')) :
      let α := alphaPath (P.field n).isFrame (fun z => (P.field n).vector (P.direction z) z)
        (P.field n).field (P.path n) (s + t) z
      let α' := alphaPath (P'.field m).isFrame (fun z => (P'.field m).vector (P'.direction z) z)
        (P'.field m).field (P'.path m) (s' + t) z
      3 / 4 ≤ ‖α‖ ^ 2 ∧ 3 / 4 ≤ ‖α'‖ ^ 2 ∧ ‖α' - α‖ < ‖α‖ := by
    intro α α'
    have h1 : 7 / 8 ≤ ‖α‖ ^ 2 := hα t ht z hz h0 hx
    have h2 : ‖α' - α‖ ≤ 1 / 16 := by
      obtain ⟨-, hv', hv1⟩ := hU1 z (hFU hz)
      have h3 : α' - α = alphaPart ((P.field n).field z) (P.direction z)
          ((P'.path m (s' + t)).2 z - (P.path n (s + t)).2 z) := by
        simp only [α, α', alphaPath, P.direction_eq, P'.direction_eq]
        simp only [hd, hv', alphaPart, mul_sub, sub_mul]
        module
      rw [h3]
      exact (le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq
        (LargeField.norm_sq_eq hv1 (P.direction_self z)).symm) (norm_nonneg _)).trans (hs t ht z hz)
    have h3 : 187 / 200 ≤ ‖α‖ := by
      by_contra! h3
      nlinarith [norm_nonneg α]
    have h4 : 3 / 4 ≤ ‖α'‖ ^ 2 := by
      have h5 := norm_sub_norm_le α α'
      rw [norm_sub_rev] at h5
      nlinarith [norm_nonneg α']
    exact ⟨by linarith, h4, by linarith⟩
  -- the numbers of zeros on discs in the screen
  have hdisc {E : ℂ → M} (hE : F.IsLabelDisc ε y E) :
      ∫ ζ in ball 0 1, discDensity (P'.form m) (fun ζ => (s', E ζ)) ζ =
        ∫ ζ in ball 0 1, discDensity (P.form n) (fun ζ => (s, E ζ)) ζ := by
    refine (P.isWindingForm n).integral_discDensity_eq (P.contMDiff_direction_field n)
      (P.direction_field_self n) (P'.contMDiff_direction_field m) (P'.direction_field_self m)
      (P.field n).contMDiff (P'.field m).contMDiff hP hP' (P'.isWindingForm m)
      (hE.contMDiffOn.continuousOn.isOpen_inter_preimage isOpen_ball hU)
      (fun ζ hζ => ⟨closedBall_subset_ball (by norm_num) hζ,
        hFU (hE.mem_screen ζ (mem_closedBall_zero_iff.1 hζ))⟩)
      (hE.contMDiffOn.mono inter_subset_left) (fun ζ hζ => ?_) fun ζ hζ => ?_
    · obtain ⟨-, h1, h2⟩ := hU1 _ hζ.2
      rw [P.direction_eq, P'.direction_eq, hd]
      exact ⟨h2, h1, rfl⟩
    · have h1 := key 0 (by simp) _ (hE.mem_screen ζ hζ.le) (hE.le_norm_winding ζ hζ)
        (hE.ne_page_of_mem ζ hζ)
      simpa only [add_zero] using h1
  refine ⟨fun t ht z hz h0 hx => ?_,
    fun p hp => (hdisc (hε.isLabelDisc_page hy hp)).trans (h.integral_page p hp),
    (hdisc (hε.isLabelDisc_short hy hD)).trans h.integral_short⟩
  have h1 := (key (t - s') ht z hz h0 hx).2.1
  rw [add_sub_cancel] at h1
  exact not_lt.2 h1

end SeibergWitten.HeegaardPlug
