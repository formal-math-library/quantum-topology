/-
A smoothly bicollared sphere is the image of the round sphere under a homeomorphism of the space
which is a diffeomorphism off one point.
-/
import Canon.Lemmas.Schoenflies.Smooth.Exterior
import Canon.Lemmas.Schoenflies.Inversion
import Canon.Lemmas.Schoenflies.Sides
import Canon.Lemmas.Schoenflies.Unbounded
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Smoothly bicollared spheres

A smooth bicollar of a sphere in an inner product space `E` of dimension at least two is given
as a chart `W` of the punctured space `E ∖ 0` into `E`, smooth both ways; the sphere is the image
of the unit sphere.  The main result says that `W` agrees near the unit sphere, possibly after
the inversion `z ↦ z / ‖z‖ ^ 2` of the punctured space, with a homeomorphism `H` of `E` which is
smooth off the origin and whose inverse is smooth off `H 0`; the point `H 0` can be any point
`W z₀` deep enough in the bounded end of the collar.

* `Schoenflies.inversionChart`: the inversion in a unit sphere as a chart.
* `Schoenflies.exists_homeomorph_of_charts`: gluing an outer and an inner chart of the punctured
  space along a shell.
* `Schoenflies.exists_homeomorph_of_sides`: the homeomorphism for a chart whose inner side is
  bounded.
* `Schoenflies.exists_sides_of_chart`: the two sides of a chart of the punctured space.
* `Schoenflies.exists_shrinkChart`: a radial chart of the punctured space onto a shell which is
  the identity on a smaller shell.
* `Schoenflies.exists_homeomorph_of_bounded_inner`: the homeomorphism with its centre at a point
  deep in the bounded end of the collar.
* `Schoenflies.exists_homeomorph_of_smooth_chart`: the main result.
-/

open Set Metric Topology Filter
open scoped ContDiff

namespace Schoenflies

section Inversion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The inversion in the unit sphere about `p` as an open partial homeomorphism of the
complement of `p`. -/
noncomputable def inversionChart (p : E) : OpenPartialHomeomorph E E where
  toFun := unitInversion p
  invFun := unitInversion p
  source := {p}ᶜ
  target := {p}ᶜ
  map_source' := fun _ hy h => hy (unitInversion_eq_center_iff.1 h)
  map_target' := fun _ hy h => hy (unitInversion_eq_center_iff.1 h)
  left_inv' := fun y _ => unitInversion_involutive p y
  right_inv' := fun y _ => unitInversion_involutive p y
  open_source := isOpen_compl_singleton
  open_target := isOpen_compl_singleton
  continuousOn_toFun := continuousOn_unitInversion p
  continuousOn_invFun := continuousOn_unitInversion p

/-- The inversion about the origin inverts the norm. -/
theorem norm_unitInversion_zero (z : E) : ‖unitInversion 0 z‖ = ‖z‖⁻¹ := by
  simpa using norm_unitInversion_sub (0 : E) z

/-- The inversion about the origin moves no nonzero point to the origin. -/
theorem unitInversion_zero_ne {z : E} (hz : z ≠ 0) : unitInversion 0 z ≠ 0 := fun h =>
  hz (unitInversion_eq_center_iff.1 h)

end Inversion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inversion in a unit sphere of an inner product space is smooth off its centre. -/
theorem contDiffAt_unitInversion {p y : E} (hy : y ≠ p) :
    ContDiffAt ℝ ∞ (unitInversion p) y := by
  unfold unitInversion radialFun
  have hne : y - p ≠ 0 := sub_ne_zero.2 hy
  have hn : ContDiffAt ℝ ∞ (fun z : E => ‖z - p‖) y :=
    (contDiffAt_norm ℝ hne).comp y (contDiffAt_id.sub contDiffAt_const)
  refine contDiffAt_const.add (ContDiffAt.smul ?_ (contDiffAt_id.sub contDiffAt_const))
  exact (hn.inv (norm_ne_zero_iff.2 hne)).div hn (norm_ne_zero_iff.2 hne)

/-- The inversion chart of an inner product space is smooth both ways. -/
theorem isSmoothPartial_inversionChart (p : E) : IsSmoothPartial (inversionChart p) :=
  ⟨fun _ hy => contDiffAt_unitInversion hy, fun _ hy => contDiffAt_unitInversion hy⟩

/-- Gluing an outer and an inner chart.  Let `e₁` and `e₂` be charts of the punctured space
`E ∖ 0`, smooth both ways, which agree on the shell `9 / 10 ≤ ‖z‖ ≤ 10 / 9`, such that the
complement of a point `q` is the disjoint union of the image under `e₁` of the exterior
`1 ≤ ‖z‖` and the image under `e₂` of the punctured open unit ball, and such that `e₁` sends far
points far while `e₂` tends to `q` at the origin.  Then the map which is `e₁` on the exterior,
`e₂` on the punctured ball and sends the origin to `q` is a homeomorphism of `E`, smooth off the
origin, with inverse smooth off `q`. -/
theorem exists_homeomorph_of_charts [ProperSpace E] {e₁ e₂ : OpenPartialHomeomorph E E} {q : E}
    (h₁ : e₁.source = {0}ᶜ) (h₂ : e₂.source = {0}ᶜ) (hs₁ : IsSmoothPartial e₁)
    (hs₂ : IsSmoothPartial e₂)
    (hshell : ∀ z, 9 / 10 ≤ ‖z‖ → ‖z‖ ≤ 10 / 9 → e₁ z = e₂ z)
    (hdisj : ∀ z w, 1 ≤ ‖z‖ → w ≠ 0 → ‖w‖ < 1 → e₁ z ≠ e₂ w)
    (hq₁ : ∀ z, 1 ≤ ‖z‖ → e₁ z ≠ q) (hq₂ : ∀ w, w ≠ 0 → ‖w‖ < 1 → e₂ w ≠ q)
    (hsurj : ∀ y, y ≠ q → (∃ z, 1 ≤ ‖z‖ ∧ e₁ z = y) ∨ ∃ w, w ≠ 0 ∧ ‖w‖ < 1 ∧ e₂ w = y)
    (hlim₁ : ∀ R : ℝ, ∃ R' : ℝ, ∀ z, R' ≤ ‖z‖ → R ≤ ‖e₁ z‖)
    (hlim₂ : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ w, w ≠ 0 → ‖w‖ < δ → ‖e₂ w - q‖ < ε) :
    ∃ H : E ≃ₜ E, H 0 = q ∧ (∀ z, 9 / 10 ≤ ‖z‖ → H z = e₁ z) ∧
      (∀ z, z ≠ 0 → ‖z‖ ≤ 10 / 9 → H z = e₂ z) ∧
      (∀ z, z ≠ 0 → ContDiffAt ℝ ∞ H z) ∧ ∀ y, y ≠ q → ContDiffAt ℝ ∞ H.symm y := by
  classical
  let Hf : E → E := fun z => if z = 0 then q else if 1 ≤ ‖z‖ then e₁ z else e₂ z
  have hH0 : Hf 0 = q := if_pos rfl
  have hH1 : ∀ z, 9 / 10 ≤ ‖z‖ → Hf z = e₁ z := by
    intro z hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hz)
    show (if z = 0 then q else if 1 ≤ ‖z‖ then e₁ z else e₂ z) = e₁ z
    rw [if_neg hz0]
    by_cases h1 : 1 ≤ ‖z‖
    · rw [if_pos h1]
    · rw [if_neg h1]
      exact (hshell z hz (by linarith)).symm
  have hH2 : ∀ z, z ≠ 0 → ‖z‖ ≤ 10 / 9 → Hf z = e₂ z := by
    intro z hz0 hz
    show (if z = 0 then q else if 1 ≤ ‖z‖ then e₁ z else e₂ z) = e₂ z
    rw [if_neg hz0]
    by_cases h1 : 1 ≤ ‖z‖
    · rw [if_pos h1]
      exact hshell z (by linarith) hz
    · rw [if_neg h1]
  have hm₁ : ∀ z, z ≠ 0 → z ∈ e₁.source := fun z hz => by
    rw [h₁]
    exact hz
  have hm₂ : ∀ z, z ≠ 0 → z ∈ e₂.source := fun z hz => by
    rw [h₂]
    exact hz
  -- local agreement with the two charts
  have hopen₁ : IsOpen {w : E | 9 / 10 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hopen₂ : IsOpen ({0}ᶜ ∩ {w : E | ‖w‖ < 10 / 9}) :=
    isOpen_compl_singleton.inter (isOpen_lt continuous_norm continuous_const)
  have hev₁ : ∀ z, 9 / 10 < ‖z‖ → ∀ᶠ w in 𝓝 z, Hf w = e₁ w := by
    intro z hz
    filter_upwards [hopen₁.mem_nhds hz] with w hw
    exact hH1 w (le_of_lt hw)
  have hev₂ : ∀ z, z ≠ 0 → ‖z‖ < 10 / 9 → ∀ᶠ w in 𝓝 z, Hf w = e₂ w := by
    intro z hz0 hz
    filter_upwards [hopen₂.mem_nhds ⟨hz0, hz⟩] with w hw
    exact hH2 w hw.1 (le_of_lt hw.2)
  have hcases : ∀ z : E, 9 / 10 < ‖z‖ ∨ ‖z‖ < 10 / 9 := fun z => by
    rcases lt_or_ge ‖z‖ 1 with h | h
    · exact Or.inr (h.trans_le (by norm_num))
    · exact Or.inl (lt_of_lt_of_le (by norm_num) h)
  have hsmooth : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ Hf z := by
    intro z hz0
    rcases hcases z with h | h
    · exact (hs₁.1 z (hm₁ z hz0)).congr_of_eventuallyEq (hev₁ z h)
    · exact (hs₂.1 z (hm₂ z hz0)).congr_of_eventuallyEq (hev₂ z hz0 h)
  have hcont : Continuous Hf := by
    rw [continuous_iff_continuousAt]
    intro z
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hδe⟩ := hlim₂ ε hε
      refine ⟨min δ 1, lt_min hδ one_pos, fun w hw => ?_⟩
      rw [dist_zero_right] at hw
      rw [hH0, dist_eq_norm]
      rcases eq_or_ne w 0 with rfl | hw0
      · rw [hH0, sub_self, norm_zero]
        exact hε
      · rw [hH2 w hw0 (hw.le.trans ((min_le_right δ 1).trans (by norm_num)))]
        exact hδe w hw0 (lt_of_lt_of_le hw (min_le_left δ 1))
    · exact (hsmooth z hz0).continuousAt
  have hne0 : ∀ z, z ≠ 0 → Hf z ≠ q := by
    intro z hz0
    rcases lt_or_ge ‖z‖ 1 with h | h
    · rw [hH2 z hz0 (by linarith)]
      exact hq₂ z hz0 h
    · rw [hH1 z (le_trans (by norm_num) h)]
      exact hq₁ z h
  have hinj : Function.Injective Hf := by
    intro z z' hzz
    rcases eq_or_ne z 0 with rfl | hz0
    · rcases eq_or_ne z' 0 with rfl | hz0'
      · rfl
      · rw [hH0] at hzz
        exact absurd hzz.symm (hne0 z' hz0')
    · rcases eq_or_ne z' 0 with rfl | hz0'
      · rw [hH0] at hzz
        exact absurd hzz (hne0 z hz0)
      · rcases lt_or_ge ‖z‖ 1 with h | h <;> rcases lt_or_ge ‖z'‖ 1 with h' | h'
        · rw [hH2 z hz0 (by linarith), hH2 z' hz0' (h'.le.trans (by norm_num))] at hzz
          exact e₂.injOn (hm₂ z hz0) (hm₂ z' hz0') hzz
        · rw [hH2 z hz0 (h.le.trans (by norm_num)), hH1 z' (by linarith)] at hzz
          exact absurd hzz.symm (hdisj z' z h' hz0 h)
        · rw [hH1 z (by linarith), hH2 z' hz0' (h'.le.trans (by norm_num))] at hzz
          exact absurd hzz (hdisj z z' h hz0' h')
        · rw [hH1 z (by linarith), hH1 z' (le_trans (by norm_num) h')] at hzz
          exact e₁.injOn (hm₁ z hz0) (hm₁ z' hz0') hzz
  have hsurj' : Function.Surjective Hf := by
    intro y
    rcases eq_or_ne y q with rfl | hy
    · exact ⟨0, hH0⟩
    · rcases hsurj y hy with ⟨z, hz, rfl⟩ | ⟨w, hw0, hw, rfl⟩
      · exact ⟨z, hH1 z (by linarith)⟩
      · exact ⟨w, hH2 w hw0 (by linarith)⟩
  have hproper : IsProperMap Hf := by
    rw [isProperMap_iff_tendsto_cocompact]
    refine ⟨hcont, tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_⟩
    rw [Filter.tendsto_atTop]
    intro R
    obtain ⟨R', hR'⟩ := hlim₁ R
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (max R' 1)] with z hz
    rw [dist_zero_right, hH1 z ((le_trans (by norm_num) (le_max_right R' 1)).trans hz)]
    exact hR' z ((le_max_left R' 1).trans hz)
  let H : E ≃ₜ E := (Equiv.ofBijective Hf ⟨hinj, hsurj'⟩).toHomeomorphOfContinuousClosed hcont
    hproper.isClosedMap
  refine ⟨H, hH0, hH1, hH2, hsmooth, fun y hy => ?_⟩
  -- the inverse is smooth off `q`
  obtain ⟨z, rfl⟩ := H.surjective y
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hy hH0
  have hkey : ∀ (e : OpenPartialHomeomorph E E) (U : Set E), IsOpen U → z ∈ U → U ⊆ e.source →
      (∀ w ∈ U, H w = e w) → IsSmoothPartial e → ContDiffAt ℝ ∞ H.symm (H z) := by
    intro e U hU hzU hUs hUe hes
    have hev : ∀ᶠ y in 𝓝 (H z), H.symm y = e.symm y := by
      have hopen : IsOpen (H '' U) := H.isOpenMap U hU
      filter_upwards [hopen.mem_nhds ⟨z, hzU, rfl⟩] with y hy
      obtain ⟨w, hw, rfl⟩ := hy
      rw [H.symm_apply_apply, hUe w hw, e.left_inv (hUs hw)]
    have hzt : H z ∈ e.target := by
      rw [hUe z hzU]
      exact e.map_source (hUs hzU)
    exact (hes.2 (H z) hzt).congr_of_eventuallyEq hev
  rcases hcases z with h | h
  · refine hkey e₁ {w | 9 / 10 < ‖w‖} hopen₁ h (fun w hw => ?_) (fun w hw => hH1 w (le_of_lt hw))
      hs₁
    have hw' : 9 / 10 < ‖w‖ := hw
    exact hm₁ w (norm_pos_iff.1 (by linarith))
  · exact hkey e₂ ({0}ᶜ ∩ {w | ‖w‖ < 10 / 9}) hopen₂ ⟨hz0, h⟩ (fun w hw => hm₂ w hw.1)
      (fun w hw => hH2 w hw.1 (le_of_lt hw.2)) hs₂

/-- **A smooth bicollar with bounded inner side.**  Let `W` be a chart of the punctured inner
product space `E ∖ 0` into `E`, smooth both ways, such that the complement of the band
`W {1 / 2 < ‖z‖ < 2}` is the union of two disjoint closed sets `A ⊇ W {0 < ‖z‖ ≤ 1 / 2}` and
`B ⊇ W {2 ≤ ‖z‖}`, with `A` bounded, and let `q` be a point of `A` off the image of `W`.  Then
there is a homeomorphism `H` of `E` with `H 0 = q` which agrees with `W` on the shell
`9 / 10 ≤ ‖z‖ ≤ 10 / 9`, is smooth off the origin and has an inverse smooth off `q`. -/
theorem exists_homeomorph_of_sides [ProperSpace E] [Nontrivial E]
    {W : OpenPartialHomeomorph E E} (hW : W.source = {0}ᶜ) (hWs : IsSmoothPartial W)
    {A B : Set E} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hcover : A ∪ B = (W '' {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2})ᶜ)
    (hWA : ∀ z, z ≠ 0 → ‖z‖ ≤ 1 / 2 → W z ∈ A) (hWB : ∀ z, 2 ≤ ‖z‖ → W z ∈ B)
    (hbdd : Bornology.IsBounded A) {q : E} (hqA : q ∈ A) (hqW : q ∉ W.target) :
    ∃ H : E ≃ₜ E, H 0 = q ∧ (∀ z, 9 / 10 ≤ ‖z‖ → ‖z‖ ≤ 10 / 9 → H z = W z) ∧
      (∀ z, z ≠ 0 → ContDiffAt ℝ ∞ H z) ∧ ∀ y, y ≠ q → ContDiffAt ℝ ∞ H.symm y := by
  -- the two inversions
  have hJ : Function.Involutive (unitInversion q) := unitInversion_involutive q
  have hι : Function.Involutive (unitInversion (0 : E)) := unitInversion_involutive 0
  have hJq : ∀ y, unitInversion q y = q ↔ y = q := fun y => unitInversion_eq_center_iff
  have hιn : ∀ z : E, ‖unitInversion 0 z‖ = ‖z‖⁻¹ := norm_unitInversion_zero
  have hι0 : ∀ z : E, z ≠ 0 → unitInversion 0 z ≠ 0 := fun z hz => unitInversion_zero_ne hz
  have hinv_le : ∀ (z : E) (a : ℝ), z ≠ 0 → ‖z‖ ≤ a → a⁻¹ ≤ ‖unitInversion 0 z‖ := by
    intro z a hz h
    rw [hιn]
    exact inv_anti₀ (norm_pos_iff.2 hz) h
  have hinv_ge : ∀ (z : E) (a : ℝ), 0 < a → a ≤ ‖z‖ → ‖unitInversion 0 z‖ ≤ a⁻¹ := by
    intro z a ha h
    rw [hιn]
    exact inv_anti₀ ha h
  have hinv_lt : ∀ (z : E) (a : ℝ), z ≠ 0 → ‖z‖ < a → a⁻¹ < ‖unitInversion 0 z‖ := by
    intro z a hz h
    rw [hιn]
    exact inv_strictAnti₀ (norm_pos_iff.2 hz) h
  have hinv_gt : ∀ (z : E) (a : ℝ), 0 < a → a < ‖z‖ → ‖unitInversion 0 z‖ < a⁻¹ := by
    intro z a ha h
    rw [hιn]
    exact inv_strictAnti₀ ha h
  -- the chart and its sides
  have hmemW : ∀ z, z ≠ 0 → z ∈ W.source := fun z hz => by
    rw [hW]
    exact hz
  have hinjW : ∀ z z', z ≠ 0 → z' ≠ 0 → W z = W z' → z = z' := fun z z' hz hz' h =>
    W.injOn (hmemW z hz) (hmemW z' hz') h
  have hWt : ∀ y, y ∈ W.target ↔ ∃ z, z ≠ 0 ∧ W z = y := by
    intro y
    rw [← W.image_source_eq_target, hW]
    exact ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, h⟩, fun ⟨z, hz, h⟩ => ⟨z, hz, h⟩⟩
  have hWq : ∀ z, z ≠ 0 → W z ≠ q := fun z hz h => hqW ((hWt q).2 ⟨z, hz, h⟩)
  have hqB : q ∉ B := fun h => Set.disjoint_left.1 hAB hqA h
  have hband : ∀ z, 1 / 2 < ‖z‖ → ‖z‖ < 2 → W z ∉ A ∪ B := by
    intro z h1 h2
    rw [hcover]
    exact fun h => h ⟨z, ⟨h1, h2⟩, rfl⟩
  have hWnB : ∀ z, z ≠ 0 → ‖z‖ < 2 → W z ∉ B := by
    intro z hz h2 hB'
    rcases le_or_gt ‖z‖ (1 / 2) with h1 | h1
    · exact Set.disjoint_left.1 hAB (hWA z hz h1) hB'
    · exact hband z h1 h2 (Or.inr hB')
  have hWnA : ∀ z, 1 / 2 < ‖z‖ → W z ∉ A := by
    intro z h1 hA'
    rcases lt_or_ge ‖z‖ 2 with h2 | h2
    · exact hband z h1 h2 (Or.inl hA')
    · exact Set.disjoint_left.1 hAB hA' (hWB z h2)
  have hcovT : ∀ y, y ∉ W.target → y ∈ A ∨ y ∈ B := by
    intro y hyW
    have : y ∈ A ∪ B := by
      rw [hcover]
      rintro ⟨z, ⟨h1, -⟩, rfl⟩
      exact hyW ((hWt _).2 ⟨z, norm_pos_iff.1 (by linarith), rfl⟩)
    exact this
  -- the outer chart
  obtain ⟨e₁, he₁s, he₁sm, he₁W, he₁t, he₁lim⟩ :=
    exists_smooth_exterior hW hWs hA hB hAB hcover hWA hWB hbdd
  have hm₁ : ∀ z, z ≠ 0 → z ∈ e₁.source := fun z hz => by
    rw [he₁s]
    exact hz
  -- the inverted chart
  set W₂ : OpenPartialHomeomorph E E :=
    (inversionChart 0).trans (W.trans (inversionChart q)) with hW₂def
  have hW₂z : ∀ z, W₂ z = unitInversion q (W (unitInversion 0 z)) := fun z => rfl
  have hW₂s : W₂.source = {0}ᶜ := by
    ext z
    rw [hW₂def, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source, hW]
    exact ⟨fun h => h.1, fun hz => ⟨hz, hι0 z hz, hWq _ (hι0 z hz)⟩⟩
  have hW₂sm : IsSmoothPartial W₂ :=
    (isSmoothPartial_inversionChart 0).trans (hWs.trans (isSmoothPartial_inversionChart q))
  have hW₂t : ∀ y, y ∈ W₂.target ↔ unitInversion q y ∈ W.target := by
    intro y
    rw [← W₂.image_source_eq_target, hW₂s, hWt]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨unitInversion 0 z, hι0 z hz, by rw [hW₂z, hJ]⟩
    · rintro ⟨w, hw, hwy⟩
      refine ⟨unitInversion 0 w, hι0 w hw, ?_⟩
      rw [hW₂z, hι, hwy, hJ]
  have hm₂ : ∀ z, z ≠ 0 → z ∈ W₂.source := fun z hz => by
    rw [hW₂s]
    exact hz
  -- the sides of the inverted chart
  have hA₂ : IsClosed (insert q (unitInversion q ⁻¹' B)) := by
    rw [← isOpen_compl_iff]
    have : (insert q (unitInversion q ⁻¹' B))ᶜ = {q}ᶜ ∩ unitInversion q ⁻¹' Bᶜ := by
      ext y
      simp only [mem_compl_iff, mem_insert_iff, mem_preimage, mem_inter_iff, mem_singleton_iff,
        not_or]
    rw [this]
    exact (continuousOn_unitInversion q).isOpen_inter_preimage isOpen_compl_singleton
      hB.isOpen_compl
  have hB₂ : IsClosed (unitInversion q ⁻¹' A \ {q}) := by
    rw [← isOpen_compl_iff]
    have : (unitInversion q ⁻¹' A \ {q})ᶜ = insert q (unitInversion q ⁻¹' Aᶜ) := by
      ext y
      constructor
      · intro h
        by_cases hyq : y = q
        · exact Or.inl hyq
        · exact Or.inr fun hyA => h ⟨hyA, hyq⟩
      · rintro (h | h) ⟨h1, h2⟩
        · exact h2 h
        · exact h h1
    rw [this]
    exact isOpen_insert_preimage_unitInversion hA.isOpen_compl (by rwa [compl_compl])
  have hAB₂ : Disjoint (insert q (unitInversion q ⁻¹' B)) (unitInversion q ⁻¹' A \ {q}) := by
    rw [Set.disjoint_left]
    rintro y (rfl | hy) ⟨hy2, hy3⟩
    · exact hy3 rfl
    · exact Set.disjoint_left.1 hAB hy2 hy
  have hband₂ : ∀ y, y ∈ W₂ '' {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} ↔
      unitInversion q y ∈ W '' {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} := by
    intro y
    have hshell : ∀ z : E, 1 / 2 < ‖z‖ → ‖z‖ < 2 →
        1 / 2 < ‖unitInversion 0 z‖ ∧ ‖unitInversion 0 z‖ < 2 := by
      intro z h1 h2
      have hz : z ≠ 0 := norm_pos_iff.1 (lt_of_le_of_lt (by norm_num) h1)
      have h3 := hinv_lt z 2 hz h2
      have h4 := hinv_gt z (1 / 2) (by norm_num) h1
      norm_num at h3 h4
      exact ⟨h3, h4⟩
    constructor
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      exact ⟨unitInversion 0 z, hshell z h1 h2, by rw [hW₂z, hJ]⟩
    · rintro ⟨w, ⟨h1, h2⟩, hwy⟩
      refine ⟨unitInversion 0 w, hshell w h1 h2, ?_⟩
      rw [hW₂z, hι, hwy, hJ]
  have hcover₂ : insert q (unitInversion q ⁻¹' B) ∪ (unitInversion q ⁻¹' A \ {q}) =
      (W₂ '' {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2})ᶜ := by
    ext y
    rw [mem_compl_iff, hband₂]
    have hiff : unitInversion q y ∉ W '' {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} ↔
        unitInversion q y ∈ A ∪ B := by
      rw [hcover, mem_compl_iff]
    rw [hiff]
    constructor
    · rintro ((rfl | hy) | ⟨hy, -⟩)
      · rw [unitInversion_center]
        exact Or.inl hqA
      · exact Or.inr hy
      · exact Or.inl hy
    · rintro (h | h)
      · by_cases hyq : y = q
        · exact Or.inl (Or.inl hyq)
        · exact Or.inr ⟨h, hyq⟩
      · exact Or.inl (Or.inr h)
  have hWA₂ : ∀ z, z ≠ 0 → ‖z‖ ≤ 1 / 2 → W₂ z ∈ insert q (unitInversion q ⁻¹' B) := by
    intro z hz hz2
    refine mem_insert_of_mem _ ?_
    rw [mem_preimage, hW₂z, hJ]
    have h3 := hinv_le z (1 / 2) hz hz2
    norm_num at h3
    exact hWB _ h3
  have hWB₂ : ∀ z, 2 ≤ ‖z‖ → W₂ z ∈ unitInversion q ⁻¹' A \ {q} := by
    intro z hz2
    have hz : z ≠ 0 := norm_pos_iff.1 (zero_lt_two.trans_le hz2)
    refine ⟨?_, fun h => hWq _ (hι0 z hz) ((hJq _).1 h)⟩
    rw [mem_preimage, hW₂z, hJ]
    have h3 := hinv_ge z 2 (by norm_num) hz2
    exact hWA _ (hι0 z hz) (by linarith)
  have hbdd₂ : Bornology.IsBounded (insert q (unitInversion q ⁻¹' B)) := by
    obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.1 hB.isOpen_compl q hqB
    refine (isBounded_closedBall (x := q) (r := r⁻¹)).subset ?_
    rintro y (rfl | hy)
    · exact mem_closedBall_self (inv_nonneg.2 hr.le)
    · rw [mem_closedBall, dist_eq_norm]
      have h1 : r ≤ ‖y - q‖⁻¹ := by
        rw [← norm_unitInversion_sub, ← dist_eq_norm]
        by_contra hlt
        exact hrB (mem_ball.2 (not_le.1 hlt)) hy
      have hpos : 0 < ‖y - q‖ := inv_pos.1 (hr.trans_le h1)
      exact (le_inv_comm₀ hr hpos).1 h1
  -- the exterior chart of the inverted chart, and the inner chart
  obtain ⟨e', he's, he'sm, he'W, he't, he'lim⟩ :=
    exists_smooth_exterior hW₂s hW₂sm hA₂ hB₂ hAB₂ hcover₂ hWA₂ hWB₂ hbdd₂
  have hm' : ∀ z, z ≠ 0 → z ∈ e'.source := fun z hz => by
    rw [he's]
    exact hz
  have hqW₂ : q ∉ W₂.target := by
    rw [hW₂t, unitInversion_center]
    exact hqW
  have he'q : ∀ z, z ≠ 0 → e' z ≠ q := by
    intro z hz h
    have hmem : e' z ∈ e'.target := e'.map_source (hm' z hz)
    rw [he't, h] at hmem
    rcases hmem with h1 | h1
    · exact h1.2 rfl
    · exact hqW₂ h1
  set e₂ : OpenPartialHomeomorph E E :=
    (inversionChart 0).trans (e'.trans (inversionChart q)) with he₂def
  have he₂z : ∀ z, e₂ z = unitInversion q (e' (unitInversion 0 z)) := fun z => rfl
  have he₂s : e₂.source = {0}ᶜ := by
    ext z
    rw [he₂def, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source, he's]
    exact ⟨fun h => h.1, fun hz => ⟨hz, hι0 z hz, he'q _ (hι0 z hz)⟩⟩
  have he₂sm : IsSmoothPartial e₂ :=
    (isSmoothPartial_inversionChart 0).trans (he'sm.trans (isSmoothPartial_inversionChart q))
  have he₂q : ∀ w, w ≠ 0 → e₂ w ≠ q := fun w hw h =>
    he'q _ (hι0 w hw) ((hJq _).1 (by rw [← he₂z, h]))
  -- the two charts on the shell
  have hshell : ∀ z, 9 / 10 ≤ ‖z‖ → ‖z‖ ≤ 10 / 9 → e₁ z = e₂ z := by
    intro z h1 h2
    have hz : z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) h1)
    have h3 := hinv_ge z (9 / 10) (by norm_num) h1
    norm_num at h3
    rw [he₁W z hz h2, he₂z, he'W _ (hι0 z hz) h3, hW₂z, hι, hJ]
  -- the images of the exterior and of the punctured ball
  have hOut : ∀ z, 1 ≤ ‖z‖ → e₁ z ∈ B ∨ ∃ w, 1 ≤ ‖w‖ ∧ W w = e₁ z := by
    intro z hz1
    have hz : z ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le hz1)
    have hmem : e₁ z ∈ e₁.target := e₁.map_source (hm₁ z hz)
    rw [he₁t] at hmem
    rcases hmem with h | h
    · exact Or.inl h
    · obtain ⟨w, hw, hwz⟩ := (hWt _).1 h
      refine Or.inr ⟨w, ?_, hwz⟩
      by_contra hlt
      have h3 : e₁ w = e₁ z := by rw [he₁W w hw (by linarith), hwz]
      have h4 := e₁.injOn (hm₁ w hw) (hm₁ z hz) h3
      rw [h4] at hlt
      exact hlt hz1
  have hIn : ∀ w, w ≠ 0 → ‖w‖ < 1 →
      e₂ w ∈ A ∨ ∃ w', w' ≠ 0 ∧ ‖w'‖ < 1 ∧ W w' = e₂ w := by
    intro w hw hw1
    have hιw : 1 < ‖unitInversion 0 w‖ := by
      have := hinv_lt w 1 hw hw1
      rwa [inv_one] at this
    have hmem : e' (unitInversion 0 w) ∈ e'.target := e'.map_source (hm' _ (hι0 w hw))
    rw [he't] at hmem
    rcases hmem with h | h
    · exact Or.inl h.1
    · rw [hW₂t, ← he₂z] at h
      obtain ⟨w', hw', hww⟩ := (hWt _).1 h
      refine Or.inr ⟨w', hw', ?_, hww⟩
      by_contra hge
      have h1 : ‖unitInversion 0 w'‖ ≤ 1 := by
        have := hinv_ge w' 1 one_pos (not_lt.1 hge)
        rwa [inv_one] at this
      have h3 : e' (unitInversion 0 w') = e' (unitInversion 0 w) := by
        rw [he'W _ (hι0 w' hw') (h1.trans (by norm_num)), hW₂z, hι, hww, he₂z, hJ]
      have h4 := e'.injOn (hm' _ (hι0 w' hw')) (hm' _ (hι0 w hw)) h3
      rw [h4] at h1
      exact hιw.not_ge h1
  have hpre : ∀ y, unitInversion q y ∈ e'.target →
      (∀ z', z' ≠ 0 → ‖z'‖ ≤ 1 → W₂ z' ≠ unitInversion q y) →
      ∃ w, w ≠ 0 ∧ ‖w‖ < 1 ∧ e₂ w = y := by
    intro y hy hne
    have hz's : e'.symm (unitInversion q y) ∈ e'.source := e'.map_target hy
    have hz'0 : e'.symm (unitInversion q y) ≠ 0 := by
      rw [he's] at hz's
      exact hz's
    have hz'y : e' (e'.symm (unitInversion q y)) = unitInversion q y := e'.right_inv hy
    have hz'1 : 1 < ‖e'.symm (unitInversion q y)‖ := by
      by_contra hle
      rw [not_lt] at hle
      refine hne _ hz'0 hle ?_
      rw [← he'W _ hz'0 (hle.trans (by norm_num)), hz'y]
    refine ⟨unitInversion 0 (e'.symm (unitInversion q y)), hι0 _ hz'0, ?_, ?_⟩
    · have := hinv_gt _ 1 one_pos hz'1
      rwa [inv_one] at this
    · rw [he₂z, hι, hz'y, hJ]
  -- the two images are disjoint
  have hdisj : ∀ z w, 1 ≤ ‖z‖ → w ≠ 0 → ‖w‖ < 1 → e₁ z ≠ e₂ w := by
    intro z w hz hw hw1 heq
    rcases hOut z hz with h | ⟨w₁, hw₁, hw₁z⟩
    · rcases hIn w hw hw1 with h' | ⟨w', hw', hw'1, hw'w⟩
      · rw [heq] at h
        exact Set.disjoint_left.1 hAB h' h
      · rw [heq, ← hw'w] at h
        exact hWnB w' hw' (hw'1.trans_le one_le_two) h
    · rcases hIn w hw hw1 with h' | ⟨w', hw', hw'1, hw'w⟩
      · rw [← heq, ← hw₁z] at h'
        exact hWnA w₁ (lt_of_lt_of_le (by norm_num) hw₁) h'
      · have h3 : W w₁ = W w' := by rw [hw₁z, heq, hw'w]
        have h4 := hinjW w₁ w' (norm_pos_iff.1 (zero_lt_one.trans_le hw₁)) hw' h3
        rw [h4] at hw₁
        exact hw₁.not_gt hw'1
  -- the image of the exterior misses `q`
  have hq₁ : ∀ z, 1 ≤ ‖z‖ → e₁ z ≠ q := by
    intro z hz heq
    rcases hOut z hz with h | ⟨w₁, hw₁, hw₁z⟩
    · rw [heq] at h
      exact hqB h
    · rw [heq] at hw₁z
      exact hWq w₁ (norm_pos_iff.1 (zero_lt_one.trans_le hw₁)) hw₁z
  -- the two images cover the complement of `q`
  have hsurj : ∀ y, y ≠ q →
      (∃ z, 1 ≤ ‖z‖ ∧ e₁ z = y) ∨ ∃ w, w ≠ 0 ∧ ‖w‖ < 1 ∧ e₂ w = y := by
    intro y hyq
    have hJyq : unitInversion q y ≠ q := fun h => hyq ((hJq y).1 h)
    by_cases hyW : y ∈ W.target
    · obtain ⟨w, hw, rfl⟩ := (hWt y).1 hyW
      rcases lt_or_ge ‖w‖ 1 with hw1 | hw1
      · refine Or.inr (hpre _ ?_ ?_)
        · rw [he't]
          refine Or.inr ?_
          rw [hW₂t, hJ]
          exact hyW
        · intro z' hz' hz'1 heq
          rw [hW₂z] at heq
          have h3 := hinjW _ _ (hι0 z' hz') hw (hJ.injective heq)
          have h4 := hinv_le z' 1 hz' hz'1
          rw [inv_one, h3] at h4
          exact hw1.not_ge h4
      · have hmem : W w ∈ e₁.target := by
          rw [he₁t]
          exact Or.inr hyW
        have hzs : e₁.symm (W w) ∈ e₁.source := e₁.map_target hmem
        have hz0 : e₁.symm (W w) ≠ 0 := by
          rw [he₁s] at hzs
          exact hzs
        refine Or.inl ⟨e₁.symm (W w), ?_, e₁.right_inv hmem⟩
        by_contra hlt
        have h3 : W (e₁.symm (W w)) = W w := by
          rw [← he₁W _ hz0 (by linarith), e₁.right_inv hmem]
        have h4 := hinjW _ _ hz0 hw h3
        rw [h4] at hlt
        exact hlt hw1
    · rcases hcovT y hyW with hyA | hyB
      · refine Or.inr (hpre _ ?_ ?_)
        · rw [he't]
          refine Or.inl ⟨?_, hJyq⟩
          rw [mem_preimage, hJ]
          exact hyA
        · intro z' hz' _ heq
          have h3 : unitInversion q y ∈ W₂.target := by
            rw [← heq]
            exact W₂.map_source (hm₂ z' hz')
          rw [hW₂t, hJ] at h3
          exact hyW h3
      · have hmem : y ∈ e₁.target := by
          rw [he₁t]
          exact Or.inl hyB
        have hzs : e₁.symm y ∈ e₁.source := e₁.map_target hmem
        have hz0 : e₁.symm y ≠ 0 := by
          rw [he₁s] at hzs
          exact hzs
        refine Or.inl ⟨e₁.symm y, ?_, e₁.right_inv hmem⟩
        by_contra hlt
        have h3 : W (e₁.symm y) = y := by
          rw [← he₁W _ hz0 (by linarith), e₁.right_inv hmem]
        exact hyW ((hWt y).2 ⟨_, hz0, h3⟩)
  -- the inner chart tends to `q` at the origin
  have hlim₂ : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ w, w ≠ 0 → ‖w‖ < δ → ‖e₂ w - q‖ < ε := by
    intro ε hε
    obtain ⟨R', hR'⟩ := he'lim (ε⁻¹ + ‖q‖ + 1)
    have hpos : 0 < max R' 1 := lt_of_lt_of_le one_pos (le_max_right R' 1)
    refine ⟨(max R' 1)⁻¹, inv_pos.2 hpos, fun w hw hwδ => ?_⟩
    have h1 : max R' 1 < ‖unitInversion 0 w‖ := by
      have := hinv_lt w _ hw hwδ
      rwa [inv_inv] at this
    have h2 := hR' _ ((le_max_left R' 1).trans h1.le)
    have h3 : ε⁻¹ < ‖e' (unitInversion 0 w) - q‖ := by
      have := norm_sub_norm_le (e' (unitInversion 0 w)) q
      linarith
    rw [he₂z, norm_unitInversion_sub]
    exact inv_lt_of_inv_lt₀ hε h3

  -- gluing
  obtain ⟨H, hH0, hH1, -, hHs, hHs'⟩ := exists_homeomorph_of_charts he₁s he₂s he₁sm he₂sm
    hshell hdisj hq₁ (fun w hw _ => he₂q w hw) hsurj he₁lim hlim₂
  exact ⟨H, hH0, fun z h1 h2 => by
    rw [hH1 z h1, he₁W z (norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) h1)) h2], hHs, hHs'⟩

/-- The two sides of a chart of the punctured space.  Let `W` be a chart of the punctured space
`E ∖ 0` into `E`, with `E` of dimension at least two.  Then the complement of the band
`W {1 / 2 < ‖z‖ < 2}` is the union of two disjoint closed sets `A ⊇ W {0 < ‖z‖ ≤ 1 / 2}` and
`B ⊇ W {2 ≤ ‖z‖}`, one of which is bounded. -/
theorem exists_sides_of_chart [ProperSpace E] (h : 1 < Module.rank ℝ E)
    {W : OpenPartialHomeomorph E E} (hW : W.source = {0}ᶜ) :
    ∃ A B : Set E, IsClosed A ∧ IsClosed B ∧ Disjoint A B ∧
      A ∪ B = (W '' {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2})ᶜ ∧ (∀ z, z ≠ 0 → ‖z‖ ≤ 1 / 2 → W z ∈ A) ∧
      (∀ z, 2 ≤ ‖z‖ → W z ∈ B) ∧ (Bornology.IsBounded A ∨ Bornology.IsBounded B) := by
  have : Nontrivial E := rank_pos_iff_nontrivial.mp (zero_lt_one.trans h)
  have hmemW : ∀ z, z ≠ 0 → z ∈ W.source := fun z hz => by
    rw [hW]
    exact hz
  have h2 : (0 : ℝ) < 2 := two_pos
  have h21 : (2 : ℝ) ≠ 1 := by norm_num
  have h12 : (1 : ℝ) < 2 := one_lt_two
  -- polar coordinates with radius `2 ^ t`
  let P : sphere (0 : E) 1 × ℝ → E := fun p => (2 : ℝ) ^ p.2 • (p.1 : E)
  let Q : E → sphere (0 : E) 1 × ℝ := fun z => ((polarChart E z).1, Real.logb 2 ‖z‖)
  have hPn : ∀ p, ‖P p‖ = (2 : ℝ) ^ p.2 := by
    intro p
    show ‖(2 : ℝ) ^ p.2 • (p.1 : E)‖ = _
    rw [norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos h2 _)]
  have hP0 : ∀ p, P p ≠ 0 := fun p =>
    norm_pos_iff.1 (by rw [hPn]; exact Real.rpow_pos_of_pos h2 _)
  have hPc : Continuous P :=
    (continuous_const.rpow continuous_snd fun _ => Or.inl h2.ne').smul
      (continuous_subtype_val.comp continuous_fst)
  have hQc : ContinuousOn Q {0}ᶜ := by
    refine ContinuousOn.prodMk ?_ ?_
    · exact continuous_fst.comp_continuousOn (polarChart E).continuousOn
    · exact Real.continuousOn_logb.comp continuous_norm.continuousOn fun z hz =>
        norm_ne_zero_iff.2 hz
  have hQP : ∀ p, Q (P p) = p := by
    intro p
    refine Prod.ext (Subtype.ext ?_) ?_
    · show ((polarChart E (P p)).1 : E) = p.1
      rw [polarChart_apply_fst (hP0 p), hPn]
      show ((2 : ℝ) ^ p.2)⁻¹ • (2 : ℝ) ^ p.2 • (p.1 : E) = p.1
      rw [smul_smul, inv_mul_cancel₀ (Real.rpow_pos_of_pos h2 _).ne', one_smul]
    · show Real.logb 2 ‖P p‖ = p.2
      rw [hPn, Real.logb_rpow h2 h21]
  have hPQ : ∀ z, z ≠ 0 → P (Q z) = z := by
    intro z hz
    show (2 : ℝ) ^ Real.logb 2 ‖z‖ • ((polarChart E z).1 : E) = z
    rw [Real.rpow_logb h2 h21 (norm_pos_iff.2 hz), polarChart_apply_fst hz, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 hz), one_smul]
  have hQ2 : ∀ z, z ≠ 0 → (2 : ℝ) ^ (Q z).2 = ‖z‖ := fun z hz =>
    Real.rpow_logb h2 h21 (norm_pos_iff.2 hz)
  -- the collar
  have hc : IsOpenEmbedding fun p : sphere (0 : E) 1 × ℝ => W (P p) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact W.continuousOn.comp_continuous hPc fun p => hmemW _ (hP0 p)
    · intro p p' hpp
      have := W.injOn (hmemW _ (hP0 p)) (hmemW _ (hP0 p')) hpp
      rw [← hQP p, ← hQP p', this]
    · intro U hU
      have himg : (fun p : sphere (0 : E) 1 × ℝ => W (P p)) '' U = W '' ({0}ᶜ ∩ Q ⁻¹' U) := by
        ext y
        constructor
        · rintro ⟨p, hp, rfl⟩
          exact ⟨P p, ⟨hP0 p, by rw [mem_preimage, hQP]; exact hp⟩, rfl⟩
        · rintro ⟨z, ⟨hz, hzU⟩, rfl⟩
          exact ⟨Q z, hzU, congrArg W (hPQ z hz)⟩
      rw [himg]
      exact W.isOpen_image_of_subset_source
        (hQc.isOpen_inter_preimage isOpen_compl_singleton hU) fun z hz => hmemW z hz.1
  obtain ⟨A, B, hA, hB, hAB, hcover, hcA, hcB, hbdd⟩ := exists_sides h hc
  refine ⟨A, B, hA, hB, hAB, ?_, ?_, ?_, hbdd⟩
  · rw [hcover]
    congr 1
    ext y
    constructor
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      refine ⟨P p, ⟨?_, ?_⟩, rfl⟩
      · rw [hPn, one_div, ← Real.rpow_neg_one]
        exact (Real.rpow_lt_rpow_left_iff h12).2 hp.1
      · rw [hPn]
        calc (2 : ℝ) ^ p.2 < 2 ^ (1 : ℝ) := (Real.rpow_lt_rpow_left_iff h12).2 hp.2
          _ = 2 := Real.rpow_one 2
    · rintro ⟨z, ⟨h1, h2'⟩, rfl⟩
      have hz : z ≠ 0 := norm_pos_iff.1 (by linarith)
      refine ⟨Q z, ⟨mem_univ _, ?_, ?_⟩, congrArg W (hPQ z hz)⟩
      · rw [← Real.rpow_lt_rpow_left_iff h12, hQ2 z hz, Real.rpow_neg_one, inv_eq_one_div]
        exact h1
      · rw [← Real.rpow_lt_rpow_left_iff h12, hQ2 z hz, Real.rpow_one]
        exact h2'
  · intro z hz hz2
    have hWz : W z = W (P (Q z)) := by rw [hPQ z hz]
    rw [hWz]
    refine hcA ⟨Q z, ⟨mem_univ _, ?_⟩, rfl⟩
    show (Q z).2 ≤ -1
    rw [← Real.rpow_le_rpow_left_iff h12, hQ2 z hz, Real.rpow_neg_one, inv_eq_one_div]
    exact hz2
  · intro z hz2
    have hz : z ≠ 0 := norm_pos_iff.1 (by linarith)
    have hWz : W z = W (P (Q z)) := by rw [hPQ z hz]
    rw [hWz]
    refine hcB ⟨Q z, ⟨mem_univ _, ?_⟩, rfl⟩
    show 1 ≤ (Q z).2
    rw [← Real.rpow_le_rpow_left_iff h12, hQ2 z hz, Real.rpow_one]
    exact hz2

/-- A radial chart onto a shell.  For `0 < a < b < 1` there is a radial chart of the punctured
inner product space onto the shell `a < ‖z‖ < a⁻¹`, smooth both ways, which is the identity on
the shell `b ≤ ‖z‖ ≤ b⁻¹` and keeps the punctured closed ball of radius `b` and the exterior of
the open ball of radius `b⁻¹` in themselves. -/
theorem exists_shrinkChart {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ S : OpenPartialHomeomorph E E, S.source = {0}ᶜ ∧ S.target = {z | a < ‖z‖ ∧ ‖z‖ < a⁻¹} ∧
      IsSmoothPartial S ∧ (∀ z, b ≤ ‖z‖ → ‖z‖ ≤ b⁻¹ → S z = z) ∧
      (∀ z, z ≠ 0 → ‖z‖ ≤ b → ‖S z‖ ≤ b) ∧ ∀ z, b⁻¹ ≤ ‖z‖ → b⁻¹ ≤ ‖S z‖ := by
  obtain ⟨Φ, hmono, -, h0, h1, hs0, hs1⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := b - a) (b := b) (α₀ := 1 / 2) (β₀ := a) (α₁ := 1) (β₁ := 0) (sub_lt_self _ ha)
    (by norm_num) one_pos (by linarith)
  have hb0 : 0 < b := ha.trans hab
  have hΦc : ContDiff ℝ ∞ Φ := Φ.contMDiff.contDiff
  have hΦsc : ContDiff ℝ ∞ Φ.symm := Φ.symm.contMDiff.contDiff
  have hsmono : StrictMono Φ.symm := by
    intro s t hst
    by_contra hle
    have := hmono.monotone (not_lt.1 hle)
    rw [Φ.apply_symm_apply, Φ.apply_symm_apply] at this
    exact absurd hst (not_lt.2 this)
  have hΦid : ∀ t, b ≤ t → Φ t = t := fun t ht => by
    rw [h1 t ht]
    ring
  have hΦsid : ∀ t, b ≤ t → Φ.symm t = t := fun t ht => by
    rw [hs1 t (by linarith)]
    ring
  have hΦ0 : Φ 0 = a := by
    rw [h0 0 (sub_nonneg.2 hab.le)]
    ring
  have hΦs0 : Φ.symm a = 0 := by
    rw [hs0 a (by linarith)]
    ring
  have hΦpos : ∀ s, 0 < s → a < Φ s := fun s hs => by
    rw [← hΦ0]
    exact hmono hs
  have hΦspos : ∀ t, a < t → 0 < Φ.symm t := fun t ht => by
    rw [← hΦs0]
    exact hsmono ht
  have hainv : b ≤ a⁻¹ := by
    have : 1 < a⁻¹ := (one_lt_inv₀ ha).2 (hab.trans_le hb.le)
    exact hb.le.trans this.le
  have hbinv : b ≤ b⁻¹ := by
    have : 1 < b⁻¹ := (one_lt_inv₀ hb0).2 hb
    linarith
  -- the auxiliary radius `u s = (Φ s⁻¹)⁻¹`
  have hu : ∀ s, 0 < s → 0 < (Φ s⁻¹)⁻¹ ∧ (Φ s⁻¹)⁻¹ < a⁻¹ := by
    intro s hs
    have h3 := hΦpos s⁻¹ (inv_pos.2 hs)
    exact ⟨inv_pos.2 (ha.trans h3), inv_strictAnti₀ ha h3⟩
  have hv : ∀ t, a < t → t < a⁻¹ → 0 < Φ.symm t ∧ a < (Φ.symm t)⁻¹ := by
    intro t ht ht'
    have h3 := hΦspos t ht
    refine ⟨h3, ?_⟩
    have h4 : Φ.symm t < a⁻¹ := by
      rw [← hΦsid a⁻¹ hainv]
      exact hsmono ht'
    have := inv_strictAnti₀ h3 h4
    rwa [inv_inv] at this
  obtain ⟨S, hSs, hSt, hSsm, hSa, -, hSn, -⟩ := exists_radialChart (E := E)
    (μ := fun s => Φ (Φ s⁻¹)⁻¹) (ν := fun t => (Φ.symm (Φ.symm t)⁻¹)⁻¹) (I := Ioi 0)
    (J := Ioo a a⁻¹) isOpen_Ioi isOpen_Ioo subset_rfl (fun t ht => ha.trans ht.1)
    (hΦc.comp_contDiffOn ((hΦc.comp_contDiffOn
      (contDiffOn_id.inv fun s hs => ne_of_gt hs)).inv fun s hs =>
        (ha.trans (hΦpos s⁻¹ (inv_pos.2 hs))).ne'))
    ((hΦsc.comp_contDiffOn ((hΦsc.contDiffOn.inv fun t ht =>
      (hΦspos t ht.1).ne'))).inv fun t ht => (hΦspos _ (hv t ht.1 ht.2).2).ne')
    (fun s hs => ⟨hΦpos _ (hu s hs).1, by
      have := hmono (hu s hs).2
      rwa [hΦid a⁻¹ hainv] at this⟩)
    (fun t ht => inv_pos.2 (hΦspos _ (hv t ht.1 ht.2).2))
    (fun s _ => by simp) (fun t _ => by simp)
  have hsetS : {z : E | ‖z‖ ∈ Ioi (0 : ℝ)} = {0}ᶜ := by
    ext z
    simp
  rw [hsetS] at hSs
  have hprof : ∀ s, 0 < s → s ≤ b⁻¹ → Φ (Φ s⁻¹)⁻¹ = Φ s := by
    intro s hs hsb
    have h3 : b ≤ s⁻¹ := by
      have := inv_anti₀ hs hsb
      rwa [inv_inv] at this
    rw [hΦid _ h3, inv_inv]
  refine ⟨S, hSs, hSt, hSsm, fun z hz1 hz2 => ?_, fun z hz hzb => ?_, fun z hz => ?_⟩
  · have hz0 : 0 < ‖z‖ := hb0.trans_le hz1
    rw [hSa z, hprof _ hz0 hz2, hΦid _ hz1, div_self hz0.ne', one_smul]
  · have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    rw [hSn z hz0, hprof _ hz0 (hzb.trans hbinv), ← hΦid b le_rfl]
    exact hmono.monotone hzb
  · have hz0 : 0 < ‖z‖ := (inv_pos.2 hb0).trans_le hz
    rw [hSn z hz0]
    have h3 : ‖z‖⁻¹ ≤ b := by
      have := inv_anti₀ (inv_pos.2 hb0) hz
      rwa [inv_inv] at this
    have h4 : Φ ‖z‖⁻¹ ≤ b := by
      rw [← hΦid b le_rfl]
      exact hmono.monotone h3
    have h5 : b⁻¹ ≤ (Φ ‖z‖⁻¹)⁻¹ := inv_anti₀ (ha.trans (hΦpos _ (inv_pos.2 hz0))) h4
    show b⁻¹ ≤ Φ (Φ ‖z‖⁻¹)⁻¹
    rw [hΦid _ (hbinv.trans h5)]
    exact h5

/-- A smooth bicollar with bounded inner side, with the centre deep in the collar.  Let `W` be
a chart of the punctured inner product space `E ∖ 0` into `E`, smooth both ways, whose band
`W {1 / 2 < ‖z‖ < 2}` has as complement the union of two disjoint closed sets
`A ⊇ W {0 < ‖z‖ ≤ 1 / 2}` and `B ⊇ W {2 ≤ ‖z‖}`, with `A` bounded.  Then for every `z₀` with
`0 < ‖z₀‖ ≤ 1 / 4` there is a homeomorphism `H` of `E` with `H 0 = W z₀` which agrees with `W`
on the shell `9 / 10 ≤ ‖z‖ ≤ 10 / 9`, is smooth off the origin and has an inverse smooth off
`W z₀`. -/
theorem exists_homeomorph_of_bounded_inner [ProperSpace E] [Nontrivial E]
    {W : OpenPartialHomeomorph E E} (hW : W.source = {0}ᶜ) (hWs : IsSmoothPartial W)
    {A B : Set E} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hcover : A ∪ B = (W '' {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2})ᶜ)
    (hWA : ∀ z, z ≠ 0 → ‖z‖ ≤ 1 / 2 → W z ∈ A) (hWB : ∀ z, 2 ≤ ‖z‖ → W z ∈ B)
    (hbdd : Bornology.IsBounded A) {z₀ : E} (hz₀ : z₀ ≠ 0) (hz₀' : ‖z₀‖ ≤ 1 / 4) :
    ∃ H : E ≃ₜ E, H 0 = W z₀ ∧ (∀ z, 9 / 10 ≤ ‖z‖ → ‖z‖ ≤ 10 / 9 → H z = W z) ∧
      (∀ z, z ≠ 0 → ContDiffAt ℝ ∞ H z) ∧ ∀ y, y ≠ W z₀ → ContDiffAt ℝ ∞ H.symm y := by
  obtain ⟨S, hSs, hSt, hSsm, hSid, hSle, hSge⟩ := exists_shrinkChart (E := E)
    (a := 1 / 4) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have h2 : ((1 : ℝ) / 2)⁻¹ = 2 := by norm_num
  rw [h2] at hSid hSge
  have hmemW : ∀ z, z ≠ 0 → z ∈ W.source := fun z hz => by
    rw [hW]
    exact hz
  have hSgt : ∀ z, z ≠ 0 → 1 / 4 < ‖S z‖ := fun z hz => by
    have : S z ∈ S.target := S.map_source (by rw [hSs]; exact hz)
    rw [hSt] at this
    exact this.1
  have hS0 : ∀ z, z ≠ 0 → S z ≠ 0 := fun z hz =>
    norm_pos_iff.1 (lt_trans (by norm_num) (hSgt z hz))
  set W' : OpenPartialHomeomorph E E := S.trans W with hW'def
  have hW'z : ∀ z, W' z = W (S z) := fun z => rfl
  have hW's : W'.source = {0}ᶜ := by
    ext z
    rw [hW'def, OpenPartialHomeomorph.trans_source, hSs, hW]
    exact ⟨fun h => h.1, fun hz => ⟨hz, hS0 z hz⟩⟩
  have hband : W' '' {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} = W '' {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, by rw [hW'z, hSid z hz.1.le hz.2.le]⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, by rw [hW'z, hSid z hz.1.le hz.2.le]⟩
  have hqW' : W z₀ ∉ W'.target := by
    rw [← W'.image_source_eq_target, hW's]
    rintro ⟨z, hz, hzz⟩
    have hz0 : z ≠ 0 := hz
    rw [hW'z] at hzz
    have := W.injOn (hmemW _ (hS0 z hz0)) (hmemW z₀ hz₀) hzz
    have h3 := hSgt z hz0
    rw [this] at h3
    linarith
  obtain ⟨H, hH0, hH1, hH2, hH3⟩ := exists_homeomorph_of_sides hW's (hSsm.trans hWs) hA hB hAB
    (by rw [hband]; exact hcover) (fun z hz hz2 => hWA _ (hS0 z hz) (hSle z hz hz2))
    (fun z hz2 => hWB _ (hSge z hz2)) hbdd (hWA z₀ hz₀ (hz₀'.trans (by norm_num))) hqW'
  refine ⟨H, hH0, fun z h1 h2 => ?_, hH2, hH3⟩
  rw [hH1 z h1 h2, hW'z, hSid z (le_trans (by norm_num) h1) (by linarith)]

/-- **Smoothly bicollared spheres.**  Let `W` be a chart of the punctured space `E ∖ 0` into
`E`, smooth both ways, where `E` is an inner product space of dimension at least two with
compact closed balls; the image of the unit sphere is a smoothly bicollared sphere.  Then one of
two things holds.  Either, for every `z₀` with `0 < ‖z₀‖ ≤ 1 / 4`, there is a homeomorphism `H`
of `E` with `H 0 = W z₀` which agrees with `W` on the shell `9 / 10 ≤ ‖z‖ ≤ 10 / 9`, is smooth
off the origin and has an inverse smooth off `W z₀`.  Or, for every `z₀` with `4 ≤ ‖z₀‖`, there
is such a homeomorphism which on the shell agrees with `W` after the inversion
`z ↦ z / ‖z‖ ^ 2`. -/
theorem exists_homeomorph_of_smooth_chart [ProperSpace E] (h : 1 < Module.rank ℝ E)
    {W : OpenPartialHomeomorph E E} (hW : W.source = {0}ᶜ) (hWs : IsSmoothPartial W) :
    (∀ z₀ : E, z₀ ≠ 0 → ‖z₀‖ ≤ 1 / 4 → ∃ H : E ≃ₜ E, H 0 = W z₀ ∧
        (∀ z, 9 / 10 ≤ ‖z‖ → ‖z‖ ≤ 10 / 9 → H z = W z) ∧
        (∀ z, z ≠ 0 → ContDiffAt ℝ ∞ H z) ∧ ∀ y, y ≠ W z₀ → ContDiffAt ℝ ∞ H.symm y) ∨
      ∀ z₀ : E, 4 ≤ ‖z₀‖ → ∃ H : E ≃ₜ E, H 0 = W z₀ ∧
        (∀ z, 9 / 10 ≤ ‖z‖ → ‖z‖ ≤ 10 / 9 → H z = W (unitInversion 0 z)) ∧
        (∀ z, z ≠ 0 → ContDiffAt ℝ ∞ H z) ∧ ∀ y, y ≠ W z₀ → ContDiffAt ℝ ∞ H.symm y := by
  have : Nontrivial E := rank_pos_iff_nontrivial.mp (zero_lt_one.trans h)
  obtain ⟨A, B, hA, hB, hAB, hcover, hWA, hWB, hbdd | hbdd⟩ := exists_sides_of_chart h hW
  · exact Or.inl fun z₀ hz₀ hz₀' =>
      exists_homeomorph_of_bounded_inner hW hWs hA hB hAB hcover hWA hWB hbdd hz₀ hz₀'
  · refine Or.inr fun z₀ hz₀ => ?_
    have hι : Function.Involutive (unitInversion (0 : E)) := unitInversion_involutive 0
    have hιn : ∀ z : E, ‖unitInversion 0 z‖ = ‖z‖⁻¹ := norm_unitInversion_zero
    have hι0 : ∀ z : E, z ≠ 0 → unitInversion 0 z ≠ 0 := fun z hz => unitInversion_zero_ne hz
    set W' : OpenPartialHomeomorph E E := (inversionChart 0).trans W with hW'def
    have hW'z : ∀ z, W' z = W (unitInversion 0 z) := fun z => rfl
    have hW's : W'.source = {0}ᶜ := by
      ext z
      rw [hW'def, OpenPartialHomeomorph.trans_source, hW]
      exact ⟨fun h => h.1, fun hz => ⟨hz, hι0 z hz⟩⟩
    have hshell : ∀ z : E, 1 / 2 < ‖z‖ → ‖z‖ < 2 →
        1 / 2 < ‖unitInversion 0 z‖ ∧ ‖unitInversion 0 z‖ < 2 := by
      intro z h1 h2
      rw [hιn]
      have h3 : (2 : ℝ)⁻¹ < ‖z‖⁻¹ := inv_strictAnti₀ (by linarith) h2
      have h4 : ‖z‖⁻¹ < (1 / 2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h1
      norm_num at h3 h4
      exact ⟨by linarith, h4⟩
    have hband : W' '' {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} = W '' {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨unitInversion 0 z, hshell z hz.1 hz.2, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨unitInversion 0 z, hshell z hz.1 hz.2, by rw [hW'z, hι]⟩
    have hz₀0 : z₀ ≠ 0 := norm_pos_iff.1 (zero_lt_four.trans_le hz₀)
    have hz₁ : ‖unitInversion 0 z₀‖ ≤ 1 / 4 := by
      rw [hιn]
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 4) hz₀
      norm_num at this
      linarith
    obtain ⟨H, hH0, hH1, hH2, hH3⟩ := exists_homeomorph_of_bounded_inner hW's
      ((isSmoothPartial_inversionChart 0).trans hWs) hB hA hAB.symm
      (by rw [hband, union_comm]; exact hcover)
      (fun z hz hz2 => by
        rw [hW'z]
        refine hWB _ ?_
        rw [hιn]
        have := inv_anti₀ (norm_pos_iff.2 hz) hz2
        norm_num at this
        exact this)
      (fun z hz2 => by
        have hz : z ≠ 0 := norm_pos_iff.1 (zero_lt_two.trans_le hz2)
        rw [hW'z]
        refine hWA _ (hι0 z hz) ?_
        rw [hιn]
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hz2
        norm_num at this
        linarith)
      hbdd (hι0 z₀ hz₀0) hz₁
    rw [hW'z, hι] at hH0 hH3
    exact ⟨H, hH0, fun z h1 h2 => by rw [hH1 z h1 h2, hW'z], hH2, hH3⟩

end Schoenflies
