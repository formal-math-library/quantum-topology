/-
A smooth sphere given by a diffeomorphism of a neighbourhood of the round sphere is the image of
the round sphere under a homeomorphism of the space which is smooth off one point.
-/
import Canon.Lemmas.Schoenflies.Smooth.Squash
import Canon.Lemmas.Schoenflies.Smooth.Sphere
import Canon.Lemmas.Schoenflies.Smooth.Orientation
import Canon.Lemmas.Knot.SumPrinciple.PresentedSphere
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Canon.Lemmas.Schoenflies.Smooth.Orientation.DetFderivPos
import Canon.Lemmas.Schoenflies.Smooth.Presented.Basic

/-!
# Spheres presented by a homeomorphism that is smooth off one point

The smooth Schoenflies theorem of this folder (`Schoenflies.exists_homeomorph_of_smooth_chart`)
starts from a chart of the punctured space that is smooth both ways.  A smooth sphere is usually
given as the image of the round sphere under a map `Φ` that is smooth and injective, with
positive Jacobian determinant, on some neighbourhood of the round sphere, however thin.  This
file turns such a map into a chart of the punctured space (`Φ` composed with the radial squash
of the punctured space into a thin shell) and reads off the theorem in the form used for knots:
the image of the round sphere under `Φ` is its image under a homeomorphism of the whole space
that is an orientation-preserving diffeomorphism off the origin, and the image of the origin can
be prescribed in a nonempty open set.

## Main results

* `Schoenflies.exists_chart_of_contDiffOn_nhds_sphere`: the chart of the punctured space.
* `Schoenflies.exists_homeomorph_of_contDiffOn_nhds_sphere`: the homeomorphisms, in a real inner
  product space of finite dimension at least two.
* `Knot.isPresentedSphere_image_sphere`: in `ℝ³` the image of the round sphere under `Φ` is a
  presented sphere (`Knot.IsPresentedSphere`).
-/

open Set Metric Topology Filter
open scoped ContDiff

namespace Schoenflies

section Presented

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A chart of the punctured space from a diffeomorphism near the round sphere.**  Let `Φ` be
smooth and injective on an open neighbourhood `V` of the unit sphere, with positive Jacobian
determinant there.  Then there is a chart `W` of the punctured space, smooth both ways, which
agrees with `Φ` on the unit sphere and has positive Jacobian determinant at its points. -/
theorem exists_chart_of_contDiffOn_nhds_sphere {V : Set E} {Φ : E → E} (hV : IsOpen V)
    (hSV : sphere (0 : E) 1 ⊆ V) (hΦ : ContDiffOn ℝ ∞ Φ V) (hinj : InjOn Φ V)
    (hdet : ∀ x ∈ V, 0 < (fderiv ℝ Φ x).det) :
    ∃ W : OpenPartialHomeomorph E E, W.source = {0}ᶜ ∧ IsSmoothPartial W ∧
      (∀ z, ‖z‖ = 1 → W z = Φ z) ∧ ∀ z, ‖z‖ = 1 → 0 < (fderiv ℝ W z).det := by
  obtain ⟨δ, hδ, hδV⟩ := (isCompact_sphere (0 : E) 1).exists_thickening_subset_open hV hSV
  set b : ℝ := 1 + δ with hb
  have hb1 : 1 < b := by linarith
  have hb0 : 0 < b := zero_lt_one.trans hb1
  have hopen0 : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
  -- the squash maps the punctured space into `V`
  have hmem : ∀ z : E, z ≠ 0 → squash b z ∈ V := by
    intro z hz
    obtain ⟨h1, h2⟩ := squash_mem_shell hb1 hz
    obtain ⟨s, hs, hd⟩ := exists_mem_sphere_dist_eq (squash_ne_zero hb1 hz) zero_lt_one
    refine hδV (mem_thickening_iff.2 ⟨s, hs, ?_⟩)
    rw [hd, abs_lt]
    have h3 : 1 - δ < b⁻¹ := by
      rw [inv_eq_one_div, lt_div_iff₀ hb0, hb]
      nlinarith
    constructor <;> linarith
  have hΦat : ∀ x ∈ V, ContDiffAt ℝ ∞ Φ x := fun x hx => hΦ.contDiffAt (hV.mem_nhds hx)
  have hsqd : ∀ z : E, z ≠ 0 → DifferentiableAt ℝ (squash b : E → E) z := fun z hz =>
    ((contDiffOn_squash hb0).contDiffAt (hopen0.mem_nhds hz)).differentiableAt (by simp)
  obtain ⟨W, hWs, hWf, hWsm⟩ := exists_openPartialHomeomorph_of_contDiffOn
    (V := Φ ∘ squash b) hopen0 (hΦ.comp (contDiffOn_squash hb0) fun z hz => hmem z hz)
    (fun z hz z' hz' h => injOn_squash hb1 hz hz' (hinj (hmem z hz) (hmem z' hz') h))
    (fun z hz => det_fderiv_comp_ne_zero ((hΦat _ (hmem z hz)).differentiableAt (by simp))
      (hsqd z hz) (hdet _ (hmem z hz)).ne' (det_fderiv_squash_ne_zero hb1 hz))
  refine ⟨W, hWs, hWsm, fun z hz => ?_, fun z hz => ?_⟩
  · rw [hWf, Function.comp_apply, squash_of_norm_eq_one hb0 hz]
  · have hz0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ zero_lt_one)
    have hfix : squash b z = z := squash_of_norm_eq_one hb0 hz
    rw [hWf, fderiv_comp z ((hΦat _ (hmem z hz0)).differentiableAt (by simp)) (hsqd z hz0),
      ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (hdet _ (hmem z hz0)) (det_fderiv_squash_pos hb1 hz)

/-- **A sphere given by a diffeomorphism near the round sphere is presented.**  Let `Φ` be
smooth and injective on an open neighbourhood `V` of the unit sphere of a real inner product
space `E` of finite dimension at least two, with positive Jacobian determinant there.  Then
there is a nonempty open set `O` such that every point `p₀` of `O` is the image of the origin
under a homeomorphism `H` of `E` which maps the unit sphere onto its image under `Φ`, is
smooth with positive Jacobian determinant off the origin, and has an inverse smooth off
`p₀`. -/
theorem exists_homeomorph_of_contDiffOn_nhds_sphere (hE : 1 < Module.rank ℝ E) {V : Set E}
    {Φ : E → E} (hV : IsOpen V) (hSV : sphere (0 : E) 1 ⊆ V) (hΦ : ContDiffOn ℝ ∞ Φ V)
    (hinj : InjOn Φ V) (hdet : ∀ x ∈ V, 0 < (fderiv ℝ Φ x).det) :
    ∃ O : Set E, IsOpen O ∧ O.Nonempty ∧ ∀ p₀ ∈ O, ∃ H : E ≃ₜ E, H 0 = p₀ ∧
      H '' sphere (0 : E) 1 = Φ '' sphere (0 : E) 1 ∧ ContDiffOn ℝ ∞ H {0}ᶜ ∧
      (∀ x, x ≠ 0 → 0 < (fderiv ℝ H x).det) ∧ ∀ y, y ≠ p₀ → ContDiffAt ℝ ∞ H.symm y := by
  have : Nontrivial E := rank_pos_iff_nontrivial.mp (zero_lt_one.trans hE)
  obtain ⟨W, hWs, hWsm, hWΦ, hWdet⟩ :=
    exists_chart_of_contDiffOn_nhds_sphere hV hSV hΦ hinj hdet
  have hWimg : W '' sphere (0 : E) 1 = Φ '' sphere (0 : E) 1 :=
    image_congr fun z hz => hWΦ z (mem_sphere_zero_iff_norm.1 hz)
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  -- a unit vector
  set z₁ : E := ‖x‖⁻¹ • x with hz₁def
  have hz₁ : ‖z₁‖ = 1 := by
    rw [hz₁def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxpos.ne']
  have hz₁0 : z₁ ≠ 0 := norm_pos_iff.1 (hz₁ ▸ zero_lt_one)
  have hopen0 : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
  have hshell : ∀ z : E, ‖z‖ = 1 → 9 / 10 ≤ ‖z‖ ∧ ‖z‖ ≤ 10 / 9 := fun z hz => by
    rw [hz]
    constructor <;> norm_num
  rcases exists_homeomorph_of_smooth_chart hE hWs hWsm with h1 | h2
  · refine ⟨W '' {z | z ≠ 0 ∧ ‖z‖ < 1 / 4}, ?_, ?_, ?_⟩
    · refine W.isOpen_image_of_subset_source
        (hopen0.inter (isOpen_lt continuous_norm continuous_const)) ?_
      rw [hWs]
      exact fun z hz => hz.1
    · refine ⟨W ((1 / 8 : ℝ) • z₁), (1 / 8 : ℝ) • z₁, ⟨smul_ne_zero (by norm_num) hz₁0, ?_⟩, rfl⟩
      rw [norm_smul, hz₁, Real.norm_eq_abs]
      norm_num
    · rintro _ ⟨z₀, ⟨hz₀, hz₀'⟩, rfl⟩
      obtain ⟨H, hH0, hHW, hHs, hHs'⟩ := h1 z₀ hz₀ hz₀'.le
      refine ⟨H, hH0, ?_, fun z hz => (hHs z hz).contDiffWithinAt, ?_, hHs'⟩
      · rw [← hWimg]
        exact image_congr fun z hz =>
          hHW z (hshell z (mem_sphere_zero_iff_norm.1 hz)).1
            (hshell z (mem_sphere_zero_iff_norm.1 hz)).2
      · exact det_fderiv_pos_of_shell hE H hHs (hH0 ▸ hHs') hHW (by rw [hz₁]; norm_num)
          (by rw [hz₁]; norm_num) (hWdet z₁ hz₁)
  · refine ⟨W '' {z | 4 < ‖z‖}, ?_, ?_, ?_⟩
    · refine W.isOpen_image_of_subset_source (isOpen_lt continuous_const continuous_norm) ?_
      rw [hWs]
      intro z hz
      have hz' : 4 < ‖z‖ := hz
      exact norm_pos_iff.1 (by linarith)
    · refine ⟨W ((5 : ℝ) • z₁), (5 : ℝ) • z₁, ?_, rfl⟩
      show 4 < ‖(5 : ℝ) • z₁‖
      rw [norm_smul, hz₁, Real.norm_eq_abs]
      norm_num
    · rintro _ ⟨z₀, hz₀, rfl⟩
      have hz₀' : 4 < ‖z₀‖ := hz₀
      obtain ⟨H, hH0, hHW, hHs, hHs'⟩ := h2 z₀ hz₀'.le
      obtain ⟨-, H', -, hH'0, hH's, hH's', hH'det, hH'img⟩ :=
        exists_homeomorph_det_pos_of_inversion hE H hHs (hH0 ▸ hHs') hHW
          (show 9 / 10 < ‖z₁‖ by rw [hz₁]; norm_num) (show ‖z₁‖ < 10 / 9 by rw [hz₁]; norm_num)
          (hWdet z₁ hz₁)
      refine ⟨H', hH'0.trans hH0, hH'img.trans hWimg,
        fun z hz => (hH's z hz).contDiffWithinAt, hH'det, ?_⟩
      rw [← hH0]
      exact hH's'

end Presented

end Schoenflies

namespace Knot

/-- **Smooth Schoenflies theorem, presented form.**  The image of the unit sphere of `ℝ³` under
a map that is smooth and injective, with positive Jacobian determinant, on a neighbourhood of
the unit sphere is a presented sphere. -/
theorem isPresentedSphere_image_sphere {V : Set (EuclideanSpace ℝ (Fin 3))}
    {Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hV : IsOpen V)
    (hSV : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ V) (hΦ : ContDiffOn ℝ ∞ Φ V)
    (hinj : InjOn Φ V) (hdet : ∀ x ∈ V, 0 < (fderiv ℝ Φ x).det) :
    IsPresentedSphere (Φ '' sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hE : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    have h1 : (1 : ℕ) < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [finrank_euclideanSpace_fin]
      norm_num
    exact_mod_cast Module.lt_rank_of_lt_finrank h1
  obtain ⟨O, hO, hne, h⟩ :=
    Schoenflies.exists_homeomorph_of_contDiffOn_nhds_sphere hE hV hSV hΦ hinj hdet
  refine ⟨O, hO, hne, fun p₀ hp₀ => ?_⟩
  obtain ⟨H, h1, h2, h3, h4, -⟩ := h p₀ hp₀
  exact ⟨H, h1, h2, h3, h4⟩

end Knot
