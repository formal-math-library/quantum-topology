/-
The pinched pair of a family of bands of an open subset of three-space, read in the cube.
-/
import Canon.Lemmas.Skein.TwoStrand.PairChart

/-!
# The pinched pair in the coordinates of the cube

Let a family of bands of an open subset of `ℝ³` cross a chart, which restricts a map `χ` of
`ℝ³`, in the pinched pair: two bands at the distance `pinch h μ` from the first axis, of
half-width `taper w μ`, turned about the axis by an angle `Θ`.  Over the heights `|y| ≤ 24 μ`
this is a pair of straight bands, and the map `p ↦ χ ((8 μ) • p)` gives coordinates on the cube
of half-side `24 μ` in which it is the straight pair of the standard ball, turned.

* `Skein.TwoStrand.val_image_bandSet_pinch`: the bands inside and outside the image of the
  standard ball.
* `Skein.TwoStrand.window_pinch`: the windows of the flat pinched pair in the coordinates of
  the cube.
-/

open Set Function
open Complex (I exp)

noncomputable section

namespace Skein.TwoStrand

open StripTube

variable {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
  {Z : Set (EuclideanSpace ℝ (Fin 3))}
  {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {c : EuclideanSpace ℝ (Fin 3) → U} {n : ℕ} {b : Fin n → ℝ × ℝ → U}

/-- **The pinched pair in the cube.**  Let the family of bands `b` cross the chart in the
pinched pair turned by the angle `Θ`, full turns for `24 μ ≤ |y|`.  Read in the coordinates
`p ↦ χ ((8 μ) • p)` of the cube of half-side `24 μ`, the bands meet the standard ball in the
straight pair `straightPair 1 (1/16) 3` turned by `u ↦ Θ (8 μ u)`, and outside the ball they
are the bands outside the cylinder together with the legs of the turn-backs. -/
theorem val_image_bandSet_pinch (hcχ : ∀ p ∈ Z, (c p : EuclideanSpace ℝ (Fin 3)) = χ p)
    (hci : InjOn c Z) {h w μ δ ρ : ℝ} (hμ : 0 < μ) (hμw : μ ≤ 2 * w) (hwh : w < h)
    (hμh : 40 * μ ≤ h) (hδ : 24 * μ ≤ δ) (hρ : 34 * μ ≤ ρ) (hcyl : cylinder δ ρ ⊆ Z)
    {ι : Fin 2 → Fin n} {τ κ e : Fin 2 → ℝ} {Θ : ℝ → ℝ}
    (P : IsPairPicture c δ ρ b ι τ κ e (pairCentre (pinch h μ) Θ) (pairWidth (taper w μ) Θ))
    (hΘ : ∀ y, 24 * μ ≤ |y| → exp (Θ y * I) = 1) :
    Subtype.val '' bandSet b ∩ (fun p => χ ((8 * μ) • p)) '' standardBall =
        (fun p => χ ((8 * μ) • p)) ''
          (Surface.axisTwist (fun u => Θ (8 * μ * u)) '' straightPair 1 (1 / 16) 3) ∧
      Subtype.val '' bandSet b \ (fun p => χ ((8 * μ) • p)) '' standardBall =
        (Subtype.val '' bandSet b \ χ '' cylinder δ ρ) ∪
          χ '' {p | 24 * μ < |p 0| ∧ |p 0| ≤ δ ∧ p 2 = 0 ∧
            |(|p 1|) - pinch h μ (p 0)| ≤ taper w μ (p 0)} := by
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) hρ
  have hcyl' : cyl (Icc (-δ) δ) ρ ⊆ Z := by rwa [← cylinder_eq_cyl hρ0]
  have hK : ((8 * μ) • ·) '' standardBall ⊆ cyl (Icc (-δ) δ) ρ :=
    smul_standardBall_subset_cyl hμ hδ hρ
  have hS : pairStrips (pinch h μ) (taper w μ) Θ δ ⊆ cyl (Icc (-δ) δ) ρ := P.strips_subset_cyl
  have hχi : InjOn χ Z := fun p hp p' hp' hpp' =>
    hci hp hp' (Subtype.ext (by rw [hcχ p hp, hcχ p' hp', hpp']))
  have hin : Subtype.val '' bandSet b ∩ χ '' cyl (Icc (-δ) δ) ρ =
      χ '' pairStrips (pinch h μ) (taper w μ) Θ δ :=
    (inter_image_eq_iff_val hcχ hcyl' (hS.trans hcyl')).1 P.inter
  have himg : ∀ S : Set (EuclideanSpace ℝ (Fin 3)),
      (fun p => χ ((8 * μ) • p)) '' S = χ '' (((8 * μ) • ·) '' S) := fun S =>
    (image_image χ _ S).symm
  rw [himg, himg, cylinder_eq_cyl hρ0, ← pairStrips_pinch_inter (h := h) (w := w) hμ hδ Θ,
    ← pairStrips_pinch_diff (δ := δ) hμ hμw hwh hμh hΘ]
  constructor
  · rw [hχi.image_inter (hS.trans hcyl') (hK.trans hcyl'), ← hin, inter_assoc,
      inter_eq_right.2 (image_mono hK)]
  · ext x
    constructor
    · rintro ⟨hx, hxK⟩
      by_cases hxC : x ∈ χ '' cyl (Icc (-δ) δ) ρ
      · obtain ⟨p, hp, rfl⟩ := hin.subset ⟨hx, hxC⟩
        exact Or.inr ⟨p, ⟨hp, fun hpK => hxK ⟨p, hpK, rfl⟩⟩, rfl⟩
      · exact Or.inl ⟨hx, hxC⟩
    · rintro (⟨hx, hxC⟩ | ⟨p, ⟨hp, hpK⟩, rfl⟩)
      · exact ⟨hx, fun hxK => hxC (image_mono hK hxK)⟩
      · refine ⟨(hin.superset ⟨p, hp, rfl⟩).1, ?_⟩
        rintro ⟨p', hp', hpp'⟩
        rw [hχi (hcyl' (hK hp')) (hcyl' (hS hp)) hpp'] at hp'
        exact hpK hp'

/-- A point of the flat pinched pair over a height of the cube is the point of a straight
strip of the standard ball, enlarged by the factor `8 μ`. -/
theorem pt_pinch_eq_smul_strip {h w μ : ℝ} (hμ : 0 < μ) (k : Fin 2) {t : ℝ} (ht : |t| ≤ 3)
    (s : ℝ) :
    pt (8 * μ * t) (pairCentre (pinch h μ) 0 k (8 * μ * t) +
        s * pairWidth (taper w μ) 0 k (8 * μ * t)) =
      (8 * μ) • TwoStrand.strip (![1, -1] k) (1 / 16) (t, s) := by
  have hy : |8 * μ * t| ≤ 24 * μ := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 * μ)]
    nlinarith
  rw [pairWidth_zero, taper_of_abs_le hμ (by linarith), pairCentre,
    pinch_of_abs_le hμ (by linarith)]
  ext i
  fin_cases i
  · rfl
  · simp [pt, TwoStrand.strip]
    ring
  · simp [pt, TwoStrand.strip]

/-- The windows of the flat pinched pair in the coordinates `p ↦ χ ((8 μ) • p)` of the cube:
the two straight strips of the standard ball. -/
theorem window_pinch (hcχ : ∀ p ∈ Z, (c p : EuclideanSpace ℝ (Fin 3)) = χ p)
    {h w μ δ ρ : ℝ} (hμ : 0 < μ) (hδ : 24 * μ ≤ δ) (hρ : 0 ≤ ρ) (hcyl : cylinder δ ρ ⊆ Z)
    {ι : Fin 2 → Fin n} {τ κ e : Fin 2 → ℝ}
    (P : IsPairPicture c δ ρ b ι τ κ e (pairCentre (pinch h μ) 0) (pairWidth (taper w μ) 0)) :
    (∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      (b (ι 0) (τ 0 + κ 0 * (8 * μ) * t, e 0 * s) : EuclideanSpace ℝ (Fin 3)) =
        χ ((8 * μ) • TwoStrand.strip 1 (1 / 16) (t, s))) ∧
    ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      (b (ι 1) (τ 1 + κ 1 * (8 * μ) * t, e 1 * s) : EuclideanSpace ℝ (Fin 3)) =
        χ ((8 * μ) • TwoStrand.strip (-1) (1 / 16) (t, s)) := by
  have key : ∀ k : Fin 2, ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      (b (ι k) (τ k + κ k * (8 * μ) * t, e k * s) : EuclideanSpace ℝ (Fin 3)) =
        χ ((8 * μ) • TwoStrand.strip (![1, -1] k) (1 / 16) (t, s)) := by
    intro k t ht s hs
    have ht' : |t| ≤ 3 := abs_le.2 ht
    have hy : 8 * μ * t ∈ Icc (-δ) δ := by
      have h24 : |8 * μ * t| ≤ 24 * μ := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 * μ)]
        nlinarith
      exact abs_le.1 (h24.trans hδ)
    have hmem := P.pt_mem_cyl k hy (abs_le.2 hs)
    rw [← cylinder_eq_cyl hρ] at hmem
    rw [mul_assoc, P.window k _ hy s hs, hcχ _ (hcyl hmem), pt_pinch_eq_smul_strip hμ k ht' s]
  exact ⟨key 0, key 1⟩

end Skein.TwoStrand
