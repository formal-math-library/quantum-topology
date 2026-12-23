/-
The image of a product of two curves of the once-punctured torus in the thickened twice-punctured
disc, as a link of two bands.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingImages

/-!
# Two curves of the once-punctured torus in the thickened twice-punctured disc

A plumbing map sends the thickened once-punctured torus to the thickened twice-punctured disc.  The
product of two simple closed curves of the torus, the first above the second, is sent to the link
of the two vertical bands over the images of the curves, wherever the images meet.

## Main results

* `Skein.Punctured.thread_verticalBand_proj_pair`: the product as a link.
* `Skein.Punctured.map_aeval_slopeClass_pair`: the image of the product in any thickened surface.
* `Skein.TwicePuncturedDisc.IsPlumbingData.map_aeval_slopeClass_pair`: the same in the
  twice-punctured disc.
-/

open scoped Manifold ContDiff
open Set Polynomial TopologicalSpace

namespace Skein.Punctured

/-- **The product of two curves of the punctured torus, as a link.**  Let `c 0`, `c 1` be lifts of
simple closed curves which advance by `w 0 ≠ 0` and `w 1 ≠ 0`.  The vertical band over `proj ∘ c 0`
at the heights `[m 0 - r 0, m 0 + r 0]` and the one over `proj ∘ c 1` at the lower heights
`[m 1 - r 1, m 1 + r 1]` form a family of bands, and threading `P` along it is the product of `P 0`
evaluated at the class of slope `w 0` and `P 1` evaluated at the class of slope `w 1`. -/
theorem thread_verticalBand_proj_pair
    (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus) {R : Type*} [CommRing R]
    (A : Rˣ) {c : Fin 2 → ℝ → ℝ × ℝ} {w : Fin 2 → ℤ × ℤ} (hc : ∀ k, IsPLoop (c k) (w k))
    (hw : ∀ k, w k ≠ 0) {m r : Fin 2 → ℝ} (hr : ∀ k, 0 < r k) (hm : m 1 + r 1 < m 0 - r 0)
    (P : Fin 2 → R[X]) :
    IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        (fun k => verticalBand (fun t => proj (c k t)) (fun _ => m k) (r k)) ∧
      threadFamily (thickenedOrientation o') A P
          (fun k => verticalBand (fun t => proj (c k t)) (fun _ => m k) (r k)) =
        aeval (slopeClass o' R A (w 0)) (P 0) * aeval (slopeClass o' R A (w 1)) (P 1) := by
  have hb : ∀ k, IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      fun _ : Fin 1 => verticalBand (fun t => proj (c k t)) (fun _ => m k) (r k) := fun k =>
    (hc k).isBandFamily_verticalBand_proj (m k) (hr k)
  have hup : ∀ (i j : Fin 1) (t u t' u' : ℝ), |u| ≤ 1 → |u'| ≤ 1 →
      (verticalBand (fun t => proj (c 0 t)) (fun _ => m 0) (r 0) (t, u)).1 =
        (verticalBand (fun t => proj (c 1 t)) (fun _ => m 1) (r 1) (t', u')).1 →
      (verticalBand (fun t => proj (c 1 t)) (fun _ => m 1) (r 1) (t', u')).2 <
        (verticalBand (fun t => proj (c 0 t)) (fun _ => m 0) (r 0) (t, u)).2 := by
    intro _ _ t u t' u' hu hu' _
    rw [abs_le] at hu hu'
    simp only [verticalBand_apply]
    nlinarith [mul_le_mul_of_nonneg_left hu'.2 (hr 1).le, mul_le_mul_of_nonneg_left hu.1 (hr 0).le]
  have hbb := (hb 0).append_of_above (hb 1) hup
  have hfam : Fin.append
      (fun _ : Fin 1 => verticalBand (fun t => proj (c 0 t)) (fun _ => m 0) (r 0))
      (fun _ : Fin 1 => verticalBand (fun t => proj (c 1 t)) (fun _ => m 1) (r 1)) =
      fun k : Fin 2 => verticalBand (fun t => proj (c k t)) (fun _ => m k) (r k) := by
    funext k
    fin_cases k <;> rfl
  have hP : Fin.append (fun _ : Fin 1 => P 0) (fun _ : Fin 1 => P 1) = P := by
    funext k
    fin_cases k <;> rfl
  rw [hfam] at hbb
  refine ⟨hbb, ?_⟩
  rw [← thread_verticalBand_proj o' A (hc 0) (hw 0) (m 0) (hr 0) (P 0),
    ← thread_verticalBand_proj o' A (hc 1) (hw 1) (m 1) (hr 1) (P 1),
    ← thread_append_of_above o' A (hb 0) (hb 1) hup, hP, hfam]

/-- **The image of the product of two curves of the punctured torus, as a link.**  Let
`Θ (x, h) = (Φ x, z x + s h)` be a smooth, injective, orientation-preserving map from the thickened
punctured torus to a thickened surface, with `s` smooth of positive derivative, and let `c 0`,
`c 1` be lifts of simple closed curves which advance by `w 0 ≠ 0` and `w 1 ≠ 0`.  Take the vertical
band over `proj ∘ c 0` at the heights `[m 0 - r 0, m 0 + r 0]` and the one over `proj ∘ c 1` at the
lower heights `[m 1 - r 1, m 1 + r 1]`.  The homomorphism induced by `Θ` sends the product of `P 0`
evaluated at the class of slope `w 0` and `P 1` evaluated at the class of slope `w 1` to the
threading of `P` along the two vertical bands over the curves `Φ ∘ proj ∘ c k`. -/
theorem map_aeval_slopeClass_pair
    {o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold I' ∞ F'] [T2Space F']
    {o₂ : Manifold.Orientation I' F'} {R : Type*} [CommRing R] {A : Rˣ}
    {Θ : Surface.puncturedTorus × ℝ → F' × ℝ} {Φ : Surface.puncturedTorus → F'}
    {z : Surface.puncturedTorus → ℝ} {s : ℝ → ℝ}
    (hΘ : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) ∞ Θ)
    (hinj : Function.Injective Θ)
    (ho : (thickenedOrientation o').Preserves (thickenedOrientation o₂) Θ)
    (hform : ∀ x h, Θ (x, h) = (Φ x, z x + s h)) (hs : ContDiff ℝ ∞ s)
    (hs' : ∀ h, 0 < deriv s h) {c : Fin 2 → ℝ → ℝ × ℝ} {w : Fin 2 → ℤ × ℤ}
    (hc : ∀ k, IsPLoop (c k) (w k)) (hw : ∀ k, w k ≠ 0) {m r : Fin 2 → ℝ} (hr : ∀ k, 0 < r k)
    (hm : m 1 + r 1 < m 0 - r 0) (P : Fin 2 → R[X]) :
    SkeinModule.map (thickenedOrientation o') (thickenedOrientation o₂) R A Θ
        (aeval (slopeClass o' R A (w 0)) (P 0) * aeval (slopeClass o' R A (w 1)) (P 1)) =
      threadFamily (thickenedOrientation o₂) A P fun k =>
        verticalBand (fun t => Φ (proj (c k t)))
          (fun t => z (proj (c k t)) + (s (m k + r k) + s (m k - r k)) / 2)
          ((s (m k + r k) - s (m k - r k)) / 2) := by
  obtain ⟨hb, hP⟩ := thread_verticalBand_proj_pair o' A hc hw hr hm P
  rw [← hP]
  exact SkeinModule.map_thread_verticalBand hΘ hinj ho hform hs hs'
    (γ := fun k t => proj (c k t)) hr hb P

end Skein.Punctured

namespace Skein.TwicePuncturedDisc.IsPlumbingData

open Skein.Punctured

/-- **The image of the product of two curves of the punctured torus in the thickened twice-punctured
disc, as a link.**  Let `c 0`, `c 1` be lifts of simple closed curves of the punctured torus which
advance by `w 0 ≠ 0` and `w 1 ≠ 0`, and take the vertical band over the first at the heights
`[m 0 - r 0, m 0 + r 0]` and the one over the second at the lower heights `[m 1 - r 1, m 1 + r 1]`.
The homomorphism induced by `plumbingMap F g s` sends the product of `P 0` evaluated at the class of
slope `w 0` and `P 1` evaluated at the class of slope `w 1` to the threading of `P` along the two
vertical bands over the plane curves `F ∘ c k`. -/
theorem map_aeval_slopeClass_pair {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {g : ℝ × ℝ → ℝ}
    {s : ℝ → ℝ} (h : IsPlumbingData F g s) {R : Type*} [CommRing R] {A : Rˣ}
    {c : Fin 2 → ℝ → ℝ × ℝ} {w : Fin 2 → ℤ × ℤ} (hc : ∀ k, IsPLoop (c k) (w k))
    (hw : ∀ k, w k ≠ 0) {m r : Fin 2 → ℝ} (hr : ∀ k, 0 < r k) (hm : m 1 + r 1 < m 0 - r 0)
    (P : Fin 2 → R[X]) :
    SkeinModule.map
        (thickenedOrientation (Surface.torusOrientation.restrictOpens Surface.puncturedTorus))
        (thickenedOrientation orientation) R A (plumbingMap F g s)
        (aeval (slopeClass (Surface.torusOrientation.restrictOpens Surface.puncturedTorus)
            R A (w 0)) (P 0) *
          aeval (slopeClass (Surface.torusOrientation.restrictOpens Surface.puncturedTorus)
            R A (w 1)) (P 1)) =
      threadFamily (thickenedOrientation orientation) A P fun k =>
        verticalBand (fun t => toDisc (F (c k t)))
          (fun t => g (c k t) + (s (m k + r k) + s (m k - r k)) / 2)
          ((s (m k + r k) - s (m k - r k)) / 2) := by
  have key := Skein.Punctured.map_aeval_slopeClass_pair (R := R) (A := A) h.contMDiff h.injective
    h.preserves (Φ := fun x => toDisc (F (planeLift x))) (z := fun x => g (planeLift x))
    (fun _ _ => rfl) h.contDiff_height h.deriv_height_pos hc hw hr hm P
  simpa only [h.fst_planeLift_proj ((hc _).2.2.2.1 _), h.snd_planeLift_proj ((hc _).2.2.2.1 _)]
    using key

end Skein.TwicePuncturedDisc.IsPlumbingData
