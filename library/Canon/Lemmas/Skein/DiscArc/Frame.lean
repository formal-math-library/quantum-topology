/-
The fields of directions of the horizontal bands over an arc of the plane.
-/
import Canon.Lemmas.Skein.DiscArc.Zone

/-!
# The fields of directions of the horizontal bands

The rulings of the horizontal bands over an arc `γ` of the plane point along chords of the arc.
The *frame field* at the time `l` of the path of chords is, at the parameter `t`,

* the fixed vector `w₀` near the start of the arc and the fixed vector `w₁` near its end,
* the chord `γ (pathFst δ η l t) - γ (pathSnd δ η l t)`, multiplied by the slope `σ`, between
  the parameters `4 δ` and `1 - 4 δ`,

and interpolates in between.  At the time `0` the chords are short and nearly tangent to the
arc, which allows the tilt of the vertical band; at the time `1` they start at the first end of
the arc or finish at its second end, so that the frame fields of two arcs of a convex region
with the same ends can be joined by a straight path.  This is Hopf's device for the winding
number of the tangent of a simple closed curve.

## Main definitions and statements

* `Skein.DiscArc.frameField γ σ δ η w₀ w₁ l`: the frame field.
* `Skein.DiscArc.frameField_ne_zero`: it does not vanish when the arc advances near its ends
  along directions orthogonal to `w₀` and `w₁`, and the chords do not degenerate.
* `Skein.DiscArc.frameField_transverse`: at the time `0`, no ruling of a tilted band is tangent
  to the core.
* `Skein.DiscArc.exists_pos_window`: short chords of a regular arc make an acute angle with the
  velocity at their middle.
-/

open scoped Manifold ContDiff InnerProductSpace Topology
open Set

noncomputable section

namespace Skein.DiscArc

/-- The frame field of the arc `γ` at the time `l` of the path of chords: `w₀` up to the
parameter `3 δ`, `w₁` from `1 - 3 δ` on, and `-σ` times the chord of the arc between the
parameters `4 δ` and `1 - 4 δ`. -/
def frameField (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (σ δ η : ℝ)
    (w₀ w₁ : EuclideanSpace ℝ (Fin 2)) (l t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 - frameCut δ t) • ((1 - sideStep δ t) • w₀ + sideStep δ t • w₁) -
    (frameCut δ t * σ) • (γ (pathSnd δ η l t) - γ (pathFst δ η l t))

variable {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {σ δ η l : ℝ}
  {ν₀ ν₁ w₀ w₁ : EuclideanSpace ℝ (Fin 2)}

/-- The frame fields of a smooth family of arcs, at times depending smoothly on the parameter
of the family, are smooth in the two variables. -/
theorem contDiffOn_frameField_family {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {lam : ℝ → ℝ}
    (hδ : 0 < δ) (hδ' : 8 * δ < 1) (hη : 0 < η) (hη' : η ≤ δ / 2)
    (hΓ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => Γ q.1 q.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hlam : ContDiff ℝ ∞ lam) (hlamI : ∀ u ∈ Icc (0 : ℝ) 1, lam u ∈ Icc (0 : ℝ) 1)
    (σ : ℝ) (w₀ w₁ : EuclideanSpace ℝ (Fin 2)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => frameField (Γ q.1) σ δ η w₀ w₁ (lam q.1) q.2)
      (Icc 0 1 ×ˢ Icc 0 1) := by
  have hlam' : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (lam q.1, q.2)) :=
    (hlam.comp contDiff_fst).prodMk contDiff_snd
  have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => Γ q.1 (pathSnd δ η (lam q.1) q.2))
      (Icc 0 1 ×ˢ Icc 0 1) :=
    hΓ.comp (contDiff_fst.prodMk ((contDiff_pathSnd δ η).comp hlam')).contDiffOn fun q hq =>
      ⟨hq.1, by
        have h := path_mem hδ hδ' hη hη' (hlamI q.1 hq.1) q.2
        exact ⟨h.1.trans h.2.1.le, h.2.2⟩⟩
  have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => Γ q.1 (pathFst δ η (lam q.1) q.2))
      (Icc 0 1 ×ˢ Icc 0 1) :=
    hΓ.comp (contDiff_fst.prodMk ((contDiff_pathFst δ η).comp hlam')).contDiffOn fun q hq =>
      ⟨hq.1, by
        have h := path_mem hδ hδ' hη hη' (hlamI q.1 hq.1) q.2
        exact ⟨h.1, h.2.1.le.trans h.2.2⟩⟩
  have hc : ContDiff ℝ ∞ (fun q : ℝ × ℝ => frameCut δ q.2) :=
    (contDiff_frameCut δ).comp contDiff_snd
  have hs : ContDiff ℝ ∞ (fun q : ℝ × ℝ => sideStep δ q.2) :=
    (contDiff_sideStep δ).comp contDiff_snd
  have hside : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (1 - frameCut δ q.2) •
      ((1 - sideStep δ q.2) • w₀ + sideStep δ q.2 • w₁)) :=
    (contDiff_const.sub hc).smul
      (((contDiff_const.sub hs).smul contDiff_const).add (hs.smul contDiff_const))
  exact hside.contDiffOn.sub ((hc.mul contDiff_const).contDiffOn.smul (h1.sub h2))

/-- The frame field of a smooth arc is smooth. -/
theorem contDiffOn_frameField (hδ : 0 < δ) (hδ' : 8 * δ < 1) (hη : 0 < η) (hη' : η ≤ δ / 2)
    (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1)) (hl : l ∈ Icc (0 : ℝ) 1) (σ : ℝ)
    (w₀ w₁ : EuclideanSpace ℝ (Fin 2)) :
    ContDiffOn ℝ ∞ (frameField γ σ δ η w₀ w₁ l) (Icc 0 1) := by
  have hΓ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => γ q.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    hγ.comp contDiff_snd.contDiffOn fun q hq => hq.2
  have h := contDiffOn_frameField_family (Γ := fun _ => γ) (lam := fun _ => l) hδ hδ' hη hη' hΓ
    contDiff_const (fun _ _ => hl) σ w₀ w₁
  have h2 : ContDiffOn ℝ ∞ (fun t : ℝ => ((0 : ℝ), t)) (Icc 0 1) :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  have hm : MapsTo (fun t : ℝ => ((0 : ℝ), t)) (Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1) := fun t ht =>
    ⟨⟨le_rfl, zero_le_one⟩, ht⟩
  have h3 := h.comp h2 hm
  exact h3.congr fun t _ => rfl

/-- Up to the parameter `3 δ` the frame field is the vector `w₀`. -/
theorem frameField_of_le (hδ : 0 < δ) (hδ' : 8 * δ < 1) {t : ℝ} (ht : t ≤ 3 * δ) :
    frameField γ σ δ η w₀ w₁ l t = w₀ := by
  simp [frameField, frameCut_of_le hδ ht, sideStep_of_le hδ' (show t ≤ 4 * δ by linarith)]

/-- From the parameter `1 - 3 δ` on the frame field is the vector `w₁`. -/
theorem frameField_of_ge (hδ : 0 < δ) (hδ' : 8 * δ < 1) {t : ℝ} (ht : 1 - 3 * δ ≤ t) :
    frameField γ σ δ η w₀ w₁ l t = w₁ := by
  simp [frameField, frameCut_of_ge hδ ht, sideStep_of_ge hδ' (show 1 - 4 * δ ≤ t by linarith)]

/-- Up to the parameter `4 δ` the component of the frame field along a direction orthogonal to
`w₀` is that of the chord. -/
theorem inner_frameField_of_le (hδ' : 8 * δ < 1) (hνw₀ : ⟪ν₀, w₀⟫_ℝ = 0) {t : ℝ}
    (ht : t ≤ 4 * δ) :
    ⟪ν₀, frameField γ σ δ η w₀ w₁ l t⟫_ℝ =
      -(frameCut δ t * σ * ⟪ν₀, γ (pathSnd δ η l t) - γ (pathFst δ η l t)⟫_ℝ) := by
  simp [frameField, sideStep_of_le hδ' ht, inner_sub_right, inner_smul_right, hνw₀]

/-- From the parameter `1 - 4 δ` on the component of the frame field along a direction
orthogonal to `w₁` is that of the chord. -/
theorem inner_frameField_of_ge (hδ' : 8 * δ < 1) (hνw₁ : ⟪ν₁, w₁⟫_ℝ = 0) {t : ℝ}
    (ht : 1 - 4 * δ ≤ t) :
    ⟪ν₁, frameField γ σ δ η w₀ w₁ l t⟫_ℝ =
      -(frameCut δ t * σ * ⟪ν₁, γ (pathSnd δ η l t) - γ (pathFst δ η l t)⟫_ℝ) := by
  simp [frameField, sideStep_of_ge hδ' ht, inner_sub_right, inner_smul_right, hνw₁]

/-- Near the start of an arc which advances there along the direction `ν₀`, the chords have a
positive component along `ν₀`. -/
theorem inner_chord_pos_of_le (hδ : 0 < δ) (hδ' : 8 * δ < 1) (hη : 0 < η) (hη' : η ≤ δ / 2)
    (hl : l ∈ Icc (0 : ℝ) 1) (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1))
    (hpos₀ : ∀ t ∈ Icc 0 (6 * δ), 0 < ⟪ν₀, derivWithin γ (Icc 0 1) t⟫_ℝ) {t : ℝ} (h1 : δ ≤ t)
    (h2 : t ≤ 4 * δ) : 0 < ⟪ν₀, γ (pathSnd δ η l t) - γ (pathFst δ η l t)⟫_ℝ := by
  obtain ⟨ha, hab, -⟩ := path_mem hδ hδ' hη hη' hl t
  have hb := pathSnd_le_of_le hδ hδ' hη' hl h1 h2
  have hmono := strictMonoOn_inner_of_pos (ν := ν₀) le_rfl (by linarith) hγ hpos₀
  rw [inner_sub_right, sub_pos]
  exact hmono ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩ hab

/-- Near the end of an arc which advances there along the direction `ν₁`, the chords have a
positive component along `ν₁`. -/
theorem inner_chord_pos_of_ge (hδ : 0 < δ) (hδ' : 8 * δ < 1) (hη : 0 < η) (hη' : η ≤ δ / 2)
    (hl : l ∈ Icc (0 : ℝ) 1) (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1))
    (hpos₁ : ∀ t ∈ Icc (1 - 6 * δ) 1, 0 < ⟪ν₁, derivWithin γ (Icc 0 1) t⟫_ℝ) {t : ℝ}
    (h1 : 1 - 4 * δ ≤ t) (h2 : t ≤ 1 - δ) :
    0 < ⟪ν₁, γ (pathSnd δ η l t) - γ (pathFst δ η l t)⟫_ℝ := by
  obtain ⟨-, hab, hb⟩ := path_mem hδ hδ' hη hη' hl t
  have ha := le_pathFst_of_ge hδ hδ' hη' hl h1 h2
  have hmono := strictMonoOn_inner_of_pos (ν := ν₁) (by linarith) le_rfl hγ hpos₁
  rw [inner_sub_right, sub_pos]
  exact hmono ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩ hab

/-- **The frame field does not vanish.**  The arc advances near its start along a direction
`ν₀` orthogonal to `w₀` and near its end along a direction `ν₁` orthogonal to `w₁`, and between
the parameters `4 δ` and `1 - 4 δ` the two ends of the chord are different points. -/
theorem frameField_ne_zero (hδ : 0 < δ) (hδ' : 8 * δ < 1) (hη : 0 < η) (hη' : η ≤ δ / 2)
    (hσ : σ ≠ 0) (hl : l ∈ Icc (0 : ℝ) 1) (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1))
    (hpos₀ : ∀ t ∈ Icc 0 (6 * δ), 0 < ⟪ν₀, derivWithin γ (Icc 0 1) t⟫_ℝ)
    (hpos₁ : ∀ t ∈ Icc (1 - 6 * δ) 1, 0 < ⟪ν₁, derivWithin γ (Icc 0 1) t⟫_ℝ)
    (hw₀ : w₀ ≠ 0) (hνw₀ : ⟪ν₀, w₀⟫_ℝ = 0) (hw₁ : w₁ ≠ 0) (hνw₁ : ⟪ν₁, w₁⟫_ℝ = 0)
    (hchord : ∀ t ∈ Icc (4 * δ) (1 - 4 * δ), γ (pathSnd δ η l t) ≠ γ (pathFst δ η l t))
    (t : ℝ) : frameField γ σ δ η w₀ w₁ l t ≠ 0 := by
  rcases le_or_gt t (3 * δ) with h3 | h3
  · rw [frameField_of_le hδ hδ' h3]
    exact hw₀
  rcases le_or_gt (1 - 3 * δ) t with h3' | h3'
  · rw [frameField_of_ge hδ hδ' h3']
    exact hw₁
  rcases le_or_gt t (4 * δ) with h4 | h4
  · intro h0
    have e := inner_frameField_of_le (γ := γ) (σ := σ) (η := η) (l := l) (w₁ := w₁) hδ' hνw₀ h4
    rw [h0, inner_zero_right] at e
    have hc : frameCut δ t ≠ 0 := by
      intro hc
      simp [frameField, hc, sideStep_of_le hδ' h4] at h0
      exact hw₀ h0
    have hpos := inner_chord_pos_of_le hδ hδ' hη hη' hl hγ hpos₀ (by linarith) h4
    have : frameCut δ t * σ * ⟪ν₀, γ (pathSnd δ η l t) - γ (pathFst δ η l t)⟫_ℝ ≠ 0 :=
      mul_ne_zero (mul_ne_zero hc hσ) hpos.ne'
    exact this (by linarith)
  rcases le_or_gt (1 - 4 * δ) t with h4' | h4'
  · intro h0
    have e := inner_frameField_of_ge (γ := γ) (σ := σ) (η := η) (l := l) (w₀ := w₀) hδ' hνw₁ h4'
    rw [h0, inner_zero_right] at e
    have hc : frameCut δ t ≠ 0 := by
      intro hc
      simp [frameField, hc, sideStep_of_ge hδ' h4'] at h0
      exact hw₁ h0
    have hpos := inner_chord_pos_of_ge hδ hδ' hη hη' hl hγ hpos₁ h4' (by linarith)
    have : frameCut δ t * σ * ⟪ν₁, γ (pathSnd δ η l t) - γ (pathFst δ η l t)⟫_ℝ ≠ 0 :=
      mul_ne_zero (mul_ne_zero hc hσ) hpos.ne'
    exact this (by linarith)
  · have hc : frameCut δ t = 1 := frameCut_of_mem hδ h4.le h4'.le
    simp only [frameField, hc, sub_self, zero_smul, zero_sub, one_mul, neg_ne_zero]
    exact smul_ne_zero hσ (sub_ne_zero.2 (hchord t ⟨h4.le, h4'.le⟩))

/-! ### The rulings of the tilted bands are not tangent to the core -/

/-- A vector `N`, multiplied by a nonzero number `σ`, and a vector `D` which a linear functional
separates weakly are not positively proportional in the ratio `κ σ : 1 - κ`. -/
theorem smul_ne_smul_of_inner {N D e : EuclideanSpace ℝ (Fin 2)} {κ : ℝ}
    (hκ : κ ∈ Icc (0 : ℝ) 1) (hσ : σ ≠ 0) (hN : N ≠ 0) (h1 : ⟪e, σ • N⟫_ℝ ≤ 0)
    (h2 : 0 < ⟪e, D⟫_ℝ) : (κ * σ) • N ≠ (1 - κ) • D := by
  intro h
  have e1 : κ * ⟪e, σ • N⟫_ℝ = (1 - κ) * ⟪e, D⟫_ℝ := by
    rw [← inner_smul_right, ← inner_smul_right, smul_smul, h]
  have hk : 1 - κ = 0 := by
    have h3 : κ * ⟪e, σ • N⟫_ℝ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ.1 h1
    have h4 : 0 ≤ (1 - κ) * ⟪e, D⟫_ℝ := mul_nonneg (by linarith [hκ.2]) h2.le
    have h5 : (1 - κ) * ⟪e, D⟫_ℝ = 0 := by linarith
    exact (mul_eq_zero.1 h5).resolve_right h2.ne'
  have hκ1 : κ = 1 := by linarith
  rw [hk, zero_smul, hκ1, one_mul] at h
  exact hN ((smul_eq_zero.1 h).resolve_left hσ)

/-- **At the time `0` no ruling of a tilted band is tangent to the core.**  Near the ends the
arc advances along a direction to which the rulings are orthogonal or opposite; in the middle
the ruling is opposite to a short chord, which makes an acute angle with the velocity of the
arc. -/
theorem frameField_transverse (hδ : 0 < δ) (hδ' : 8 * δ < 1) (hη : 0 < η) (hη' : η ≤ δ / 2)
    (hσ : σ ≠ 0) (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1)) (hinj : InjOn γ (Icc 0 1))
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin γ (Icc 0 1) t ≠ 0)
    (hpos₀ : ∀ t ∈ Icc 0 (6 * δ), 0 < ⟪ν₀, derivWithin γ (Icc 0 1) t⟫_ℝ)
    (hpos₁ : ∀ t ∈ Icc (1 - 6 * δ) 1, 0 < ⟪ν₁, derivWithin γ (Icc 0 1) t⟫_ℝ)
    (hw₀ : w₀ ≠ 0) (hνw₀ : ⟪ν₀, w₀⟫_ℝ = 0) (hw₁ : w₁ ≠ 0) (hνw₁ : ⟪ν₁, w₁⟫_ℝ = 0)
    (hwin : ∀ t ∈ Icc (4 * δ) (1 - 4 * δ),
      0 ≤ ⟪derivWithin γ (Icc 0 1) t, γ (t + η) - γ (t - η)⟫_ℝ)
    {t : ℝ} (ht : t ∈ Icc (2 * δ) (1 - 2 * δ)) {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) 1) :
    (κ * σ) • frameField γ σ δ η w₀ w₁ 0 t ≠ (1 - κ) • derivWithin γ (Icc 0 1) t := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hchord : ∀ t ∈ Icc (4 * δ) (1 - 4 * δ), γ (pathSnd δ η 0 t) ≠ γ (pathFst δ η 0 t) := by
    intro t _ h
    obtain ⟨ha, hab, hb⟩ := path_mem hδ hδ' hη hη' h0 t
    exact hab.ne' (hinj ⟨ha.trans hab.le, hb⟩ ⟨ha, hab.le.trans hb⟩ h)
  have hN := frameField_ne_zero hδ hδ' hη hη' hσ h0 hγ hpos₀ hpos₁ hw₀ hνw₀ hw₁ hνw₁ hchord t
  rcases le_or_gt t (4 * δ) with h4 | h4
  · refine smul_ne_smul_of_inner (e := ν₀) hκ hσ hN ?_
      (hpos₀ t ⟨by linarith [ht.1], by linarith⟩)
    have hpos := inner_chord_pos_of_le hδ hδ' hη hη' h0 hγ hpos₀ (by linarith [ht.1]) h4
    have h5 : 0 ≤ frameCut δ t * (σ * σ) * ⟪ν₀, γ (pathSnd δ η 0 t) - γ (pathFst δ η 0 t)⟫_ℝ :=
      mul_nonneg (mul_nonneg (frameCut_nonneg δ t) (mul_self_nonneg σ)) hpos.le
    rw [inner_smul_right, inner_frameField_of_le hδ' hνw₀ h4]
    linarith
  rcases le_or_gt (1 - 4 * δ) t with h4' | h4'
  · refine smul_ne_smul_of_inner (e := ν₁) hκ hσ hN ?_
      (hpos₁ t ⟨by linarith, by linarith [ht.2]⟩)
    have hpos := inner_chord_pos_of_ge hδ hδ' hη hη' h0 hγ hpos₁ h4' (by linarith [ht.2])
    have h5 : 0 ≤ frameCut δ t * (σ * σ) * ⟪ν₁, γ (pathSnd δ η 0 t) - γ (pathFst δ η 0 t)⟫_ℝ :=
      mul_nonneg (mul_nonneg (frameCut_nonneg δ t) (mul_self_nonneg σ)) hpos.le
    rw [inner_smul_right, inner_frameField_of_ge hδ' hνw₁ h4']
    linarith
  · have hc : frameCut δ t = 1 := frameCut_of_mem hδ h4.le h4'.le
    obtain ⟨e1, e2⟩ := path_zero (η := η) hδ (show δ ≤ t by linarith) (show t ≤ 1 - δ by linarith)
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine smul_ne_smul_of_inner (e := derivWithin γ (Icc 0 1) t) hκ hσ hN ?_
      (real_inner_self_pos.2 (hreg t htI))
    have hw := hwin t ⟨h4.le, h4'.le⟩
    simp only [frameField, hc, sub_self, zero_smul, zero_sub, one_mul, e1, e2, inner_smul_right,
      inner_neg_right]
    nlinarith [mul_self_nonneg σ]

/-! ### The choice of the scales -/

/-- **Short chords of a regular arc make an acute angle with the velocity at their middle.** -/
theorem exists_pos_window (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1))
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin γ (Icc 0 1) t ≠ 0) (hδ : 0 < δ) :
    ∃ η₀ > 0, ∀ η ∈ Ioc 0 η₀, ∀ t ∈ Icc (4 * δ) (1 - 4 * δ),
      0 ≤ ⟪derivWithin γ (Icc 0 1) t, γ (t + η) - γ (t - η)⟫_ℝ := by
  have hD : ContinuousOn (derivWithin γ (Icc 0 1)) (Icc 0 1) :=
    hγ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)
  obtain ⟨t₀, ht₀, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hD.norm
  have hm : 0 < ‖derivWithin γ (Icc 0 1) t₀‖ := norm_pos_iff.2 (hreg t₀ ht₀)
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hD) _ hm
  refine ⟨min (ρ / 2) δ, lt_min (by positivity) hδ, fun η hη t ht => ?_⟩
  have hη1 : η ≤ ρ / 2 := hη.2.trans (min_le_left _ _)
  have hη2 : η ≤ δ := hη.2.trans (min_le_right _ _)
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpos : ∀ x ∈ Icc (t - η) (t + η),
      0 < ⟪derivWithin γ (Icc 0 1) t, derivWithin γ (Icc 0 1) x⟫_ℝ := by
    intro x hx
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩
    have hd : dist (derivWithin γ (Icc 0 1) x) (derivWithin γ (Icc 0 1) t) <
        ‖derivWithin γ (Icc 0 1) t₀‖ :=
      hρ' x hxI t htI (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hx.1, hx.2])
    have hmt : ‖derivWithin γ (Icc 0 1) t₀‖ ≤ ‖derivWithin γ (Icc 0 1) t‖ :=
      isMinOn_iff.1 hmin t htI
    have h1 : ⟪derivWithin γ (Icc 0 1) t, derivWithin γ (Icc 0 1) x⟫_ℝ =
        ⟪derivWithin γ (Icc 0 1) t, derivWithin γ (Icc 0 1) t⟫_ℝ +
          ⟪derivWithin γ (Icc 0 1) t, derivWithin γ (Icc 0 1) x - derivWithin γ (Icc 0 1) t⟫_ℝ := by
      rw [inner_sub_right]
      ring
    have h2 := abs_real_inner_le_norm (derivWithin γ (Icc 0 1) t)
      (derivWithin γ (Icc 0 1) x - derivWithin γ (Icc 0 1) t)
    have h3 := real_inner_self_eq_norm_mul_norm (derivWithin γ (Icc 0 1) t)
    have h4 : ‖derivWithin γ (Icc 0 1) x - derivWithin γ (Icc 0 1) t‖ <
        ‖derivWithin γ (Icc 0 1) t‖ := by
      rw [← dist_eq_norm]
      exact hd.trans_le hmt
    have h5 : 0 < ‖derivWithin γ (Icc 0 1) t‖ := hm.trans_le hmt
    rw [h1, h3]
    nlinarith [(abs_le.1 h2).1]
  have hmono := strictMonoOn_inner_of_pos (ν := derivWithin γ (Icc 0 1) t) (a := t - η)
    (b := t + η) (by linarith [ht.1]) (by linarith [ht.2]) hγ hpos
  rw [inner_sub_right, sub_nonneg]
  exact (hmono ⟨le_rfl, by linarith [hη.1]⟩ ⟨by linarith [hη.1], le_rfl⟩
    (by linarith [hη.1])).le

/-- An arc whose velocity at the start has a positive component along a direction advances
along this direction near its start. -/
theorem exists_pos_inner_pos_start (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1))
    {ν : EuclideanSpace ℝ (Fin 2)} (h : 0 < ⟪ν, derivWithin γ (Icc 0 1) 0⟫_ℝ) :
    ∃ r > 0, ∀ t ∈ Icc 0 r, 0 < ⟪ν, derivWithin γ (Icc 0 1) t⟫_ℝ := by
  have hD : ContinuousOn (fun t => ⟪ν, derivWithin γ (Icc 0 1) t⟫_ℝ) (Icc 0 1) :=
    continuousOn_const.inner
      (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp))
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hnh : (fun t => ⟪ν, derivWithin γ (Icc 0 1) t⟫_ℝ) ⁻¹' Ioi 0 ∈ 𝓝[Icc 0 1] (0 : ℝ) :=
    (hD 0 h0).preimage_mem_nhdsWithin (Ioi_mem_nhds h)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hnh
  refine ⟨min (r / 2) 1, by positivity, fun t ht =>
    hsub ⟨?_, ht.1, ht.2.trans (min_le_right _ _)⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  linarith [ht.2.trans (min_le_left _ _)]

/-- An arc whose velocity at the end has a positive component along a direction advances along
this direction near its end. -/
theorem exists_pos_inner_pos_finish (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1))
    {ν : EuclideanSpace ℝ (Fin 2)} (h : 0 < ⟪ν, derivWithin γ (Icc 0 1) 1⟫_ℝ) :
    ∃ r > 0, ∀ t ∈ Icc (1 - r) 1, 0 < ⟪ν, derivWithin γ (Icc 0 1) t⟫_ℝ := by
  have hD : ContinuousOn (fun t => ⟪ν, derivWithin γ (Icc 0 1) t⟫_ℝ) (Icc 0 1) :=
    continuousOn_const.inner
      (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp))
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hnh : (fun t => ⟪ν, derivWithin γ (Icc 0 1) t⟫_ℝ) ⁻¹' Ioi 0 ∈ 𝓝[Icc 0 1] (1 : ℝ) :=
    (hD 1 h1).preimage_mem_nhdsWithin (Ioi_mem_nhds h)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hnh
  refine ⟨min (r / 2) 1, by positivity, fun t ht =>
    hsub ⟨?_, by linarith [ht.1, min_le_right (r / 2) 1], ht.2⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
  linarith [ht.1, min_le_left (r / 2) 1]

end Skein.DiscArc
