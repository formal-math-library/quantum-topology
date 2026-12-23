/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.AngleBandGerm
import Canon.Lemmas.QuantumTrace.Unique.DiagramCurl
import Canon.Lemmas.QuantumTrace.Unique.HeightWindow
import Canon.Lemmas.Skein.Wall.CurlIsCurl
import Canon.Lemmas.Skein.Wall.ThinIsotopic
import Canon.Lemmas.Skein.Wall.TwistWindow

/-!
# Twist data over a diagram with a curl

A germ of a tangle which coincides with the angle bands over a diagram away from a window of one
of its curves and which, along the window, is the vertical ribbon over the curl of a chart of
the window, is, near its cores, a system of angle bands again: over the diagram in which the
curve follows the curl along the window, with the heights lifted along the curl.  These are
twist data over the new diagram, with the same angles: the full turn which the curl has taken up
is no longer counted.

## Main results

* `Skein.exists_curlHeights`: the heights over the diagram with the curl, and the coincidence
  of the germ with the angle bands over it near the cores.
* `Skein.IsTwistData.exists_curlDiagram`: the twist data over the diagram with the curl, whose
  angle bands have thin bands isotopic to those of the germ.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {n m : ℕ}
  {lam : Surface.IdealTriangulation S F E}

/-! ### Angle bands at a time -/

/-- Where the angle vanishes, the band is vertical over its curve. -/
private theorem angleBand_of_angle_eq_zero (f₀ : F) (Y : ℝ → Fin 3 → ℝ) (H : ℝ → ℝ) {Φ : ℝ → ℝ}
    {τ : ℝ} (hΦ : Φ τ = 0) (t : ℝ) :
    angleBand lam f₀ Y H Φ (τ, t) = (lam.arcCurve f₀ (fun _ => Y τ) 0, H τ + t) := by
  simp [angleBand, angleShadow, hΦ]

/-- The band at a time depends on the curve near this time only. -/
private theorem angleBand_congr (f₀ : F) {Y Y' : ℝ → Fin 3 → ℝ} {H H' : ℝ → ℝ} (Φ : ℝ → ℝ)
    {τ : ℝ} (hY : Y' =ᶠ[𝓝 τ] Y) (hH : H' τ = H τ) (t : ℝ) :
    angleBand lam f₀ Y' H' Φ (τ, t) = angleBand lam f₀ Y H Φ (τ, t) := by
  simp only [angleBand, angleShadow, hY.eq_of_nhds, hY.deriv_eq, hH]

/-- The band over a closed curve with periodic heights and an angle which makes full turns over
a period has the period `1`. -/
private theorem angleBand_add_int (f₀ : F) {Y : ℝ → Fin 3 → ℝ} {H Φ : ℝ → ℝ} {K : ℤ}
    (hY : ∀ τ, Y (τ + 1) = Y τ) (hH : ∀ τ, H (τ + 1) = H τ)
    (hΦ : ∀ τ, Φ (τ + 1) = Φ τ + K * (2 * Real.pi)) (τ t : ℝ) (z : ℤ) :
    angleBand lam f₀ Y H Φ (τ + z, t) = angleBand lam f₀ Y H Φ (τ, t) := by
  have hper : Function.Periodic (fun τ => angleBand lam f₀ Y H Φ (τ, t)) 1 := fun τ =>
    angleBand_add_one lam f₀ hY hH hΦ τ t
  simpa using hper.int_mul z τ

/-- The band over the curl of a chart of a window: where the angle vanishes and the curve is at
the point of the curl, the band is the vertical segment of the fibre chart over this point. -/
private theorem angleBand_curl {f₀ : F} {κ : ℝ × ℝ → Fin 3 → ℝ}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    (hψκ : ∀ u ∈ Icc (-3 : ℝ) 3, ∀ v ∈ Icc (-2 : ℝ) 2, ∀ z : ℝ,
      ψ !₂[u, v, z] = (lam.arcCurve f₀ (fun _ => κ (u, v)) 0, z))
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {Y : ℝ → Fin 3 → ℝ} {H Φ : ℝ → ℝ} {τ u z : ℝ} (hu : |u| ≤ 3)
    (hY : Y τ = κ (KRel.curlFst u, ε * KRel.curlSnd u)) (hΦ : Φ τ = 0) (hH : H τ = z) (t : ℝ) :
    angleBand lam f₀ Y H Φ (τ, t) = ψ !₂[KRel.curlFst u, ε * KRel.curlSnd u, z + t] := by
  have h1 : |KRel.curlFst u| ≤ 3 := by
    by_cases h : |u| ≤ 2
    · exact (KRel.abs_curlFst_le h).trans (by norm_num)
    · rwa [KRel.curlFst_of_le_abs (by linarith [not_le.1 h])]
  have h2 : |ε * KRel.curlSnd u| ≤ 2 := by
    have hε1 : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
    rw [abs_mul, hε1, one_mul]
    exact (KRel.abs_curlSnd_le u).trans (by norm_num)
  rw [hψκ _ (abs_le.1 h1) _ (abs_le.1 h2), angleBand_of_angle_eq_zero f₀ Y H hΦ, hY, hH]

/-- The band of a curve of a diagram, for all curves at once. -/
private theorem elim_angleBands (lam : Surface.IdealTriangulation S F E) (g : Fin n → F)
    (y : Fin n → ℝ → Fin 3 → ℝ) (f : Fin m → F) (x : Fin m → ℝ → Fin 3 → ℝ)
    (ηc φc : Fin n → ℝ → ℝ) (ηa φa : Fin m → ℝ → ℝ) (k : Fin n ⊕ Fin m) :
    Sum.elim (loopAngleBands lam g y ηc φc) (arcAngleBands lam f x ηa φa) k =
      angleBand lam (diagramFace g f k) (diagramCurve y x k) (diagramHeight ηc ηa k)
        (Sum.elim φc φa k) := by
  rcases k with i | j <;> rfl

/-- A time of the inner window is a parameter of the chart. -/
private theorem exists_window_param {s₀ ℓ s' : ℝ} (hℓ : 0 < ℓ)
    (hs' : s' ∈ Icc (s₀ - 2 * ℓ) (s₀ + 2 * ℓ)) : ∃ u : ℝ, |u| ≤ 2 ∧ s' = s₀ + ℓ * u := by
  refine ⟨(s' - s₀) / ℓ, ?_, ?_⟩
  · rw [abs_le, le_div_iff₀ hℓ, div_le_iff₀ hℓ]
    exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  · field_simp
    ring

/-! ### The germ over the diagram with the curl -/

variable {g : Fin n → F} {y : Fin n → ℝ → Fin 3 → ℝ} {f : Fin m → F}
  {x : Fin m → ℝ → Fin 3 → ℝ} {ηc φc : Fin n → ℝ → ℝ} {ηa φa : Fin m → ℝ → ℝ}

/-- **The heights over a diagram with a curl.**  Let a system of bands `c₂`, `a₂` coincide with
the angle bands over a diagram, with the heights `ηc`, `ηa`, at the parameters off the inner
window `[s₀ - 2 ℓ, s₀ + 2 ℓ]` of the curve `k₀`, and let it be, along the window
`τ = s₀ + ℓ u`, `|u| ≤ 3`, the vertical ribbon over the curl of a fibre chart `ψ` which is
vertical over the map `κ` of the plane to the plane of barycentric coordinates, at the heights
`η (s₀ + ℓ curlFst u) + curlHeight η₀ u`; the angles vanish along the window.  Let `y'`, `x'` be
the curves of the diagram, except that the curve `k₀` follows the image under `κ` of the curl
along the window and is unchanged near the times off the inner window.  Then there are smooth
heights over the new curves, periodic over the closed ones, such that near the cores the bands
`c₂`, `a₂` are the angle bands over the new curves with these heights and the same angles. -/
theorem exists_curlHeights {kc : Fin n → ℤ} (hηc : ∀ i, ContDiff ℝ ∞ (ηc i))
    (hηc1 : ∀ i τ, ηc i (τ + 1) = ηc i τ) (hηa : ∀ j, ContDiff ℝ ∞ (ηa j))
    (hφc1 : ∀ i τ, φc i (τ + 1) = φc i τ + kc i * (2 * Real.pi))
    {κ : ℝ × ℝ → Fin 3 → ℝ} {k₀ : Fin n ⊕ Fin m} {s₀ ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ8 : 8 * ℓ < 1)
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    (hψκ : ∀ u ∈ Icc (-3 : ℝ) 3, ∀ v ∈ Icc (-2 : ℝ) 2, ∀ z : ℝ,
      ψ !₂[u, v, z] = (lam.arcCurve (diagramFace g f k₀) (fun _ => κ (u, v)) 0, z))
    {ε η₀ τ₂ : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hw : ∀ u ∈ Icc (-3 : ℝ) 3, Sum.elim φc φa k₀ (s₀ + ℓ * u) = 0)
    {c₂ : Fin n → ℝ × ℝ → S × ℝ} {a₂ : Fin m → ℝ × ℝ → S × ℝ}
    (hper : ∀ i s t, c₂ i (s + 1, t) = c₂ i (s, t))
    (hoff₂ : KRel.EqOffArc c₂ (loopAngleBands lam g y ηc φc) a₂ (arcAngleBands lam f x ηa φa)
      k₀ (s₀ - 2 * ℓ) (s₀ + 2 * ℓ))
    (hwin₂ : ∀ u ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ τ₂ → Sum.elim c₂ a₂ k₀ (s₀ + ℓ * u, t) =
      ψ !₂[KRel.curlFst u, ε * KRel.curlSnd u,
        diagramHeight ηc ηa k₀ (s₀ + ℓ * KRel.curlFst u) + KRel.curlHeight η₀ u + t])
    {y' : Fin n → ℝ → Fin 3 → ℝ} {x' : Fin m → ℝ → Fin 3 → ℝ}
    (hy'1 : ∀ i τ, y' i (τ + 1) = y' i τ)
    (hne : ∀ k, k ≠ k₀ → diagramCurve y' x' k = diagramCurve y x k)
    (hoff : ∀ τ ∈ KRel.coreDom (n := n) (m := m) k₀,
      (¬∃ s' ∈ Icc (s₀ - 2 * ℓ) (s₀ + 2 * ℓ), KRel.SameParam k₀ k₀ τ s') →
        diagramCurve y' x' k₀ =ᶠ[𝓝 τ] diagramCurve y x k₀)
    (hwin : ∀ u ∈ Icc (-3 : ℝ) 3, diagramCurve y' x' k₀ (s₀ + ℓ * u) =
      κ (KRel.curlFst u, ε * KRel.curlSnd u)) :
    ∃ (ηc' : Fin n → ℝ → ℝ) (ηa' : Fin m → ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (ηc' i)) ∧
      (∀ i τ, ηc' i (τ + 1) = ηc' i τ) ∧ (∀ j, ContDiff ℝ ∞ (ηa' j)) ∧
      ∀ k, ∀ s ∈ KRel.coreDom (n := n) (m := m) k, ∀ t, |t| ≤ τ₂ →
        Sum.elim (loopAngleBands lam g y' ηc' φc) (arcAngleBands lam f x' ηa' φa) k (s, t) =
          Sum.elim c₂ a₂ k (s, t) := by
  have hH : ContDiff ℝ ∞ (diagramHeight ηc ηa k₀) := by
    rcases k₀ with i | j
    · exact hηc i
    · exact hηa j
  obtain ⟨ηc', ηa', h1, h2, h3, hH1, hH2⟩ := exists_heights_add_window hηc hηc1 hηa k₀
    (b := fun u => diagramHeight ηc ηa k₀ (s₀ + ℓ * KRel.curlFst u) -
      diagramHeight ηc ηa k₀ (s₀ + ℓ * u) + KRel.curlHeight η₀ u)
    (((hH.comp (contDiff_const.add (contDiff_const.mul KRel.contDiff_curlFst))).sub
      (hH.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))).add
      (KRel.contDiff_curlHeight η₀)) (s₀ := s₀) (d := 0) hℓ (by linarith) fun u hu => by
      rw [sub_zero] at hu
      rw [KRel.curlFst_of_le_abs (by linarith), KRel.curlHeight_of_le_abs η₀ hu, sub_self,
        add_zero]
  refine ⟨ηc', ηa', h1, h2, h3, fun k s hs t ht => ?_⟩
  rw [elim_angleBands]
  by_cases hon : ∃ u ∈ Icc ((0 : ℝ) - 3) (0 + 3), KRel.SameParam k k₀ s (s₀ + ℓ * u)
  · obtain ⟨u, hu, rfl, hsu⟩ := hon
    have hu3 : u ∈ Icc (-3 : ℝ) 3 := by simpa using hu
    have key : angleBand lam (diagramFace g f k) (diagramCurve y' x' k)
        (diagramHeight ηc' ηa' k) (Sum.elim φc φa k) (s₀ + ℓ * u, t) =
        Sum.elim c₂ a₂ k (s₀ + ℓ * u, t) :=
      (angleBand_curl hψκ hε (abs_le.2 hu3) (hwin u hu3) (hw u hu3)
        ((hH1 u hu).trans (by ring)) t).trans (hwin₂ u hu3 t ht).symm
    rcases hsu with rfl | ⟨hleft, z, hz⟩
    · exact key
    · rcases k with i | j
      · have hcper : c₂ i (s + z, t) = c₂ i (s, t) := by
          have hp : Function.Periodic (fun s => c₂ i (s, t)) 1 := fun s => hper i s t
          simpa using hp.int_mul z s
        rw [hz] at key
        exact ((angleBand_add_int (g i) (hy'1 i) (h2 i) (hφc1 i) s t z).symm.trans key).trans
          hcper
      · simp at hleft
  · have hon' : ¬∃ s' ∈ Icc (s₀ - 2 * ℓ) (s₀ + 2 * ℓ), KRel.SameParam k k₀ s s' := by
      rintro ⟨s', hs', hsame⟩
      obtain ⟨u, hu2, rfl⟩ := exists_window_param hℓ hs'
      exact hon ⟨u, ⟨by linarith [(abs_le.1 hu2).1], by linarith [(abs_le.1 hu2).2]⟩, hsame⟩
    have hY : diagramCurve y' x' k =ᶠ[𝓝 s] diagramCurve y x k := by
      by_cases hk : k = k₀
      · subst hk
        exact hoff s hs hon'
      · rw [hne k hk]
    rw [angleBand_congr _ _ hY (hH2 k s hon) t, ← elim_angleBands]
    exact (hoff₂ k s hs hon' t).symm

/-! ### The twist data over the diagram with the curl -/

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}

/-- **The diagram with the curl.**  Let a germ of a tangle coincide with the angle bands of
twist data over a diagram at the parameters off the inner window of a window chart of the curve
`k₀`, and let it be, along the window, the vertical ribbon over the curl of a fibre chart which
is vertical over the window chart, at the heights `η (s₀ + ℓ curlFst u) + curlHeight η₀ u`; the
angles vanish along the window.  Then the germ has thin bands isotopic to those of the angle
bands of twist data, with the same angles and the same numbers of full turns, over a new
diagram: the curve `k₀` follows the curl along the window. -/
theorem IsTwistData.exists_curlDiagram [Subsingleton F] (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    {φc₂ : Fin n → ℝ → ℝ} {φa₂ : Fin m → ℝ → ℝ} {kc' : Fin n → ℤ} {ka' : Fin m → ℤ}
    (hT₂ : IsTwistData lam g y f x ηc ηa φc₂ φa₂ kc' ka')
    {κ : ℝ × ℝ → Fin 3 → ℝ} {k₀ : Fin n ⊕ Fin m} {s₀ ℓ : ℝ}
    (hκ : IsWindowChart y x κ k₀ s₀ ℓ)
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    (hψκ : ∀ u ∈ Icc (-3 : ℝ) 3, ∀ v ∈ Icc (-2 : ℝ) 2, ∀ z : ℝ,
      ψ !₂[u, v, z] = (lam.arcCurve (diagramFace g f k₀) (fun _ => κ (u, v)) 0, z))
    {ε η₀ τ₂ : ℝ} (hε : ε = 1 ∨ ε = -1) (hτ₂ : 0 < τ₂)
    (hw₂ : ∀ u ∈ Icc (-3 : ℝ) 3, Sum.elim φc₂ φa₂ k₀ (s₀ + ℓ * u) = 0)
    {c₂ : Fin n → ℝ × ℝ → S × ℝ} {a₂ : Fin m → ℝ × ℝ → S × ℝ}
    (hg₂ : KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary S) c₂ a₂)
    (hoff₂ : KRel.EqOffArc c₂ (loopAngleBands lam g y ηc φc₂) a₂
      (arcAngleBands lam f x ηa φa₂) k₀ (s₀ - 2 * ℓ) (s₀ + 2 * ℓ))
    (hwin₂ : ∀ u ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ τ₂ → Sum.elim c₂ a₂ k₀ (s₀ + ℓ * u, t) =
      ψ !₂[KRel.curlFst u, ε * KRel.curlSnd u,
        diagramHeight ηc ηa k₀ (s₀ + ℓ * KRel.curlFst u) + KRel.curlHeight η₀ u + t]) :
    ∃ (y' : Fin n → ℝ → Fin 3 → ℝ) (x' : Fin m → ℝ → Fin 3 → ℝ) (ηc' : Fin n → ℝ → ℝ)
      (ηa' : Fin m → ℝ → ℝ),
      IsTwistData lam g y' f x' ηc' ηa' φc₂ φa₂ kc' ka' ∧
      KRel.ThinIsotopic (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ c₂ (loopAngleBands lam g y' ηc' φc₂) a₂
        (arcAngleBands lam f x' ηa' φa₂) := by
  obtain ⟨y', x', hd', hne, hoff, hwin⟩ := hκ.exists_curl hT₂.isTangleDiagram hε
  obtain ⟨ηc', ηa', h1, h2, h3, hnear⟩ := exists_curlHeights hT₂.contDiff_loopHeight
    hT₂.loopHeight_add_one hT₂.contDiff_arcHeight hT₂.loopAngle_add_one hκ.pos_scale
    (by linarith [hκ.window.1, hκ.window.2]) hψκ hε hw₂ hg₂.closed.2.1 hoff₂ hwin₂
    (fun i => (hd'.isFaceLoop i).periodic) hne (fun τ _ => hoff τ) hwin
  have hc : ∀ i τ, c₂ i (τ, 0) = (lam.arcCurve (g i) (y' i) τ, ηc' i τ) := fun i τ => by
    rw [← show _ = c₂ i (τ, 0) from hnear (Sum.inl i) τ (mem_univ τ) 0 (by simpa using hτ₂.le)]
    simp [loopAngleBands, angleBand, angleShadow, Surface.IdealTriangulation.arcCurve,
      Surface.IdealRealization.faceCurve]
  have ha : ∀ j, ∀ τ ∈ Icc (0 : ℝ) 1, a₂ j (τ, 0) = (lam.arcCurve (f j) (x' j) τ, ηa' j τ) :=
    fun j τ hτ => by
      rw [← show _ = a₂ j (τ, 0) from hnear (Sum.inr j) τ hτ 0 (by simpa using hτ₂.le)]
      simp [arcAngleBands, angleBand, angleShadow, Surface.IdealTriangulation.arcCurve,
        Surface.IdealRealization.faceCurve]
  exact ⟨y', x', ηc', ηa', IsTwistData.of_isTangleGerm h hside hd' hg₂ hc ha h1 h2 h3
    hT₂.contDiff_loopAngle hT₂.loopAngle_add_one hT₂.contDiff_arcAngle hT₂.arcAngle_ends,
    KRel.thinIsotopic_of_eq_near hτ₂ hnear⟩

end Skein
