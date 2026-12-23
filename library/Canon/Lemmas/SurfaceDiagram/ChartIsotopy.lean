/-
Link diagrams on a surface: isotopies of the plane implanted in a chart.
-/
import Canon.Lemmas.SurfaceDiagram.Image
import Canon.Lemmas.PlaneIsotopy.Implant

/-!
# Isotopies supported in a chart

An isotopy of the plane that is the identity outside a compact subset of the image of a smooth
plane chart of the surface is implanted in the surface
(`PlaneIsotopy.exists_isotopy_of_chart`).  Its time-one map is a diffeomorphism of the surface,
supported in the chart, which fixes the marked points, because these lie on the boundary, and
carries every link diagram to an isotopic one.

## Main results

* `Skein.SurfaceDiagram.exists_diffeomorph_of_chart`: the diffeomorphism of the surface given by
  an isotopy of the plane supported in a chart.
* `Skein.SurfaceDiagram.IsSurgery.exists_isotopic_of_chart`: moving the picture of a surgery by
  such an isotopy gives an isotopic diagram.
* `Skein.SurfaceDiagram.IsCrossingChart.exists_diffeomorph_isImage_self`: an isotopy of the plane
  preserving the signs of the two coordinates, implanted in a crossing chart, preserves the
  diagram.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

namespace SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}
  [T2Space F]

/-- An isotopy of the plane supported in a compact subset of the image of a smooth plane chart
gives a diffeomorphism of the surface, supported in the chart, which carries every link diagram
to an isotopic one. -/
theorem exists_diffeomorph_of_chart [IsManifold (𝓡∂ 2) ∞ F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) (hKe : K ⊆ e.target)
    (G : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯
      (ℝ × EuclideanSpace ℝ (Fin 2)))
    (hG1 : ∀ q, (G q).1 = q.1) (hG0 : ∀ x, G (0, x) = (0, x))
    (hGK : ∀ t, ∀ x ∉ K, G (t, x) = (t, x)) :
    ∃ φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F, (∀ b ∈ B, φ b = b) ∧
      (∀ D D' : SurfaceDiagram B, IsImage φ D D' → D.IsotopicB D') ∧
      (∀ q ∉ e.source, φ q = q) ∧ (∀ q ∈ e.source, φ q ∈ e.source ∧ e (φ q) = (G (1, e q)).2) ∧
      ∀ q ∉ e.source, ∀ᶠ x in 𝓝 q, φ x = x := by
  obtain ⟨Φ, hΦ1, hΦ0, hΦo, hΦi⟩ :=
    PlaneIsotopy.exists_isotopy_of_chart e he.1 he.2 hK hKe G hG1 hG0 hGK
  have hBs : ∀ b ∈ B, b ∉ e.source := fun b hb hbs =>
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint b).1
      (isInteriorPoint_of_isSmoothChart he hbs) (hB hb)
  have hΦB : ∀ t, ∀ b ∈ B, Φ (t, b) = (t, b) := fun t b hb => hΦo t b (hBs b hb)
  have hφo : ∀ q ∉ e.source, timeDiffeo Φ hΦ1 1 q = q := fun q hq => by
    rw [timeDiffeo_apply, hΦo 1 q hq]
  have hφi : ∀ q ∈ e.source, timeDiffeo Φ hΦ1 1 q ∈ e.source ∧
      e (timeDiffeo Φ hΦ1 1 q) = (G (1, e q)).2 := fun q hq => by
    rw [timeDiffeo_apply]
    exact hΦi 1 q hq
  refine ⟨timeDiffeo Φ hΦ1 1, fun b hb => hφo b (hBs b hb),
    fun D D' h => IsImage.isotopic Φ hΦ1 hΦ0 hΦB h, hφo, hφi, fun q hq => ?_⟩
  have hKc : IsClosed (e.symm '' K) :=
    (hK.image_of_continuousOn (e.continuousOn_symm.mono hKe)).isClosed
  have hqK : q ∉ e.symm '' K := by
    rintro ⟨x, hx, rfl⟩
    exact hq (e.map_target (hKe hx))
  filter_upwards [hKc.isOpen_compl.mem_nhds hqK] with x hx
  by_cases hxs : x ∈ e.source
  · obtain ⟨h1, h2⟩ := hφi x hxs
    have hxK : e x ∉ K := fun h => hx ⟨e x, h, e.left_inv hxs⟩
    rw [hGK 1 _ hxK] at h2
    exact e.injOn h1 hxs h2
  · exact hφo x hxs

/-- The time-one map of an isotopy of the plane is injective. -/
theorem injective_snd_apply_one
    (G : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯
      (ℝ × EuclideanSpace ℝ (Fin 2)))
    (hG1 : ∀ q, (G q).1 = q.1) : Function.Injective fun x => (G (1, x)).2 := by
  intro x y hxy
  have h : G (1, x) = G (1, y) := Prod.ext ((hG1 (1, x)).trans (hG1 (1, y)).symm) hxy
  exact (Prod.ext_iff.1 (G.injective h)).2

/-- Moving the picture of a surgery by an isotopy of the plane supported in a compact subset of
the image of the chart gives an isotopic link diagram. -/
theorem IsSurgery.exists_isotopic_of_chart [IsManifold (𝓡∂ 2) ∞ F] (hB : B ⊆ (𝓡∂ 2).boundary F)
    {D D₁ : SurfaceDiagram B} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (he : IsSmoothChart (𝓡 2) e) {P : Set (EuclideanSpace ℝ (Fin 2))} (hs : IsSurgery D D₁ e P)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) (hKe : K ⊆ e.target)
    (G : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯
      (ℝ × EuclideanSpace ℝ (Fin 2)))
    (hG1 : ∀ q, (G q).1 = q.1) (hG0 : ∀ x, G (0, x) = (0, x))
    (hGK : ∀ t, ∀ x ∉ K, G (t, x) = (t, x)) :
    ∃ D₂ : SurfaceDiagram B, D₁.IsotopicB D₂ ∧
      IsSurgery D D₂ e ((fun x => (G (1, x)).2) '' P) := by
  obtain ⟨φ, hφB, hφiso, hφo, hφi, hφev⟩ :=
    exists_diffeomorph_of_chart hB he hK hKe G hG1 hG0 hGK
  obtain ⟨D₂, him⟩ := exists_isImage φ hφB D₁
  have hmem : ∀ q, q ∈ D₂.carrier ↔ φ.symm q ∈ D₁.carrier := by
    intro q
    rw [← him.1]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [φ.symm_apply_apply]
    · intro h
      exact ⟨φ.symm q, h, φ.apply_symm_apply q⟩
  refine ⟨D₂, hφiso D₁ D₂ him, fun q hq => ?_, fun q hq => ?_⟩
  · -- inside the chart
    have hq' : φ.symm q ∈ e.source := by
      by_contra h
      have h' := hφo _ h
      rw [φ.apply_symm_apply] at h'
      exact h (h' ▸ hq)
    obtain ⟨-, h2⟩ := hφi _ hq'
    rw [φ.apply_symm_apply] at h2
    refine ⟨?_, ?_⟩
    · rw [hmem, (hs.1 _ hq').1, h2]
      exact ((injective_snd_apply_one G hG1).mem_set_image).symm
    · have h3 := (hs.1 _ hq').2
      have h4 : D₂.mark (φ (φ.symm q)) =
          ((fun x => x ∈ (∅ : Set F) : F → Prop) : Filter.Germ (𝓝 (φ (φ.symm q))) Prop) :=
        (him.mark_iff φ.toHomeomorph (φ.symm q) ∅).2 h3
      exact (mark_congr D₂ (φ.apply_symm_apply q) _).1 h4
  · -- outside the chart
    have hq' : φ.symm q = q := by
      conv_lhs => rw [← hφo q hq]
      exact φ.symm_apply_apply q
    refine ⟨by rw [hmem, hq', (hs.2 q hq).1], ?_⟩
    rw [← (hs.2 q hq).2]
    obtain ⟨N, hN⟩ := exists_germ_eq (D₁.mark q)
    rw [hN]
    have h5 : D₁.mark q = ((fun x => φ x ∈ N : F → Prop) : Filter.Germ (𝓝 q) Prop) := by
      rw [hN, germ_eq_iff]
      filter_upwards [hφev q hq] with x hx
      rw [hx]
    have h6 := (him.mark_iff φ.toHomeomorph q N).2 h5
    exact (mark_congr D₂ (hφo q hq) _).1 h6

/-- An isotopy of the plane that preserves the signs of the two coordinates, supported in a
compact subset of the image of a crossing chart, gives a diffeomorphism of the surface that
preserves the diagram. -/
theorem IsCrossingChart.exists_diffeomorph_isImage_self [IsManifold (𝓡∂ 2) ∞ F]
    (hB : B ⊆ (𝓡∂ 2).boundary F)
    {D : SurfaceDiagram B} {p : F} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (h : IsCrossingChart D p e)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) (hKe : K ⊆ e.target)
    (G : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯
      (ℝ × EuclideanSpace ℝ (Fin 2)))
    (hG1 : ∀ q, (G q).1 = q.1) (hG0 : ∀ x, G (0, x) = (0, x))
    (hGK : ∀ t, ∀ x ∉ K, G (t, x) = (t, x))
    (hsign : ∀ x, ∀ i : Fin 2, SignType.sign ((G (1, x)).2 i) = SignType.sign (x i)) :
    ∃ φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F, (∀ b ∈ B, φ b = b) ∧
      (∀ D₁ D₁' : SurfaceDiagram B, IsImage φ D₁ D₁' → D₁.IsotopicB D₁') ∧
      IsImage φ D D ∧ φ p = p ∧
      (∀ q ∈ e.source, φ q ∈ e.source ∧ e (φ q) = (G (1, e q)).2) := by
  obtain ⟨φ, hφB, hφiso, hφo, hφi, hφev⟩ :=
    exists_diffeomorph_of_chart hB h.isSmoothChart hK hKe G hG1 hG0 hGK
  have hzero : ∀ x (i : Fin 2), (G (1, x)).2 i = 0 ↔ x i = 0 := fun x i => by
    rw [← sign_eq_zero_iff, hsign, sign_eq_zero_iff]
  have hp : φ p = p := by
    obtain ⟨h1, h2⟩ := hφi p h.mem_source
    refine e.injOn h1 h.mem_source ?_
    rw [h2, h.map_eq_zero]
    ext i
    exact (hzero 0 i).2 rfl
  have hcar : ∀ q, φ q ∈ D.carrier ↔ q ∈ D.carrier := by
    intro q
    by_cases hq : q ∈ e.source
    · obtain ⟨h1, h2⟩ := hφi q hq
      rw [h.mem_iff q hq, h.mem_iff _ h1, h2, hzero, hzero]
    · rw [hφo q hq]
  refine ⟨φ, hφB, hφiso, ⟨?_, ?_⟩, hp, hφi⟩
  · ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hcar x).2 hx
    · intro hq
      refine ⟨φ.symm q, ?_, φ.apply_symm_apply q⟩
      rw [← hcar, φ.apply_symm_apply]
      exact hq
  · intro q N hN
    by_cases hq : q ∈ e.source
    · by_cases hqp : q = p
      · subst hqp
        rw [mark_congr D hp] at hN
        rw [h.mark_eq] at hN ⊢
        rw [germ_eq_iff] at hN ⊢
        have hc : Filter.Tendsto φ (𝓝 q) (𝓝 q) := by
          have := φ.continuous.continuousAt (x := q)
          rwa [ContinuousAt, hp] at this
        filter_upwards [hc.eventually hN, e.open_source.mem_nhds hq] with x hx hxs
        obtain ⟨h1, h2⟩ := hφi x hxs
        rw [← hx, h2, ← sign_eq_one_iff, ← sign_eq_one_iff, sign_mul, sign_mul, hsign, hsign]
      · obtain ⟨h1, h2⟩ := hφi q hq
        have hne : φ q ≠ p := fun h' => hqp (φ.injective (h'.trans hp.symm))
        rw [h.mark_eq_false h1 hne, germ_eq_iff] at hN
        rw [h.mark_eq_false hq hqp, germ_eq_iff]
        filter_upwards [(φ.continuous.continuousAt (x := q)).eventually hN] with x hx
        exact hx
    · rw [mark_congr D (hφo q hq)] at hN
      rw [hN, germ_eq_iff]
      filter_upwards [hφev q hq] with x hx
      rw [hx]

end SurfaceDiagram

end Skein
