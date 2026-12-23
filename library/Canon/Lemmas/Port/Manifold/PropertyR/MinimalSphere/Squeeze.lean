import Canon.Lemmas.Port.Notions.FiniteType.HomologySphere.FramedSurgery
import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic
import Canon.Lemmas.Port.Notions.Manifold.Casson.ReciprocalSurgery
import Canon.Lemmas.Port.Notions.Manifold.Oriented
import Canon.Lemmas.Port.Notions.Manifold.SphereOrientation
import Canon.Lemmas.Port.Notions.Manifold.ThreeManifold.EmbeddedSurface
import Canon.Lemmas.Port.Manifold.Surface.Transport
import Canon.Lemmas.Port.Manifold.Surgery.ThinGluing
import Canon.Lemmas.Port.Manifold.TwoComplements

/-!
# Reducing spheres are counted near the new core

A collared sphere that bounds no ball and meets thin solid tori about the new core in the meridian
discs over finitely many points gives a reducing sphere with these marks, both tubes being
squeezed. So a minimal reducing sphere cannot be moved by a diffeomorphism to meet the new core
less often.

## Main results

* `Port.IsSeifertFramedTube.comp_squeeze`
* `Port.PropertyR.SurgerySphere.IsMinimal.card_le`
* `Port.PropertyR.SurgerySphere.IsMinimal.card_le_of_diffeomorph`
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Port

open BorromeanTubes (squeeze squeezeCoord)

/-- Squeezing a tube does not change its Seifert framing: the longitudes are homotopic along the
positive radii. -/
theorem IsSeifertFramedTube.comp_squeeze {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M} {K : Set M} {τ : Circle × ℂ → M}
    (h : IsSeifertFramedTube o K τ) {δ : ℝ} (hδ : 0 < δ) :
    IsSeifertFramedTube o K (τ ∘ fun q : Circle × ℂ => (q.1, squeeze δ q.2)) := by
  obtain ⟨hτ, hl⟩ := h
  have hG : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      fun q : Circle × ℂ => (q.1, squeeze δ q.2) := fun q =>
    SlamDunk.isLocalDiffeomorphAt_prod (SlamDunk.isLocalDiffeomorphAt_circle_id _)
      (BorromeanTubes.isLocalDiffeomorph_squeeze hδ.ne' _)
  have h' := SlamDunk.isOrientedTube_comp hτ hG
    (fun p q e => Prod.ext (congrArg Prod.fst e :)
      (BorromeanTubes.injective_squeeze hδ.ne' (congrArg Prod.snd e :)))
    (solidTorusCoord_squeezeCoord δ) (BorromeanTubes.hasFDerivAt_squeezeCoord _)
    (by rw [BorromeanTubes.det_diagonal]; exact sq_pos_of_pos hδ)
  have hK : coreCircle (τ ∘ fun q : Circle × ℂ => (q.1, squeeze δ q.2)) = K := by
    simp only [coreCircle, comp_apply, BorromeanTubes.squeeze_zero, hτ.range_core]
  rw [hK] at h'
  refine ⟨h', hl.of_homotopic ?_⟩
  set s : ℝ := δ * (√2)⁻¹
  have hs : squeeze δ 1 = (s : ℂ) := by
    simp [squeeze, s, OpenPartialHomeomorph.univUnitBall_apply, one_add_one_eq_two]
  have hpos : ∀ t : unitInterval, (((1 - t : ℝ) + t * s : ℝ) : ℂ) ≠ 0 := fun t => by
    have h2 : 0 < s := by positivity
    rw [Complex.ofReal_ne_zero]
    intro h0; rcases t.2.2.eq_or_lt with h1 | h1
    · rw [h1] at h0; linarith
    · nlinarith [mul_nonneg t.2.1 h2.le]
  refine ⟨{
    toFun := fun q => ⟨τ (q.2, (((1 - q.1 : ℝ) + q.1 * s : ℝ) : ℂ)), hτ.notMem (hpos q.1)⟩
    continuous_toFun := (hτ.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _
    map_zero_left := fun z => Subtype.ext (by simp [IsOrientedTube.longitude])
    map_one_left := fun z => Subtype.ext (by simp [IsOrientedTube.longitude, hs]) }⟩

end Port
