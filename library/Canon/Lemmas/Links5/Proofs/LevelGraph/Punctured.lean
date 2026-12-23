/-
The meridional surface of a sphere level.
-/
import Canon.Lemmas.Links5.Proofs.LevelGraph.Levels
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Models.Published5.LevelOfTube

/-!
# The meridional surface of a sphere level

A collared sphere in a closed 3-manifold that meets a tube in meridian discs leaves a meridional
surface in every space that is identified with the exterior of the tube.

## Main results

* `Links5.LevelGraph.isPunctured_pullSurface`: the meridional surface.
* `Links5.LevelGraph.IsPunctured.upperSide`: its coorientation.
-/

open Set Topology
open Canon.SpherePair (Gluing SphereLevel)
open Published5 (IsTube MeridionalSurface)
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

noncomputable section

namespace Links5.LevelGraph

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {f : Circle × ℂ → M}

/-- The sphere crosses the tube of radius one half in meridian discs. -/
theorem crosses_side (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) (L : SphereLevel f) :
    IsTube.Crosses (halfTube f) 2 L.side := by
  rintro ⟨z, w⟩ hw h0
  have hn : ∀ w : ℂ, ‖w‖ < 2 → ‖w / 2‖ ≤ 1 := fun w hw => by
    rw [norm_div, Complex.norm_ofNat]
    linarith
  have hz : z ∈ L.points := (L.tube_mem_iff z (w / 2) (hn w hw)).1 h0
  obtain ⟨a, rfl⟩ := Circle.exp_surjective z
  refine ⟨((L.crossingSign (Circle.exp a) : ℤ) : ℝ), by simp, ?_⟩
  have hshift : Filter.Tendsto (fun s => a + s) (𝓝 0) (𝓝 a) :=
    (continuous_const.add continuous_id).tendsto' _ _ (add_zero a)
  filter_upwards [hshift.eventually (L.eventually_pos_iff hf hz rfl), eventually_exp_mem_iff _ hz]
    with s hs hs' w hw
  have h1 := hs (w / 2) (hn w hw)
  have h2 := (L.tube_mem_iff _ _ (hn w hw)).trans hs'
  rw [add_sub_cancel_left] at h1
  show SignType.sign (L.side (f (Circle.exp a * Circle.exp s, w / 2))) = _
  rw [← Circle.exp_add]
  set c := ((L.crossingSign (Circle.exp a) : ℤ) : ℝ) with hc
  have hc0 : c ≠ 0 := by simp [hc]
  rcases lt_trichotomy (c * s) 0 with h | h | h
  · rw [sign_neg h, sign_neg]
    refine lt_of_le_of_ne (not_lt.1 fun h3 => ?_) fun h3 => ?_
    · exact absurd (h1.1 h3) h.not_gt
    · rw [h2.1 h3, mul_zero] at h
      exact lt_irrefl 0 h
  · rw [h, h2.2 ((mul_eq_zero.1 h).resolve_left hc0)]
  · rw [sign_pos h, sign_pos (h1.2 h)]

/-- The height is continuous near the sphere. -/
theorem continuousAt_side (L : SphereLevel f) :
    ∀ᶠ x in 𝓝ˢ {x | L.side x = 0}, ContinuousAt L.side x :=
  Filter.mem_of_superset (L.collar_isOpenEmbedding.isOpen_range.mem_nhdsSet.2 fun _ hx =>
    L.mem_range_of_side_eq_zero hx) fun _ hx => (L.contMDiffAt_side hx).continuousAt

/-- The sphere is the set of zeros of the height. -/
theorem setOf_side_eq_zero (L : SphereLevel f) :
    {x | L.side x = 0} = range fun y => L.collar (y, 0) :=
  ext L.side_eq_zero_iff

/-- The meridional surface in the exterior of the tube. -/
def levelSurface [T2Space M] [CompactSpace M] (hf : IsOpenEmbedding f)
    (hf' : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) (L : SphereLevel f) :
    MeridionalSurface (halfTube f) (IsTube.Exterior (halfTube f)) :=
  MeridionalSurface.ofLevel .of_chartedSpace (isOpenEmbedding_halfTube hf) (h := L.side) (by
      rw [setOf_side_eq_zero]
      exact TopManifold.isProperSubmanifold_of_bicollar (k := 2) L.collar_isOpenEmbedding
        L.isClosed_middle)
    ((Homeomorph.setCongr (setOf_side_eq_zero L)).trans (L.collar_isOpenEmbedding.isEmbedding.comp
      (isEmbedding_prodMkLeft 0)).toHomeomorph.symm)
    (by
      obtain ⟨z, hz⟩ := Finset.card_pos.1 (zero_lt_one.trans L.one_lt_card_points)
      exact ⟨z, (L.tube_mem_iff z _ (by simp)).2 hz⟩)
    (crosses_side hf' L)

variable {Y : Type*} [TopologicalSpace Y] {ν : Circle × ℂ → M}

/-- A meridional surface seen in a homeomorphic space. -/
def pullSurface (φ : X ≃ₜ Y) (P : MeridionalSurface ν Y) : MeridionalSurface ν X where
  isClosedManifold := P.isClosedManifold
  isOpenEmbedding := P.isOpenEmbedding
  exterior := φ.trans P.exterior
  surface := φ ⁻¹' P.surface
  isProperSubmanifold := by
    have h := P.isProperSubmanifold.image_homeomorph φ.symm
    rwa [φ.symm.image_eq_preimage_symm] at h
  isPlanar := by
    let ψ : φ ⁻¹' P.surface ≃ₜ P.surface := φ.subtype fun _ => Iff.rfl
    obtain ⟨h, g, hg⟩ := P.isPlanar
    exact ⟨φ.isConnected_preimage.2 h, g ∘ ψ, hg.comp ψ.isEmbedding⟩
  exists_meridians := by
    obtain ⟨Z, hZ, h⟩ := P.exists_meridians
    refine ⟨Z, hZ, fun x => ?_⟩
    rw [← TopManifold.preimage_boundary φ]
    exact h (φ x)

/-- **A sphere level has a meridional surface in every copy of the exterior.** -/
theorem isPunctured_pullSurface [T2Space M] [CompactSpace M] (hf : IsOpenEmbedding f)
    (hf' : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) (L : SphereLevel f)
    (φ : X ≃ₜ IsTube.Exterior (halfTube f)) :
    IsPunctured (fun x => (φ x : M)) L (pullSurface φ (levelSurface hf hf' L)) where
  coe_exterior _ := rfl
  mem_surface_iff _ := Iff.rfl

/-- The coorientation with the points above the sphere on the positive side. -/
def IsPunctured.upperSide {e : X → M} {L : SphereLevel f} {P : MeridionalSurface (halfTube f) X}
    (hP : IsPunctured e L P) (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) :
    P.Coorientation :=
  .ofCrosses (τ := P.boundaryTorus) (h := fun x => L.side (e x)) (ext hP.mem_surface_iff)
    (((hP.isEmbedding.continuous.tendsto_nhdsSet fun _ hx => hx).eventually
      (continuousAt_side L)).mono fun _ hx => hx.comp hP.isEmbedding.continuous.continuousAt)
    (by
      obtain ⟨z, hz⟩ := P.nonempty_punctures
      exact ⟨(z, 1), (hP.mem_surface_iff _).1 hz⟩)
    fun p hp => by
      have hn (w : Circle) : ‖(w : ℂ)‖ < 2 := w.norm_coe.trans_lt one_lt_two
      have he : ∀ z w, e (P.boundaryTorus (z, w)) = halfTube f (z, w) := hP.torus_eq
      obtain ⟨c, hc0, hc⟩ := crosses_side hf L (p.1, (p.2 : ℂ)) (hn _) (he _ _ ▸ hp)
      exact ⟨c, hc0, hc.mono fun s hs w => he _ _ ▸ hs w (hn w)⟩

end Links5.LevelGraph

end
