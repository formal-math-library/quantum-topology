/-
The framed skein of a thickened plane region, from links in the manifold and from diagrams.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Thickening
import Canon.Lemmas.BareCurves.SkeinLift
import Canon.Lemmas.Homfly.DisjointUnion
import Canon.Lemmas.Homfly.Writhe.Twist
import Canon.Lemmas.SkeinStructure.PlacedSkein.Circle
import Canon.Lemmas.SkeinStructure.PlacedSkein.Crossing

/-!
# The framed skein of a thickened plane region

An oriented manifold that is placed onto the thickening of a plane region has the framed HOMFLYPT
skein `Homfly.FramedSkein` of its bands, and the region has the skein `Homfly.ClosedSkein` of its
framed closed curves.  They are the same module.

## Main results

* `SkeinStructure.PlacedSkein.isSkeinValue`: the class of bands of a framed link over the region
  satisfies the relations of the skein.
* `SkeinStructure.PlacedSkein.exists_skeinEquiv`: the isomorphism of the two skeins.
* `SkeinStructure.PlacedSkein.exists_thickeningEquiv`: the isomorphism for the thickened region.
-/

open Set Function Homfly Skein SkeinStructure.BandBridge
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.PlacedSkein

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F : Set ℂ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {j : M → R3}
  {R : Type*} [CommRing R]

/-- The class of bands of a framed link over the region satisfies the relations of the skein. -/
theorem isSkeinValue [T2Space M] [FiniteDimensional ℝ E] [I.Boundaryless]
    (hj : IsPlacement F o j) (hF : thickening F ⊆ range j) (hE : Module.finrank ℝ E = 3)
    (v : Rˣ) {z δ : R} (hδ : δ * z = (↑v⁻¹ : R) - v) :
    BareCurves.IsSkeinValue (fun _ => ()) (fun _ => v⁻¹) z fun T : ClosedLink F =>
      FramedSkein.ofClass o (↑v⁻¹ : R) z δ (linkClass hj hF hE (Quot.mk _ T)) where
  isotopic _ _ h := congrArg (fun c => FramedSkein.ofClass o (↑v⁻¹ : R) z δ (linkClass hj hF hE c))
    (Quot.sound h)
  curl φ T T' hφ h h' ha := by
    rw [ofClass_linkClass_eq_of_corePoints hj hF hE v z δ (corePoints_eq_of_twistedStrand h h' ha),
      writhe_sub_of_twistedStrand hφ.1 T.2 T'.2 h h' ha, zpow_one]
  crossing φ Tp Tm Tz hφ hp hm hz ham haz :=
    ofClass_linkClass_crossing hj hF hE v z δ hφ hp hm hz ham haz
  circle φ T T' hφ h h' ha := by
    rw [inv_inv]
    exact ofClass_linkClass_circle hj hF hE v hδ hφ h h' ha

/-- **The framed skein of a placed manifold is the skein of the region.**  Bands go to the framed
link whose framed points they run through. -/
theorem exists_skeinEquiv [T2Space M] [FiniteDimensional ℝ E] [I.Boundaryless]
    (hj : IsPlacement F o j) (hF : thickening F ⊆ range j) (hE : Module.finrank ℝ E = 3)
    (v : Rˣ) {z δ : R} (hz : IsUnit z) (hδ : δ * z = (↑v⁻¹ : R) - v) :
    ∃ e : FramedSkein o (↑v⁻¹ : R) z δ ≃ₗ[R] ClosedSkein F 1 v z,
      ∀ {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) {T : ClosedLink F},
        IsBandsOf j b T.1 → e (FramedSkein.mk o _ z δ b hb) = ClosedSkein.mk 1 v z T := by
  obtain ⟨L, hL⟩ := exists_planeMap hj hz hδ
  obtain ⟨f, hf⟩ : ∃ f : ClosedSkein F 1 v z →ₗ[R] FramedSkein o (↑v⁻¹ : R) z δ,
      ∀ T, f (ClosedSkein.mk 1 v z T) =
        FramedSkein.ofClass o (↑v⁻¹ : R) z δ (linkClass hj hF hE (Quot.mk _ T)) := by
    have h := (isSkeinValue hj hF hE v hδ).exists_linearMap
    rwa [inv_inv] at h
  have key {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) {T : ClosedLink F}
      (h : IsBandsOf j b T.1) : L (FramedSkein.mk o _ z δ b hb) = ClosedSkein.mk 1 v z T := by
    rw [hL, bandValue_eq_mk rfl]
    exact ClosedSkein.mk_eq_of_points_eq h
  refine ⟨LinearEquiv.ofLinearMap L f (ClosedSkein.linear_ext fun T => ?_)
    (FramedSkein.hom_ext fun n b hb => ?_), key⟩
  · obtain ⟨n, b, hb, hbT⟩ := exists_isBandsOf hj hF T
    simp only [LinearMap.comp_apply, hf, linkClass_mk hj hF hE hb hbT, LinearMap.id_apply]
    exact key hb hbT
  · have h := (hj.isBandsIn hb).isCurvesIn_level abs_zero_le_one
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [key hb (T := ⟨_, h.isSurfaceTangle⟩) rfl, hf,
      linkClass_mk hj hF hE hb (T := ⟨_, h.isSurfaceTangle⟩) rfl]
    rfl

/-- **The framed skein of a thickened region** is the skein of the region. -/
theorem exists_thickeningEquiv (F : Set ℂ) (v : Rˣ) {z δ : R} (hz : IsUnit z)
    (hδ : δ * z = (↑v⁻¹ : R) - v) :
    ∃ e : FramedSkein (SkeinCount.thickeningOrientation F) (↑v⁻¹ : R) z δ ≃ₗ[R]
        ClosedSkein F 1 v z,
      ∀ {n : ℕ} {b : Fin n → ℝ × ℝ → SkeinCount.thickening F} (hb : IsBandFamily (𝓡 3) b)
        {T : ClosedLink F}, IsBandsOf Subtype.val b T.1 →
          e (FramedSkein.mk _ _ z δ b hb) = ClosedSkein.mk 1 v z T :=
  exists_skeinEquiv ⟨contMDiff_subtype_val, Subtype.val_injective,
    Manifold.Orientation.restrictOpens_preserves _ _, Subtype.range_coe.le⟩ Subtype.range_coe.ge
    (by simp) v hz hδ

end SkeinStructure.PlacedSkein
