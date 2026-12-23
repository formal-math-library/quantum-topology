/-
The full twist of the pair `far`, `inn` in a chart of an open subset of three-space.
-/
import Canon.Lemmas.Skein.TripleTwistDuo
import Canon.Lemmas.Skein.ChartOfDet

/-!
# The full twist of the pair `far`, `inn`, chart form

The relation of the pair `far`, `inn` twisted once about the axis of a cylinder
(`Skein.TripleTwist.IsDuoSetting.exists_mk_duoTwist`) takes place in a setting
(`Skein.TripleTwist.IsDuoSetting`).  This file produces the setting from the data in which the
one-strand and the two-strand twist lemmas are stated, and it restates the relation for these
data: a map `χ` of `ℝ³` which, on an open set containing the cylinder, is smooth and injective,
has positive Jacobian determinant and takes its values in the open subset `U`, the links being
given by their carriers and the two strands as windows of a band family of the untwisted link.

## Main statements

* `Skein.TripleTwist.duoCapB_subset_cyl`: the picture with the turn-backs lies in the cylinder.
* `Skein.TripleTwist.exists_isDuoSetting_opens`: the setting in a chart.
* `Skein.SkeinModule.exists_mk_duoTwist_eq_opens`: the relation in a chart.
-/

open Set Filter
open Complex (I exp)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

namespace TripleTwist

open StripTube

/-- The picture of the pair with its turn-backs lies in the cylinder. -/
theorem duoCapB_subset_cyl {s w a δ : ℝ} (hs : 0 < s) (hw : 0 < w) (hws : 32 * w ≤ s)
    (ha : 0 ≤ a) (haδ : a ≤ δ) : duoCapB s w a δ ⊆ cyl (Icc (-δ) δ) (16 * s) :=
  union_subset
    (sdiff_subset.trans (duoPic_subset_cyl hw.le (by linarith) fun k _ =>
      (norm_duoPos_le hs.le k).trans (by linarith)))
    ((capB_subset_tubeB hw hws).trans (tubeB_subset_cyl hs.le ha haδ))

/-- **The setting of the full twist of the pair in a chart.**  Let `χ` be a map of `ℝ³` which,
on an open set `Z` containing the cylinder of radius `16 s` over the heights `[-δ, δ]`, is
smooth and injective, has positive Jacobian determinant and takes its values in the open subset
`U`.  Let the framed link `X` of `U` have the band family `β`, two of whose bands run through
the cylinder as the static pair `far`, `inn` of strips of half-width `w` (lengthwise windows,
affine in the height, the band orientation agreeing with the picture), and let `X` meet the
image of the cylinder in the image of the static pair.  Then there is a chart `c` of `U` on
`Z`, equal to `χ` there, with an inverse `c'`, such that `c`, `c'`, the part `O` of `X` outside
the image of the cylinder and the bands `β` form a setting; `X` has the picture of the static
pair, and a framed link has the picture `P` inside the cylinder if and only if its carrier is
that of `X` outside the image of the cylinder together with `χ '' P`. -/
theorem exists_isDuoSetting_opens (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    {Z : Set (EuclideanSpace ℝ (Fin 3))} (hZ : IsOpen Z)
    {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hχ : ContDiffOn ℝ ∞ χ Z)
    (hχU : MapsTo χ Z (U : Set (EuclideanSpace ℝ (Fin 3))))
    (hχdet : ∀ p ∈ Z, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ χ p (EuclideanSpace.single j (1 : ℝ)))
    (hχi : InjOn χ Z) {s w δ : ℝ} (hs : 0 < s) (hw : 0 < w) (hws : 8 * w ≤ s) (hδ : 0 < δ)
    (hcyl : cyl (Icc (-δ) δ) (16 * s) ⊆ Z)
    {X : FramedLink (𝓡 3) U} {n : ℕ} {β : Fin n → ℝ × ℝ → U} (hβ : IsBandFamily (𝓡 3) β)
    (hX : (X : Set U) = bandSet β)
    {ι : Fin 2 → Fin n} {t₀ c₀ e : Fin 2 → ℝ} (he : ∀ k, |e k| = 1) (hce : ∀ k, 0 < c₀ k * e k)
    (hwin : ∀ k, ∀ t ∈ Icc (-δ) δ, ∀ x ∈ Icc (-1 : ℝ) 1,
      (β (ι k) (t₀ k + c₀ k * t, e k * x) : EuclideanSpace ℝ (Fin 3)) =
        χ (pt t (duoPos s k + x * w)))
    (hin : Subtype.val '' (X : Set U) ∩ χ '' cyl (Icc (-δ) δ) (16 * s) =
      χ '' duoPic w δ (fun k _ => duoPos s k) fun _ _ => 0) :
    ∃ (c : EuclideanSpace ℝ (Fin 3) → U) (c' : U → EuclideanSpace ℝ (Fin 3)),
      (∀ p ∈ Z, (c p : EuclideanSpace ℝ (Fin 3)) = χ p) ∧
      IsDuoSetting c c' Z ((X : Set U) \ c '' cyl (Icc (-δ) δ) (16 * s)) β s w δ ∧
      (X : Set U) = ((X : Set U) \ c '' cyl (Icc (-δ) δ) (16 * s)) ∪
        c '' duoPic w δ (fun k _ => duoPos s k) (fun _ _ => 0) ∧
      ∀ (L : FramedLink (𝓡 3) U) (P : Set (EuclideanSpace ℝ (Fin 3))),
        P ⊆ cyl (Icc (-δ) δ) (16 * s) →
        ((L : Set U) = ((X : Set U) \ c '' cyl (Icc (-δ) δ) (16 * s)) ∪ c '' P ↔
          Subtype.val '' (L : Set U) =
            (Subtype.val '' (X : Set U) \ χ '' cyl (Icc (-δ) δ) (16 * s)) ∪ χ '' P) := by
  classical
  have hne : Z.Nonempty := by
    refine ⟨pt 0 0, hcyl ⟨?_, ?_⟩⟩
    · rw [pt_apply_zero]
      exact ⟨by linarith, hδ.le⟩
    · rw [cx_pt, norm_zero]
      positivity
  obtain ⟨c, c', hcχ, hc, -⟩ := IsChartOn.exists_of_contDiffOn_opens U hZ hne hχ hχU hχdet hχi
  have hval : ∀ S : Set (EuclideanSpace ℝ (Fin 3)), S ⊆ Z → Subtype.val '' (c '' S) = χ '' S :=
    fun S hS => by
      rw [image_image]
      exact image_congr fun p hp => hcχ p (hS hp)
  have hinj : Function.Injective (Subtype.val : U → EuclideanSpace ℝ (Fin 3)) :=
    Subtype.val_injective
  have hduo : duoPic w δ (fun k _ => duoPos s k) (fun _ _ => 0) ⊆ cyl (Icc (-δ) δ) (16 * s) :=
    duoPic_subset_cyl hw.le (by linarith) fun k _ => (norm_duoPos_le hs.le k).trans (by linarith)
  have hOval : Subtype.val '' ((X : Set U) \ c '' cyl (Icc (-δ) δ) (16 * s)) =
      Subtype.val '' (X : Set U) \ χ '' cyl (Icc (-δ) δ) (16 * s) := by
    rw [image_sdiff hinj, hval _ hcyl]
  have hXin : (X : Set U) ∩ c '' cyl (Icc (-δ) δ) (16 * s) =
      c '' duoPic w δ (fun k _ => duoPos s k) fun _ _ => 0 := by
    apply hinj.image_injective
    rw [image_inter hinj, hval _ hcyl, hval _ (hduo.trans hcyl)]
    exact hin
  have hX' : (X : Set U) = ((X : Set U) \ c '' cyl (Icc (-δ) δ) (16 * s)) ∪
      c '' duoPic w δ (fun k _ => duoPos s k) fun _ _ => 0 := by
    rw [← hXin, sdiff_union_inter]
  refine ⟨c, c', hcχ, ?_, hX', fun L P hP => ?_⟩
  · exact
    { chart := hc
      det_pos := fun p hp => by
        have hev : (fun q => (c q : EuclideanSpace ℝ (Fin 3))) =ᶠ[𝓝 p] χ := by
          filter_upwards [hZ.mem_nhds hp] with q hq
          exact hcχ q hq
        rw [hev.fderiv_eq]
        exact hχdet p hp
      subset := hcyl
      disjoint := disjoint_sdiff_left
      s_pos := hs
      w_pos := hw
      w_le := hws
      δ_pos := hδ
      isPicture := ⟨hβ, by rw [← hX]; exact hX', hduo⟩
      window := fun k => by
        refine ⟨ι k, t₀ k - c₀ k * δ, 2 * δ * c₀ k, e k, he k, ?_, fun x hx t ht => ?_⟩
        · rw [mul_assoc]
          exact mul_pos (by linarith) (hce k)
        · have hy : -δ + (δ - -δ) * x ∈ Icc (-δ) δ := by
            constructor
            · nlinarith [hx.1]
            · nlinarith [hx.2]
          have hmem : pt (-δ + (δ - -δ) * x) (duoPos s k + t * w) ∈
              cyl (Icc (-δ) δ) (16 * s) := by
            refine ⟨hy, ?_⟩
            rw [cx_pt]
            have h1 : ‖(t : ℂ) * (w : ℂ)‖ ≤ w := by
              rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                Real.norm_eq_abs, abs_of_pos hw]
              exact mul_le_of_le_one_left hw.le (abs_le.2 ht)
            have h2 := norm_add_le (duoPos s k) ((t : ℂ) * (w : ℂ))
            linarith [norm_duoPos_le hs.le k]
          have h3 := hwin k _ hy t ht
          rw [show t₀ k - c₀ k * δ + 2 * δ * c₀ k * x = t₀ k + c₀ k * (-δ + (δ - -δ) * x) by
            ring]
          exact Subtype.ext (h3.trans (hcχ _ (hcyl hmem)).symm) }
  · have himg : Subtype.val '' (((X : Set U) \ c '' cyl (Icc (-δ) δ) (16 * s)) ∪ c '' P) =
        (Subtype.val '' (X : Set U) \ χ '' cyl (Icc (-δ) δ) (16 * s)) ∪ χ '' P := by
      rw [image_union, hOval, hval _ (hP.trans hcyl)]
    constructor
    · intro hL
      rw [hL, himg]
    · intro hL
      apply hinj.image_injective
      rw [hL, himg]

end TripleTwist

open StripTube TripleTwist

/-- **The full twist of the pair `far`, `inn`, chart form.**  Let `χ` be a chart of `ℝ³` on the
open set `Z`, with values in the open subset `U`, of positive Jacobian determinant.  Let the
framed link `X` have the band family `β`, two of whose bands run through the cylinder of radius
`16 s` over the heights `[-δ, δ]` as the static pair of strips `far`, `inn` (lengthwise windows,
affine in the height, the band orientation agreeing with the picture: `0 < c₀ k * e k`), and
let `XT` be `X` with the cylinder twisted once about its axis.  Then there is a framed link
`Xe` which differs from `X` only in the cylinder, where it shows the pair with its turn-backs
over the zone `B` (`Skein.TripleTwist.duoCapB`), and `[XT] = A⁸ [X] + (A⁶ - A²) [Xe]`. -/
theorem SkeinModule.exists_mk_duoTwist_eq_opens
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (R : Type*) [CommRing R] (A : Rˣ)
    (hA₁ : IsUnit ((A : R) ^ 4 - 1)) (hA₂ : IsUnit ((A : R) ^ 4 + 1))
    {Z : Set (EuclideanSpace ℝ (Fin 3))} (hZ : IsOpen Z)
    {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hχ : ContDiffOn ℝ ∞ χ Z)
    (hχU : MapsTo χ Z (U : Set (EuclideanSpace ℝ (Fin 3))))
    (hχdet : ∀ p ∈ Z, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ χ p (EuclideanSpace.single j (1 : ℝ)))
    (hχi : InjOn χ Z)
    {s w a δ : ℝ} (hs : 0 < s) (hw : 0 < w) (hws : 32 * w ≤ s) (ha : 0 < a) (haδ : a < δ)
    (hwa : 560 * w ≤ 3 * a) (hcyl : cyl (Icc (-δ) δ) (16 * s) ⊆ Z)
    {X XT : FramedLink (𝓡 3) U} {n : ℕ} {β : Fin n → ℝ × ℝ → U} (hβ : IsBandFamily (𝓡 3) β)
    (hX : (X : Set U) = bandSet β)
    {ι : Fin 2 → Fin n} {t₀ c₀ e : Fin 2 → ℝ} (he : ∀ k, |e k| = 1) (hce : ∀ k, 0 < c₀ k * e k)
    (hwin : ∀ k, ∀ t ∈ Icc (-δ) δ, ∀ x ∈ Icc (-1 : ℝ) 1,
      (β (ι k) (t₀ k + c₀ k * t, e k * x) : EuclideanSpace ℝ (Fin 3)) =
        χ (pt t (duoPos s k + x * w)))
    (hin : Subtype.val '' (X : Set U) ∩ χ '' cyl (Icc (-δ) δ) (16 * s) =
      χ '' duoPic w δ (fun k _ => duoPos s k) fun _ _ => 0)
    (hinT : Subtype.val '' (XT : Set U) ∩ χ '' cyl (Icc (-δ) δ) (16 * s) =
      χ '' (Surface.axisTwist (Surface.twistAngle a) ''
        duoPic w δ (fun k _ => duoPos s k) fun _ _ => 0))
    (hout : Subtype.val '' (X : Set U) \ χ '' cyl (Icc (-δ) δ) (16 * s) =
      Subtype.val '' (XT : Set U) \ χ '' cyl (Icc (-δ) δ) (16 * s)) :
    ∃ Xe : FramedLink (𝓡 3) U,
      Subtype.val '' (Xe : Set U) =
        (Subtype.val '' (X : Set U) \ χ '' cyl (Icc (-δ) δ) (16 * s)) ∪
          χ '' duoCapB s w a δ ∧
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A XT =
        ((A ^ 8 : Rˣ) : R) •
            SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A X +
          (((A ^ 6 : Rˣ) : R) - ((A ^ 2 : Rˣ) : R)) •
            SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A Xe := by
  have hδ : 0 < δ := ha.trans haδ
  obtain ⟨c, c', -, hS, hX', hcar⟩ := exists_isDuoSetting_opens U hZ hχ hχU hχdet hχi hs hw
    (by linarith) hδ hcyl hβ hX he hce hwin hin
  -- the picture of the twisted link lies in the cylinder
  have hduoT : Surface.axisTwist (Surface.twistAngle a) ''
      duoPic w δ (fun k _ => duoPos s k) (fun _ _ => 0) ⊆ cyl (Icc (-δ) δ) (16 * s) := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨h0, h1⟩ := hS.isPicture.subset hp
    refine ⟨by rwa [Surface.axisTwist_apply_zero], ?_⟩
    rwa [axisTwist_eq, cx_pt, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hXT' := (hcar XT _ hduoT).2 (by rw [hout, ← hinT, sdiff_union_inter])
  obtain ⟨Xe, hXe, hmk⟩ := hS.exists_mk_duoTwist R A hA₁ hA₂ ha haδ hws hwa hX' hXT'
  exact ⟨Xe, (hcar Xe _ (duoCapB_subset_cyl hs hw hws ha.le haδ.le)).1 hXe, hmk⟩

end Skein
