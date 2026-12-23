import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.Arch
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.Basic
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.Criterion
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.Profiles
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.Profile

/-!
# The slab map of a surface with bands

A band surface gives an embedding of the slab with one fixed line for each band. Below the rim the
plane under the slab goes to the half plane of the surface; the arch over the hole of a band goes
to the band at the level of that band, and the feet of the arch to those of the band by a move of
the line that depends on the height.

## Main definitions

* `Canon.BandSurface.Profiles`, `Canon.BandSurface.Profiles.embedding`

## Main results

* `Canon.BandSurface.Profiles.exists_slabMap_image`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon

open SlabModel
open SurfaceStringLink (cylinderPoint cylinderPoint_height cylinderPoint_fst
  contMDiffOn_cylinderPoint isBoundaryPoint_iff)

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The point of the plane under a point of space. -/
def SlabModel.planeUnder : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3)))

lemma SlabModel.planeUnder_apply (p : V) : planeUnder p = ⟨p 0, p 1⟩ :=
  Complex.ext (by simp [planeUnder]) (by simp [planeUnder])

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

/-- A map into the cylinder has injective differential where its shadow and height together
do. -/
private theorem injective_differential_cylinderPoint [IsManifold I ∞ S] {g : V → S} {e : V → ℝ}
    {p : V} (hg : ContMDiffAt (𝓡 3) I ∞ g p) (he : ContDiffAt ℝ ∞ e p)
    (hp : e p ∈ Ioo (0 : ℝ) 1)
    (hk : ∀ v : V, differential (𝓡 3) I g p v = 0 → fderiv ℝ e p v = 0 → v = 0) :
    Injective (differential (𝓡 3) (surfaceCylinderModel I)
      (fun a => cylinderPoint (g a) (e a)) p) := by
  set F : V → S × unitInterval := fun a => cylinderPoint (g a) (e a)
  have hev : ∀ᶠ a in 𝓝 p, e a ∈ Ioo (0 : ℝ) 1 :=
    he.continuousAt.eventually (isOpen_Ioo.mem_nhds hp)
  have hF : MDifferentiableAt (𝓡 3) (surfaceCylinderModel I) F p := by
    have h1 : ContMDiffAt (𝓡 3) (surfaceCylinderModel I) 1 F p := by
      rw [ContinuousLinearEquiv.contMDiffAt_transContinuousLinearEquiv_right]
      refine (hg.of_le (by simp)).prodMk ?_
      exact ((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := 1)).contMDiffAt
        (Icc_mem_nhds hp.1 hp.2)).comp p (he.of_le (by simp)).contMDiffAt
    exact h1.mdifferentiableAt one_ne_zero
  have hfst : MDifferentiableAt (surfaceCylinderModel I) I (Prod.fst : S × unitInterval → S)
      (F p) :=
    ((ContinuousLinearEquiv.contMDiffAt_transContinuousLinearEquiv_left _).2
      (contMDiffAt_fst (n := (1 : ℕ∞ω)))).mdifferentiableAt one_ne_zero
  have hsnd : MDifferentiableAt (surfaceCylinderModel I) 𝓘(ℝ)
      (fun q : S × unitInterval => (q.2 : ℝ)) (F p) :=
    ((ContinuousLinearEquiv.contMDiffAt_transContinuousLinearEquiv_left _).2
      (((contMDiff_subtypeVal_Icc (n := (1 : ℕ∞ω))).contMDiffAt).comp (F p)
        contMDiffAt_snd)).mdifferentiableAt one_ne_zero
  refine (injective_iff_map_eq_zero _).2 fun v hv => hk v ?_ ?_
  · have := mfderiv_comp p hfst hF
    unfold differential at hv ⊢
    rw [show Prod.fst ∘ F = g from rfl] at this
    rw [this]
    exact (congrArg (mfderiv _ _ _ (F p)) hv).trans (ContinuousLinearMap.map_zero _)
  · have := mfderiv_comp p hsnd hF
    have he' : (fun q : S × unitInterval => (q.2 : ℝ)) ∘ F =ᶠ[𝓝 p] e := hev.mono fun a ha =>
      cylinderPoint_height (g a) (Ioo_subset_Icc_self ha)
    rw [he'.mfderiv_eq, mfderiv_eq_fderiv] at this
    rw [this]
    exact (congrArg (mfderiv _ _ _ (F p)) hv).trans (ContinuousLinearMap.map_zero _)

/-- A positive partial derivative kills only zero. -/
private lemma eq_zero_of_fderiv_fst {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) {a b t : ℝ}
    (hd : 0 < deriv (fun x => f (x, b)) a) (h0 : fderiv ℝ f (a, b) (t, 0) = 0) : t = 0 := by
  have h : HasDerivAt (fun x => f (x, b)) (fderiv ℝ f (a, b) (1, 0)) a :=
    (hf (a, b)).hasFDerivAt.comp_hasDerivAt a ((hasDerivAt_id' a).prodMk (hasDerivAt_const a b))
  rw [show ((t, 0) : ℝ × ℝ) = t • (1, 0) by simp, map_smul, ← h.deriv, smul_eq_mul] at h0
  exact (mul_eq_zero.1 h0).resolve_right hd.ne'

/-- A positive partial derivative kills only zero. -/
private lemma eq_zero_of_fderiv_snd {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : G × ℝ → ℝ} (hf : Differentiable ℝ f) {a : G} {b t : ℝ}
    (hd : 0 < deriv (fun x => f (a, x)) b) (h0 : fderiv ℝ f (a, b) (0, t) = 0) : t = 0 := by
  have h : HasDerivAt (fun x => f (a, x)) (fderiv ℝ f (a, b) (0, 1)) b :=
    (hf (a, b)).hasFDerivAt.comp_hasDerivAt b ((hasDerivAt_const b a).prodMk (hasDerivAt_id' b))
  rw [show ((0, t) : G × ℝ) = t • (0, 1) by simp, map_smul, ← h.deriv, smul_eq_mul] at h0
  exact (mul_eq_zero.1 h0).resolve_right hd.ne'

namespace BandSurface

variable {x : Fin n → S}

/-- The data of an embedding of the slab from a band surface. -/
structure Profiles (B : BandSurface I x) where
  /-- The squeeze of the plane. -/
  plane : PlaneSqueeze n B.numBands
  /-- The coordinates on the arches. -/
  arch : ArchCoordinates
  /-- The rise of the columns. -/
  rise : Rise n B.numBands
  /-- The heights over the columns. -/
  level : ColumnHeights n B.numBands rise.toFun
  /-- The moves of the line. -/
  twist : FootTwist n B.foot B.width

/-- Every band surface has profiles. -/
theorem nonempty_profiles (B : BandSurface I x) : Nonempty B.Profiles := by
  obtain ⟨ι⟩ := exists_planeSqueeze n B.numBands
  obtain ⟨Λ⟩ := exists_archCoordinates
  obtain ⟨m⟩ := exists_rise n B.numBands
  obtain ⟨η⟩ := exists_heights n B.numBands m.smooth
  obtain ⟨ψ⟩ := exists_twist n (P := B.foot) B.width_pos fun j => by
    have h1 := B.foot_separated (i := (j, true)) (j := (j, false)) (by simp)
    simp only [abs_of_pos (sub_pos.2 (B.foot_lt j))] at h1
    linarith
  exact ⟨⟨ι, Λ, m, η, ψ⟩⟩

namespace Profiles

variable {B : BandSurface I x} (D : B.Profiles)

/-- The squeezed point of the plane under a point. -/
def point (p : V) : ℂ := D.plane.toFun (planeUnder p)

/-- The height of the image of a point. -/
def height (p : V) : ℝ := D.level.toFun (D.point p, p 2)

/-- The point of the half plane to which a low point goes. -/
def discPoint (p : V) : ℂ :=
  ⟨D.twist.toFun ((D.point p).re, D.height p), D.rise.toFun ((D.point p).re, (D.point p).im)⟩

/-- The point of the strip to which a point over the column `j` goes. -/
def bandPoint (j : Fin B.numBands) (p : V) : ℂ :=
  ⟨(D.arch.toFun (D.point p - holeCentre n j)).re,
    bandCoord (D.arch.toFun (D.point p - holeCentre n j)).im⟩

open Classical in
/-- The point of the surface to which a point goes. -/
def shadow (p : V) : S :=
  if (D.point p).im ≤ 1 / 16 then B.disc (D.discPoint p)
  else if hc : ∃ j, |(D.point p).re - (holeCentre n j).re| < 1 / 3 then
    B.band hc.choose (D.bandPoint hc.choose p)
  else B.disc 0

/-- The embedding of the slab without its fixed lines. -/
def embedding (p : V) : S × unitInterval := cylinderPoint (D.shadow p) (D.height p)

variable {p : V}

lemma planeUnder_mem (hp : p ∈ slabDomain n B.numBands) :
    planeUnder p ∈ holeDomain n B.numBands := fun j hj => hp.2 ⟨j,
  by simpa [planeUnder_apply, holeCentre_re] using congrArg Complex.re hj,
  by simpa [planeUnder_apply, holeCentre_im] using congrArg Complex.im hj⟩

lemma contDiffAt_point (hp : p ∈ slabDomain n B.numBands) : ContDiffAt ℝ ∞ D.point p :=
  (D.plane.smooth.contDiffAt ((isOpen_holeDomain n _).mem_nhds (planeUnder_mem hp))).comp p
    planeUnder.contDiff.contDiffAt

lemma contDiffAt_height (hp : p ∈ slabDomain n B.numBands) : ContDiffAt ℝ ∞ D.height p :=
  D.level.smooth.contDiffAt.comp p ((D.contDiffAt_point hp).prodMk
    (EuclideanSpace.proj (2 : Fin 3) : V →L[ℝ] ℝ).contDiff.contDiffAt)

lemma height_mem (hp : p ∈ slabDomain n B.numBands) : D.height p ∈ Ioo (0 : ℝ) 1 :=
  D.level.mem_Ioo _ _ hp.1

lemma sub_mem_archRegion (hp : p ∈ slabDomain n B.numBands) (j : Fin B.numBands)
    (hy : 3 / 64 < (D.point p).im) : D.point p - holeCentre n j ∈ archRegion :=
  ⟨by rw [Complex.sub_im, holeCentre_im, sub_zero]; exact hy,
    D.plane.lt_dist _ (planeUnder_mem hp) j⟩

lemma height_mem_bandHeights (hp : p ∈ slabDomain n B.numBands) (j : Fin B.numBands)
    (hX : |(D.point p).re - (holeCentre n j).re| < 1 / 3) (hy : 3 / 64 < (D.point p).im) :
    D.height p ∈ bandHeights j :=
  D.level.mem_bandHeights _ j hX.le (by rw [D.rise.eq_of_le _ _ hy.le]; linarith) _ hp.1

lemma bandPoint_mem (hp : p ∈ slabDomain n B.numBands) (j : Fin B.numBands)
    (hy : 3 / 64 < (D.point p).im) : D.bandPoint j p ∈ bandStrip :=
  ⟨(D.arch.mem_strip _ (D.sub_mem_archRegion hp j hy)).1, bandCoord_mem _⟩

lemma bandPoint_re_mem (hp : p ∈ slabDomain n B.numBands) (j : Fin B.numBands)
    (hy : 1 / 16 < (D.point p).im) : (D.bandPoint j p).re ∈ Ioo (0 : ℝ) 1 :=
  D.arch.re_mem _ (D.sub_mem_archRegion hp j (by linarith))
    (by rw [Complex.sub_im, holeCentre_im, sub_zero]; exact hy)

lemma discPoint_im_le (hy : (D.point p).im ≤ 1 / 16) : (D.discPoint p).im ≤ 1 :=
  calc D.rise.toFun ((D.point p).re, (D.point p).im)
      ≤ D.rise.toFun ((D.point p).re, 1 / 16) :=
        (strictMono_of_deriv_pos (D.rise.deriv_pos (D.point p).re)).monotone hy
    _ = 1 := by rw [D.rise.eq_of_le _ _ (by norm_num)]; norm_num

/-- Where both formulas apply they agree. -/
private lemma band_eq_disc (hp : p ∈ slabDomain n B.numBands) (j : Fin B.numBands)
    (hX : |(D.point p).re - (holeCentre n j).re| < 1 / 3) (hy : 3 / 64 < (D.point p).im)
    (hy' : (D.point p).im < 5 / 64) : B.band j (D.bandPoint j p) = B.disc (D.discPoint p) := by
  set q := D.point p with hq
  have hz := D.sub_mem_archRegion hp j hy
  have hu := D.height_mem_bandHeights hp j hX hy
  have hstrip := D.bandPoint_mem hp j hy
  rw [← hq] at hz
  have him : (q - holeCentre n j).im = q.im := by
    rw [Complex.sub_im, holeCentre_im, sub_zero]
  have hm : D.rise.toFun (q.re, q.im) = 16 * q.im := D.rise.eq_of_le _ _ hy.le
  have hX' : 1 / 12 ≤ |q.re - (holeCentre n j).re| := by
    by_contra hc
    push Not at hc
    have hn : (1 / 8 : ℝ) ^ 2 < ‖q - holeCentre n j‖ ^ 2 :=
      pow_lt_pow_left₀ hz.2 (by norm_num) two_ne_zero
    rw [Complex.sq_norm, Complex.normSq_apply, him, Complex.sub_re] at hn
    nlinarith [abs_nonneg (q.re - (holeCentre n j).re), sq_abs (q.re - (holeCentre n j).re)]
  have hψ := D.twist.eq_foot j _ hu (q.re - (holeCentre n j).re) (by linarith)
  rw [add_sub_cancel] at hψ
  rcases le_abs'.1 hX' with hs | hs
  · have hl := D.arch.left_foot _ hz (by rw [him]; exact hy') (by rw [Complex.sub_re]; linarith)
    rw [him, Complex.sub_re] at hl
    rw [B.band_start j _ hstrip (by simp only [bandPoint, ← hq, hl]; linarith)]
    congr 1
    simp only [discPoint, bandPoint, ← hq, hl, hm, hψ.1 hs]
    refine Complex.ext ?_ ?_ <;> simp only
    ring
  · have hl := D.arch.right_foot _ hz (by rw [him]; exact hy') (by rw [Complex.sub_re]; linarith)
    rw [him, Complex.sub_re] at hl
    rw [B.band_end j _ hstrip (by simp only [bandPoint, ← hq, hl]; linarith)]
    congr 1
    simp only [discPoint, bandPoint, ← hq, hl, hm, hψ.2 hs]
    refine Complex.ext ?_ ?_ <;> simp only
    ring

lemma exists_shadow_eq_band (hp : p ∈ slabDomain n B.numBands) (hy : 1 / 16 < (D.point p).im) :
    ∃ j, |(D.point p).re - (holeCentre n j).re| < 1 / 3 ∧
      D.shadow p = B.band j (D.bandPoint j p) := by
  have hc := D.plane.exists_column _ (planeUnder_mem hp) (by
    show 1 / 128 ≤ (D.point p).im; linarith)
  exact ⟨_, Exists.choose_spec
    (p := fun j => |(D.point p).re - (holeCentre n j).re| < 1 / 3) hc,
    by simp only [shadow, if_neg (not_le.2 hy)]; exact dif_pos hc⟩

lemma shadow_eq_disc (hp : p ∈ slabDomain n B.numBands) (hy : (D.point p).im < 5 / 64) :
    D.shadow p = B.disc (D.discPoint p) := by
  rcases le_or_gt (D.point p).im (1 / 16) with hy' | hy'
  · exact if_pos hy'
  · obtain ⟨j, hX, hj⟩ := D.exists_shadow_eq_band hp hy'
    rw [hj, D.band_eq_disc hp j hX (by linarith) hy]

lemma shadow_eq_band (hp : p ∈ slabDomain n B.numBands) (j : Fin B.numBands)
    (hX : |(D.point p).re - (holeCentre n j).re| < 1 / 3) (hy : 3 / 64 < (D.point p).im) :
    D.shadow p = B.band j (D.bandPoint j p) := by
  rcases le_or_gt (D.point p).im (1 / 16) with hy' | hy'
  · rw [D.shadow_eq_disc hp (by linarith), D.band_eq_disc hp j hX hy (by linarith)]
  · obtain ⟨i, hi, hgi⟩ := D.exists_shadow_eq_band hp hy'
    rw [hgi, eq_of_abs_sub_holeCentre_lt n hi hX]

private lemma low_or_column (hp : p ∈ slabDomain n B.numBands) :
    (D.point p).im < 5 / 64 ∨
      ∃ j : Fin B.numBands, |(D.point p).re - (holeCentre n j).re| < 1 / 3 ∧
        3 / 64 < (D.point p).im := by
  rcases lt_or_ge (D.point p).im (5 / 64) with hy | hy
  · exact Or.inl hy
  · obtain ⟨j, hX, -⟩ := D.exists_shadow_eq_band hp (by linarith)
    exact Or.inr ⟨j, hX, by linarith⟩

private lemma shadow_eventually_disc (hp : p ∈ slabDomain n B.numBands)
    (hy : (D.point p).im < 5 / 64) : D.shadow =ᶠ[𝓝 p] fun a => B.disc (D.discPoint a) := by
  filter_upwards [(isOpen_slabDomain n _).mem_nhds hp, (Complex.continuous_im.continuousAt.comp
    (D.contDiffAt_point hp).continuousAt).eventually (eventually_lt_nhds hy)] with a ha ha'
  exact D.shadow_eq_disc ha ha'

private lemma shadow_eventually_band (hp : p ∈ slabDomain n B.numBands) (j : Fin B.numBands)
    (hX : |(D.point p).re - (holeCentre n j).re| < 1 / 3) (hy : 3 / 64 < (D.point p).im) :
    D.shadow =ᶠ[𝓝 p] fun a => B.band j (D.bandPoint j a) := by
  filter_upwards [(isOpen_slabDomain n _).mem_nhds hp, (Complex.continuous_im.continuousAt.comp
    (D.contDiffAt_point hp).continuousAt).eventually (eventually_gt_nhds hy),
    ((continuous_abs.comp (Complex.continuous_re.sub continuous_const)).continuousAt.comp
      (D.contDiffAt_point hp).continuousAt).eventually (eventually_lt_nhds hX)] with a ha ha' ha''
  exact D.shadow_eq_band ha j ha'' ha'

private lemma contDiffAt_discPoint (hp : p ∈ slabDomain n B.numBands) :
    ContDiffAt ℝ ∞ D.discPoint p := by
  have hre := Complex.reCLM.contDiff.contDiffAt.comp p (D.contDiffAt_point hp)
  have him := Complex.imCLM.contDiff.contDiffAt.comp p (D.contDiffAt_point hp)
  exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp p
    ((D.twist.smooth.contDiffAt.comp p (hre.prodMk (D.contDiffAt_height hp))).prodMk
      (D.rise.smooth.contDiffAt.comp p (hre.prodMk him)))

private lemma contDiffAt_arch {z : ℂ} (hz : z ∈ archRegion) : ContDiffAt ℝ ∞ D.arch.toFun z :=
  D.arch.smooth.contDiffAt (((isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt continuous_const continuous_norm)).mem_nhds hz)

private lemma contDiffAt_bandPoint (hp : p ∈ slabDomain n B.numBands) (j : Fin B.numBands)
    (hy : 3 / 64 < (D.point p).im) : ContDiffAt ℝ ∞ (D.bandPoint j) p := by
  have hL := (D.contDiffAt_arch (D.sub_mem_archRegion hp j hy)).comp p
    ((D.contDiffAt_point hp).sub contDiffAt_const)
  exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp p
    ((Complex.reCLM.contDiff.contDiffAt.comp p hL).prodMk
      (contDiff_bandCoord.contDiffAt.comp p (Complex.imCLM.contDiff.contDiffAt.comp p hL)))

private lemma contMDiffAt_shadow (hp : p ∈ slabDomain n B.numBands) :
    ContMDiffAt (𝓡 3) I ∞ D.shadow p := by
  rcases D.low_or_column hp with hy | ⟨j, hX, hy⟩
  · exact ((B.disc_smooth _).comp p
      (D.contDiffAt_discPoint hp).contMDiffAt).congr_of_eventuallyEq
        (D.shadow_eventually_disc hp hy)
  · exact (((B.band_smooth j).contMDiffAt
      ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds (D.bandPoint_mem hp j hy))).comp p
        (D.contDiffAt_bandPoint hp j hy).contMDiffAt).congr_of_eventuallyEq
          (D.shadow_eventually_band hp j hX hy)

/-- The point of the plane and the height determine a point of space to first order. -/
private lemma eq_zero_of_fderiv (hp : p ∈ slabDomain n B.numBands) (v : V)
    (hq0 : fderiv ℝ D.point p v = 0) (he0 : fderiv ℝ D.height p v = 0) : v = 0 := by
  have hι := ((D.plane.smooth.contDiffAt
    ((isOpen_holeDomain n _).mem_nhds (planeUnder_mem hp))).differentiableAt
    (by simp)).hasFDerivAt
  have hfd : fderiv ℝ D.point p = _ := (hι.comp p planeUnder.hasFDerivAt).fderiv
  have hq1 := hq0
  rw [hfd, ContinuousLinearMap.comp_apply] at hq0
  have hPv : planeUnder v = 0 := (injective_iff_map_eq_zero _).1
    (D.plane.differential_injective _ (planeUnder_mem hp)) _ hq0
  have hqd := ((D.contDiffAt_point hp).differentiableAt (by simp)).hasFDerivAt
  have hη := (D.level.smooth.differentiable (by simp) (D.point p, p 2)).hasFDerivAt
  rw [show fderiv ℝ D.height p = _ from (hη.comp
    p (hqd.prodMk (EuclideanSpace.proj (2 : Fin 3) : V →L[ℝ] ℝ).hasFDerivAt)).fderiv] at he0
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hq1] at he0
  have h2 := eq_zero_of_fderiv_snd (D.level.smooth.differentiable (by simp))
    (D.level.deriv_pos _ _) he0
  rw [planeUnder_apply] at hPv
  ext i
  fin_cases i
  · simpa using congrArg Complex.re hPv
  · simpa using congrArg Complex.im hPv
  · simpa using h2

private lemma eq_zero_of_differential_shadow (hp : p ∈ slabDomain n B.numBands) (v : V)
    (hv : differential (𝓡 3) I D.shadow p v = 0) (he0 : fderiv ℝ D.height p v = 0) : v = 0 := by
  refine D.eq_zero_of_fderiv hp v ?_ he0
  have hqd := ((D.contDiffAt_point hp).differentiableAt (by simp)).hasFDerivAt
  have hed := ((D.contDiffAt_height hp).differentiableAt (by simp)).hasFDerivAt
  have hre := Complex.reCLM.hasFDerivAt.comp p hqd
  have him := Complex.imCLM.hasFDerivAt.comp p hqd
  rcases D.low_or_column hp with hy | ⟨j, hX, hy⟩
  · have hw : fderiv ℝ D.discPoint p v = 0 := by
      unfold differential at hv
      rw [(D.shadow_eventually_disc hp hy).mfderiv_eq,
        show (fun a => B.disc (D.discPoint a)) = B.disc ∘ D.discPoint from rfl,
        mfderiv_comp p ((B.disc_smooth _).mdifferentiableAt (by simp))
          ((D.contDiffAt_discPoint hp).differentiableAt (by simp)).mdifferentiableAt,
        mfderiv_eq_fderiv] at hv
      exact (injective_iff_map_eq_zero _).1 (B.disc_differential _) _ hv
    have hψD := (D.twist.smooth.differentiable (by simp)
      ((D.point p).re, D.height p)).hasFDerivAt.comp p (hre.prodMk hed)
    have hmD := (D.rise.smooth.differentiable (by simp)
      ((D.point p).re, (D.point p).im)).hasFDerivAt.comp p (hre.prodMk him)
    rw [show fderiv ℝ D.discPoint p = _ from
      (Complex.equivRealProdCLM.symm.hasFDerivAt.comp p (hψD.prodMk hmD)).fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      EmbeddingLike.map_eq_zero_iff] at hw
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, he0,
      Prod.mk_eq_zero] at hw
    have hr := eq_zero_of_fderiv_fst (D.twist.smooth.differentiable (by simp))
      (D.twist.deriv_pos _ _) hw.1
    rw [hr] at hw
    exact Complex.ext hr (eq_zero_of_fderiv_snd (D.rise.smooth.differentiable (by simp))
      (D.rise.deriv_pos _ _) hw.2)
  · have hw : fderiv ℝ (D.bandPoint j) p v = 0 := by
      unfold differential at hv
      rw [(D.shadow_eventually_band hp j hX hy).mfderiv_eq,
        show (fun a => B.band j (D.bandPoint j a)) = B.band j ∘ D.bandPoint j from rfl,
        mfderiv_comp p (((B.band_smooth j).contMDiffAt
          ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds
            (D.bandPoint_mem hp j hy))).mdifferentiableAt (by simp))
          ((D.contDiffAt_bandPoint hp j hy).differentiableAt (by simp)).mdifferentiableAt,
        mfderiv_eq_fderiv] at hv
      exact (injective_iff_map_eq_zero _).1
        (B.band_differential j _ (D.bandPoint_mem hp j hy)) _ hv
    have hz := D.sub_mem_archRegion hp j hy
    have hL := ((D.contDiffAt_arch hz).differentiableAt (by simp)).hasFDerivAt.comp p
      (hqd.sub_const (holeCentre n j))
    have hb := (contDiff_bandCoord.differentiable (by simp)
      (D.arch.toFun (D.point p - holeCentre n j)).im).hasDerivAt.comp_hasFDerivAt p
        (Complex.imCLM.hasFDerivAt.comp p hL)
    rw [show fderiv ℝ (D.bandPoint j) p = _ from (Complex.equivRealProdCLM.symm.hasFDerivAt.comp p
        ((Complex.reCLM.hasFDerivAt.comp p hL).prodMk hb)).fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      EmbeddingLike.map_eq_zero_iff] at hw
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, smul_apply,
      Prod.mk_eq_zero, smul_eq_mul, mul_eq_zero,
      (deriv_bandCoord_pos _).ne', false_or] at hw
    exact (injective_iff_map_eq_zero _).1 (D.arch.differential_injective _ hz) _
      (Complex.ext hw.1 hw.2)

private lemma shadow_ne {a b : V} (ha : a ∈ slabDomain n B.numBands)
    (hb : b ∈ slabDomain n B.numBands) (hya : 1 / 16 < (D.point a).im)
    (hyb : (D.point b).im ≤ 1 / 16) : D.shadow a ≠ D.shadow b := by
  obtain ⟨j, -, hgj⟩ := D.exists_shadow_eq_band ha hya
  rw [hgj, D.shadow_eq_disc hb (by linarith)]
  exact B.band_disc j _ (D.bandPoint_mem ha j (by linarith)) (D.bandPoint_re_mem ha j hya) _
    (D.discPoint_im_le hyb)

/-- The embedding is injective. -/
theorem injOn_embedding : InjOn D.embedding (slabDomain n B.numBands) := by
  intro a ha b hb hab
  have hh : D.height a = D.height b := by
    rw [← cylinderPoint_height (D.shadow a) (Ioo_subset_Icc_self (D.height_mem ha)),
      ← cylinderPoint_height (D.shadow b) (Ioo_subset_Icc_self (D.height_mem hb))]
    exact congrArg (fun z : S × unitInterval => (z.2 : ℝ)) hab
  have hgg : D.shadow a = D.shadow b := congrArg Prod.fst hab
  have hqq : D.point a = D.point b := by
    rcases le_or_gt (D.point a).im (1 / 16) with hya | hya <;>
      rcases le_or_gt (D.point b).im (1 / 16) with hyb | hyb
    · rw [D.shadow_eq_disc ha (by linarith), D.shadow_eq_disc hb (by linarith)] at hgg
      have hw := B.disc_injective hgg
      have hwr : D.twist.toFun ((D.point a).re, D.height a) =
          D.twist.toFun ((D.point b).re, D.height b) := congrArg Complex.re hw
      have hwi : D.rise.toFun ((D.point a).re, (D.point a).im) =
          D.rise.toFun ((D.point b).re, (D.point b).im) := congrArg Complex.im hw
      rw [hh] at hwr
      have hr := (strictMono_of_deriv_pos fun t => D.twist.deriv_pos t _).injective hwr
      rw [hr] at hwi
      exact Complex.ext hr ((strictMono_of_deriv_pos (D.rise.deriv_pos _)).injective hwi)
    · exact absurd hgg.symm (D.shadow_ne hb ha hyb hya)
    · exact absurd hgg (D.shadow_ne ha hb hya hyb)
    · obtain ⟨i, hXi, hgi⟩ := D.exists_shadow_eq_band ha hya
      obtain ⟨j, hXj, hgj⟩ := D.exists_shadow_eq_band hb hyb
      obtain rfl : i = j := eq_of_mem_bandHeights (D.height_mem_bandHeights ha i hXi (by linarith))
        (hh ▸ D.height_mem_bandHeights hb j hXj (by linarith))
      rw [hgi, hgj] at hgg
      have hw := B.band_injOn i (D.bandPoint_mem ha i (by linarith))
        (D.bandPoint_mem hb i (by linarith)) hgg
      exact sub_left_injective (D.arch.injOn (D.sub_mem_archRegion ha i (by linarith))
        (D.sub_mem_archRegion hb i (by linarith))
        (Complex.ext (by simpa [bandPoint] using congrArg Complex.re hw)
          ((strictMono_of_deriv_pos deriv_bandCoord_pos).injective
            (by simpa [bandPoint] using congrArg Complex.im hw))))
  have hPP : planeUnder a = planeUnder b :=
    D.plane.injOn (planeUnder_mem ha) (planeUnder_mem hb) hqq
  rw [planeUnder_apply, planeUnder_apply] at hPP
  have hz : a 2 = b 2 := by
    have : D.level.toFun (D.point a, a 2) = D.level.toFun (D.point b, b 2) := hh
    rw [hqq] at this
    exact (strictMono_of_deriv_pos (D.level.deriv_pos _)).injective this
  ext i
  fin_cases i
  · simpa using congrArg Complex.re hPP
  · simpa using congrArg Complex.im hPP
  · simpa using hz

private lemma isInteriorPoint_embedding [IsManifold I ∞ S]
    (hp : p ∈ slabDomain n B.numBands) :
    (surfaceCylinderModel I).IsInteriorPoint (D.embedding p) := by
  have hi : I.IsInteriorPoint (D.shadow p) := by
    rcases D.low_or_column hp with hy | ⟨j, hX, hy⟩
    · rw [D.shadow_eq_disc hp hy]; exact B.disc_interior _
    · rw [D.shadow_eq_band hp j hX hy]; exact B.band_interior j _ (D.bandPoint_mem hp j hy)
  rw [(surfaceCylinderModel I).isInteriorPoint_iff_not_isBoundaryPoint,
    isBoundaryPoint_iff (show I.IsInteriorPoint (D.embedding p).1 from hi),
    show ((D.embedding p).2 : ℝ) = D.height p from
      cylinderPoint_height _ (Ioo_subset_Icc_self (D.height_mem hp))]
  rintro (h0 | h0) <;> linarith [(D.height_mem hp).1, (D.height_mem hp).2]

private lemma embedding_line (i : Fin n) (t : ℝ) : D.embedding !₂[(i : ℝ) + 1, 0, t] =
    cylinderPoint (B.disc (D.twist.toFun ((i : ℝ) + 1, t))) t := by
  set p : V := !₂[(i : ℝ) + 1, 0, t]
  have hfar : ∀ j : Fin B.numBands, 1 ≤ |((i : ℝ) + 1) - (holeCentre n j).re| := fun j => by
    rw [holeCentre_re, abs_sub_comm]
    have : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    refine le_trans ?_ (le_abs_self _)
    push_cast
    linarith [(Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ _)]
  have hPp : planeUnder p = ((i : ℕ) : ℂ) + 1 := by
    rw [planeUnder_apply]; exact Complex.ext (by simp [p]) (by simp [p])
  have hq : D.point p = ((i : ℕ) : ℂ) + 1 := by
    show D.plane.toFun (planeUnder p) = _
    rw [hPp]
    refine D.plane.eq_self _ (fun j => le_trans (by norm_num) ((hfar j).trans ?_))
      (Or.inl (by norm_num))
    simpa using Complex.abs_re_le_norm (((i : ℕ) : ℂ) + 1 - holeCentre n j)
  have hm : D.rise.toFun ((D.point p).re, (D.point p).im) = 0 := by
    rw [hq, D.rise.eq_outside _ _ (fun j => le_trans (show (1 : ℝ) / 4 ≤ 1 by norm_num)
      (by simpa using hfar j))]
    simp
  have he : D.height p = t := by
    show D.level.toFun (D.point p, p 2) = t
    rw [D.level.eq_self _ _ (by rw [hm]; norm_num)]
    simp [p]
  have hg : D.shadow p = B.disc (D.twist.toFun ((i : ℝ) + 1, t)) := by
    simp only [shadow]
    rw [if_pos (by rw [hq]; norm_num)]
    congr 1
    refine Complex.ext ?_ ?_
    · show D.twist.toFun ((D.point p).re, D.height p) = _
      rw [he, hq]
      simp
    · show D.rise.toFun ((D.point p).re, (D.point p).im) = _
      rw [hm]
      simp
  show cylinderPoint (D.shadow p) (D.height p) = _
  rw [hg, he]

private lemma embedding_near_ends (i : Fin n) {t : ℝ} (hnear : t < 1 / 16 ∨ 1 - 1 / 16 < t) :
    D.embedding !₂[(i : ℝ) + 1, 0, t] = (x i, projIcc 0 1 zero_le_one t) := by
  rw [D.embedding_line, D.twist.eq_self _ _ (fun hu => by
    rcases hnear with h | h <;> linarith [hu.1, hu.2]), ← B.disc_point i]
  push_cast
  rfl

/-- Some slab map has the image of the embedding and its values on the lines of the end
points. -/
theorem exists_slabMap_image [IsManifold I ∞ S] [T2Space S]
    (o : ManifoldOrientation (surfaceCylinderModel I) (S × unitInterval)) :
    ∃ F : SlabMap o x B.numBands,
      F.toFun '' slabDomain n B.numBands = D.embedding '' slabDomain n B.numBands ∧
      ∀ (i : Fin n) (t : ℝ), F.toFun !₂[(i : ℝ) + 1, 0, t] =
        cylinderPoint (B.disc (D.twist.toFun ((i : ℝ) + 1, t))) t := by
  obtain ⟨F, hF⟩ := exists_slabMap_of_injOn o
    (contMDiffOn_cylinderPoint (fun p hp => (D.contMDiffAt_shadow hp).contMDiffWithinAt)
      (fun p hp => (D.contDiffAt_height hp).contDiffWithinAt)
      fun p hp => Ioo_subset_Icc_self (D.height_mem hp))
    D.injOn_embedding (fun p hp => D.isInteriorPoint_embedding hp)
    (fun p hp => injective_differential_cylinderPoint (D.contMDiffAt_shadow hp)
      (D.contDiffAt_height hp) (D.height_mem hp) (D.eq_zero_of_differential_shadow hp))
    ⟨1 / 16, by norm_num, fun i t _ hnear => D.embedding_near_ends i hnear⟩
  refine ⟨F, ?_⟩
  rcases hF with hF | hF
  · rw [hF]; exact ⟨rfl, D.embedding_line⟩
  have hmem : ∀ p ∈ slabDomain n B.numBands,
      (!₂[p 0, -p 1, p 2] : V) ∈ slabDomain n B.numBands := fun p hp =>
    ⟨by simpa using hp.1, fun ⟨j, hj, hj'⟩ => hp.2 ⟨j, by simpa using hj, by simpa using hj'⟩⟩
  rw [hF, image_comp]
  refine ⟨congrArg _ (Subset.antisymm (image_subset_iff.2 hmem) fun p hp => ⟨_, hmem p hp, ?_⟩),
    fun i t => ?_⟩
  · ext i; fin_cases i <;> simp
  · rw [← D.embedding_line]
    exact congrArg D.embedding (by ext k; fin_cases k <;> simp)

end Profiles

end BandSurface

end Canon
