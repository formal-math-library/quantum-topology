import Canon.Other.Proofs.Lemmas.Manifold.CompactCutoff
import Canon.Other.Proofs.Lemmas.Manifold.CompactSupportFlow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Convex.Combination
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Transverse surfaces near the boundary of a tetrahedron

A regular surface transverse to all faces of a tetrahedron is a product near the boundary of the
tetrahedron. The height is the product of the barycentric coordinates. Moving towards the centre,
corrected by the gradient along the face through the point, gives a field which is tangent to the
surface and makes each small coordinate grow; its flow lines cross the small heights once.

## Main definitions

* `Canon.Chartwise.baryHeight`: the product of the barycentric coordinates.

## Main results

* `Canon.Chartwise.exists_shell`: the zeros are products near the boundary.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Chartwise

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The product of the barycentric coordinates, the height above the boundary of a tetrahedron. -/
def baryHeight (b : AffineBasis (Fin 4) ℝ E3) (x : E3) : ℝ := ∏ i, b.coord i x

variable (b : AffineBasis (Fin 4) ℝ E3)

/-- The linear part of a barycentric coordinate. -/
private def coordLinear (a : Fin 4) : E3 →L[ℝ] ℝ := (b.coord a).linear.toContinuousLinearMap

private theorem coordLinear_sub (a : Fin 4) (x y : E3) :
    coordLinear b a (x - y) = b.coord a x - b.coord a y :=
  (b.coord a).linearMap_vsub x y

private theorem hasFDerivAt_coord (a : Fin 4) (x : E3) :
    HasFDerivAt (fun y => b.coord a y) (coordLinear b a) x := by
  have e : (fun y => b.coord a y) = fun y => coordLinear b a y + b.coord a 0 := funext fun y => by
    have := coordLinear_sub b a y 0
    rw [sub_zero] at this
    linarith
  exact e ▸ (coordLinear b a).hasFDerivAt.add_const _

private theorem continuous_coord (a : Fin 4) : Continuous fun y => b.coord a y :=
  continuous_iff_continuousAt.2 fun x => (hasFDerivAt_coord b a x).continuousAt

/-- The height is continuous. -/
theorem continuous_baryHeight : Continuous (baryHeight b) :=
  continuous_finsetProd _ fun a _ => continuous_coord b a

private theorem fderiv_baryHeight_apply (x v : E3) :
    fderiv ℝ (baryHeight b) x v =
      ∑ a, (∏ c ∈ Finset.univ.erase a, b.coord c x) * coordLinear b a v := by
  have := (HasFDerivAt.finsetProd (u := Finset.univ) (g := fun a y => b.coord a y)
    fun a _ => hasFDerivAt_coord b a x).fderiv
  rw [show baryHeight b = fun y => ∏ a, b.coord a y from rfl, this]
  simp

/-- The inside of a tetrahedron consists of its points of positive height. -/
theorem mem_interior_convexHull_iff_baryHeight_pos (x : E3) :
    x ∈ interior (convexHull ℝ (range b)) ↔ x ∈ convexHull ℝ (range b) ∧ 0 < baryHeight b x := by
  rw [b.interior_convexHull, b.convexHull_eq_nonneg_coord]
  refine ⟨fun h => ⟨fun i => (h i).le, Finset.prod_pos fun i _ => h i⟩, fun h i =>
    lt_of_le_of_ne (h.1 i) fun e => h.2.ne' (Finset.prod_eq_zero (Finset.mem_univ i) e.symm)⟩

variable (f : E3 → ℝ)

/-- The gradient of `f` along the face through a point. -/
private def faceGradient (x : E3) : E3 :=
  ∑ a, (b.coord a x * fderiv ℝ f x (b a - x)) • (b a - x)

/-- The surface in the tetrahedron. -/
private def edgePiece : Set E3 := {x | f x = 0} ∩ convexHull ℝ (range b)

private theorem sum_coord_smul_sub (x : E3) : ∑ a, b.coord a x • (b a - x) = 0 := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, b.sum_coord_apply_eq_one,
    one_smul, b.linear_combination_coord_eq_self, sub_self]

private theorem coordLinear_faceGradient (a : Fin 4) (x : E3) :
    coordLinear b a (faceGradient b f x) = b.coord a x * fderiv ℝ f x (b a - x) := by
  have h0 : ∑ c, b.coord c x * fderiv ℝ f x (b c - x) = 0 := by
    have := congrArg (fderiv ℝ f x) (sum_coord_smul_sub b x)
    simpa [map_sum] using this
  simp only [faceGradient, map_sum, map_smul, coordLinear_sub, b.coord_apply, smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h0, zero_mul, sub_zero]
  simp

private theorem fderiv_faceGradient (x : E3) :
    fderiv ℝ f x (faceGradient b f x) = ∑ a, b.coord a x * fderiv ℝ f x (b a - x) ^ 2 := by
  simp only [faceGradient, map_sum, map_smul, smul_eq_mul, sq, mul_assoc]

variable {f}

private theorem isCompact_edgePiece (hf : Continuous f) : IsCompact (edgePiece b f) :=
  ((finite_range b).isCompact_convexHull ℝ).inter_left (isClosed_eq hf continuous_const)

/-- A field tangent to the levels of `f` which moves the points of the surface off every face they
are on. -/
private theorem exists_inward_field (hf : ContDiff ℝ ∞ f)
    (hD : ∀ x ∈ edgePiece b f, 0 < fderiv ℝ f x (faceGradient b f x)) :
    ∃ (V : E3 → E3) (m : Fin 4 → E3 → ℝ), ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      (∀ x, fderiv ℝ f x (V x) = 0) ∧ (∀ a, ContinuousOn (m a) (edgePiece b f)) ∧
      ∀ a, ∀ x ∈ edgePiece b f, coordLinear b a (V x) = 1 / 4 - b.coord a x * m a x := by
  set c := Finset.univ.centroid ℝ b
  set U := faceGradient b f
  set D := fun x => fderiv ℝ f x (U x)
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right le_rfl
  have hcoord : ∀ a, ContDiff ℝ ∞ fun x => b.coord a x := fun a => by
    have e : (fun x => b.coord a x) = fun x => coordLinear b a x + b.coord a 0 :=
      funext fun y => by
        have := coordLinear_sub b a y 0
        rw [sub_zero] at this
        linarith
    exact e ▸ (coordLinear b a).contDiff.add contDiff_const
  have hU : ContDiff ℝ ∞ U := ContDiff.sum fun a _ =>
    ((hcoord a).mul (hdf.clm_apply (contDiff_const.sub contDiff_id))).smul
      (contDiff_const.sub contDiff_id)
  have hDs : ContDiff ℝ ∞ D := hdf.clm_apply hU
  set k := fun x => fderiv ℝ f x (c - x) / D x
  set Ω := {x | 0 < D x}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const hDs.continuous
  have hk : ∀ x ∈ Ω, ContDiffAt ℝ ∞ k x := fun x hx =>
    ((hdf.clm_apply (contDiff_const.sub contDiff_id)).contDiffAt).div hDs.contDiffAt hx.ne'
  obtain ⟨G, hG, hcG, hGΩ⟩ := exists_compact_between (isCompact_edgePiece b hf.continuous) hΩ hD
  obtain ⟨χ, N, hχ, -, hFN, hχ1, hχG, -⟩ :=
    exists_cutoff_of_isCompact (E := E3)
      (M := E3) (isCompact_edgePiece b hf.continuous)
      isOpen_interior hcG
  let V : E3 → E3 := fun x => χ x • ((c - x) - k x • U x)
  have hVc : HasCompactSupport V := HasCompactSupport.intro' (hG.of_isClosed_subset
      (isClosed_tsupport χ) (hχG.trans interior_subset)) (isClosed_tsupport χ) fun x hx => by
    simp [V, image_eq_zero_of_notMem_tsupport hx]
  refine ⟨V, fun a x => 1 + k x * fderiv ℝ f x (b a - x), contDiff_iff_contDiffAt.2 fun x => ?_,
    hVc, fun x => ?_, fun a x hx => ?_, fun a x hx => ?_⟩
  · by_cases hx : x ∈ tsupport χ
    · exact hχ.contDiff.contDiffAt.smul ((contDiffAt_const.sub contDiffAt_id).sub
        ((hk x (hGΩ (interior_subset (hχG hx)))).smul hU.contDiffAt))
    · refine (contDiffAt_const (c := (0 : E3))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp [V, hy]
  · by_cases hx : x ∈ tsupport χ
    · have : D x ≠ 0 := (hGΩ (interior_subset (hχG hx)) : 0 < D x).ne'
      simp only [V, map_smul, map_sub, smul_eq_mul]
      rw [show fderiv ℝ f x (U x) = D x from rfl]
      simp only [k, map_sub]
      rw [div_mul_cancel₀ _ this, sub_self, mul_zero]
    · simp [V, image_eq_zero_of_notMem_tsupport hx]
  · refine ((continuousAt_const.add ((hk x (hD x hx)).continuousAt.mul ?_))).continuousWithinAt
    exact (hdf.continuous.clm_apply (continuous_const.sub continuous_id)).continuousAt
  · simp only [V, hχ1 x (hFN hx), one_smul]
    rw [map_sub (coordLinear b a), map_smul, coordLinear_faceGradient, coordLinear_sub,
      show b.coord a c = 1 / 4 by rw [b.coord_apply_centroid (Finset.mem_univ a)]; simp,
      smul_eq_mul]
    ring

/-- Near the boundary a field as in `exists_inward_field` raises the height. -/
private theorem exists_height_increasing (hf : Continuous f) {V : E3 → E3}
    {m : Fin 4 → E3 → ℝ} (hm : ∀ a, ContinuousOn (m a) (edgePiece b f))
    (hV : ∀ a, ∀ x ∈ edgePiece b f, coordLinear b a (V x) = 1 / 4 - b.coord a x * m a x) :
    ∃ ε > (0 : ℝ), ∀ x ∈ edgePiece b f, 0 < baryHeight b x → baryHeight b x ≤ ε →
      0 < fderiv ℝ (baryHeight b) x (V x) := by
  have hM : ∀ a, ∃ M, ∀ x ∈ edgePiece b f, |m a x| ≤ M := fun a =>
    ((isCompact_edgePiece b hf).exists_bound_of_continuousOn (hm a)).imp fun M hM x hx => hM x hx
  choose M hM using hM
  set S := 1 + ∑ a, |M a|
  have hS : 0 < S := by positivity
  refine ⟨(1 / (8 * S)) ^ 4, by positivity, fun x hx hpos hle => ?_⟩
  have hnn : ∀ a, 0 < b.coord a x := fun a => by
    have := (mem_interior_convexHull_iff_baryHeight_pos b x).2 ⟨hx.2, hpos⟩
    rw [b.interior_convexHull] at this
    exact this a
  obtain ⟨a₀, ha₀⟩ : ∃ a, b.coord a x ≤ 1 / (8 * S) := by
    by_contra h
    push Not at h
    refine hle.not_gt ?_
    calc (1 / (8 * S)) ^ 4 = ∏ _a : Fin 4, (1 / (8 * S)) := by simp
      _ < baryHeight b x := Finset.prod_lt_prod_of_nonempty (fun a _ => by positivity)
          (fun a _ => h a) Finset.univ_nonempty
  rw [fderiv_baryHeight_apply]
  have hterm : ∀ a, (∏ c ∈ Finset.univ.erase a, b.coord c x) * coordLinear b a (V x) =
      baryHeight b x * (1 / (4 * b.coord a x) - m a x) := fun a => by
    rw [hV a x hx, show baryHeight b x = ∏ c, b.coord c x from rfl,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
    have := (hnn a).ne'
    field_simp
  simp only [hterm, ← Finset.mul_sum]
  refine mul_pos hpos ?_
  rw [Finset.sum_sub_distrib]
  have h₁ : 1 / (4 * b.coord a₀ x) ≤ ∑ a, 1 / (4 * b.coord a x) :=
    Finset.single_le_sum (f := fun a => 1 / (4 * b.coord a x))
      (fun a _ => by have := hnn a; positivity) (Finset.mem_univ a₀)
  have h₂ : 2 * S ≤ 1 / (4 * b.coord a₀ x) := by
    rw [le_div_iff₀ (by have := hnn a₀; positivity)]
    rw [le_div_iff₀ (by positivity)] at ha₀
    linarith
  have h₃ : ∑ a, m a x ≤ ∑ a, |M a| :=
    Finset.sum_le_sum fun a _ => (le_abs_self _).trans ((hM a x hx).trans (le_abs_self _))
  have : ∑ a, |M a| = S - 1 := by simp [S]
  linarith

/-- A surface transverse to the faces of a tetrahedron is a product at small heights. -/
private theorem exists_shell_surface (hf : ContDiff ℝ ∞ f)
    (hD : ∀ x ∈ edgePiece b f, 0 < fderiv ℝ f x (faceGradient b f x)) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      (∀ x ∈ edgePiece b f, 0 < baryHeight b x → baryHeight b x ≤ ε →
        ∃ v, fderiv ℝ f x v = 0 ∧ fderiv ℝ (baryHeight b) x v ≠ 0) ∧
      ∃ G : ({x // x ∈ edgePiece b f ∧ baryHeight b x = ε}) × Icc (0 : ℝ) ε → E3,
        IsEmbedding G ∧ range G = edgePiece b f ∩ {x | baryHeight b x ≤ ε} ∧
          (∀ q, baryHeight b (G q) = q.2) ∧ ∀ q, (q.2 : ℝ) = ε → G q = q.1 := by
  obtain ⟨V, m, hVs, hVc, hfV, hm, hV⟩ := exists_inward_field b hf hD
  obtain ⟨ε₀, hε₀, hraise⟩ := exists_height_increasing b hf.continuous hm hV
  refine ⟨ε₀, hε₀, fun ε hε hεle => ⟨fun x hx h1 h2 =>
    ⟨V x, hfV x, (hraise x hx h1 (h2.trans hεle)).ne'⟩, ?_⟩⟩
  set H := baryHeight b
  have hH : Continuous H := continuous_baryHeight b
  have hcm : CMDiff ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (⟨x, V x⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) :=
    contMDiff_vectorSpace_iff_contDiff.2 hVs
  have hK : IsCompact (tsupport V) := hVc
  have hV0 : ∀ x ∉ tsupport V, V x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  obtain ⟨Φ, h0, hadd, hint, -⟩ := exists_flow_of_eq_zero (v := V) hcm hK hV0
  have hΦ : Continuous fun p : ℝ × E3 => Φ p.1 p.2 :=
    (contMDiff_flow_of_eq_zero (v := V) hcm h0 hint hK hV0).continuous
  have hder : ∀ x t, HasDerivAt (fun t => Φ t x) (V (Φ t x)) t := fun x t => by
    have this : HasFDerivAt (fun t => Φ t x) ((1 : ℝ →L[ℝ] ℝ).smulRight (V (Φ t x))) t :=
      hasMFDerivAt_iff_hasFDerivAt.1 (hint x t)
    simpa using this.hasDerivAt
  have hcurve : ∀ x, Continuous fun t => Φ t x := fun x =>
    hΦ.comp (continuous_id.prodMk continuous_const)
  have hconst : ∀ x t, f (Φ t x) = f x := fun x t => by
    have hd : ∀ s, HasDerivAt (fun s => f (Φ s x)) 0 s := fun s => by
      have := ((hf.differentiable (by simp)) (Φ s x)).hasFDerivAt.comp_hasDerivAt s (hder x s)
      rwa [hfV] at this
    rw [is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0,
      h0]
  have hmem : ∀ x, f x = 0 → ∀ t, (Φ t x ∈ edgePiece b f ↔ ∀ a, 0 ≤ b.coord a (Φ t x)) :=
    fun x hx t => by
      rw [edgePiece, b.convexHull_eq_nonneg_coord]
      exact ⟨fun h => h.2, fun h => ⟨(hconst x t).trans hx, h⟩⟩
  have hdc : ∀ x a t, HasDerivAt (fun t => b.coord a (Φ t x)) (coordLinear b a (V (Φ t x))) t :=
    fun x a t => (hasFDerivAt_coord b a _).comp_hasDerivAt t (hder x t)
  -- the edgePiece is kept forwards, and left for the inside
  have hfwd : ∀ x ∈ edgePiece b f, ∀ t : ℝ, 0 ≤ t → Φ t x ∈ edgePiece b f := by
    intro x hx t ht
    have hcl : IsClosed ((fun t => Φ t x) ⁻¹' edgePiece b f) :=
      (isCompact_edgePiece b hf.continuous).isClosed.preimage (hcurve x)
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (hcl.inter isClosed_Icc)
      (by simpa [h0] using hx) (fun s hs => ?_) (right_mem_Icc.2 ht)
    have hs' := (hmem x hx.1 s).1 hs.1
    have hall : ∀ a, ∀ᶠ u in 𝓝[>] s, 0 ≤ b.coord a (Φ u x) := fun a => by
      rcases (hs' a).lt_or_eq with hpos | hzero
      · exact (((hdc x a s).continuousAt.eventually_mem (isOpen_Ioi.mem_nhds hpos)).filter_mono
          nhdsWithin_le_nhds).mono fun u hu => le_of_lt hu
      · have hd : 0 < coordLinear b a (V (Φ s x)) := by
          rw [hV a _ hs.1, ← hzero]; norm_num
        filter_upwards [((hasDerivAt_iff_tendsto_slope.1 (hdc x a s)).mono_left
          (nhdsWithin_mono _ (show Ioi s ⊆ {s}ᶜ from fun u hu => ne_of_gt hu))).eventually
          (Ioi_mem_nhds hd),
          self_mem_nhdsWithin] with u hu hus
        rw [slope_def_field, ← hzero, sub_zero] at hu
        exact ((div_pos_iff_of_pos_right (sub_pos.2 hus)).1 hu).le
    filter_upwards [eventually_all.2 hall] with u hu
    exact (hmem x hx.1 u).2 hu
  have hin : ∀ x ∈ edgePiece b f, ∀ t : ℝ, 0 < t → 0 < H (Φ t x) := by
    intro x hx t ht
    refine Finset.prod_pos fun a _ =>
      lt_of_le_of_ne ((hmem x hx.1 t).1 (hfwd x hx t ht.le) a) fun hzero => ?_
    have hd : 0 < coordLinear b a (V (Φ t x)) := by
      rw [hV a _ (hfwd x hx t ht.le), ← hzero]; norm_num
    obtain ⟨u, hu, hut, hu0⟩ := ((((hasDerivAt_iff_tendsto_slope.1 (hdc x a t)).mono_left
      (nhdsWithin_mono _ (show Iio t ⊆ {t}ᶜ from fun u hu => ne_of_lt hu))).eventually
      (Ioi_mem_nhds hd)).and
      ((show ∀ᶠ u in 𝓝[<] t, u < t from self_mem_nhdsWithin).and
        (show ∀ᶠ u in 𝓝[<] t, 0 < u from
          eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds ht)))).exists
    rw [slope_def_field, ← hzero, sub_zero, div_pos_iff] at hu
    rcases hu with ⟨-, hh⟩ | ⟨hh, -⟩
    · exact absurd hh (not_lt.2 (sub_nonpos.2 (le_of_lt hut)))
    · exact hh.not_ge ((hmem x hx.1 u).1 (hfwd x hx u (le_of_lt hu0)) a)
  have hHd : ∀ y, HasFDerivAt H (fderiv ℝ H y) y := fun y => by
    have := HasFDerivAt.finsetProd (u := Finset.univ) (g := fun a y => b.coord a y)
      fun a _ => hasFDerivAt_coord b a y
    exact this.differentiableAt.hasFDerivAt
  have hdH : ∀ x t, HasDerivAt (fun t => H (Φ t x)) (fderiv ℝ H (Φ t x) (V (Φ t x))) t :=
    fun x t => HasFDerivAt.comp_hasDerivAt (l := H) t (hHd (Φ t x)) (hder x t)
  have hHc : ∀ x, Continuous fun t => H (Φ t x) := fun x => hH.comp (hcurve x)
  -- small heights come before the others and grow strictly
  have hlow : ∀ x ∈ edgePiece b f, ∀ t : ℝ, 0 ≤ t → H (Φ t x) ≤ ε →
      ∀ s : ℝ, 0 ≤ s → s ≤ t → H (Φ s x) ≤ ε := by
    intro x hx t ht hHt s hs hst
    by_contra! hbig
    set A := Icc s t ∩ {u | H (Φ u x) ≤ ε}
    have hA : IsClosed A := isClosed_Icc.inter (isClosed_le (hHc x) continuous_const)
    have hAne : A.Nonempty := ⟨t, ⟨hst, le_rfl⟩, hHt⟩
    have hAb : BddBelow A := ⟨s, fun u hu => hu.1.1⟩
    obtain ⟨⟨hsu, hut⟩, hu⟩ := hA.csInf_mem hAne hAb
    set u := sInf A
    have hsu' : s < u := lt_of_le_of_ne hsu fun e => hbig.not_ge (e ▸ hu)
    have hd : 0 < fderiv ℝ H (Φ u x) (V (Φ u x)) :=
      hraise _ (hfwd x hx u (by linarith)) (hin x hx u (by linarith)) (hu.trans hεle)
    obtain ⟨w, hw, hwu, hws⟩ := ((((hasDerivAt_iff_tendsto_slope.1 (hdH x u)).mono_left
      (nhdsWithin_mono _ (show Iio u ⊆ {u}ᶜ from fun w hw => ne_of_lt hw))).eventually
      (Ioi_mem_nhds hd)).and
      ((show ∀ᶠ w in 𝓝[<] u, w < u from self_mem_nhdsWithin).and
        (show ∀ᶠ w in 𝓝[<] u, s < w from
          eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hsu')))).exists
    rw [slope_def_field, div_pos_iff] at hw
    rcases hw with ⟨-, hh⟩ | ⟨hh, -⟩
    · exact absurd hh (not_lt.2 (sub_nonpos.2 (le_of_lt hwu)))
    · have hwA : H (Φ w x) ≤ ε := by linarith [show H (Φ u x) ≤ ε from hu]
      exact absurd (csInf_le hAb (show w ∈ A from
        ⟨⟨le_of_lt hws, (le_of_lt hwu).trans hut⟩, hwA⟩)) (not_le.2 hwu)
  have hmono : ∀ x ∈ edgePiece b f, ∀ t : ℝ, 0 ≤ t → H (Φ t x) ≤ ε →
      StrictMonoOn (fun t => H (Φ t x)) (Icc 0 t) := fun x hx t ht hHt =>
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (hHc x).continuousOn
      (fun s _ => (hdH x s).hasDerivWithinAt) fun s hs => by
        rw [interior_Icc] at hs
        exact hraise _ (hfwd x hx s hs.1.le) (hin x hx s hs.1)
          ((hlow x hx t ht hHt s hs.1.le hs.2.le).trans hεle)
  -- the crossing time
  set T := edgePiece b f ∩ {x | H x ≤ ε}
  have hT : IsCompact T :=
    (isCompact_edgePiece b hf.continuous).inter_right (isClosed_le hH continuous_const)
  have hreach : ∀ x ∈ T, ∃ t : ℝ, 0 ≤ t ∧ H (Φ t x) = ε := by
    intro x hx
    by_contra! hne
    have hle : ∀ t : ℝ, 0 ≤ t → H (Φ t x) ≤ ε := fun t ht => by
      by_contra! hbig
      obtain ⟨s, hs, hse⟩ := intermediate_value_Icc ht (hHc x).continuousOn
        (show ε ∈ Icc (H (Φ 0 x)) (H (Φ t x)) from ⟨by rw [h0]; exact hx.2, hbig.le⟩)
      exact hne s hs.1 hse
    have h1 : ∀ t : ℝ, 1 ≤ t → H (Φ 1 x) ≤ H (Φ t x) := fun t ht =>
      (hmono x hx.1 t (zero_le_one.trans ht) (hle t (zero_le_one.trans ht))).monotoneOn
        ⟨zero_le_one, ht⟩ ⟨zero_le_one.trans ht, le_rfl⟩ ht
    set C := edgePiece b f ∩ {y | H (Φ 1 x) ≤ H y ∧ H y ≤ ε}
    have hC : IsCompact C := (isCompact_edgePiece b hf.continuous).inter_right
      ((isClosed_le continuous_const hH).inter (isClosed_le hH continuous_const))
    have hCne : C.Nonempty := ⟨Φ 1 x, hfwd x hx.1 1 zero_le_one, le_rfl, hle 1 zero_le_one⟩
    have hcd : Continuous fun y => fderiv ℝ H y (V y) := by
      simp only [H, fderiv_baryHeight_apply]
      exact continuous_finsetSum _ fun a _ =>
        (continuous_finsetProd _ fun c _ => continuous_coord b c).mul
          ((coordLinear b a).continuous.comp hVs.continuous)
    obtain ⟨y₀, hy₀, hmin⟩ := hC.exists_isMinOn hCne hcd.continuousOn
    set q := fderiv ℝ H y₀ (V y₀)
    have hq : 0 < q :=
      hraise y₀ hy₀.1 ((hin x hx.1 1 one_pos).trans_le hy₀.2.1) (hy₀.2.2.trans hεle)
    have hlin : ∀ t : ℝ, 1 ≤ t → q * (t - 1) ≤ H (Φ t x) - H (Φ 1 x) := fun t ht =>
      (convex_Ici (1 : ℝ)).mul_sub_le_image_sub_of_le_deriv (hHc x).continuousOn
        (fun s _ => (hdH x s).differentiableAt.differentiableWithinAt) (fun s hs => by
          rw [interior_Ici] at hs
          rw [(hdH x s).deriv]
          exact hmin ⟨hfwd x hx.1 s (zero_le_one.trans hs.le), h1 s hs.le,
            hle s (zero_le_one.trans hs.le)⟩) 1 (mem_Ici.2 le_rfl) t ht ht
    have h2 := hlin (1 + (ε + 1) / q) (le_add_of_nonneg_right (by positivity))
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hq.ne'] at h2
    linarith [hle (1 + (ε + 1) / q) (by positivity), hin x hx.1 1 one_pos]
  choose! τ hτ0 hτ using hreach
  have hbefore : ∀ x ∈ T, ∀ t : ℝ, 0 ≤ t → t < τ x → H (Φ t x) < ε := fun x hx t ht htτ =>
    (hmono x hx.1 (τ x) (hτ0 x hx) (hτ x hx).le ⟨ht, htτ.le⟩
      ⟨hτ0 x hx, le_rfl⟩ htτ).trans_eq (hτ x hx)
  have hafter : ∀ x ∈ T, ∀ t : ℝ, τ x < t → ε < H (Φ t x) := fun x hx t htτ => by
    by_contra! hle
    have := hmono x hx.1 t ((hτ0 x hx).trans htτ.le) hle ⟨hτ0 x hx, htτ.le⟩
      ⟨(hτ0 x hx).trans htτ.le, le_rfl⟩ htτ
    simp only [hτ x hx] at this
    exact this.not_ge hle
  have hτc : ContinuousOn τ T := fun x hx => by
    refine tendsto_order.2 ⟨fun l hl => ?_, fun l hl => ?_⟩
    · rcases lt_or_ge l 0 with hl0 | hl0
      · exact eventually_of_mem self_mem_nhdsWithin fun y hy => hl0.trans_le (hτ0 y hy)
      have : ∀ᶠ y in 𝓝[T] x, H (Φ l y) < ε :=
        eventually_nhdsWithin_of_eventually_nhds ((hH.comp (hΦ.comp
          (continuous_const.prodMk continuous_id))).continuousAt.eventually_mem
            (Iio_mem_nhds (hbefore x hx l hl0 hl)))
      filter_upwards [this, self_mem_nhdsWithin] with y hy hyT
      by_contra! hle
      rcases hle.lt_or_eq with hlt | heq
      · exact hy.not_gt (hafter y hyT l hlt)
      · exact hy.ne (heq ▸ hτ y hyT)
    · have : ∀ᶠ y in 𝓝[T] x, ε < H (Φ l y) :=
        eventually_nhdsWithin_of_eventually_nhds ((hH.comp (hΦ.comp
          (continuous_const.prodMk continuous_id))).continuousAt.eventually_mem
            (Ioi_mem_nhds (hafter x hx l hl)))
      filter_upwards [this, self_mem_nhdsWithin] with y hy hyT
      by_contra! hle
      rcases hle.lt_or_eq with hlt | heq
      · exact hy.not_gt (hbefore y hyT l ((hτ0 x hx).trans hl.le) hlt)
      · exact hy.ne' (heq.symm ▸ hτ y hyT)
  -- the foot on the level `ε` and the height are coordinates
  let S := {x // x ∈ edgePiece b f ∧ H x = ε}
  have hH0 : ∀ x ∈ edgePiece b f, 0 ≤ H x := fun x hx =>
    Finset.prod_nonneg fun a _ => by
      have := hx.2
      rw [b.convexHull_eq_nonneg_coord] at this
      exact this a
  let P : T → S × Icc (0 : ℝ) ε := fun x =>
    (⟨Φ (τ x) x, hfwd x x.2.1 _ (hτ0 x x.2), hτ x x.2⟩, ⟨H x, hH0 x x.2.1, x.2.2⟩)
  have hPc : Continuous P := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _)
      ((hH.comp continuous_subtype_val).subtype_mk _)
    exact hΦ.comp (hτc.domRestrict.prodMk continuous_subtype_val)
  have hPi : Function.Injective P := fun x y hxy => by
    wlog hle : τ y ≤ τ x generalizing x y
    · exact (this y x hxy.symm (le_of_lt (not_le.1 hle))).symm
    have e1 : Φ (τ x) (x : E3) = Φ (τ y) y := congrArg (fun p => (p.1 : E3)) hxy
    have e2 : H (x : E3) = H y := congrArg (fun p => (p.2 : ℝ)) hxy
    have e3 : Φ (τ x - τ y) (x : E3) = y := by
      rw [sub_eq_neg_add, hadd, e1, ← hadd, neg_add_cancel, h0]
    rcases (sub_nonneg.2 hle).lt_or_eq with hlt | heq
    · have := hmono x x.2.1 (τ x) (hτ0 x x.2) (hτ x x.2).le ⟨le_rfl, hτ0 x x.2⟩
        ⟨hlt.le, sub_le_self _ (hτ0 y y.2)⟩ hlt
      simp only [h0, e3, e2] at this
      exact absurd this (lt_irrefl _)
    · exact Subtype.ext (by rw [← e3, ← heq, h0])
  obtain ⟨R₀, hR₀⟩ := hT.bddAbove_image hτc
  have hPs : Function.Surjective P := by
    rintro ⟨⟨y, hyF, hy⟩, ⟨l, hl0, hl⟩⟩
    set B := {R | 0 ≤ R ∧ Φ (-R) y ∈ edgePiece b f}
    have hBT : ∀ R ∈ B, Φ (-R) y ∈ T ∧ τ (Φ (-R) y) = R := fun R hR => by
      have e : Φ R (Φ (-R) y) = y := by rw [← hadd, add_neg_cancel, h0]
      have hmemT : Φ (-R) y ∈ T := ⟨hR.2, by
        have := hlow _ hR.2 R hR.1 (by rw [e]; exact hy.le) 0 le_rfl hR.1
        rwa [h0] at this⟩
      refine ⟨hmemT, le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)⟩
      · have := hbefore _ hmemT R hR.1 hlt
        rw [e, hy] at this
        exact lt_irrefl _ this
      · have := hafter _ hmemT R hlt
        rw [e, hy] at this
        exact lt_irrefl _ this
    have hBb : BddAbove B :=
      ⟨R₀, fun R hR => (hBT R hR).2 ▸ hR₀ (mem_image_of_mem τ (hBT R hR).1)⟩
    have hBc : IsClosed B := isClosed_Ici.inter
      ((isCompact_edgePiece b hf.continuous).isClosed.preimage ((hcurve y).comp continuous_neg))
    obtain ⟨hR0, hRF⟩ := hBc.csSup_mem ⟨0, le_rfl, by rwa [neg_zero, h0]⟩ hBb
    set R := sSup B
    have hbot : H (Φ (-R) y) = 0 := by
      refine le_antisymm (not_lt.1 fun hpos => ?_) (hH0 _ hRF)
      have hint' : ∀ a, 0 < b.coord a (Φ (-R) y) := fun a => by
        have := (mem_interior_convexHull_iff_baryHeight_pos b _).2 ⟨hRF.2, hpos⟩
        rw [b.interior_convexHull] at this
        exact this a
      have hopen : ∀ᶠ u in 𝓝 R, ∀ a, 0 < b.coord a (Φ (-u) y) := eventually_all.2 fun a =>
        ((continuous_coord b a).comp ((hcurve y).comp continuous_neg)).continuousAt.eventually_mem
          (Ioi_mem_nhds (hint' a))
      obtain ⟨u, hu, huR⟩ := ((hopen.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi R))).exists
      exact (not_le.2 huR) (le_csSup hBb
        ⟨hR0.trans (le_of_lt huR), (hmem y hyF.1 _).2 fun a => (hu a).le⟩)
    obtain ⟨s, hs, hsl⟩ := intermediate_value_Icc hR0 (hHc (Φ (-R) y)).continuousOn
      (show l ∈ Icc (H (Φ 0 (Φ (-R) y))) (H (Φ R (Φ (-R) y))) from
        ⟨by rwa [h0, hbot], by rwa [← hadd, add_neg_cancel, h0, hy]⟩)
    have hsB : R - s ∈ B := ⟨sub_nonneg.2 hs.2, by
      rw [neg_sub, sub_eq_add_neg, hadd]
      exact hfwd _ hRF s hs.1⟩
    refine ⟨⟨_, (hBT _ hsB).1⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · show Φ (τ (Φ (-(R - s)) y)) (Φ (-(R - s)) y) = y
      rw [(hBT _ hsB).2, ← hadd, add_neg_cancel, h0]
    · show H (Φ (-(R - s)) y) = l
      rw [neg_sub, sub_eq_add_neg, hadd]
      exact hsl
  have : CompactSpace T := isCompact_iff_compactSpace.1 hT
  let e : T ≃ₜ S × Icc (0 : ℝ) ε :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective P ⟨hPi, hPs⟩) hPc
  refine ⟨fun q => (e.symm q).1, IsEmbedding.subtypeVal.comp e.symm.isEmbedding, ?_, fun q => ?_,
    fun q hq => ?_⟩
  · rw [range_comp' Subtype.val e.symm, e.symm.surjective.range_eq, image_univ,
      Subtype.range_coe_subtype]
    rfl
  · conv_rhs => rw [← e.apply_symm_apply q]
    rfl
  · have h1 : H (e.symm q).1 = ε :=
      (congrArg (fun p => (p.2 : ℝ)) (e.apply_symm_apply q)).trans hq
    have h2 : τ (e.symm q).1 = 0 := by
      refine le_antisymm (not_lt.1 fun hlt => ?_) (hτ0 _ (e.symm q).2)
      have := hbefore _ (e.symm q).2 0 le_rfl hlt
      rw [h0, h1] at this
      exact lt_irrefl _ this
    have h3 : Φ (τ (e.symm q).1) (e.symm q).1 = q.1 :=
      congrArg (fun p => (p.1 : E3)) (e.apply_symm_apply q)
    rwa [h2, h0] at h3

variable {b}

/-- Transversality to the faces makes the gradient along the face through a zero non-zero. -/
private theorem fderiv_faceGradient_pos (ht : ∀ u : Finset E3, (u : Set E3) ⊆ range b →
      ∀ y ∈ convexHull ℝ (u : Set E3), f y = 0 →
        ∃ v ∈ vectorSpan ℝ (u : Set E3), fderiv ℝ f y v ≠ 0)
    {x : E3} (hx : x ∈ edgePiece b f) : 0 < fderiv ℝ f x (faceGradient b f x) := by
  classical
  have hnn : ∀ a, 0 ≤ b.coord a x := by
    have := hx.2
    rwa [b.convexHull_eq_nonneg_coord] at this
  rw [fderiv_faceGradient]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun a _ => mul_nonneg (hnn a) (sq_nonneg _)) fun h0 => ?_
  have hzero : ∀ a, b.coord a x ≠ 0 → fderiv ℝ f x (b a - x) = 0 := fun a ha => by
    simpa [ha] using (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => mul_nonneg (hnn a) (sq_nonneg _))).1 h0.symm a (Finset.mem_univ a)
  set A := Finset.univ.filter fun a => b.coord a x ≠ 0
  have hxA : ∑ a ∈ A, b.coord a x • b a = x := by
    rw [Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => by
        rw [show b.coord a x = 0 by simpa [A] using ha, zero_smul],
      b.linear_combination_coord_eq_self]
  have hA1 : ∑ a ∈ A, b.coord a x = 1 := by
    rw [Finset.sum_filter_ne_zero, b.sum_coord_apply_eq_one]
  have hAs : (A.image b : Set E3) ⊆ range b := by
    rw [Finset.coe_image]
    exact image_subset_range _ _
  have hxh : x ∈ convexHull ℝ (A.image b : Set E3) := hxA ▸
    (convex_convexHull ℝ _).sum_mem (fun a _ => hnn a) hA1 fun a ha =>
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem b ha))
  obtain ⟨v, hv, hne⟩ := ht _ hAs x hxh hx.1
  refine hne ?_
  rw [vectorSpan_def] at hv
  refine (Submodule.span_le (p := LinearMap.ker (fderiv ℝ f x).toLinearMap)).2 ?_ hv
  rintro _ ⟨p, hp, q, hq, rfl⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq)
  show fderiv ℝ f x (b a - b c) = 0
  rw [← sub_sub_sub_cancel_right (b a) (b c) x, map_sub, hzero a (Finset.mem_filter.1 ha).2,
    hzero c (Finset.mem_filter.1 hc).2, sub_self]

/-- Near the boundary of a tetrahedron the zeros of finitely many functions transverse to all its
faces are transverse to the levels of the height and are products. -/
theorem exists_shell (b : AffineBasis (Fin 4) ℝ E3) {n : ℕ} {f : ℕ → E3 → ℝ}
    (hf : ∀ i ≤ n, ContDiff ℝ ∞ (f i))
    (ht : ∀ i ≤ n, ∀ u : Finset E3, (u : Set E3) ⊆ range b →
      ∀ y ∈ convexHull ℝ (u : Set E3), f i y = 0 →
        ∃ v ∈ vectorSpan ℝ (u : Set E3), fderiv ℝ (f i) y v ≠ 0) :
    let Δ := convexHull ℝ (range b)
    let F := fun i => {x | f i x = 0} ∩ Δ
    ∃ ε > (0 : ℝ),
      (∀ i ≤ n, ∀ x ∈ F i, 0 < baryHeight b x → baryHeight b x ≤ ε →
        ∃ v, fderiv ℝ (f i) x v = 0 ∧ fderiv ℝ (baryHeight b) x v ≠ 0) ∧
      ∀ i ≤ n, ∃ G : ({x // x ∈ F i ∧ baryHeight b x = ε}) × Icc (0 : ℝ) ε → E3,
        IsEmbedding G ∧ range G = F i ∩ {x | baryHeight b x ≤ ε} ∧
          (∀ q, baryHeight b (G q) = q.2) ∧ ∀ q, (q.2 : ℝ) = ε → G q = q.1 := by
  intro Δ F
  have key := fun i (hi : i ≤ n) => exists_shell_surface (f := f i) b (hf i hi)
    fun x hx => fderiv_faceGradient_pos (ht i hi) hx
  choose ε₀ hε₀ hε₀' using key
  set ε := (Finset.range (n + 1)).attach.inf' ⟨⟨0, by simp⟩, Finset.mem_attach _ _⟩
    fun i => ε₀ i.1 (Finset.mem_range_succ_iff.1 i.2)
  have hε : 0 < ε := (Finset.lt_inf'_iff _).2 fun i _ => hε₀ i.1 _
  have hle : ∀ i (hi : i ≤ n), ε ≤ ε₀ i hi := fun i hi =>
    Finset.inf'_le (fun i : {x // x ∈ Finset.range (n + 1)} =>
      ε₀ i.1 (Finset.mem_range_succ_iff.1 i.2))
      (Finset.mem_attach _ ⟨i, Finset.mem_range_succ_iff.2 hi⟩)
  exact ⟨ε, hε, fun i hi => (hε₀' i hi ε hε (hle i hi)).1,
    fun i hi => (hε₀' i hi ε hε (hle i hi)).2⟩

end Canon.Chartwise

end
