import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveReparam
import Canon.Other.Proofs.Lemmas.Knot.TubularNeighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.Disc.Thickening
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.EdgeExtension

/-!
# A thickened disc below a band

A disc below a curve at level zero is moved slightly so that it leaves the level transversely, and
is thickened so that the edges of the parallel discs are the parallels of the curve in a band
about it, all at level zero.

## Main results

* `LayerCollar.exists_discTube`
-/

noncomputable section

open Set Function Filter Metric Module Real
open scoped Manifold ContDiff Topology InnerProductSpace

namespace Canon

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A smooth map between spaces of the same dimension that is injective and immersive on a compact
set is so near it. -/
theorem exists_isOpen_injOn_of_injective_fderiv {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (hdim : finrank ℝ X = finrank ℝ Y) {f : X → Y}
    (hf : ContDiff ℝ ∞ f) {C : Set X} (hC : IsCompact C) (hinj : InjOn f C)
    (himm : ∀ x ∈ C, Injective (fderiv ℝ f x)) :
    ∃ O, IsOpen O ∧ C ⊆ O ∧ InjOn f O ∧ ∀ x ∈ O, Injective (fderiv ℝ f x) := by
  obtain ⟨W, hW, hCW, hWinj⟩ := hinj.exists_isOpen_superset hC
    (fun x _ => hf.continuous.continuousAt) fun x hx => by
      let e := (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap ⟨himm x hx,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1
          (himm x hx)⟩).toContinuousLinearEquiv
      have he : HasStrictFDerivAt f (e : X →L[ℝ] Y) x :=
        (hf.contDiffAt.hasStrictFDerivAt (by simp)).congr_fderiv (by ext v; rfl)
      exact ⟨_, (he.toOpenPartialHomeomorph f).open_source.mem_nhds
        he.mem_toOpenPartialHomeomorph_source, (he.toOpenPartialHomeomorph f).injOn⟩
  exact ⟨W ∩ fderiv ℝ f ⁻¹' {L | Injective L},
    hW.inter (ContinuousLinearMap.isOpen_injective.preimage (hf.continuous_fderiv (by simp))),
    fun x hx => ⟨hCW hx, himm x hx⟩, hWinj.mono inter_subset_left, fun x hx => hx.2⟩

/-- A path arriving at the zero level from below does so with a velocity that does not point
down. -/
theorem nonneg_snd_of_not_mem {T : (ℝ × ℝ) × ℝ → E3} (hT : ContDiff ℝ ∞ T) {q u : (ℝ × ℝ) × ℝ}
    (hTd : Injective (fderiv ℝ T q)) (hq : q.2 = 0) {γ : ℝ → E3} (hγ1 : γ 1 = T q)
    (hγ : HasDerivAt γ (fderiv ℝ T q u) 1)
    (hout : ∀ r ∈ Ioo (0 : ℝ) 1, γ r ∉ T '' {p | 0 ≤ p.2}) : 0 ≤ u.2 := by
  let e := (LinearEquiv.ofBijective (fderiv ℝ T q).toLinearMap ⟨hTd,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1
      hTd⟩).toContinuousLinearEquiv
  have he : HasStrictFDerivAt T (e : (ℝ × ℝ) × ℝ →L[ℝ] E3) q :=
    (hT.contDiffAt.hasStrictFDerivAt (by simp)).congr_fderiv (by ext v <;> rfl)
  set P := he.toOpenPartialHomeomorph T
  have hsrc : q ∈ P.source := he.mem_toOpenPartialHomeomorph_source
  set L : E3 → (ℝ × ℝ) × ℝ := he.localInverse T e q
  have hL : L (γ 1) = q := hγ1 ▸ P.left_inv hsrc
  have hd : HasDerivAt (fun r => (L (γ r)).2) u.2 1 := by
    have h1 : HasFDerivAt L (e.symm : E3 →L[ℝ] (ℝ × ℝ) × ℝ) (γ 1) :=
      hγ1 ▸ he.to_localInverse.hasFDerivAt
    have h2 := h1.comp_hasDerivAt (1 : ℝ) hγ
    rw [show (e.symm : E3 →L[ℝ] (ℝ × ℝ) × ℝ) (fderiv ℝ T q u) = u from
      e.symm_apply_apply u] at h2
    exact hasFDerivAt_snd.comp_hasDerivAt (1 : ℝ) h2
  refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono _ fun r (hr : r ∈ Iio (1 : ℝ)) => (mem_Iio.1 hr).ne)) ?_
  have htgt : ∀ᶠ r in 𝓝 (1 : ℝ), γ r ∈ P.target :=
    hγ.continuousAt.preimage_mem_nhds (P.open_target.mem_nhds (hγ1 ▸ P.map_source hsrc))
  filter_upwards [nhdsWithin_le_nhds htgt, Ioo_mem_nhdsLT zero_lt_one] with r hr hr01
  have hneg : (L (γ r)).2 < 0 := not_le.1 fun h =>
    hout r hr01 ⟨L (γ r), h, P.right_inv hr⟩
  rw [slope_def_field, hL, hq, sub_zero]
  exact (div_pos_of_neg_of_neg hneg (by linarith [hr01.2])).le

/-- The cross product is orthogonal to both factors. -/
private theorem inner_normalVector (a b : E3) :
    ⟪normalVector a b, a⟫_ℝ = 0 ∧ ⟪normalVector a b, b⟫_ℝ = 0 := by
  constructor <;>
    (simp [normalVector, cross_apply, PiLp.inner_apply, Fin.sum_univ_three]; ring)

/-- The cross product of smooth fields is smooth. -/
private theorem contDiff_cross {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A B : X → E3} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ fun x => normalVector (A x) (B x) := by
  have ha := contDiff_euclidean.1 hA
  have hb := contDiff_euclidean.1 hB
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [normalVector, cross_apply]
  · exact ((ha 1).mul (hb 2)).sub ((ha 2).mul (hb 1))
  · exact ((ha 2).mul (hb 0)).sub ((ha 0).mul (hb 2))
  · exact ((ha 0).mul (hb 1)).sub ((ha 1).mul (hb 0))

/-- A linear map of the plane into space splits into its values at `1` and `I`. -/
private theorem apply_re_im (L : ℂ →L[ℝ] E3) (v : ℂ) :
    L v = v.re • L 1 + v.im • L Complex.I := by
  conv_lhs => rw [← Complex.re_add_im v, show (v.re : ℂ) = v.re • 1 by simp,
    show (v.im : ℂ) * Complex.I = v.im • Complex.I by simp]
  rw [map_add, map_smul, map_smul]

/-- A vector off the normal plane completes an injective image of the plane to a frame. -/
private theorem frame_of_inner_ne_zero {L : ℂ →L[ℝ] E3} (hL : Injective L) {N : E3}
    (hN : ⟪normalVector (L 1) (L Complex.I), N⟫_ℝ ≠ 0) {v : ℂ} {s : ℝ}
    (h : L v + s • N = 0) : v = 0 ∧ s = 0 := by
  have hi := congrArg (fun X => ⟪normalVector (L 1) (L Complex.I), X⟫_ℝ) h
  simp only [apply_re_im L v, inner_add_right, inner_smul_right, inner_zero_right,
    (inner_normalVector _ _).1, (inner_normalVector _ _).2, mul_zero, zero_add] at hi
  have hs : s = 0 := (mul_eq_zero.1 hi).resolve_right hN
  subst hs
  exact ⟨(injective_iff_map_eq_zero L).1 hL v (by simpa using h), rfl⟩

/-- The normal of an injective image of the plane is not zero. -/
private theorem inner_normal_self_ne_zero {L : ℂ →L[ℝ] E3} (hL : Injective L) :
    ⟪normalVector (L 1) (L Complex.I), normalVector (L 1) (L Complex.I)⟫_ℝ ≠ 0 := by
  intro h0
  have hz := inner_self_eq_zero.1 h0
  have h := frame_independent (T := L 1) (v := L Complex.I) (a := 0) (b := 0) (c := 1)
    (fun e => by simpa using (injective_iff_map_eq_zero L).1 hL 1 e)
    (fun k e => by
      have := hL (e.trans (L.map_smul k 1).symm)
      simpa using congrArg Complex.im this)
    (by simp [hz])
  exact one_ne_zero h.2.2

namespace LayerCollar

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] (c : LayerCollar F)

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The disc below the core of a band can be turned so that its edge runs through the core at unit
speed of the angle, starting at a given point. -/
theorem exists_disc_param (b : SignedBand F) (hb : c.BoundsDiscBelow b.core) (t₀ : ℝ) :
    ∃ (d : ℂ → E3) (σ : ℤˣ) (φ : ℝ → ℝ), ContDiff ℝ ∞ d ∧
      (∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z)) ∧ InjOn d (closedBall 0 1) ∧
      Disjoint (d '' ball 0 1) (c.toFun '' (univ ×ˢ Ici 0)) ∧ ContDiff ℝ ∞ φ ∧ φ 0 = t₀ ∧
      (∀ θ, 0 < ((σ : ℤ) : ℝ) * deriv φ θ) ∧ (∀ θ, φ (θ + 1) = φ θ + (σ : ℤ)) ∧
      ∀ θ, d (edgePoint θ) = c.toFun (b.band (φ θ, 0), 0) := by
  obtain ⟨d, hd, himm, hinj, hsph, hdis⟩ := hb
  set T := c.thickBand b 0
  have hT : ∀ t, T ((t, 0), 0) = c.toFun (b.band (t, 0), 0) := fun t => by simp [T, thickBand]
  have hTd : ∀ t, HasDerivAt (fun t => T ((t, 0), 0))
      (fderiv ℝ T ((t, 0), 0) ((1, 0), 0)) t := fun t =>
    ((c.contDiff_thickBand b 0).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))).prodMk (hasDerivAt_const t (0 : ℝ)))
  have hed : ∀ t, HasDerivAt edgePoint (edgePoint t * ((2 * π : ℝ) * Complex.I)) t := fun t => by
    have h := ((hasDerivAt_id t).const_mul (2 * π)).ofReal_comp.mul_const Complex.I
    unfold edgePoint
    simpa [mul_comm, mul_left_comm] using h.cexp
  have hne : ∀ t, edgePoint t * ((2 * π : ℝ) * Complex.I) ≠ 0 := fun t =>
    mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (by simp [pi_ne_zero]) Complex.I_ne_zero)
  have hmem : ∀ θ, edgePoint θ ∈ closedBall (0 : ℂ) 1 := fun θ => by simp [norm_edgePoint]
  have hdd : ∀ t, HasDerivAt (fun t => d (edgePoint t))
      (fderiv ℝ d (edgePoint t) (edgePoint t * ((2 * π : ℝ) * Complex.I))) t := fun t =>
    (hd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hed t)
  obtain ⟨r, g, hg⟩ := exists_circleReparam (γ := fun t => d (edgePoint t))
    (γ' := fun t => T ((t, 0), 0)) (hd.comp contDiff_edgePoint)
    ((c.contDiff_thickBand b 0).comp
      ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const))
    (fun t => congrArg d (edgePoint_add_one t))
    (fun t => by simpa [T] using c.thickBand_add_int b 0 ((t, 0), 0) 1)
    (fun t h => hne t ((injective_iff_map_eq_zero _).1 (himm _ (norm_edgePoint t).le) _
      ((hdd t).deriv.symm.trans h)))
    (fun t h => by
      have h' := (injective_iff_map_eq_zero _).1 (c.injective_fderiv_thickBand b 0 _) _
        ((hTd t).deriv.symm.trans h)
      simp at h')
    (fun s t h => edgePoint_eq_iff.1 (hinj (hmem s) (hmem t) h).symm)
    (fun s t h => by
      simp only [hT] at h
      exact (b.isAnnularBand.injective_mod (s, 0) (t, 0) (Prod.ext_iff.1 (c.injective h)).1).2)
    (by
      rintro _ ⟨t, rfl⟩
      obtain ⟨_, ⟨s, rfl⟩, h⟩ := hsph ▸ mem_image_of_mem d
        (show edgePoint t ∈ sphere (0 : ℂ) 1 by simp [norm_edgePoint])
      exact ⟨s, (hT s).trans h⟩)
  set σ : ℤˣ := if r then -1 else 1
  have hσ : ((σ : ℤ) : ℝ) * (σ : ℤ) = 1 := by
    rcases Int.units_eq_one_or σ with h | h <;> rw [h] <;> simp
  have hg' : ∀ θ, d (edgePoint θ) = c.toFun (b.band (g.toFun ((σ : ℤ) * θ), 0), 0) := fun θ => by
    rw [← hT]
    have h := hg ((σ : ℤ) * θ)
    rcases r with _ | _ <;> simpa [σ] using h
  set θ₀ : ℝ := (σ : ℤ) * g.symm.toFun t₀
  set L : ℂ →L[ℝ] ℂ := ((ContinuousLinearMap.mul ℂ ℂ).flip (edgePoint θ₀)).restrictScalars ℝ
  have hL : ∀ z, L z = z * edgePoint θ₀ := fun z => rfl
  have hnorm : ∀ z, ‖L z‖ = ‖z‖ := fun z => by simp [hL, norm_edgePoint]
  have hLinj : Injective L := mul_left_injective₀ (Complex.exp_ne_zero _)
  refine ⟨d ∘ L, σ, fun θ => g.toFun ((σ : ℤ) * (θ + θ₀)), hd.comp L.contDiff, fun z hz => ?_,
    hinj.comp hLinj.injOn fun z hz => by simpa [hnorm] using hz, ?_,
    g.smooth.comp (contDiff_const.mul (contDiff_id.add contDiff_const)), ?_, fun θ => ?_,
    fun θ => ?_, fun θ => ?_⟩
  · rw [fderiv_comp z (hd.differentiable (by simp) _) L.differentiableAt, L.fderiv]
    exact (himm _ ((hnorm z).trans_le hz)).comp hLinj
  · refine hdis.mono_left ?_
    rw [image_comp]
    exact image_mono (image_subset_iff.2 fun z hz => by simpa [hnorm] using hz)
  · simp [θ₀, ← mul_assoc, hσ, CircleReparam.symm, CircleReparam.toFun_symm]
  · have h := ((g.differentiable _).hasDerivAt.comp θ
      (((hasDerivAt_id θ).add_const θ₀).const_mul ((σ : ℤ) : ℝ))).deriv
    simp only [comp_def, id, mul_one] at h
    rw [h, mul_comm, mul_assoc, hσ, mul_one]
    exact g.deriv_pos _
  · rcases Int.units_eq_one_or σ with h | h <;> rw [h] <;> simp only [Units.val_one, Units.val_neg,
      Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
    · rw [add_right_comm, g.map_add_one]
    · have := g.map_add_one (-(θ + 1 + θ₀))
      rw [show -(θ + 1 + θ₀) + 1 = -(θ + θ₀) by ring] at this
      linarith
  · show d (edgePoint θ * edgePoint θ₀) = _
    rw [← edgePoint_add, hg']


omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- Near a point of a thickened band the level of a point of the collar is a continuously
differentiable function of the point. -/
theorem exists_levelFun (b : SignedBand F) (q : (ℝ × ℝ) × ℝ) :
    ∃ (U : Set E3) (L : E3 → ℝ), IsOpen U ∧ c.thickBand b 0 q ∈ U ∧ U ⊆ range c.toFun ∧
      ContDiffOn ℝ 1 L U ∧
      (∀ p, c.toFun p ∈ U → L (c.toFun p) = p.2) ∧
      ∀ u, fderiv ℝ L (c.thickBand b 0 q) (fderiv ℝ (c.thickBand b 0) q u) = u.2 := by
  set T := c.thickBand b 0
  have hTs : ContDiff ℝ ∞ T := c.contDiff_thickBand b 0
  have hTd := c.injective_fderiv_thickBand b 0 q
  let e := (LinearEquiv.ofBijective (fderiv ℝ T q).toLinearMap ⟨hTd,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1
      hTd⟩).toContinuousLinearEquiv
  have he : HasStrictFDerivAt T (e : (ℝ × ℝ) × ℝ →L[ℝ] E3) q :=
    (hTs.contDiffAt.hasStrictFDerivAt (by simp)).congr_fderiv (by ext v <;> rfl)
  set P := he.toOpenPartialHomeomorph T
  have hsrc : q ∈ P.source := he.mem_toOpenPartialHomeomorph_source
  have htgt : T q ∈ P.target := P.map_source hsrc
  have hd : HasFDerivAt T (e : (ℝ × ℝ) × ℝ →L[ℝ] E3) (P.symm (T q)) := by
    rw [show P.symm (T q) = q from P.left_inv hsrc]
    exact he.hasFDerivAt
  have hat : ContDiffAt ℝ 1 (fun x => (P.symm x).2) (T q) :=
    contDiff_snd.contDiffAt.comp _ (P.contDiffAt_symm htgt hd (hTs.contDiffAt.of_le (by simp)))
  obtain ⟨u, hu, hLu⟩ := hat.contDiffOn le_rfl (by simp)
  obtain ⟨U, hUu, hU, hTU⟩ := _root_.mem_nhds_iff.1 hu
  refine ⟨U ∩ P.target, fun x => (P.symm x).2, hU.inter P.open_target, ⟨hTU, htgt⟩,
    fun x hx => ⟨((b.band (P.symm x).1, (P.symm x).2)), ?_⟩,
    hLu.mono fun x hx => hUu hx.1, fun p hp => ?_, fun v => ?_⟩
  · simpa [T, thickBand, P] using P.right_inv hx.2
  · have h : T (P.symm (c.toFun p)) = c.toFun p := P.right_inv hp.2
    simp only [T, thickBand, zero_add] at h
    exact (congrArg Prod.snd (c.injective h) :)
  · have h : HasFDerivAt (fun x => (P.symm x).2)
        ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp (e.symm : E3 →L[ℝ] (ℝ × ℝ) × ℝ)) (T q) :=
      hasFDerivAt_snd.comp (T q) he.to_localInverse.hasFDerivAt
    rw [h.fderiv]
    exact congrArg Prod.snd (e.symm_apply_apply v)


omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The disc below the core of a band, thickened so that the edges of the parallel discs are the
parallels of the core in the band and that their insides miss a given compact set of the levels
from zero up. Along the edge the outward direction of the discs points up. -/
theorem exists_discTube (b : SignedBand F) (hb : c.BoundsDiscBelow b.core) (t₀ : ℝ) {K : Set E3}
    (hK : IsCompact K) (hKs : K ⊆ c.toFun '' (univ ×ˢ Ici 0)) :
    ∃ (Φ : ℂ × ℝ → E3) (σ : ℤˣ) (φ : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ ContDiff ℝ ∞ Φ ∧
      ContDiff ℝ ∞ φ ∧ φ 0 = t₀ ∧ (∀ θ, 0 < ((σ : ℤ) : ℝ) * deriv φ θ) ∧
      (∀ θ, φ (θ + 1) = φ θ + (σ : ℤ)) ∧
      (∀ θ s, Φ (edgePoint θ, s) = c.toFun (b.band (φ θ, s), 0)) ∧
      InjOn Φ (closedBall 0 1 ×ˢ Icc (-δ) δ) ∧
      (∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-δ) δ, Injective (fderiv ℝ Φ p)) ∧
      (∀ p ∈ ball (0 : ℂ) 1 ×ˢ Icc (-δ) δ, Φ p ∉ K) ∧
      ∀ θ, ∀ s ∈ Icc (-δ) δ, ∃ u : (ℝ × ℝ) × ℝ, 0 < u.2 ∧
        fderiv ℝ Φ (edgePoint θ, s) (edgePoint θ, 0) =
          fderiv ℝ (c.thickBand b 0) ((φ θ, s), 0) u := by
  obtain ⟨d, σ, φ, hd, himm, hinj, hdis, hφ, hφ0, hφσ, hφ1, hedge⟩ := c.exists_disc_param b hb t₀
  set T := c.thickBand b 0
  have hTs : ContDiff ℝ ∞ T := c.contDiff_thickBand b 0
  have hTi : ∀ q, Injective (fderiv ℝ T q) := c.injective_fderiv_thickBand b 0
  have hT0 : ∀ t s, T ((t, s), 0) = c.toFun (b.band (t, s), 0) := fun t s => by simp [T, thickBand]
  have hTsur : ∀ q, Surjective (fderiv ℝ T q) := fun q =>
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)
      (f := (fderiv ℝ T q).toLinearMap)).1 (hTi q)
  have hJ : ∀ θ s, (((φ (θ + 1), s), 0) : (ℝ × ℝ) × ℝ) =
      ((φ θ, s), 0) + ((((σ : ℤ) : ℝ), 0), 0) := fun θ s => by simp [hφ1]
  have hTper : ∀ θ s, T ((φ (θ + 1), s), 0) = T ((φ θ, s), 0) := fun θ s => by
    rw [hJ]; exact c.thickBand_add_int b 0 _ _
  have hT'per : ∀ θ s, fderiv ℝ T ((φ (θ + 1), s), 0) = fderiv ℝ T ((φ θ, s), 0) := fun θ s => by
    rw [hJ]; exact c.fderiv_thickBand_add_int b 0 _ _
  have hDTs : ∀ v, ContDiff ℝ ∞ fun p : ℝ × ℝ => fderiv ℝ T ((φ p.1, p.2), 0) v := fun v =>
    ((hTs.fderiv_right le_rfl).comp (((hφ.comp contDiff_fst).prodMk contDiff_snd).prodMk
      contDiff_const)).clm_apply contDiff_const
  have hnorm : ∀ θ r, ‖(r : ℝ) • edgePoint θ‖ = |r| := fun θ r => by
    rw [norm_smul, norm_edgePoint, mul_one, Real.norm_eq_abs]
  have hball : ∀ θ, ∀ r ∈ Ioo (0 : ℝ) 1, r • edgePoint θ ∈ ball (0 : ℂ) 1 := fun θ r hr => by
    rw [mem_ball_zero_iff, hnorm, abs_of_pos hr.1]; exact hr.2
  have hline : ∀ θ, HasDerivAt (fun r : ℝ => r • edgePoint θ) (edgePoint θ) 1 := fun θ => by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const (edgePoint θ)
  -- pushing the disc down near its edge
  set V : ℝ × ℝ → E3 := fun p => fderiv ℝ T ((φ p.1, 0), 0) ((0, 0), 1)
  have hV : ∀ t q, V (t + 1, q) = V (t, q) := fun t q => by simp only [V]; rw [hT'per]
  set EV : ℂ → E3 := fun z => edgeExtension (1 / 2) V (z, 0)
  have hEVs : ContDiff ℝ ∞ EV := (contDiff_edgeExtension hV
    ((hDTs _).comp (contDiff_fst.prodMk contDiff_const)) (by norm_num) (by norm_num)).comp
      (contDiff_id.prodMk contDiff_const)
  have hEV : ∀ θ, EV (edgePoint θ) = fderiv ℝ T ((φ θ, 0), 0) ((0, 0), 1) := fun θ =>
    edgeExtension_edgePoint hV (by norm_num) θ 0
  have hsq : ContDiff ℝ ∞ fun z : ℂ => Complex.normSq z := by
    simp only [Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  set D : ℝ → ℂ → E3 := fun η z => d z + (η * (Complex.normSq z - 1)) • EV z
  have hDs : ∀ η, ContDiff ℝ ∞ (D η) := fun η =>
    hd.add ((contDiff_const.mul (hsq.sub contDiff_const)).smul hEVs)
  have hDedge : ∀ η θ, D η (edgePoint θ) = d (edgePoint θ) := fun η θ => by
    simp [D, Complex.normSq_eq_norm_sq, norm_edgePoint]
  set n₀ : ℂ → E3 := fun z => normalVector (fderiv ℝ d z 1) (fderiv ℝ d z Complex.I)
  have hn₀s : ContDiff ℝ ∞ n₀ := contDiff_cross
    ((hd.fderiv_right le_rfl).clm_apply contDiff_const)
    ((hd.fderiv_right le_rfl).clm_apply contDiff_const)
  set G : ℂ × (ℝ × ℝ) → E3 × ℝ := fun p => (D p.2.1 p.1 + p.2.2 • n₀ p.1, p.2.1)
  have hGs : ContDiff ℝ ∞ G := ((hd.comp contDiff_fst).add
    (((contDiff_fst.comp contDiff_snd).mul ((hsq.comp contDiff_fst).sub contDiff_const)).smul
      (hEVs.comp contDiff_fst)) |>.add ((contDiff_snd.comp contDiff_snd).smul
        (hn₀s.comp contDiff_fst))).prodMk (contDiff_fst.comp contDiff_snd)
  have hD0 : ∀ z, D 0 z = d z := fun z => by simp [D]
  have hGimm : ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ ({0} : Set (ℝ × ℝ)), Injective (fderiv ℝ G p) := by
    rintro ⟨z, w⟩ ⟨hz, rfl⟩
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hG := (hGs.differentiable (by simp) (z, 0)).hasFDerivAt
    have h1 : v.2.1 = 0 := by
      have := ((ContinuousLinearMap.snd ℝ E3 ℝ).hasFDerivAt.comp (z, (0 : ℝ × ℝ)) hG).unique
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℂ (ℝ × ℝ))).hasFDerivAt.congr_of_eventuallyEq
          (Eventually.of_forall fun x => rfl))
      simpa [hv] using (DFunLike.congr_fun this v).symm
    have hl : HasDerivAt (fun t : ℝ => ((z, (0 : ℝ × ℝ)) : ℂ × (ℝ × ℝ)) + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ((z, 0) : ℂ × (ℝ × ℝ))
    have h2 : HasDerivAt (fun t : ℝ => (d (z + t • v.1) + (t * v.2.2) • n₀ (z + t • v.1)))
        ((fderiv ℝ G (z, 0) v).1) 0 := by
      have h3 := (hG.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp))
      have h4 := hasFDerivAt_fst.comp_hasDerivAt (0 : ℝ) h3
      refine h4.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp [G, h1, hD0]
    have hl' : HasDerivAt (fun t : ℝ => z + t • v.1) v.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.1).const_add z
    have h5 := ((hd.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl'
      (by simp)).add (((hasDerivAt_id (0 : ℝ)).mul_const v.2.2).smul
        ((hn₀s.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl'
          (by simp)))
    have h6 := h2.unique h5
    rw [hv] at h6
    have hzero : fderiv ℝ d z v.1 + v.2.2 • n₀ z = 0 := by simpa using h6.symm
    obtain ⟨h7, h8⟩ := frame_of_inner_ne_zero (himm z (mem_closedBall_zero_iff.1 hz))
      (inner_normal_self_ne_zero (himm z (mem_closedBall_zero_iff.1 hz))) hzero
    exact Prod.ext h7 (Prod.ext h1 h8)
  obtain ⟨O, hO, hCO, hOinj, hOimm⟩ := exists_isOpen_injOn_of_injective_fderiv
    (by simp [Complex.finrank_real_complex]) hGs
    ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_singleton (x := (0 : ℝ × ℝ))))
    (fun p hp q hq h => by
      obtain ⟨z, w⟩ := p
      obtain ⟨z', w'⟩ := q
      obtain ⟨hz, rfl⟩ := hp
      obtain ⟨hz', rfl⟩ := hq
      simp [G, hD0] at h
      exact Prod.ext (hinj hz hz' h) rfl)
    hGimm
  have hcollar : ∀ q : (ℝ × ℝ) × ℝ, T q = c.toFun (b.band q.1, q.2) := fun q => by
    simp [T, thickBand]
  have hη₁ : ∀ᶠ η : ℝ in 𝓝 0, ∀ z ∈ closedBall (0 : ℂ) 1,
      z ∈ ball (0 : ℂ) 1 → 0 ≤ η → D η z ∉ K := by
    have hDc : Continuous fun p : ℝ × ℂ => D p.1 p.2 := ((hd.continuous.comp continuous_snd).add
      ((continuous_fst.mul ((hsq.continuous.comp continuous_snd).sub continuous_const)).smul
        (hEVs.continuous.comp continuous_snd)))
    refine (isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually fun z hz => ?_
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · have h0 : D 0 z ∉ K := fun hzK => Set.disjoint_left.1 hdis
        (mem_image_of_mem d (mem_ball_zero_iff.2 h)) (hKs (hD0 z ▸ hzK))
      filter_upwards [(hK.isClosed.isOpen_compl.preimage hDc).mem_nhds
        (show ((0 : ℝ), z) ∈ (fun p : ℝ × ℂ => D p.1 p.2) ⁻¹' Kᶜ from h0)] with p hp
      exact fun _ _ => hp
    · obtain ⟨U, L, hU, hqU, hUc, hL, hLc, hLd⟩ := c.exists_levelFun b ((φ (edgeTurns z), 0), 0)
      have hzT : D 0 z = T ((φ (edgeTurns z), 0), 0) := by
        rw [hD0, hT0, ← hedge, edgePoint_edgeTurns h]
      have hΩ : IsOpen {p : ℝ × ℂ | D p.1 p.2 ∈ U ∧ 0 < fderiv ℝ L (D p.1 p.2) (EV p.2)} := by
        have hop := hU.preimage hDc
        exact ContinuousOn.isOpen_inter_preimage
          (((hL.continuousOn_fderiv_of_isOpen hU le_rfl).comp hDc.continuousOn
            fun p hp => hp).clm_apply
            (hEVs.continuous.comp continuous_snd).continuousOn) hop isOpen_Ioi
      have hmem : ((0 : ℝ), z) ∈
          {p : ℝ × ℂ | D p.1 p.2 ∈ U ∧ 0 < fderiv ℝ L (D p.1 p.2) (EV p.2)} := by
        refine ⟨show D 0 z ∈ U from hzT ▸ hqU, show 0 < fderiv ℝ L (D 0 z) (EV z) from ?_⟩
        have hEz : EV z = fderiv ℝ T ((φ (edgeTurns z), 0), 0) ((0, 0), 1) := by
          rw [← hEV, edgePoint_edgeTurns h]
        rw [hzT, hEz, hLd]
        exact one_pos
      obtain ⟨r, hr, hball'⟩ := isOpen_iff.1 hΩ _ hmem
      filter_upwards [ball_mem_nhds _ hr] with p hp hpb hη0
      obtain ⟨η, x⟩ := p
      intro hpK
      have hseg : ∀ t ∈ Icc (0 : ℝ) η,
          D t x ∈ U ∧ 0 < fderiv ℝ L (D t x) (EV x) := fun t ht => @hball' (t, x) (by
        rw [mem_ball, Prod.dist_eq, max_lt_iff] at hp ⊢
        refine ⟨?_, hp.2⟩
        have h1 := hp.1
        simp only [Real.dist_eq, sub_zero] at h1 ⊢
        rw [abs_lt] at h1 ⊢
        constructor <;> linarith [ht.1, ht.2])
      have hder : ∀ t ∈ Icc (0 : ℝ) η, HasDerivAt (fun t => L (D t x))
          ((Complex.normSq x - 1) * fderiv ℝ L (D t x) (EV x)) t := fun t ht => by
        have h1 : HasDerivAt (fun t : ℝ => D t x) ((Complex.normSq x - 1) • EV x) t := by
          simpa [D] using (((hasDerivAt_id t).mul_const (Complex.normSq x - 1)).smul_const
            (EV x)).const_add (d x)
        have h2 := ((hL.differentiableOn one_ne_zero).differentiableAt
          (hU.mem_nhds (hseg t ht).1)).hasFDerivAt.comp_hasDerivAt t h1
        simpa [comp_def] using h2
      have hanti : AntitoneOn (fun t => L (D t x)) (Icc 0 η) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 η)
          (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hder t (interior_subset ht)).hasDerivWithinAt) fun t ht => by
            refine mul_nonpos_of_nonpos_of_nonneg ?_ (hseg t (interior_subset ht)).2.le
            have := mem_ball_zero_iff.1 hpb
            rw [Complex.normSq_eq_norm_sq]
            nlinarith [norm_nonneg x]
      obtain ⟨⟨y, lev⟩, ⟨-, hlev⟩, hy⟩ := hKs hpK
      have hηx : L (D η x) = lev := by
        rw [← hy]
        exact hLc _ (hy ▸ (hseg η (right_mem_Icc.2 hη0)).1)
      have h0x : 0 ≤ L (D 0 x) := le_trans (show 0 ≤ L (D η x) by rw [hηx]; exact hlev)
        (hanti (left_mem_Icc.2 hη0) (right_mem_Icc.2 hη0) hη0)
      have hPx : d x ∈ U := hD0 x ▸ (hseg 0 (left_mem_Icc.2 hη0)).1
      obtain ⟨u, hu⟩ := hUc hPx
      refine Set.disjoint_left.1 hdis (mem_image_of_mem d hpb) ⟨u, ⟨mem_univ _, ?_⟩, hu⟩
      rw [hD0, ← hu, hLc u (by rw [hu]; exact hPx)] at h0x
      exact h0x
  obtain ⟨A, B, -, hB, hA, h0B, hAB⟩ := generalized_tube_lemma (isCompact_closedBall (0 : ℂ) 1)
    (isCompact_singleton (x := (0 : ℝ × ℝ))) hO hCO
  obtain ⟨ε, hε, hεB⟩ := isOpen_iff.1 hB 0 (h0B rfl)
  obtain ⟨ε₁, hε₁, hεK⟩ := Metric.eventually_nhds_iff.1 hη₁
  set η : ℝ := min ε ε₁ / 2
  have hη : 0 < η := half_pos (lt_min hε hε₁)
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, (z, ((η, 0) : ℝ × ℝ)) ∈ O := fun z hz =>
    hAB ⟨hA hz, hεB (by
      simp [Prod.norm_def, abs_of_pos hη, hη.le]
      linarith [min_le_left ε ε₁, show η = min ε ε₁ / 2 from rfl])⟩
  set e : ℂ → E3 := D η
  have he : ContDiff ℝ ∞ e := hDs η
  have heinj : InjOn e (closedBall 0 1) := fun z hz z' hz' h => by
    have := hOinj (hmem z hz) (hmem z' hz') (by simp [G, e] at h ⊢; exact h)
    exact congrArg Prod.fst this
  have heK : ∀ z ∈ ball (0 : ℂ) 1, e z ∉ K := fun z hz =>
    hεK (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη]
      linarith [min_le_right ε ε₁, show η = min ε ε₁ / 2 from rfl]) z
      (ball_subset_closedBall hz) hz hη.le
  have heimm : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ e z) := fun z hz => by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hlin : HasFDerivAt (fun x : ℂ => ((x, ((η, 0) : ℝ × ℝ)) : ℂ × (ℝ × ℝ)))
        ((ContinuousLinearMap.id ℝ ℂ).prod 0) z := (hasFDerivAt_id z).prodMk
          (hasFDerivAt_const _ z)
    have h1 := (hGs.differentiable (by simp) _).hasFDerivAt.comp z hlin
    have h2 : HasFDerivAt (fun x : ℂ => G (x, (η, 0))) ((fderiv ℝ e z).prod 0) z := by
      refine ((he.differentiable (by simp) z).hasFDerivAt.prodMk
        (hasFDerivAt_const η z)).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      simp [G, e]
    have h3 := DFunLike.congr_fun (h1.unique h2) v
    have := (injective_iff_map_eq_zero _).1 (hOimm _ (hmem z hz)) (v, 0) (by
      simpa [hv, Prod.ext_iff] using h3)
    exact congrArg Prod.fst this
  -- the outward direction at the edge now points up
  have hrad : ∀ θ, ∃ u : (ℝ × ℝ) × ℝ, 0 < u.2 ∧
      fderiv ℝ e (edgePoint θ) (edgePoint θ) = fderiv ℝ T ((φ θ, 0), 0) u := fun θ => by
    obtain ⟨u, hu⟩ := hTsur ((φ θ, 0), 0) (fderiv ℝ d (edgePoint θ) (edgePoint θ))
    have h1 := (hd.differentiable (by simp) (edgePoint θ)).hasFDerivAt.comp_hasDerivAt_of_eq
      (1 : ℝ) (hline θ) (one_smul ℝ _).symm
    have hu0 : 0 ≤ u.2 := by
      refine nonneg_snd_of_not_mem hTs (hTi _) (q := ((φ θ, 0), 0)) rfl
        (by rw [comp_apply, one_smul, hedge, hT0]) (hu ▸ h1) fun r hr => ?_
      rintro ⟨p, hp, hpe⟩
      exact Set.disjoint_left.1 hdis (mem_image_of_mem d (hball θ r hr))
        ⟨(b.band p.1, 0 + p.2), ⟨mem_univ _, by simpa using hp⟩, hpe⟩
    refine ⟨u + ((0, 0), 2 * η), by simp; linarith, ?_⟩
    have h2 : HasDerivAt (fun r : ℝ => (η * (r ^ 2 - 1)) • EV (r • edgePoint θ))
        ((2 * η) • fderiv ℝ T ((φ θ, 0), 0) ((0, 0), 1)) 1 := by
      have := (((hasDerivAt_pow 2 (1 : ℝ)).sub_const 1).const_mul η).smul
        ((hEVs.differentiable (by simp) (edgePoint θ)).hasFDerivAt.comp_hasDerivAt_of_eq
          (1 : ℝ) (hline θ) (one_smul ℝ _).symm)
      refine HasDerivAt.congr_of_eventuallyEq (this.congr_deriv (by simp [hEV, mul_comm]))
        (Eventually.of_forall fun r => ?_)
      simp
    have h3 := (he.differentiable (by simp) (edgePoint θ)).hasFDerivAt.comp_hasDerivAt_of_eq
      (1 : ℝ) (hline θ) (one_smul ℝ _).symm
    rw [h3.unique ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)),
      map_add, hu, show (((0, 0), 2 * η) : (ℝ × ℝ) × ℝ) = (2 * η) • ((0, 0), 1) by simp, map_smul]
    simp [e, D, Complex.normSq_eq_norm_sq, norm_edgePoint]
  -- the normal side of the band along the edge
  set n : ℂ → E3 := fun z => normalVector (fderiv ℝ e z 1) (fderiv ℝ e z Complex.I)
  have hns : ContDiff ℝ ∞ n := contDiff_cross
    ((he.fderiv_right le_rfl).clm_apply contDiff_const)
    ((he.fderiv_right le_rfl).clm_apply contDiff_const)
  set W : ℝ × ℝ → E3 := fun p => fderiv ℝ T ((φ p.1, 0), 0) ((0, 1), 0)
  have hW : ∀ t q, W (t + 1, q) = W (t, q) := fun t q => by simp only [W]; rw [hT'per]
  set τ : ℂ → ℝ := fun z => ⟪n z, edgeExtension (1 / 2) W (z, 0)⟫_ℝ
  have hτs : Continuous τ := hns.continuous.inner (((contDiff_edgeExtension hW
    ((hDTs _).comp (contDiff_fst.prodMk contDiff_const)) (by norm_num) (by norm_num)).comp
      (contDiff_id.prodMk contDiff_const)).continuous)
  have hτe : ∀ θ, τ (edgePoint θ) = ⟪n (edgePoint θ), W (θ, 0)⟫_ℝ := fun θ => by
    simp only [τ]
    rw [edgeExtension_edgePoint hW (by norm_num)]
  have hτne : ∀ θ, τ (edgePoint θ) ≠ 0 := fun θ h => by
    rw [hτe] at h
    have hz : edgePoint θ ∈ closedBall (0 : ℂ) 1 := by simp [norm_edgePoint]
    set L := fderiv ℝ e (edgePoint θ)
    let M : ℂ × ℝ →ₗ[ℝ] E3 := L.toLinearMap.coprod
      ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (n (edgePoint θ)))
    have hMi : Injective M := (injective_iff_map_eq_zero M).2 fun p hp => by
      obtain ⟨h1, h2⟩ := frame_of_inner_ne_zero (heimm _ hz)
        (inner_normal_self_ne_zero (heimm _ hz)) (v := p.1) (s := p.2)
        (by simpa [M] using hp)
      exact Prod.ext h1 h2
    obtain ⟨⟨v, k⟩, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Complex.finrank_real_complex]) (f := M)).1 hMi (W (θ, 0))
    have hv' : L v + k • n (edgePoint θ) = W (θ, 0) := by simpa [M] using hv
    have hk : k = 0 := by
      have hi := congrArg (fun X => ⟪n (edgePoint θ), X⟫_ℝ) hv'
      simp only [inner_add_right, inner_smul_right, apply_re_im L v, h] at hi
      simp only [n, L, (inner_normalVector _ _).1, (inner_normalVector _ _).2, mul_zero,
        zero_add] at hi
      exact (mul_eq_zero.1 hi).resolve_right (inner_normal_self_ne_zero (heimm _ hz))
    rw [hk, zero_smul, add_zero] at hv'
    -- the direction along the edge
    have h4 : L (edgePoint θ * ((2 * π : ℝ) * Complex.I)) =
        fderiv ℝ T ((φ θ, 0), 0) ((deriv φ θ, 0), 0) := by
      have hep : HasDerivAt edgePoint (edgePoint θ * ((2 * π : ℝ) * Complex.I)) θ := by
        have h := ((hasDerivAt_id θ).const_mul (2 * π)).ofReal_comp.mul_const Complex.I
        unfold edgePoint
        simpa [mul_comm, mul_left_comm] using h.cexp
      have h1 := (he.differentiable (by simp) (edgePoint θ)).hasFDerivAt.comp_hasDerivAt θ hep
      have h2 := (hTs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ
        (((hφ.differentiable (by simp) θ).hasDerivAt.prodMk (hasDerivAt_const θ (0 : ℝ))).prodMk
          (hasDerivAt_const θ (0 : ℝ)))
      exact h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => by
        simp [e, hDedge, hedge, hT0]))
    obtain ⟨u, hu2, hu⟩ := hrad θ
    set α : ℝ := (v / edgePoint θ).re
    set β : ℝ := (v / edgePoint θ).im / (2 * π)
    have hvd : v = α • edgePoint θ + β • (edgePoint θ * ((2 * π : ℝ) * Complex.I)) := by
      have h1 := Complex.re_add_im (v / edgePoint θ)
      have h2 : ((v / edgePoint θ).im : ℂ) = (β : ℂ) * (2 * π : ℝ) := by
        rw [← Complex.ofReal_mul, div_mul_cancel₀ _ two_pi_pos.ne']
      simp only [Complex.real_smul]
      calc v = v / edgePoint θ * edgePoint θ :=
            (div_mul_cancel₀ v (Complex.exp_ne_zero _)).symm
        _ = ((α : ℂ) + (β : ℂ) * (2 * π : ℝ) * Complex.I) * edgePoint θ := by rw [← h2, h1]
        _ = _ := by ring
    rw [hvd, map_add, map_smul, map_smul, h4, hu, ← map_smul, ← map_smul, ← map_add] at hv'
    have h5 := hTi _ hv'
    simp [Prod.ext_iff, hu2.ne'] at h5
    obtain ⟨⟨-, h6⟩, h7⟩ := h5
    simp [h7] at h6
  obtain ⟨s', hs'⟩ : ∃ s' : ℝ, ∀ θ, 0 < s' * τ (edgePoint θ) := by
    rcases (hτne 0).lt_or_gt with h | h
    · exact ⟨-1, fun θ => DiscThickening.pos_of_ne_zero (g := fun θ => -1 * τ (edgePoint θ))
        (continuous_const.mul (hτs.comp contDiff_edgePoint.continuous)) (by simpa using hτne)
        (x₀ := 0) (by simpa using h) θ⟩
    · exact ⟨1, fun θ => DiscThickening.pos_of_ne_zero (g := fun θ => 1 * τ (edgePoint θ))
        (continuous_const.mul (hτs.comp contDiff_edgePoint.continuous)) (by simpa using hτne)
        (x₀ := 0) (by simpa using h) θ⟩
  obtain ⟨κ, hκh, hκ1, hκ⟩ : ∃ κ : ℝ, 1 / 2 ≤ κ ∧ κ < 1 ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, κ < ‖z‖ ^ 2 → 0 < s' * τ z := by
    set S := closedBall (0 : ℂ) 1 ∩ {z | s' * τ z ≤ 0}
    have hS : IsCompact S := (isCompact_closedBall _ _).inter_right
      (isClosed_le (continuous_const.mul hτs) continuous_const)
    rcases S.eq_empty_or_nonempty with hS0 | hSne
    · exact ⟨1 / 2, le_rfl, by norm_num, fun z hz _ =>
        not_le.1 fun h => eq_empty_iff_forall_notMem.1 hS0 z ⟨hz, h⟩⟩
    · obtain ⟨z₁, hz₁, hmax⟩ := hS.exists_isMaxOn hSne (continuous_norm.pow 2).continuousOn
      have hlt : ‖z₁‖ < 1 := (mem_closedBall_zero_iff.1 hz₁.1).lt_of_ne fun h =>
        absurd (hs' (edgeTurns z₁)) (not_lt.2 (by rw [edgePoint_edgeTurns h]; exact hz₁.2))
      refine ⟨max (1 / 2) (‖z₁‖ ^ 2), le_max_left _ _,
        max_lt (by norm_num) ((sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_norm])),
        fun z hz hzκ => not_le.1 fun h => ?_⟩
      exact (lt_of_le_of_lt (le_max_right _ _) hzκ).not_ge (hmax ⟨hz, h⟩)
  have hκ0 : 0 < κ := lt_of_lt_of_le (by norm_num) hκh
  -- the thickening
  set Δ : ℝ × ℝ → E3 := fun p => T ((φ p.1, p.2), 0) - T ((φ p.1, 0), 0)
  have hΔ : ∀ t q, Δ (t + 1, q) = Δ (t, q) := fun t q => by simp only [Δ]; rw [hTper, hTper]
  set Φ : ℂ × ℝ → E3 := fun p =>
    e p.1 + edgeExtension κ Δ p + (p.2 * (1 - edgeCutoff κ p.1) * s') • n p.1
  have hΦs : ContDiff ℝ ∞ Φ := ((he.comp contDiff_fst).add (contDiff_edgeExtension hΔ
    ((hTs.comp (((hφ.comp contDiff_fst).prodMk contDiff_snd).prodMk contDiff_const)).sub
      (hTs.comp (((hφ.comp contDiff_fst).prodMk contDiff_const).prodMk contDiff_const)))
    hκ0 hκ1)).add (((contDiff_snd.mul (contDiff_const.sub ((contDiff_edgeCutoff κ).comp
      contDiff_fst))).mul contDiff_const).smul (hns.comp contDiff_fst))
  have hΦe : ∀ θ s, Φ (edgePoint θ, s) = c.toFun (b.band (φ θ, s), 0) := fun θ s => by
    simp only [Φ]
    rw [edgeExtension_edgePoint hΔ hκ1, edgeCutoff_of_norm_eq hκ1 (norm_edgePoint θ)]
    simp [Δ, e, hDedge, hedge, hT0]
  have hΦ0 : ∀ z, Φ (z, 0) = e z := fun z => by simp [Φ, edgeExtension, Δ]
  have hΦimm : ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ), Injective (fderiv ℝ Φ p) := by
    rintro ⟨z, s⟩ ⟨hz, rfl⟩
    set N : E3 := edgeCutoff κ z • W (edgeTurns z, 0) + ((1 - edgeCutoff κ z) * s') • n z
    have hd1 : ∀ v : ℂ, fderiv ℝ Φ (z, 0) (v, 0) = fderiv ℝ e z v := fun v => by
      have h1 := (hΦs.differentiable (by simp) (z, 0)).hasFDerivAt.comp z
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) z (0 : ℝ))
      have h2 := (he.differentiable (by simp) z).hasFDerivAt.congr_of_eventuallyEq
        (f₁ := fun x => Φ (x, 0)) (Eventually.of_forall hΦ0)
      simpa using DFunLike.congr_fun (h1.unique h2) v
    have hd2 : fderiv ℝ Φ (z, 0) (0, 1) = N := by
      have h1 := (hΦs.differentiable (by simp) (z, 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) z).prodMk (hasDerivAt_id (0 : ℝ)))
      have h2 : HasDerivAt (fun r : ℝ => T ((φ (edgeTurns z), r), 0) - T ((φ (edgeTurns z), 0), 0))
          (W (edgeTurns z, 0)) 0 :=
        ((hTs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (((hasDerivAt_const (0 : ℝ) (φ (edgeTurns z))).prodMk (hasDerivAt_id (0 : ℝ))).prodMk
            (hasDerivAt_const (0 : ℝ) (0 : ℝ)))).sub_const _
      have h3 := ((h2.const_smul (edgeCutoff κ z)).const_add (e z)).add
        ((((hasDerivAt_id (0 : ℝ)).mul_const (1 - edgeCutoff κ z)).mul_const s').smul_const (n z))
      refine h1.unique ((h3.congr_deriv (by simp [N])).congr_of_eventuallyEq
        (Eventually.of_forall fun r => ?_))
      simp [Φ, edgeExtension, Δ]
    have hN : ⟪normalVector (fderiv ℝ e z 1) (fderiv ℝ e z Complex.I), N⟫_ℝ ≠ 0 := by
      have hpos : 0 < ⟪n z, n z⟫_ℝ := lt_of_le_of_ne real_inner_self_nonneg
        (inner_normal_self_ne_zero (heimm z hz)).symm
      have hcut := edgeCutoff_mem κ z
      suffices h : s' * ⟪n z, N⟫_ℝ ≠ 0 from (mul_ne_zero_iff.1 h).2
      rw [inner_add_right, inner_smul_right, inner_smul_right, mul_add]
      refine ne_of_gt ?_
      rcases eq_or_ne (edgeCutoff κ z) 0 with h0 | h0
      · rw [h0]
        have hs0 : s' ≠ 0 := fun h => by simpa [h] using hs' 0
        nlinarith [mul_pos (mul_self_pos.2 hs0) hpos]
      · have hz' : κ < ‖z‖ ^ 2 := not_le.1 fun h => h0 (edgeCutoff_of_norm_le hκ1 h)
        have h1 := hκ z hz hz'
        have h2 : 0 ≤ edgeCutoff (1 / 2) z := (edgeCutoff_mem _ z).1
        have h3 : 0 < s' * ⟪n z, W (edgeTurns z, 0)⟫_ℝ := by
          simp only [τ, edgeExtension, inner_smul_right] at h1
          rw [mul_left_comm] at h1
          exact pos_of_mul_pos_right h1 h2
        nlinarith [mul_pos (lt_of_le_of_ne hcut.1 (Ne.symm h0)) h3,
          mul_nonneg (mul_nonneg (sub_nonneg.2 hcut.2) (mul_self_nonneg s')) hpos.le]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [show v = (v.1, 0) + v.2 • ((0 : ℂ), (1 : ℝ)) by simp, map_add, map_smul, hd1, hd2] at hv
    obtain ⟨h1, h2⟩ := frame_of_inner_ne_zero (heimm z hz) hN hv
    exact Prod.ext h1 h2
  obtain ⟨O', hO', hCO', hO'inj, hO'imm⟩ := exists_isOpen_injOn_of_injective_fderiv
    (by simp [Complex.finrank_real_complex]) hΦs
    ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_singleton (x := (0 : ℝ))))
    (fun p hp q hq h => by
      obtain ⟨z, w⟩ := p
      obtain ⟨z', w'⟩ := q
      obtain ⟨hz, rfl⟩ := hp
      obtain ⟨hz', rfl⟩ := hq
      rw [hΦ0, hΦ0] at h
      exact Prod.ext (heinj hz hz' h) rfl) hΦimm
  -- the sense of the outward direction along the edge
  set m : ℝ × ℝ → E3 := fun p => normalVector (fderiv ℝ T ((φ p.1, p.2), 0) ((1, 0), 0))
    (fderiv ℝ T ((φ p.1, p.2), 0) ((0, 1), 0))
  set R : ℝ × ℝ → E3 := fun p => fderiv ℝ Φ (edgePoint p.1, p.2) (edgePoint p.1, 0)
  set Q : ℝ × ℝ → ℝ := fun p =>
    ⟪m p, R p⟫_ℝ * ⟪m p, fderiv ℝ T ((φ p.1, p.2), 0) ((0, 0), 1)⟫_ℝ
  have hQs : Continuous Q :=
    ((contDiff_cross (hDTs _) (hDTs _)).continuous.inner
      (((hΦs.fderiv_right le_rfl).comp ((contDiff_edgePoint.comp contDiff_fst).prodMk
        contDiff_snd)).clm_apply ((contDiff_edgePoint.comp contDiff_fst).prodMk
          (contDiff_const (c := (0 : ℝ))))).continuous).mul
    ((contDiff_cross (hDTs _) (hDTs _)).continuous.inner (hDTs _).continuous)
  have hm : ∀ (p : ℝ × ℝ) (u : (ℝ × ℝ) × ℝ), ⟪m p, fderiv ℝ T ((φ p.1, p.2), 0) u⟫_ℝ =
      u.2 * ⟪m p, fderiv ℝ T ((φ p.1, p.2), 0) ((0, 0), 1)⟫_ℝ := fun p u => by
    conv_lhs => rw [show u = u.1.1 • ((1, 0), 0) + u.1.2 • ((0, 1), 0) + u.2 • ((0, 0), 1) by
      simp [Prod.ext_iff]]
    simp only [map_add, map_smul, inner_add_right, inner_smul_right, m,
      (inner_normalVector _ _).1, (inner_normalVector _ _).2, mul_zero, zero_add]
  have hm1 : ∀ p : ℝ × ℝ, ⟪m p, fderiv ℝ T ((φ p.1, p.2), 0) ((0, 0), 1)⟫_ℝ ≠ 0 := fun p h => by
    obtain ⟨u, hu⟩ := hTsur ((φ p.1, p.2), 0) (m p)
    have hmm : ⟪m p, m p⟫_ℝ = 0 := by
      have := hm p u
      rwa [hu, h, mul_zero] at this
    have hm0 : m p = 0 := inner_self_eq_zero.1 hmm
    have hlin := frame_independent (T := fderiv ℝ T ((φ p.1, p.2), 0) ((1, 0), 0))
      (v := fderiv ℝ T ((φ p.1, p.2), 0) ((0, 1), 0)) (a := 0) (b := 0) (c := 1)
      (fun e => by simpa using (injective_iff_map_eq_zero _).1 (hTi _) _ e)
      (fun k e => by simpa using hTi _ (e.trans ((fderiv ℝ T ((φ p.1, p.2), 0)).map_smul k _).symm))
      (by simp only [m] at hm0; simp [hm0])
    exact one_ne_zero hlin.2.2
  have hQ0 : ∀ θ, 0 < Q (θ, 0) := fun θ => by
    obtain ⟨u, hu2, hu⟩ := hrad θ
    have hR : R (θ, 0) = fderiv ℝ T ((φ θ, 0), 0) u := by
      rw [← hu]
      have h1 := (hΦs.differentiable (by simp) (edgePoint θ, 0)).hasFDerivAt.comp (edgePoint θ)
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) (edgePoint θ) (0 : ℝ))
      have h2 := (he.differentiable (by simp) (edgePoint θ)).hasFDerivAt.congr_of_eventuallyEq
        (f₁ := fun x => Φ (x, 0)) (Eventually.of_forall hΦ0)
      simpa [R] using DFunLike.congr_fun (h1.unique h2) (edgePoint θ)
    simp only [Q]
    rw [hR, hm, mul_assoc]
    exact mul_pos hu2 (mul_self_pos.2 (hm1 _))
  obtain ⟨A₁, B₁, -, hB₁, hA₁, h0B₁, hAB₁⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (isCompact_singleton (x := (0 : ℝ)))
    (isOpen_lt continuous_const hQs) (fun p hp => by
      obtain ⟨θ, s⟩ := p
      obtain ⟨-, rfl⟩ := hp
      exact hQ0 θ)
  obtain ⟨A₂, B₂, -, hB₂, hA₂, h0B₂, hAB₂⟩ := generalized_tube_lemma
    (isCompact_closedBall (0 : ℂ) 1) (isCompact_singleton (x := (0 : ℝ))) hO' hCO'
  have hKnear : ∀ᶠ s : ℝ in 𝓝 0, ∀ z ∈ closedBall (0 : ℂ) 1,
      z ∈ ball (0 : ℂ) 1 → Φ (z, s) ∉ K := by
    have hswap : Continuous fun p : ℝ × ℂ => Φ (p.2, p.1) :=
      hΦs.continuous.comp (continuous_snd.prodMk continuous_fst)
    refine (isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually fun z hz => ?_
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · filter_upwards [(hK.isClosed.isOpen_compl.preimage hswap).mem_nhds
        (show ((0 : ℝ), z) ∈ (fun p : ℝ × ℂ => Φ (p.2, p.1)) ⁻¹' Kᶜ from
          (show Φ (z, 0) ∉ K from (hΦ0 z).symm ▸ heK z (mem_ball_zero_iff.2 h)))] with p hp
      exact fun _ => hp
    · obtain ⟨U, L, hU, hqU, -, hL, hLc, hLd⟩ := c.exists_levelFun b ((φ (edgeTurns z), 0), 0)
      obtain ⟨u, hu2, hu⟩ := hrad (edgeTurns z)
      rw [edgePoint_edgeTurns h] at hu
      have hzT : Φ (z, 0) = T ((φ (edgeTurns z), 0), 0) := by
        rw [hT0, ← hΦe, edgePoint_edgeTurns h]
      set Ω := {p : ℝ × ℂ | Φ (p.2, p.1) ∈ U ∧ p.2 ≠ 0 ∧
        0 < fderiv ℝ L (Φ (p.2, p.1)) (fderiv ℝ Φ (p.2, p.1) (p.2, 0))}
      have hΩ : IsOpen Ω := by
        have hop := (hU.preimage hswap).inter ((isOpen_ne (x := (0 : ℂ))).preimage continuous_snd)
        have hc2 : Continuous fun p : ℝ × ℂ => fderiv ℝ Φ (p.2, p.1) (p.2, 0) :=
          ((hΦs.continuous_fderiv (by simp)).comp (continuous_snd.prodMk continuous_fst)).clm_apply
            (continuous_snd.prodMk continuous_const)
        refine isOpen_iff_mem_nhds.2 fun p hp => ?_
        have hc := ((hL.continuousOn_fderiv_of_isOpen hU le_rfl).comp hswap.continuousOn
          fun p hp => hp).clm_apply hc2.continuousOn
        filter_upwards [(ContinuousOn.isOpen_inter_preimage (hc.mono inter_subset_left) hop
          isOpen_Ioi).mem_nhds ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩] with q hq
        exact ⟨hq.1.1, hq.1.2, hq.2⟩
      have hmem0 : ((0 : ℝ), z) ∈ Ω := by
        refine ⟨show Φ (z, 0) ∈ U from hzT ▸ hqU, fun h0 => by simp [show z = 0 from h0] at h,
          show 0 < fderiv ℝ L (Φ (z, 0)) (fderiv ℝ Φ (z, 0) (z, 0)) from ?_⟩
        have h1 := (hΦs.differentiable (by simp) (z, 0)).hasFDerivAt.comp z
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) z (0 : ℝ))
        have h2 := (he.differentiable (by simp) z).hasFDerivAt.congr_of_eventuallyEq
          (f₁ := fun x => Φ (x, 0)) (Eventually.of_forall hΦ0)
        have h3 : fderiv ℝ Φ (z, 0) (z, 0) = fderiv ℝ e z z := by
          simpa using DFunLike.congr_fun (h1.unique h2) z
        rw [h3, hzT, hu, hLd]
        exact hu2
      obtain ⟨r, hr, hball'⟩ := isOpen_iff.1 hΩ _ hmem0
      filter_upwards [ball_mem_nhds _ (show (0 : ℝ) < min (r / 3) 1 by positivity)] with p hp hpb
      obtain ⟨s, x⟩ := p
      intro hpK
      rw [mem_ball, Prod.dist_eq, max_lt_iff] at hp
      have hpx : dist x z < r / 3 := hp.2.trans_le (min_le_left _ _)
      have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hpb
      have hx0 : (0 : ℝ) < ‖x‖ := by
        have h1 := norm_sub_norm_le z x
        have h2 : dist x z < 1 := hp.2.trans_le (min_le_right _ _)
        rw [dist_eq_norm, norm_sub_rev] at h2
        linarith
      have hseg : ∀ k ∈ Icc (1 : ℝ) ‖x‖⁻¹, (s, k • x) ∈ Ω := fun k hk => hball' (by
        rw [mem_ball, Prod.dist_eq, max_lt_iff]
        refine ⟨hp.1.trans_le ((min_le_left _ _).trans (by linarith)), ?_⟩
        have h1 : k * ‖x‖ ≤ 1 := by
          rw [← le_div_iff₀ hx0, one_div]; exact hk.2
        have h2 : dist (k • x) x ≤ 1 - ‖x‖ := by
          rw [dist_eq_norm, show k • x - x = (k - 1) • x by rw [sub_smul, one_smul], norm_smul,
            Real.norm_eq_abs, abs_of_nonneg (by linarith [hk.1])]
          linarith
        have h3 : 1 - ‖x‖ ≤ dist x z := by
          rw [dist_comm, dist_eq_norm, ← h]
          exact norm_sub_norm_le z x
        linarith [dist_triangle (k • x) x z])
      have hder : ∀ k ∈ Icc (1 : ℝ) ‖x‖⁻¹, HasDerivAt (fun k => L (Φ (k • x, s)))
          (fderiv ℝ L (Φ (k • x, s)) (fderiv ℝ Φ (k • x, s) (x, 0))) k := fun k hk => by
        have h1 := (hΦs.differentiable (by simp) (k • x, s)).hasFDerivAt.comp_hasDerivAt k
          (((hasDerivAt_id k).smul_const x).prodMk (hasDerivAt_const k s))
        have h2 := ((hL.differentiableOn one_ne_zero).differentiableAt
          (hU.mem_nhds (hseg k hk).1)).hasFDerivAt.comp_hasDerivAt k h1
        simpa [comp_def] using h2
      have hle : (1 : ℝ) < ‖x‖⁻¹ := one_lt_inv_iff₀.2 ⟨hx0, hx1⟩
      have hmono : StrictMonoOn (fun k => L (Φ (k • x, s))) (Icc 1 ‖x‖⁻¹) := by
        refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
          (fun k hk => (hder k hk).continuousAt.continuousWithinAt)
          (fun k hk => (hder k (interior_subset hk)).hasDerivWithinAt) fun k hk => ?_
        have hk' := interior_subset hk
        have h1 : fderiv ℝ Φ (k • x, s) (k • x, 0) = k • fderiv ℝ Φ (k • x, s) (x, 0) := by
          rw [← map_smul, Prod.smul_mk, smul_zero]
        have h2 := (hseg k hk').2.2
        rw [h1, map_smul, smul_eq_mul] at h2
        exact pos_of_mul_pos_right h2 (by linarith [hk'.1])
      obtain ⟨⟨y, lev⟩, ⟨-, hlev⟩, hy⟩ := hKs hpK
      have h1 : L (Φ ((1 : ℝ) • x, s)) = lev := by
        have hU1 := (hseg 1 (left_mem_Icc.2 hle.le)).1
        rw [one_smul] at hU1 ⊢
        rw [← hy]
        exact hLc _ (hy ▸ hU1)
      obtain ⟨θ, hθ⟩ : ∃ θ, edgePoint θ = ‖x‖⁻¹ • x :=
        ⟨edgeTurns (‖x‖⁻¹ • x), edgePoint_edgeTurns (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne'])⟩
      have h2 : L (Φ (‖x‖⁻¹ • x, s)) = 0 := by
        have hU1 := (hseg _ (right_mem_Icc.2 hle.le)).1
        rw [← hθ, hΦe] at hU1 ⊢
        exact hLc _ hU1
      have := hmono (left_mem_Icc.2 hle.le) (right_mem_Icc.2 hle.le) hle
      simp only [h1, h2] at this
      exact absurd this (not_lt.2 hlev)
  obtain ⟨ε₂, hε₂, hεΦ⟩ := Metric.eventually_nhds_iff.1 hKnear
  obtain ⟨δ, hδ, hδB⟩ := nhds_basis_closedBall.mem_iff.1
    (((hB₁.inter hB₂).inter isOpen_ball).mem_nhds
      ⟨⟨h0B₁ rfl, h0B₂ rfl⟩, mem_ball_self hε₂⟩)
  have hIcc : Icc (-δ) δ ⊆ (B₁ ∩ B₂) ∩ ball 0 ε₂ := fun s hs => hδB (by
    rw [mem_closedBall, Real.dist_eq, sub_zero]; exact abs_le.2 hs)
  have hsub : closedBall (0 : ℂ) 1 ×ˢ Icc (-δ) δ ⊆ O' := fun p hp =>
    hAB₂ ⟨hA₂ hp.1, (hIcc hp.2).1.2⟩
  refine ⟨Φ, σ, φ, δ, hδ, hΦs, hφ, hφ0, hφσ, hφ1, hΦe, hO'inj.mono hsub,
    fun p hp => hO'imm p (hsub hp),
    fun p hp => hεΦ (mem_ball.1 (hIcc hp.2).2) p.1 (ball_subset_closedBall hp.1) hp.1,
    fun θ s hs => ?_⟩
  have hQ : 0 < Q (Int.fract θ, s) :=
    hAB₁ ⟨hA₁ ⟨Int.fract_nonneg θ, (Int.fract_lt_one θ).le⟩, (hIcc hs).1.1⟩
  have hperQ : Periodic (fun x => Q (x, s)) 1 := fun x => by
    simp only [Q, m, R, hT'per, edgePoint_add_one]
  have hQθ : 0 < Q (θ, s) := by
    have := hperQ.sub_int_mul_eq (x := θ) ⌊θ⌋
    rw [mul_one] at this
    rwa [show Q (Int.fract θ, s) = Q (θ, s) from this] at hQ
  obtain ⟨u, hu⟩ := hTsur ((φ θ, s), 0) (R (θ, s))
  refine ⟨u, ?_, hu.symm⟩
  simp only [Q] at hQθ
  rw [← hu, hm, mul_assoc] at hQθ
  exact pos_of_mul_pos_left hQθ (mul_self_nonneg _)

end LayerCollar

end Canon
