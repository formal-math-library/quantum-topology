/-
The inside of the 3-ball is the thickened plane.
-/
import Canon.Lemmas.Analysis.ThinTube
import Canon.Lemmas.Bordism.SpaceBall
import Canon.Lemmas.CGP.UnitBall.Halves
import Canon.Lemmas.Skein.EuclideanSplit
import Canon.Lemmas.Skein.Fibred.ChartShrink
import Canon.Lemmas.Skein.HeightOrientation
import Canon.Lemmas.WRT.SpherePoints
import Canon.Bordism.Extended

/-!
# A model of the 3-ball

The 3-ball with boundary the sphere is a 3-manifold whose inside is the plane times a line: the
radial diffeomorphism of space onto the open ball, composed with the identification of the
thickened plane with space, is an orientation-preserving diffeomorphism onto the complement of
the boundary.

## Main results

* `WRT.SpherePoints.exists_ballModel`: it glues with another ball to the 3-sphere.
* `WRT.SpherePoints.exists_roughBallModel`: reparametrised by a height change that is
  differentiable once only, it keeps all properties but smoothness.
-/

open scoped Manifold ContDiff
open BordismB Set Metric Function
open Skein (ofCoords3 norm_sq_ofCoords3 ofCoords3_coords3 coords3_ofCoords3)
open Knot (coords3)

noncomputable section

namespace WRT.SpherePoints

/-- The radial diffeomorphism of space onto the unit ball has positive Jacobian determinant. -/
private theorem det_fderiv_univBall_pos (w : EuclideanSpace ℝ (Fin (2 + 1))) :
    0 < (fderiv ℝ (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) w).det := by
  set f : EuclideanSpace ℝ (Fin (2 + 1)) → ℝ := fun w =>
    (fderiv ℝ (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) w).det
  have hc : Continuous f := ContinuousLinearMap.continuous_det.comp
    ((OpenPartialHomeomorph.contDiff_univBall (n := 1)).continuous_fderiv (by norm_num))
  have hne : ∀ w, f w ≠ 0 := fun w h => by
    have h1 := LinearMap.bot_lt_ker_of_det_eq_zero h
    rw [LinearMap.ker_eq_bot.2 (ThinTube.injective_fderiv_univBall one_pos w)] at h1
    exact lt_irrefl _ h1
  have h0 : 0 < f 0 := by
    show 0 < LinearMap.det _
    rw [(Skein.Fibred.hasFDerivAt_univBall_zero one_pos).fderiv, one_smul,
      ContinuousLinearMap.coe_id, LinearMap.det_id]
    norm_num
  by_contra h
  obtain ⟨z, hz⟩ := intermediate_value_univ w 0 hc ⟨not_lt.1 h, h0.le⟩
  exact hne z hz

/-- A 3-ball with boundary the sphere whose inside is, orientation included, the plane times a
line, of weight `0`, and which glues along the sphere with another ball to the 3-sphere. -/
theorem exists_ballModel :
    ∃ (H : ExtendedBordismB ExtendedSurface.empty sphereSurface)
      (ι : EuclideanSpace ℝ (Fin 2) × ℝ → H.toBordismB.carrier),
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ ι ∧ Injective ι ∧
      (Skein.thickenedOrientation (Manifold.Orientation.euclidean 2)).Preserves
        H.toBordismB.orientation ι ∧
      range ι = ((𝓡∂ (2 + 1)).boundary H.toBordismB.carrier)ᶜ ∧
      H.weight = 0 ∧
      ∃ (N : BordismB (ClosedOrientedManifold.sphere 2) (ClosedOrientedManifold.empty 2))
        (j₁ : H.toBordismB.carrier → (BordismB.sphere 2).carrier)
        (j₂ : N.carrier → (BordismB.sphere 2).carrier),
        BordismB.IsGluing H.toBordismB N (BordismB.sphere 2) j₁ j₂ := by
  obtain ⟨D, hβ, hg, -, ha⟩ := CGP.UnitBall.exists_ballCut
  obtain ⟨-, j₁, -, -, -, -, hglue, -⟩ := CGP.UnitBall.exists_isGluing_ballCut D hβ hg ha
  let W : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.sphere 2) :=
    D.bordism.reverse
  let e : W.carrier → EuclideanSpace ℝ (Fin (2 + 1)) := fun w =>
    ofCoords3 (CGP.UnitBall.ballMap D w)
  have hsq : ∀ v : EuclideanSpace ℝ (Fin (2 + 1)),
      (coords3 v).1 ^ 2 + (coords3 v).2.1 ^ 2 + (coords3 v).2.2 ^ 2 = ‖v‖ ^ 2 := fun v => by
    rw [← norm_sq_ofCoords3, ofCoords3_coords3]
  let b := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1
  have hbs : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hbt : b.target = ball 0 1 := OpenPartialHomeomorph.univBall_target _ one_pos
  have hlt : ∀ v, (coords3 (b v)).1 ^ 2 + (coords3 (b v)).2.1 ^ 2 + (coords3 (b v)).2.2 ^ 2 < 1 :=
    fun v => by
      rw [hsq]
      have h : b v ∈ ball (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 :=
        hbt ▸ b.map_source (hbs ▸ mem_univ v)
      have h1 := mem_ball_zero_iff.1 h
      nlinarith [norm_nonneg (b v)]
  let j : EuclideanSpace ℝ (Fin 2) × ℝ → W.carrier := fun q =>
    CGP.UnitBall.ballInv hg (coords3 (b (Skein.joinEuclidean q)))
  let γ : W.carrier → EuclideanSpace ℝ (Fin 2) × ℝ := fun w =>
    ((!₂[b.symm (e w) 0, b.symm (e w) 1] : EuclideanSpace ℝ (Fin 2)), b.symm (e w) 2)
  have hje : ∀ q, e (j q) = b (Skein.joinEuclidean q) := fun q => by
    show ofCoords3 (CGP.UnitBall.ballMap D (CGP.UnitBall.ballInv hg _)) = _
    rw [CGP.UnitBall.ballMap_ballInv hg (hlt _).le, ofCoords3_coords3]
  have hbd : ∀ x, x ∈ (𝓡∂ (2 + 1)).boundary W.carrier ↔ ‖e x‖ = 1 := fun x => by
    have hcol : ∀ z : (ClosedOrientedManifold.sphere 2).carrier,
        e (W.outCollar (Manifold.halfLineMk 0, z)) = z.1 := fun z => by
      have h0 : (Manifold.halfLineMk 0).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
      show ofCoords3 (CGP.UnitBall.ballMap D (D.inCollar (Manifold.halfLineMk 0, z))) = _
      rw [CGP.UnitBall.ballMap_inCollar_radial hβ ha _ (by rw [h0]; norm_num) z, h0]
      simp only [sub_zero, one_mul]
      exact ofCoords3_coords3 _
    rw [W.boundary_eq]
    constructor
    · rintro (⟨⟨t, y⟩, -, -⟩ | ⟨⟨t, z⟩, ht, rfl⟩)
      · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) y
      · rw [Manifold.halfLine_ext (show Manifold.halfLineCoord t =
          Manifold.halfLineCoord (Manifold.halfLineMk 0) from
            ht.trans (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm), hcol]
        exact mem_sphere_zero_iff_norm.1 z.2
    · intro hx
      refine Or.inr ⟨(Manifold.halfLineMk 0, ⟨e x, mem_sphere_zero_iff_norm.2 hx⟩),
        Manifold.halfLineCoord_mk_of_nonneg le_rfl, CGP.UnitBall.injective_ballMap hg ?_⟩
      have h := congrArg coords3 (hcol ⟨e x, mem_sphere_zero_iff_norm.2 hx⟩)
      simpa [e] using h
  have hU : ∀ x, x ∈ ((𝓡∂ (2 + 1)).boundary W.carrier)ᶜ ↔
      e x ∈ ball (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 := fun x => by
    have h1 : ‖e x‖ ^ 2 ≤ 1 := by
      rw [norm_sq_ofCoords3]; exact CGP.UnitBall.ballMap_mem hg x
    have hle : ‖e x‖ ≤ 1 := by nlinarith [norm_nonneg (e x)]
    rw [mem_compl_iff, hbd, mem_ball_zero_iff]
    exact ⟨fun h => lt_of_le_of_ne hle h, fun h => h.ne⟩
  have hjmem : ∀ q, j q ∈ ((𝓡∂ (2 + 1)).boundary W.carrier)ᶜ := fun q => by
    rw [hU, hje, ← hbt]; exact b.map_source (hbs ▸ mem_univ _)
  have hright : ∀ x ∈ ((𝓡∂ (2 + 1)).boundary W.carrier)ᶜ, j (γ x) = x := fun x hx => by
    show CGP.UnitBall.ballInv hg (coords3 (b (Skein.joinEuclidean (γ x)))) = x
    rw [Skein.joinEuclidean_split, b.right_inv (hbt.symm ▸ (hU x).1 hx)]
    simp only [e, coords3_ofCoords3]
    exact CGP.UnitBall.ballInv_ballMap hg x
  have hleft : ∀ q, γ (j q) = q := fun q => by
    simp only [γ, hje, b.left_inv (hbs ▸ mem_univ _)]
    exact Skein.split_joinEuclidean q
  have hinner : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      fun q => coords3 (b (Skein.joinEuclidean q)) :=
    (coords3.contMDiff (n := ∞)).comp
      ((OpenPartialHomeomorph.contDiff_univBall.contMDiff).comp Skein.contMDiff_joinEuclidean)
  let Φ : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1))
      (EuclideanSpace ℝ (Fin 2) × ℝ) W.carrier ∞ :=
    { toFun := j, invFun := γ, source := univ
      target := ((𝓡∂ (2 + 1)).boundary W.carrier)ᶜ
      map_source' := fun q _ => hjmem q
      map_target' := fun x _ => mem_univ _
      left_inv' := fun q _ => hleft q
      right_inv' := hright
      open_source := isOpen_univ
      open_target := (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isOpen_compl
      contMDiffOn_toFun := fun q _ =>
        ((CGP.UnitBall.contMDiffAt_ballInv hg (hlt _)).comp q hinner.contMDiffAt).contMDiffWithinAt
      contMDiffOn_invFun := Skein.contMDiff_splitEuclidean.comp_contMDiffOn
        ((OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn).comp
          (((ofCoords3.contMDiff (n := ∞)).comp
            (CGP.UnitBall.contMDiff_ballMap hg)).contMDiffOn) fun x hx => (hU x).1 hx) }
  refine ⟨⟨W, 0⟩, j, fun q => ⟨Φ, mem_univ q, fun _ _ => rfl⟩, Function.LeftInverse.injective hleft,
    fun q => ?_, Subset.antisymm (range_subset_iff.2 hjmem) fun x hx => ⟨γ x, hright x hx⟩,
    rfl, D.bordism, j₁, D.incl, hglue⟩
  exact (CGP.UnitBall.preservesAt_neg_ballInv hβ hg (hlt _)).comp
      (f := fun q => coords3 (b (Skein.joinEuclidean q)))
      ((CGP.UnitBall.preserves_coords3 _).comp
        ((Manifold.Orientation.preservesAt_ofModel_of_det_pos _
          (det_fderiv_univBall_pos (Skein.joinEuclidean q))).comp
          (Skein.preserves_joinEuclidean q)
          ((OpenPartialHomeomorph.contDiff_univBall.contMDiff).mdifferentiableAt
            (n := ∞) (by simp))
          (Skein.contMDiff_joinEuclidean.mdifferentiableAt (by simp)))
        ((coords3.contMDiff (n := ∞)).mdifferentiableAt (by simp))
        (((OpenPartialHomeomorph.contDiff_univBall.contMDiff).comp
          Skein.contMDiff_joinEuclidean).mdifferentiableAt (n := ∞) (by simp)))
      ((CGP.UnitBall.contMDiffAt_ballInv hg (hlt _)).mdifferentiableAt (by simp))
      (hinner.mdifferentiableAt (by simp))

/-- The height change `t ↦ t + t |t|` has the derivative `1 + 2 |t|`. -/
private theorem hasDerivAt_add_mul_abs (t : ℝ) :
    HasDerivAt (fun s : ℝ => s + s * |s|) (1 + 2 * |t|) t := by
  refine (hasDerivAt_id t).add ?_
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact ((hasDerivAt_id t).mul (hasDerivAt_abs_neg ht)).congr_deriv (by
      simp [abs_of_neg ht]; ring)
  · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope]
    refine (((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).congr' ?_).trans
      (by simp)
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [slope_def_field, abs_zero, mul_zero, sub_zero, sub_zero, mul_div_cancel_left₀ _ hs]
  · exact ((hasDerivAt_id t).mul (hasDerivAt_abs_pos ht)).congr_deriv (by
      simp [abs_of_pos ht]; ring)

/-- The model of the ball after a height change that is differentiable once only: injective,
orientation-preserving, onto the inside, and not smooth. -/
theorem exists_roughBallModel :
    ∃ (H : ExtendedBordismB ExtendedSurface.empty sphereSurface)
      (ι : EuclideanSpace ℝ (Fin 2) × ℝ → H.toBordismB.carrier),
      Injective ι ∧
      (Skein.thickenedOrientation (Manifold.Orientation.euclidean 2)).Preserves
        H.toBordismB.orientation ι ∧
      range ι = ((𝓡∂ (2 + 1)).boundary H.toBordismB.carrier)ᶜ ∧
      ¬ ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ ι := by
  obtain ⟨H, ι, hloc, hinj, ho, hr, -⟩ := exists_ballModel
  let g : ℝ → ℝ := fun s => s + s * |s|
  have hg : ∀ t, HasDerivAt g (1 + 2 * |t|) t := hasDerivAt_add_mul_abs
  have hgd : Differentiable ℝ g := fun t => (hg t).differentiableAt
  have hpos : ∀ t, 0 < deriv g t := fun t => by rw [(hg t).deriv]; positivity
  have hsurj : Surjective g := fun y => by
    have h1 : g (-|y|) ≤ y := by
      have := neg_abs_le y
      simp only [g, abs_neg, abs_abs]
      nlinarith [abs_nonneg y]
    have h2 : y ≤ g |y| := by
      have := le_abs_self y
      simp only [g, abs_abs]
      nlinarith [abs_nonneg y]
    exact intermediate_value_univ (-|y|) |y| hgd.continuous ⟨h1, h2⟩
  refine ⟨H, fun q => ι (q.1, g q.2), fun q q' h => ?_, fun q => ?_, ?_, fun h => ?_⟩
  · have h' := hinj h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h'
    exact Prod.ext h₁ ((strictMono_of_deriv_pos hpos).injective h₂)
  · refine Manifold.Orientation.PreservesAt.comp (g := ι) (f := fun q : EuclideanSpace ℝ (Fin 2) × ℝ => (q.1, g q.2))
      (ho (q.1, g q.2)) (Skein.Height.preservesAt_prodMap_id_comp
        (φ := id) (Manifold.Orientation.euclidean 2)
        ((Module.Basis.singleton (Fin 1) ℝ).reindex
          (finCongr (Module.finrank_self ℝ).symm)).orientation hgd hpos
        (Manifold.Orientation.preservesAt_id _ q) mdifferentiableAt_id)
      (hloc.contMDiff.mdifferentiableAt (by simp)) ?_
    exact mdifferentiableAt_fst.prodMk (((hgd q.2).mdifferentiableAt).comp q mdifferentiableAt_snd)
  · rw [← hr]
    refine Subset.antisymm (range_subset_iff.2 fun q => mem_range_self _) ?_
    rintro _ ⟨⟨x, t⟩, rfl⟩
    obtain ⟨s, rfl⟩ := hsurj t
    exact ⟨(x, s), rfl⟩
  · let k : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun s => (0, s)
    have hk : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ k := contMDiff_const.prodMk contMDiff_id
    have hl := hloc (0, g 0)
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        (fun s => (hl.localInverse (ι (0, g s))).2) 0 :=
      contMDiffAt_snd.comp _ (hl.localInverse_contMDiffAt.comp (0 : ℝ)
        ((h.comp hk).contMDiffAt (x := 0)))
    have hev : (fun s => (hl.localInverse (ι (0, g s))).2) =ᶠ[nhds (0 : ℝ)] g := by
      have hc : ContinuousAt (fun s => ((0 : EuclideanSpace ℝ (Fin 2)), g s)) 0 :=
        (continuous_const.prodMk hgd.continuous).continuousAt
      filter_upwards [hc.tendsto.eventually hl.localInverse_eventuallyEq_left] with s hs
      exact congrArg Prod.snd hs
    have h2 : ContDiffAt ℝ 2 g 0 :=
      ((h1.congr_of_eventuallyEq hev.symm).contDiffAt).of_le (WithTop.coe_le_coe.2 le_top)
    have h3 : DifferentiableAt ℝ (deriv g) 0 :=
      (h2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [show deriv g = fun t => 1 + 2 * |t| from funext fun t => (hg t).deriv] at h3
    refine not_differentiableAt_abs_zero ?_
    have h4 := (h3.sub_const 1).const_mul (1 / 2 : ℝ)
    simpa using h4

end WRT.SpherePoints
