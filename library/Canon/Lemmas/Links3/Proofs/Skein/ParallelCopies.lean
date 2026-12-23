import Canon.Bridge.Proofs.SpinModular.FrameClasses.Meridian
import Canon.Bridge.Proofs.Surgery.AlongSpace
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.Lemmas.Knot.SatelliteLinkUnique
import Canon.Lemmas.Knot.TubePoints
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist
import Canon.Lemmas.Skein.TubeBand
import Canon.Other.Proofs.Lemmas.Skein.ParallelCopies.Uniqueness
import Canon.Other.Proofs.Lemmas.Skein.Slide.CoreTube

/-!
# Parallel copies of a framed knot and parallels of a knot

In the 3-sphere, parallel copies of a knot along the radii of a tube, run through in the direction
of the knot, are its parallels with the framing number of the tube.  Every framed link of an
oriented three-manifold is framed by the radii of a tube, so this covers all framed knots.

## Main results

* `Published3.Links.isParallelLink_iff_isParallelCopies`
* `Published3.Links.exists_radiusLink_eq`
-/

noncomputable section

open Set Function Metric Module Real Canon.SolidTorus
open scoped Manifold ContDiff

namespace Published3.Links

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {k : ℕ}

/-- The curves of a framed link, with period `2π`. -/
private def curves {b : Fin k → ℝ → TangentBundle (𝓡 3) M} (hb : Canon.IsFramedLinkBand b) :
    Knot.Link (𝓡 3) M k where
  toFun j θ := (b j ((2 * π)⁻¹ * θ)).proj
  contMDiff' j := (Bundle.contMDiff_proj (TangentSpace (𝓡 3))).comp
    ((hb.smooth j).comp (contDiff_const.mul contDiff_id).contMDiff)
  periodic' j θ := by
    change (b j ((2 * π)⁻¹ * (θ + 2 * π))).proj = _
    rw [mul_add, inv_mul_cancel₀ (by positivity), hb.periodic]
  mfderiv_ne_zero' j θ h0 := by
    have hs : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ fun u => (b j u).proj :=
      (Bundle.contMDiff_proj (TangentSpace (𝓡 3))).comp (hb.smooth j)
    have hm : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => (2 * π)⁻¹ * t) θ
        ((2 * π)⁻¹ • ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id θ).const_mul (2 * π)⁻¹).hasMFDerivAt
    have hc := ((hs.mdifferentiableAt (by simp)).hasMFDerivAt.comp θ hm).mfderiv
    rw [show (fun u => (b j u).proj) ∘ (fun t : ℝ => (2 * π)⁻¹ * t) =
      fun t => (b j ((2 * π)⁻¹ * t)).proj from rfl, h0] at hc
    refine (hb.independent j ((2 * π)⁻¹ * θ)).ne_zero 0 ?_
    have h1 : mfderiv 𝓘(ℝ) (𝓡 3) (fun u => (b j u).proj) ((2 * π)⁻¹ * θ)
        ((2 * π)⁻¹ * (2 * π)) = 0 := (DFunLike.congr_fun hc (2 * π : ℝ)).symm
    rwa [inv_mul_cancel₀ (by positivity)] at h1
  injective' i j s t h := by
    obtain ⟨rfl, m, hm⟩ := hb.injective i j _ _ h
    refine ⟨rfl, -m, ?_⟩
    have h2 : (2 * π)⁻¹ * (s - t) = -m := by linarith
    rw [← mul_inv_cancel_left₀ (show (2 * π) ≠ 0 by positivity) (s - t), h2]
    push_cast
    ring

private theorem curves_apply {b : Fin k → ℝ → TangentBundle (𝓡 3) M}
    (hb : Canon.IsFramedLinkBand b) (j : Fin k) (t : ℝ) :
    curves hb j (2 * π * t) = (b j t).proj := by
  change (b j ((2 * π)⁻¹ * (2 * π * t))).proj = _
  rw [inv_mul_cancel_left₀ (by positivity)]

/-- Longitudes of a smooth family of embedded bands, at moving heights, are isotopic. -/
private theorem isotopicB_of_bands {G : ℝ × ℝ × ℝ → M}
    (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ G) {ε : ℝ}
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, Canon.IsSmoothBand (𝓡 3) (fun p => G (u, p)) ε)
    {x : Fin k → ℝ → ℝ} (hx : ∀ j, ContDiff ℝ ∞ (x j))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, Injective fun j => x j u)
    (hxε : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, |x j u| < ε) {D D' : Knot.Link (𝓡 3) M k}
    (hD : ∀ j t, D j (2 * π * t) = G (0, t, x j 0))
    (hD' : ∀ j t, D' j (2 * π * t) = G (1, t, x j 1)) : D.IsotopicB D' := by
  have hτ (u : ℝ) : smoothTransition u ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  let F (u : ℝ) : Knot.Link (𝓡 3) M k :=
    curves ((hb _ (hτ u)).isFramedLinkBand (hinj _ (hτ u)) (hxε _ (hτ u)))
  have hF (u : ℝ) (j : Fin k) (θ : ℝ) :
      F u j θ = G (smoothTransition u, (2 * π)⁻¹ * θ, x j (smoothTransition u)) := rfl
  have hFs : Knot.Link.IsSmoothFamily F := fun j =>
    hG.comp (Knot.Link.contMDiff_prod_iff_contDiff.2
      ((smoothTransition.contDiff.comp contDiff_fst).prodMk
        ((contDiff_const.mul contDiff_snd).prodMk
          ((hx j).comp (smoothTransition.contDiff.comp contDiff_fst)))))
  have h0 : F 0 = D := Knot.Link.ext fun j θ => by
    rw [hF, ← mul_inv_cancel_left₀ (show 2 * π ≠ 0 by positivity) θ, hD, smoothTransition.zero,
      inv_mul_cancel_left₀ (by positivity)]
  have h1 : F 1 = D' := Knot.Link.ext fun j θ => by
    rw [hF, ← mul_inv_cancel_left₀ (show 2 * π ≠ 0 by positivity) θ, hD', smoothTransition.one,
      inv_mul_cancel_left₀ (by positivity)]
  exact h0 ▸ h1 ▸ Knot.Link.isotopic_of_isSmoothFamily hFs 0 1

/-- The band of a tube over the real diameter of the disc. -/
private def realBand {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K) (p : ℝ × ℝ) : M :=
  T.periodOne 0 (p.1, (p.2 : ℂ))

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
private theorem isSmoothBand_realBand {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K) :
    Canon.IsSmoothBand (𝓡 3) (realBand T) 1 := by
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := T.isBandFamily (ι := id) injective_id
  exact ⟨one_pos, h₁ 0, fun s t => h₂ 0 t s,
    fun t t' s s' hs hs' h => (h₄ 0 0 t s t' s' hs hs' h).2, fun t s hs => h₃ 0 t s hs⟩

omit [T2Space M] in
private theorem radiusBand_eq {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K) (t : ℝ) :
    T.radiusBand 0 t = Canon.bandLongitude (𝓡 3) (realBand T) 0 t := by
  have hT := (T.isTubeSystem_periodOne.isLocalDiffeomorph 0 (t, ((0 : ℝ) : ℂ))).mdifferentiableAt
    (by simp)
  have hc := hT.hasMFDerivAt.comp (t, (0 : ℝ)) (hasFDerivAt_fst.prodMk
    (Complex.ofRealCLM.hasFDerivAt.comp (t, (0 : ℝ)) hasFDerivAt_snd)).hasMFDerivAt
  have h : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (realBand T) (t, 0) ((0, 1) : ℝ × ℝ) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T.periodOne 0) (t, ((0 : ℝ) : ℂ)) ((0, ((1 : ℝ) : ℂ)) : ℝ × ℂ) :=
    DFunLike.congr_fun hc.mfderiv ((0, 1) : ℝ × ℝ)
  exact congrArg (Bundle.TotalSpace.mk (T.periodOne 0 (t, 0))) h.symm

/-- A thin solid torus in the coordinates along a framed link: lengths are kept at the core. -/
private def thin (ε : ℝ) (x : ℝ × ℂ) : ℝ × (Fin 2 → ℝ) :=
  ((2 * π)⁻¹ * x.1, ε • toPlane (tubeFactor ((√2 / ε) • x.2)))

private theorem contDiff_thin (ε : ℝ) : ContDiff ℝ ∞ (thin ε) :=
  (contDiff_const.mul contDiff_fst).prodMk
    ((toPlane.contDiff.comp (contDiff_tubeFactor.comp (contDiff_snd.const_smul _))).const_smul ε)

private theorem norm_thin_le {ε : ℝ} (hε : 0 < ε) (x : ℝ × ℂ) : ‖(thin ε x).2‖ ≤ ε := by
  change ‖ε • toPlane (tubeFactor ((√2 / ε) • x.2))‖ ≤ ε
  rw [norm_smul, norm_of_nonneg hε.le]
  exact mul_le_of_le_one_right hε.le ((norm_toPlane_le _).trans (norm_tubeFactor_lt_one _).le)

private theorem thin_injective {ε : ℝ} (hε : 0 < ε) {x y : ℝ × ℂ}
    (h : (thin ε x).2 = (thin ε y).2) : x.2 = y.2 :=
  smul_right_injective ℂ (div_pos (by positivity : 0 < √2) hε).ne'
    (tubeFactor_injective (toPlane_injective (smul_right_injective _ hε.ne' h)))

omit [T2Space M] in
/-- A positive frame along a framed link gives an oriented thin solid torus. -/
private theorem preservesAt_thin {ψ : ℝ × (Fin 2 → ℝ) → M}
    (hψ : ContMDiff 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) (𝓡 3) ∞ ψ) {o : Manifold.Orientation (𝓡 3) M} {ε : ℝ}
    (hε : 0 < ε) {x : ℝ × ℂ} (h : Canon.IsPositiveFrame (o.toOther.orient (ψ (thin ε x)))
      (Canon.Skein.tubeFrame (I := 𝓡 3) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) ψ
        (thin ε x))) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt o
      (ψ ∘ thin ε) x := by
  have hl : HasFDerivAt (thin ε) (((2 * π)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((ε • toPlane).comp (((fderiv ℝ tubeFactor ((√2 / ε) • x.2)).comp
        ((√2 / ε) • ContinuousLinearMap.id ℝ ℂ)).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))) x :=
    (hasFDerivAt_fst.const_mul ((2 * π)⁻¹)).prodMk ((ε • toPlane).hasFDerivAt.comp x
      (((contDiff_tubeFactor.differentiable (by simp) _).hasFDerivAt.comp x.2
        ((hasFDerivAt_id x.2).const_smul (√2 / ε))).comp x hasFDerivAt_snd))
  rw [Manifold.Orientation.preservesAt_iff_other]
  have hc : Canon.differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (ψ ∘ thin ε) x = _ :=
    ((hψ.mdifferentiableAt (by simp)).hasMFDerivAt.comp x hl.hasMFDerivAt).mfderiv
  rw [hc]
  have h := preservesOrientation_comp_tube (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) h
    (inv_pos.2 two_pi_pos) hε (T := (fderiv ℝ tubeFactor ((√2 / ε) • x.2)).comp
      ((√2 / ε) • ContinuousLinearMap.id ℝ ℂ)) ?_
  · rw [SpinModular.coverOrientation_eq_std] at h
    exact h
  · have hs : 0 < √2 / ε := div_pos (by positivity) hε
    change 0 < LinearMap.det ((fderiv ℝ tubeFactor ((√2 / ε) • x.2)).toLinearMap.comp
      ((√2 / ε) • LinearMap.id))
    rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact mul_pos (det_fderiv_tubeFactor_pos _) (pow_pos hs _)

/-- At the core the thin solid torus keeps the radii. -/
private theorem hasFDerivAt_thin_zero {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasFDerivAt (fun p : ℝ × ℂ => thin ε (2 * π * p.1, p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        (toPlane.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) (t, 0) := by
  have h0 : HasFDerivAt tubeFactor ((√2)⁻¹ • ContinuousLinearMap.id ℝ ℂ)
      ((√2 / ε) • (0 : ℂ)) := by
    have h1 : DifferentiableAt ℝ (fun z : ℂ => (√(‖z‖ ^ 2 + 2))⁻¹) ((√2 / ε) • (0 : ℂ)) :=
      (((contDiff_norm_sq ℝ (E := ℂ) (n := ∞)).add contDiff_const).sqrt fun z => by positivity).inv
        (fun z => by positivity) |>.differentiable (by simp) _
    exact (h1.hasFDerivAt.smul (hasFDerivAt_id _)).congr_fderiv (by simp)
  have h2 := (((hasFDerivAt_fst (𝕜 := ℝ) (p := (t, (0 : ℂ)))).const_mul (2 * π)).const_mul
    ((2 * π)⁻¹)).prodMk ((ε • toPlane).hasFDerivAt.comp (t, (0 : ℂ))
      (h0.comp (t, (0 : ℂ)) (hasFDerivAt_snd.const_smul (√2 / ε))))
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_)
  · exact inv_mul_cancel_left₀ (show 2 * π ≠ 0 by positivity) v.1
  · change ε • toPlane ((√2)⁻¹ • (√2 / ε) • v.2) = toPlane v.2
    rw [smul_smul, map_smul, smul_smul, show ε * ((√2)⁻¹ * (√2 / ε)) = 1 by field_simp, one_smul]

/-- Every framed link of an oriented three-manifold is framed by the radii of a tube that preserves
orientation. -/
theorem exists_radiusLink_eq (o : Manifold.Orientation (𝓡 3) M) (L : Canon.FramedLink (𝓡 3) M) :
    ∃ (K : Knot.Link (𝓡 3) M L.numComponents) (T : Knot.Tube K),
      T.PreservesOrientation o ∧ T.radiusLink = L := by
  obtain ⟨ψ, hψ, hper, hmid, hd, ε, hε, hpos, hjoint⟩ :=
    Canon.Skein.exists_tubes (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) o.toOther L
  have ho (i : Fin L.numComponents) (x : ℝ × ℂ) := preservesAt_thin (o := o) (hψ i) hε
    (hpos i (thin ε x).1 (thin ε x).2 (norm_thin_le hε x)).1
  have h0 (t : ℝ) : thin ε (t, 0) = ((2 * π)⁻¹ * t, 0) := by
    simp [thin, tubeFactor]
  let T : Knot.Tube (curves L.isFramedLinkBand) :=
    { toFun := fun i => ψ i ∘ thin ε
      contMDiff' := fun i => by
        have h := (hψ i).comp (contDiff_thin ε).contMDiff
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact h
      periodic' := fun i t w => by
        change ψ i ((2 * π)⁻¹ * (t + 2 * π), _) = _
        rw [mul_add, inv_mul_cancel₀ (by positivity), hper]
        rfl
      mfderiv_injective' := fun i p => by
        have h := (Manifold.Orientation.PreservesAt.bijective_mfderiv (ho i p)).1
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact h
      injective' := fun i j s t w w' h => by
        obtain ⟨hij, hw, m, hm⟩ :=
          hjoint i j _ _ _ _ (norm_thin_le hε (s, w)) (norm_thin_le hε (t, w')) h
        have h' : (2 * π)⁻¹ * t = (2 * π)⁻¹ * s + m := hm
        have h'' : (2 * π)⁻¹ * (s - t) = -m := by linarith
        refine ⟨hij, thin_injective hε hw, -m, ?_⟩
        rw [← mul_inv_cancel_left₀ (show 2 * π ≠ 0 by positivity) (s - t), h'']
        push_cast
        ring
      core' := fun i t => by
        change ψ i (thin ε (t, 0)) = _
        rw [h0, hmid]
        rfl }
  refine ⟨_, T, ho, ?_⟩
  have h : T.radiusBand = L.band := funext fun i => funext fun t => by
    have e : thin ε (2 * π * t, 0) = (t, 0) := by
      rw [h0, inv_mul_cancel_left₀ (by positivity)]
    have hT : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T.periodOne i) (t, 0) _ :=
      ((hψ i).mdifferentiableAt (by simp)).hasMFDerivAt.comp (t, (0 : ℂ))
        (hasFDerivAt_thin_zero hε t).hasMFDerivAt
    have hw := ((hψ i).mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : Fin 2 → ℝ)
      ((hasFDerivAt_const t (0 : Fin 2 → ℝ)).prodMk (hasFDerivAt_id _)).hasMFDerivAt
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · exact (congrArg (ψ i) e).trans (hmid i t)
    · have h₁ : (T.radiusBand i t).2 = Canon.differential 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) (𝓡 3) (ψ i)
          (thin ε (2 * π * t, 0)) (0, toPlane 1) :=
        DFunLike.congr_fun hT.mfderiv ((0, 1) : ℝ × ℂ)
      have h₂ : Canon.differential 𝓘(ℝ, Fin 2 → ℝ) (𝓡 3) (fun w => ψ i (t, w)) 0 ![1, 0] =
          Canon.differential 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) (𝓡 3) (ψ i) (t, 0) (0, ![1, 0]) :=
        DFunLike.congr_fun hw.mfderiv ![1, 0]
      have h₃ : toPlane 1 = ![1, 0] := by
        simp [toPlane_apply]
      rw [e, h₃, ← h₂] at h₁
      exact h₁.trans (hd i t)
  unfold Knot.Tube.radiusLink
  simp only [h]

variable {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {f : ℤ}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The parallel of a knot, in a tube with the same framing. -/
private theorem isParallelLink_iff_isotopicB {T : Knot.Tube K} (ho : T.PreservesOrientation o)
    (hf : T.HasFraming 0 f) {L D : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (hD : ∀ j t, D j t = T 0 (t, ((j : ℕ) : ℂ) / k)) :
    Knot.IsParallelLink o f K L ↔ L.IsotopicB D := by
  let A := T.twist fun _ => -f
  have hA : A.HasFraming 0 0 := by
    have h := (T.hasFraming_twist_iff (fun _ => -f) 0 f).2 hf
    rwa [add_neg_cancel] at h
  have hAo : A.PreservesOrientation o := fun i => Knot.Tube.twist_preserves _ (ho i)
  have hAD (j : Fin k) (t : ℝ) : D j t = A 0 (Knot.parallelPattern k f j t) := by
    rw [Knot.Tube.apply_parallelPattern, hD, ← T.twist_neg_twist_apply (fun _ => -f), neg_neg]
  unfold Knot.IsParallelLink
  rw [Knot.isSatelliteLink_knot_iff]
  constructor
  · rintro ⟨hP, -, B, hB, hBo, S, hS, hLS⟩
    exact hLS.trans (Knot.Tube.isotopicB_of_families A B (fun _ => 0) (fun _ => 0) (fun _ => hA)
      (fun _ => B.isZeroFramed_iff_forall_hasFraming_zero.1 hB 0) hAo hBo hP hS hAD)
  · intro h
    exact ⟨Knot.contDiff_parallelPattern k f, Knot.norm_parallelPattern_lt_one k f, A,
      A.isZeroFramed_iff_forall_hasFraming_zero.2 fun i => Subsingleton.elim 0 i ▸ hA, hAo, D, hAD,
      h⟩

/-- Parallel copies along the radii of a tube are isotopic to the copies inside the tube. -/
private theorem isotopicB_of_isParallelCopies (T : Knot.Tube K)
    {L : Canon.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hL : T.radiusLink.IsParallelCopies (fun _ => k) L) (σ : Fin k ≃ Fin L.numComponents)
    {D D' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (hD : ∀ j t, D j (2 * π * t) = L.curve (σ j) t)
    (hD' : ∀ j t, D' j t = T 0 (t, ((j : ℕ) : ℂ) / k)) : D.IsotopicB D' := by
  obtain ⟨e, δ, he, -, hK, g, s, hs, hsδ, hL⟩ := hL
  have hc (c : Fin T.radiusLink.numComponents) : c = (0 : Fin 1) :=
    Subsingleton.elim (α := Fin 1) c 0
  have hδ : 0 < δ := (he (0 : Fin 1)).width_pos
  obtain ⟨G, hG, η, hη, hGη⟩ := Canon.IsStripFamily.exists_family
    ((he (0 : Fin 1)).isBandFamily (hK (0 : Fin 1)))
    ((isSmoothBand_realBand T).isBandFamily (radiusBand_eq T))
  obtain ⟨ε, hε, hGε⟩ := T.radiusLink.exists_width (G := fun _ => G) fun c => by
    rw [hc c]
    exact hG
  -- the heights, and smaller ones
  set x : Fin k → ℝ := fun j => s (σ j)
  have hx : Injective x := fun i j h =>
    σ.injective (hs _ _ ((hc _).trans (hc _).symm) h)
  set d := min (min ε η) δ / δ
  have hd : 0 < d := div_pos (lt_min (lt_min hε hη) hδ) hδ
  have hd1 : d ≤ 1 := (div_le_one hδ).2 (min_le_right _ _)
  have hdx (j : Fin k) : |d * x j| < min (min ε η) δ := by
    rw [abs_mul, abs_of_pos hd]
    calc d * |x j| < d * δ := mul_lt_mul_of_pos_left (hsδ _) hd
      _ = _ := div_mul_cancel₀ _ hδ.ne'
  simp only [lt_min_iff] at hdx
  have hdi : Injective fun j => d * x j := fun i j h => hx (mul_left_cancel₀ hd.ne' h)
  let D₁ := curves ((he (0 : Fin 1)).isFramedLinkBand hdi fun j => (hdx j).2)
  obtain ⟨D₂, hD₂⟩ := T.exists_constLink (fun j => ((d * x j : ℝ) : ℂ))
    fun i j h => hdi (Complex.ofReal_injective h)
  have hpos (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 < 1 + u * (d - 1) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hd1) (sub_nonneg.2 hu.2)]
  have h1 : D.IsotopicB D₁ := by
    refine isotopicB_of_bands (G := fun z => e (0 : Fin 1) z.2) (ε := δ)
      ((he (0 : Fin 1)).smooth.comp contDiff_snd.contMDiff) (fun u _ => he (0 : Fin 1))
      (x := fun j u => (1 + u * (d - 1)) * x j) (fun j => by fun_prop)
      (fun u hu i j h => hx (mul_left_cancel₀ (hpos u hu).ne' h)) (fun u hu j => ?_)
      (fun j t => ?_) fun j t => ?_
    · rw [abs_mul, abs_of_pos (hpos u hu)]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans_lt (hsδ (σ j))
      nlinarith [mul_nonneg hu.1 (sub_nonneg.2 hd1)]
    · rw [hD, zero_mul, add_zero, one_mul, ← hc (g (σ j)).1]
      exact congrArg Bundle.TotalSpace.proj (hL (σ j) t)
    · rw [one_mul, add_sub_cancel]
      exact curves_apply _ j t
  have h2 : D₁.IsotopicB D₂ := by
    refine isotopicB_of_bands hG.smooth (fun u hu => (hGε u hu).1 (0 : Fin 1))
      (x := fun j _ => d * x j) (fun j => contDiff_const) (fun _ _ => hdi)
      (fun _ _ j => (hdx j).1.1) (fun j t => ?_) fun j t => ?_
    · rw [(hGη t _ (hdx j).1.2).1]
      exact curves_apply _ j t
    · rw [(hGη t _ (hdx j).1.2).2, hD₂]
      rfl
  exact (h1.trans h2).trans (T.isotopic_constLinks
    (fun i j h => hdi (Complex.ofReal_injective h)) (Knot.parallelRadius_injective k) hD₂ hD')

/-- Let the radii of a tube frame a knot of the 3-sphere, with framing number `f`.  A link is the
`k`-parallel of the knot with framing `f` exactly when it is isotopic to `k` parallel copies of the
framed knot, all run through in the direction of the knot. -/
theorem isParallelLink_iff_isParallelCopies {T : Knot.Tube K} (ho : T.PreservesOrientation o)
    (hf : T.HasFraming 0 f) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) :
    Knot.IsParallelLink o f K L ↔
      ∃ (L' : Canon.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (σ : Fin k ≃ Fin L'.numComponents)
        (D : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k),
        T.radiusLink.IsParallelCopies (fun _ => k) L' ∧
          (∀ j t, D j (2 * π * t) = L'.curve (σ j) t) ∧ L.IsotopicB D := by
  obtain ⟨D, hD⟩ := T.exists_constLink _ (Knot.parallelRadius_injective k)
  rw [isParallelLink_iff_isotopicB ho hf hD]
  constructor
  · intro h
    have hinj : Injective fun j : Fin k => ((j : ℕ) : ℝ) / k := fun i j h =>
      Knot.parallelRadius_injective k (by simpa using congrArg ((↑) : ℝ → ℂ) h)
    have hlt (j : Fin k) : |((j : ℕ) : ℝ) / k| < 1 := by
      have hk : (0 : ℝ) < k := Nat.cast_pos.2 j.pos
      rw [abs_of_nonneg (by positivity), div_lt_one hk]
      exact Nat.cast_lt.2 j.isLt
    refine ⟨(isSmoothBand_realBand T).longitudes _ hinj hlt, Equiv.refl _, D,
      ⟨fun _ => realBand T, 1, fun _ => isSmoothBand_realBand T,
        fun c c' _ _ _ _ _ _ _ => Subsingleton.elim (α := Fin 1) c c', fun c t => ?_,
        (Equiv.uniqueSigma fun _ : Fin 1 => Fin k).symm, _, fun i j _ h => hinj h, hlt,
        fun j t => rfl⟩, fun j t => ?_, h⟩
    · obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) c 0
      exact radiusBand_eq T t
    · change _ = T 0 (2 * π * t, ((((j : ℕ) : ℝ) / k : ℝ) : ℂ))
      rw [hD, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
  · rintro ⟨L', σ, D', hL', hD', h⟩
    exact h.trans (isotopicB_of_isParallelCopies T hL' σ hD' hD)

end Published3.Links
