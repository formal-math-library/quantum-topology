import Canon.Other.Proofs.Lemmas.Knot.FramingNumber
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube

/-!
# Tubes of a layered link

About each component of a layered link the thickened band gives a tube: a small disc turned once
against the sense of the band. Its transversal velocity is a quarter of the framing, so the tubes
realise the framing numbers.

## Main definitions

* `LayerCollar.turnDisc ε p`: the disc squeezed and turned once as it goes round;
* `LayerCollar.layerTube c w i`: the tube of the `i`-th component.

## Main results

* `LayerCollar.hasTubeFramings_layerTube`.
-/

noncomputable section

open Set Filter Function Real Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon

open Link (tubeCover exists_int_of_tubeCover_eq surjective_tubeCover)
open RegluingTwist (knotTube isLocalDiffeomorph_knotTube)

namespace LayerCollar

/-- The disc over `p.1`, squeezed and turned once against the sense `ε`. -/
def turnDisc (ε : ℤˣ) (p : ℝ × ℂ) : ℂ :=
  BorromeanTubes.squeeze (1 / 4) (p.2 * ((Circle.exp (2 * π * p.1) ^ ((-ε : ℤˣ) : ℤ) : Circle) : ℂ))

/-- On the solid torus the turned disc is the knot tube. -/
theorem tubeCover_turnDisc (ε : ℤˣ) (p : ℝ × ℂ) :
    tubeCover (p.1, turnDisc ε p) = knotTube (-ε) (tubeCover p) := rfl

/-- Turning the disc is a local diffeomorphism. -/
theorem isLocalDiffeomorph_turnDisc (ε : ℤˣ) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ fun p => (p.1, turnDisc ε p) := fun p => by
  refine (CircleSurgery.isLocalDiffeomorph_tubeCover (p.1, turnDisc ε p)).of_comp
    (g := fun p : ℝ × ℂ => (p.1, turnDisc ε p)) (z := p) ?_ ?_
  · refine (continuous_fst.prodMk ((BorromeanTubes.isLocalDiffeomorph_squeeze
      (δ := 1 / 4) (by norm_num)).contMDiff.continuous.comp
      (continuous_snd.mul ?_))).continuousAt
    exact continuous_subtype_val.comp ((RegluingTwist.signPow (-ε)).continuous.comp
      (Circle.exp.continuous.comp (continuous_const.mul continuous_fst)))
  · exact (CircleSurgery.isLocalDiffeomorph_tubeCover p).comp _ _ (isLocalDiffeomorph_knotTube _ _)

/-- The turned disc goes round with period one. -/
theorem turnDisc_periodic (ε : ℤˣ) (t : ℝ) (x : ℂ) :
    turnDisc ε (t + 1, x) = turnDisc ε (t, x) := by
  have h : Circle.exp (2 * π * (t + 1)) = Circle.exp (2 * π * t) :=
    Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩
  rw [turnDisc, turnDisc, h]

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  (c : LayerCollar F) (w : List (SignedBand F))

/-- The tube about the `i`-th component of the layered link. -/
def layerTube (i : Fin (c.layeredLink w).numComponents) (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  c.thickBand (w[i.1]'i.2) i.1 (tubeBandCoord (p.1, turnDisc (w[i.1]'i.2).sign p))

/-- The tubes are local diffeomorphisms. -/
theorem isLocalDiffeomorph_layerTube (i : Fin (c.layeredLink w).numComponents) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (c.layerTube w i) := fun p => by
  let P : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ :=
    { toEquiv := Equiv.addLeft (i.1 : ℝ)
      contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
      contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff }
  exact (isLocalDiffeomorph_turnDisc (w[i.1]'i.2).sign p).comp _ _
    ((tubeBandCoord.isLocalDiffeomorph _).comp _ _
      ((((w[i.1]'i.2).isAnnularBand.isLocalDiffeomorph _).prodMap (P.isLocalDiffeomorph _)).comp _ _
        (c.isLocalDiffeomorph _)))

/-- The tubes are tubes about the layered link. -/
theorem isOpenTubeFamily_layerTube :
    (c.layeredLink w).toLink.IsOpenTubeFamily (c.layerTube w) where
  smooth i := contMDiff_iff_contDiff.1 (show ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (c.layerTube w i) from
    (c.isLocalDiffeomorph_layerTube w i).contMDiff)
  periodic i t x := by
    simp only [layerTube, turnDisc_periodic]
    refine congrArg c.toFun (Prod.ext ?_ rfl)
    exact (w[i.1]'i.2).isAnnularBand.periodic t _
  deriv_bijective i p := by
    have h := bijective_differential (c.isLocalDiffeomorph_layerTube w i p) (by simp)
    rwa [differential, mfderiv_eq_fderiv] at h
  eq_imp i j p q h := by
    have e := Prod.ext_iff.1 (c.injective h)
    have hp := (Complex.abs_im_le_norm _).trans_lt
      (BorromeanTubes.norm_squeeze_lt (δ := 1 / 4) (by norm_num)
      (p.2 * ((Circle.exp (2 * π * p.1) ^ ((-(w[i.1]'i.2).sign : ℤˣ) : ℤ) : Circle) : ℂ)))
    have hq := (Complex.abs_im_le_norm _).trans_lt
      (BorromeanTubes.norm_squeeze_lt (δ := 1 / 4) (by norm_num)
      (q.2 * ((Circle.exp (2 * π * q.1) ^ ((-(w[j.1]'j.2).sign : ℤˣ) : ℤ) : Circle) : ℂ)))
    have hl : (i.1 : ℝ) + (turnDisc (w[i.1]'i.2).sign p).im =
        (j.1 : ℝ) + (turnDisc (w[j.1]'j.2).sign q).im := e.2
    simp only [turnDisc] at hl
    rw [abs_lt] at hp hq
    obtain rfl : i = j := by
      have h1 : (i.1 : ℝ) < (j.1 : ℕ) + 1 := by linarith
      have h2 : (j.1 : ℝ) < (i.1 : ℕ) + 1 := by linarith
      norm_cast at h1 h2
      exact Fin.ext (by omega)
    obtain ⟨hre, k, hk⟩ := (w[i.1]'i.2).isAnnularBand.injective_mod _ _ e.1
    change (turnDisc _ p).re = (turnDisc _ q).re at hre
    change q.1 = p.1 + (k : ℝ) at hk
    have hd : turnDisc (w[i.1]'i.2).sign p = turnDisc (w[i.1]'i.2).sign q :=
      Complex.ext hre (by simpa [turnDisc] using hl)
    have hexp : Circle.exp (2 * π * q.1) = Circle.exp (2 * π * p.1) :=
      Circle.exp_eq_exp.2 ⟨k, by rw [hk]; ring⟩
    refine ⟨rfl, ?_, k, hk⟩
    have h' := BorromeanTubes.injective_squeeze (δ := 1 / 4) (by norm_num) hd
    rw [hexp] at h'
    exact mul_right_cancel₀ (Circle.coe_ne_zero _) h'
  core i t := by
    have h : turnDisc (w[i.1]'i.2).sign (t, 0) = 0 := by simp [turnDisc,
      BorromeanTubes.squeeze_zero]
    simp only [layerTube, h]
    rfl

/-- The transversal velocity of a tube is a quarter of the framing. -/
theorem tubeVector_layerTube (i : Fin (c.layeredLink w).numComponents) (t : ℝ) :
    Link.tubeVector (L := (c.layeredLink w).toLink) (c.layerTube w) i t =
      (1 / 4 : ℝ) • (c.layeredLink w).framing i t := by
  set ε := (w[i.1]'i.2).sign
  set u : ℂ := ((Circle.exp (2 * π * t) ^ ((-ε : ℤˣ) : ℤ) : Circle) : ℂ)
  have hu : u = ⟨cos (2 * π * t), -((ε : ℤ) : ℝ) * sin (2 * π * t)⟩ := by
    have he : u = Complex.exp (((((-ε : ℤˣ) : ℤ) : ℝ) * (2 * π * t) : ℝ) * Complex.I) := by
      rw [← Circle.coe_exp, ← zsmul_eq_mul, Circle.exp_zsmul]
    rw [he]
    rcases Int.units_eq_one_or ε with h | h <;> apply Complex.ext <;>
      simp [h, Complex.exp_re, Complex.exp_im]
  -- the derivative of the turned disc across the core
  have hs : HasDerivAt (fun s : ℝ => (t, turnDisc ε (t, (s : ℂ))))
      ((0 : ℝ), (1 / 4 : ℝ) • u) 0 := by
    refine (hasDerivAt_const (0 : ℝ) t).prodMk ?_
    have hg : Tendsto (fun s : ℝ => (1 / 4 * (√(1 + s ^ 2))⁻¹ : ℝ) • u) (𝓝 0)
        (𝓝 ((1 / 4 : ℝ) • u)) := by
      have hc : ContinuousAt (fun s : ℝ => (1 / 4 * (√(1 + s ^ 2))⁻¹ : ℝ) • u) 0 := by
        fun_prop (disch := simp)
      simpa using hc.tendsto
    rw [hasDerivAt_iff_tendsto_slope]
    refine (hg.mono_left nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun s hs => ?_)
    have hn : ‖(s : ℂ) * u‖ = |s| := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
    simp only [slope_def_module, turnDisc, Complex.ofReal_zero, zero_mul,
      BorromeanTubes.squeeze_zero, sub_zero]
    rw [BorromeanTubes.squeeze, OpenPartialHomeomorph.univUnitBall_apply]
    change _ = s⁻¹ • ((1 / 4 : ℝ) • (√(1 + ‖(s : ℂ) * u‖ ^ 2))⁻¹ • ((s : ℂ) * u))
    rw [hn, sq_abs, ← Complex.real_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    field_simp [show s ≠ 0 from hs]
  set T := c.thickBand (w[i.1]'i.2) i.1
  have h0 : tubeBandCoord (t, turnDisc ε (t, ((0 : ℝ) : ℂ))) = ((t, 0), 0) := by
    simp only [turnDisc, Complex.ofReal_zero, zero_mul, BorromeanTubes.squeeze_zero]
    rfl
  have hJ : HasFDerivAt (fun p : ℝ × ℂ => ((p.1, p.2.re), p.2.im))
      (((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))).prod
        (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) (t, turnDisc ε (t, ((0 : ℝ) : ℂ))) :=
    (hasFDerivAt_fst.prodMk (Complex.reCLM.hasFDerivAt.comp _ hasFDerivAt_snd)).prodMk
      (Complex.imCLM.hasFDerivAt.comp _ hasFDerivAt_snd)
  have h1 := (((c.contDiff_thickBand (w[i.1]'i.2) i.1).differentiable (by simp)
    _).hasFDerivAt.comp _ hJ).comp_hasDerivAt (0 : ℝ) hs
  have h2 : HasDerivAt (fun s : ℝ => c.layerTube w i (t, (s : ℂ)))
      (Link.tubeVector (L := (c.layeredLink w).toLink) (c.layerTube w) i t) 0 := by
    have hc : HasDerivAt (fun s : ℝ => (t, (s : ℂ))) ((0 : ℝ), (1 : ℂ)) 0 :=
      (hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ)).ofReal_comp
    have := (((c.isOpenTubeFamily_layerTube w).smooth i).differentiable (by simp)
      (t, ((0 : ℝ) : ℂ))).hasFDerivAt.comp_hasDerivAt 0 hc
    simpa [Link.tubeVector, Function.comp_def] using this
  rw [h2.unique h1]
  change fderiv ℝ T (tubeBandCoord (t, turnDisc ε (t, ((0 : ℝ) : ℂ))))
      ((0, ((1 / 4 : ℝ) • u).re), ((1 / 4 : ℝ) • u).im) =
    (1 / 4 : ℝ) • fderiv ℝ T ((t, 0), 0) (turn ε t)
  rw [h0, ← map_smul]
  congr 1
  simp [turn, hu]

/-- The tubes realise the framing numbers of the layered link. -/
theorem hasTubeFramings_layerTube :
    (c.layeredLink w).toLink.HasTubeFramings (c.layerTube w) (c.layeredLink w).framingNumber :=
  Link.hasTubeFramings_of_hasPushOffLinking (c.isOpenTubeFamily_layerTube w) fun i => by
    rw [show Link.tubeVector (L := (c.layeredLink w).toLink) (c.layerTube w) i =
      fun t => (1 / 4 : ℝ) • (c.layeredLink w).framing i t from
      funext (c.tubeVector_layerTube w i)]
    exact ((c.layeredLink w).hasPushOffLinking_framingNumber i).smul_pos (by norm_num)

end LayerCollar

end Canon
