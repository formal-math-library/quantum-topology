/-
The inside of a solid torus is the thickened punctured plane.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Lemmas.WRT.PointStateSpace.TorusGluing
import Canon.Manifold.Orientation.Euclidean
import Canon.Skein.Algebra

/-!
# A handlebody of genus one

The first solid torus of the 3-sphere is a filling of the torus whose inside is the punctured
plane times a line: the point `(z, s)` has first coordinate on the ray of `z` and second
coordinate `(log ‖z‖ + s i)` scaled into the disc of radius `√(1/2)`.

## Main results

* `WRT.exists_solidTorusInside`: the inside of the first piece of a gluing cut out that way.
* `WRT.exists_solidTorusModel`: the model, with its gluing to the 3-sphere.
* `WRT.exists_solidTorusModel_handlebody`: the same, homeomorphic to the standard handlebody.
-/

open scoped Manifold ContDiff
open BordismB Set Metric Function WRT.Clifford

noncomputable section

namespace WRT

/-- The plane without its origin. -/
def planeWithoutOrigin : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{z | z ≠ 0}, isOpen_ne⟩

namespace SolidTorusModel

/-- The plane as the complex numbers. -/
private def planeEquiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

/-- The scaling of the plane into the disc of radius `√(1/2)`. -/
private def intoDisc (v : ℂ) : ℂ := (√(1 / 2) / √(1 + ‖v‖ ^ 2)) • v

/-- The inverse of the scaling into the disc. -/
private def outOfDisc (w : ℂ) : ℂ := (1 / √(1 / 2 - ‖w‖ ^ 2)) • w

private theorem norm_intoDisc_sq (v : ℂ) :
    ‖intoDisc v‖ ^ 2 = (1 / 2) * (‖v‖ ^ 2 / (1 + ‖v‖ ^ 2)) := by
  rw [intoDisc, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
    Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
  ring

private theorem norm_intoDisc_lt (v : ℂ) : ‖intoDisc v‖ ^ 2 < 1 / 2 := by
  have h : ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  rw [norm_intoDisc_sq]
  linarith

private theorem outOfDisc_intoDisc (v : ℂ) : outOfDisc (intoDisc v) = v := by
  have h : 1 / 2 - ‖intoDisc v‖ ^ 2 = (1 / 2) / (1 + ‖v‖ ^ 2) := by
    rw [norm_intoDisc_sq]; field_simp; ring
  have h1 : √(1 / 2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have h2 : √(1 + ‖v‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [outOfDisc, h, Real.sqrt_div' _ (by positivity), intoDisc, smul_smul]
  convert one_smul ℝ v using 2
  field_simp

private theorem intoDisc_outOfDisc {w : ℂ} (hw : ‖w‖ ^ 2 < 1 / 2) :
    intoDisc (outOfDisc w) = w := by
  have hd : 0 < 1 / 2 - ‖w‖ ^ 2 := sub_pos.2 hw
  have h : 1 + ‖outOfDisc w‖ ^ 2 = (1 / 2) / (1 / 2 - ‖w‖ ^ 2) := by
    have key : ∀ a d : ℝ, d ≠ 0 → a + d = 1 / 2 → 1 + 1 / d * a = 1 / 2 / d := fun a d hd h => by
      rw [← h]; field_simp; ring
    rw [outOfDisc, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hd.le,
      one_pow]
    exact key _ _ hd.ne' (add_sub_cancel _ _)
  have h1 : √(1 / 2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have h2 : √(1 / 2 - ‖w‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  rw [intoDisc, h, Real.sqrt_div' _ hd.le, outOfDisc, smul_smul]
  convert one_smul ℝ w using 2
  generalize √(1 / 2 : ℝ) = a at h1 ⊢
  generalize √(1 / 2 - ‖w‖ ^ 2) = c at h2 ⊢
  field_simp

/-- The second coordinate of the point of the solid torus over `(z, s)`. -/
private def second (q : planeWithoutOrigin × ℝ) : ℂ :=
  intoDisc (Real.log ‖planeEquiv q.1.1‖ + q.2 * Complex.I)

/-- The point of the 3-sphere over `(z, s)`. -/
private def point (q : planeWithoutOrigin × ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Complex.spherePair ((√(1 - ‖second q‖ ^ 2) : ℝ) * (PlanarDomain.dir (planeEquiv q.1.1) : ℂ))
    (second q) (by
      rw [norm_sq_ofReal_sqrt_mul (r := 1 - ‖second q‖ ^ 2)
        (by have := norm_intoDisc_lt (Real.log ‖planeEquiv q.1.1‖ + q.2 * Complex.I)
            rw [second]; linarith)]
      ring)

private theorem planeEquiv_ne (z : planeWithoutOrigin) : planeEquiv z.1 ≠ 0 := fun h =>
  z.2 (planeEquiv.injective (h.trans (map_zero planeEquiv).symm))

private theorem normSq₂_point (q : planeWithoutOrigin × ℝ) :
    normSq₂ (point q : EuclideanSpace ℝ (Fin 4)) < 1 / 2 := by
  rw [point, normSq₂_spherePair]
  exact norm_intoDisc_lt _

/-- The inverse of the model, on the coordinates. -/
private def back (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  (planeEquiv.symm (Real.exp (outOfDisc (coord₂ x)).re • (PlanarDomain.dir (coord₁ x) : ℂ)),
    (outOfDisc (coord₂ x)).im)

private theorem back_point (q : planeWithoutOrigin × ℝ) : back (point q) = (q.1.1, q.2) := by
  have hpos : 0 < √(1 - ‖second q‖ ^ 2) := Real.sqrt_pos.2 (by
    have := norm_intoDisc_lt (Real.log ‖planeEquiv q.1.1‖ + q.2 * Complex.I)
    rw [second]; linarith)
  have hn : 0 < ‖planeEquiv q.1.1‖ := norm_pos_iff.2 (planeEquiv_ne q.1)
  simp only [back, point, coord₁_spherePair, coord₂_spherePair]
  rw [PlanarDomain.dir_mul_coe hpos, second, outOfDisc_intoDisc]
  refine Prod.ext ?_ (by simp)
  show planeEquiv.symm _ = _
  rw [ContinuousLinearEquiv.symm_apply_eq, Complex.real_smul]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero, Real.exp_log hn]
  exact PlanarDomain.norm_mul_dir (planeEquiv_ne q.1)

private theorem point_back {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : normSq₂ (x : EuclideanSpace ℝ (Fin 4)) < 1 / 2) :
    ∃ q : planeWithoutOrigin × ℝ, point q = x := by
  have hn : ∀ u : Circle, ‖(u : ℂ)‖ = 1 := fun u => Circle.norm_coe u
  have hne : (back x).1 ≠ 0 := fun h => by
    have h' : Real.exp (outOfDisc (coord₂ (x : EuclideanSpace ℝ (Fin 4)))).re •
        (PlanarDomain.dir (coord₁ (x : EuclideanSpace ℝ (Fin 4))) : ℂ) = 0 :=
      planeEquiv.symm.injective (h.trans (map_zero planeEquiv.symm).symm)
    have h'' := congrArg (fun c : ℂ => ‖c‖) h'
    simp [hn] at h''
  refine ⟨(⟨(back x).1, hne⟩, (back x).2), ?_⟩
  set w := coord₂ (x : EuclideanSpace ℝ (Fin 4))
  have hw : ‖w‖ ^ 2 < 1 / 2 := by rwa [norm_coord₂_sq]
  have hsum := normSq_add x
  have h1 : planeEquiv (back x).1 = Real.exp (outOfDisc w).re •
      (PlanarDomain.dir (coord₁ (x : EuclideanSpace ℝ (Fin 4))) : ℂ) :=
    planeEquiv.apply_symm_apply _
  have hsec : second (⟨(back x).1, hne⟩, (back x).2) = w := by
    rw [second, h1, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.log_exp]
    show intoDisc (((outOfDisc w).re : ℂ) + ((outOfDisc w).im : ℂ) * Complex.I) = w
    rw [Complex.re_add_im, intoDisc_outOfDisc hw]
  have hdir : PlanarDomain.dir (planeEquiv (back x).1) =
      PlanarDomain.dir (coord₁ (x : EuclideanSpace ℝ (Fin 4))) := by
    rw [h1, Complex.real_smul, PlanarDomain.dir_mul_coe (Real.exp_pos _)]
  refine Subtype.ext ?_
  conv_rhs => rw [← spherePair_coord x (by rw [norm_coord₁_sq, norm_coord₂_sq]; linarith)]
  refine congrArg Subtype.val (Complex.spherePair_eq_iff.2 ⟨?_, hsec⟩)
  rw [hsec, hdir, show 1 - ‖w‖ ^ 2 = normSq₁ (x : EuclideanSpace ℝ (Fin 4)) by
    rw [norm_coord₂_sq]; linarith, ← norm_coord₁]
  exact PlanarDomain.norm_mul_dir ((normSq₁_pos_iff _).1 (by linarith))

private theorem contMDiff_intoDisc : ContDiff ℝ ∞ intoDisc := by
  refine (contDiff_const.div ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun v => ?_)
    fun v => ?_).smul contDiff_id <;> positivity

private theorem contMDiff_point :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ point := by
  have hfact := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hz : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      fun q : planeWithoutOrigin × ℝ => planeEquiv q.1.1 :=
    planeEquiv.contDiff.contMDiff.comp (contMDiff_subtype_val.comp contMDiff_fst)
  have hlog : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun q : planeWithoutOrigin × ℝ => Real.log ‖planeEquiv q.1.1‖ := fun q =>
    (((contDiffAt_norm ℝ (planeEquiv_ne q.1)).log
      (norm_ne_zero_iff.2 (planeEquiv_ne q.1))).contMDiffAt).comp q hz.contMDiffAt
  have hv : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ second := by
    have h1 : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ fun q : planeWithoutOrigin × ℝ =>
        ((Real.log ‖planeEquiv q.1.1‖ : ℝ) : ℂ) :=
      (Complex.ofRealCLM.contDiff.contMDiff (n := ∞)).comp hlog
    have h2 : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ fun q : planeWithoutOrigin × ℝ =>
        ((q.2 : ℝ) : ℂ) * Complex.I :=
      ((Complex.ofRealCLM.contDiff.mul contDiff_const).contMDiff (n := ∞)).comp contMDiff_snd
    exact contMDiff_intoDisc.contMDiff.comp (h1.add h2)
  have hroot : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun q : planeWithoutOrigin × ℝ => √(1 - ‖second q‖ ^ 2) := fun q => by
    have h : ContDiffAt ℝ ∞ (fun v : ℂ => √(1 - ‖v‖ ^ 2)) (second q) := by
      refine (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt ?_
      have := norm_intoDisc_lt (Real.log ‖planeEquiv q.1.1‖ + q.2 * Complex.I)
      rw [second]
      linarith
    exact ContMDiffAt.comp (g := fun v : ℂ => √(1 - ‖v‖ ^ 2)) q h.contMDiffAt (hv q)
  have h1 : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      fun q : planeWithoutOrigin × ℝ =>
        √(1 - ‖second q‖ ^ 2) • (PlanarDomain.dir (planeEquiv q.1.1) : ℂ) :=
    hroot.smul fun q => (PlanarDomain.contMDiff_coe_circle.contMDiffAt).comp q
      ((PlanarDomain.contMDiffAt_dir (planeEquiv_ne q.1)).comp q hz.contMDiffAt)
  have h3 : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      fun q => (point q : EuclideanSpace ℝ (Fin 4)) := by
    refine (contDiff_pair.contMDiff.comp (h1.prodMk_space hv)).congr fun q => ?_
    simp only [Function.comp_apply, Complex.real_smul]
    rfl
  exact ContMDiff.codRestrict_sphere h3 fun q => (point q).2

private theorem isLocalDiffeomorph_point :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ point := by
  have hfact := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hne : (planeWithoutOrigin : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨EuclideanSpace.single 0 1, fun h => by simpa using congrArg (fun v => v 0) h⟩
  let z₀ : planeWithoutOrigin := ⟨_, hne.choose_spec⟩
  classical
  let inv : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → planeWithoutOrigin × ℝ := fun x =>
    if h : (back x).1 ≠ 0 then (⟨(back x).1, h⟩, (back x).2) else (z₀, 0)
  have hinv : ∀ q, inv (point q) = q := fun q => by
    have h := back_point q
    have h1 : (back (point q)).1 = q.1.1 := congrArg Prod.fst h
    simp only [inv, dif_pos (show (back (point q)).1 ≠ 0 by rw [h1]; exact q.1.2)]
    exact Prod.ext (Subtype.ext h1) (show (back (point q)).2 = q.2 by rw [h])
  have hS : IsOpen {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      normSq₂ (x : EuclideanSpace ℝ (Fin 4)) < 1 / 2} :=
    isOpen_lt (contDiff_normSq₂.continuous.comp continuous_subtype_val) continuous_const
  have hsmooth : ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ inv
      {x | normSq₂ (x : EuclideanSpace ℝ (Fin 4)) < 1 / 2} := fun x hx => by
    obtain ⟨q, hq⟩ := point_back hx
    have hsum := normSq_add x
    have hx' : normSq₂ (x : EuclideanSpace ℝ (Fin 4)) < 1 / 2 := hx
    have hc : coord₁ (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 :=
      (normSq₁_pos_iff _).1 (by linarith)
    have hout : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞
        (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          outOfDisc (coord₂ (y : EuclideanSpace ℝ (Fin 4)))) x := by
      have hd : 0 < 1 / 2 - ‖coord₂ (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 := by
        rw [norm_coord₂_sq]; linarith
      have ho : ContDiffAt ℝ ∞ outOfDisc (coord₂ (x : EuclideanSpace ℝ (Fin 4))) :=
        (contDiffAt_const.div ((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt hd.ne')
          (Real.sqrt_pos.2 hd).ne').smul contDiffAt_id
      exact (ho.comp _ contDiff_coord₂.contDiffAt).contMDiffAt.comp x (contMDiff_coe_sphere x)
    have hdir : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞
        (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          (PlanarDomain.dir (coord₁ (y : EuclideanSpace ℝ (Fin 4))) : ℂ)) x :=
      (PlanarDomain.contMDiff_coe_circle.contMDiffAt).comp x
        ((PlanarDomain.contMDiffAt_dir hc).comp x
          (contDiff_coord₁.contMDiff.contMDiffAt.comp x (contMDiff_coe_sphere x)))
    have hb1 : ContMDiffAt (𝓡 3) (𝓡 2) ∞
        (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (back y).1) x :=
      planeEquiv.symm.contDiff.contMDiff.contMDiffAt.comp x
        ((((Real.contDiff_exp.comp Complex.reCLM.contDiff).contMDiff.contMDiffAt).comp x hout).smul
          hdir)
    have hb2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞
        (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (back y).2) x :=
      Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp x hout
    have hev : ∀ᶠ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 in nhds x, (back y).1 ≠ 0 :=
      hb1.continuousAt.eventually_ne (by rw [← hq, back_point]; exact q.1.2)
    refine (ContMDiffAt.prodMk (?_ : ContMDiffAt (𝓡 3) (𝓡 2) ∞ (fun y => (inv y).1) x)
      (hb2.congr_of_eventuallyEq ?_)).contMDiffWithinAt
    · rw [← ContMDiffAt.subtypeVal_comp_iff]
      refine hb1.congr_of_eventuallyEq ?_
      filter_upwards [hev] with y hy
      simp [inv, hy]
    · filter_upwards [hev] with y hy
      show Prod.snd (dite _ _ _) = _
      rw [dif_pos hy]
  let Φ : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (planeWithoutOrigin × ℝ)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞ :=
    { toFun := point, invFun := inv, source := univ
      target := {x | normSq₂ (x : EuclideanSpace ℝ (Fin 4)) < 1 / 2}
      map_source' := fun q _ => normSq₂_point q
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun q _ => hinv q
      right_inv' := fun x hx => by
        obtain ⟨q, rfl⟩ := point_back hx
        exact congrArg point (hinv q)
      open_source := isOpen_univ
      open_target := hS
      contMDiffOn_toFun := contMDiff_point.contMDiffOn
      contMDiffOn_invFun := hsmooth }
  exact fun q => ⟨Φ, mem_univ q, fun _ _ => rfl⟩

end SolidTorusModel

open SolidTorusModel in
/-- The first piece of a gluing of the 3-sphere along a torus, cut out as the solid torus
`normSq₂ ≤ 1/2`, has the punctured plane times a line as its inside. -/
theorem exists_solidTorusInside {H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended}
    {N : ExtendedBordismB flatTorusExtended ExtendedSurface.empty}
    {j₁ : H.toBordismB.carrier → (BordismB.sphere 2).carrier}
    {j₂ : N.toBordismB.carrier → (BordismB.sphere 2).carrier}
    (hG : H.IsGluing N ⟨BordismB.sphere 2, 0⟩ j₁ j₂)
    (hr : range j₁ =
      {x | normSq₂ (CGP.UnitBall.s3Diffeo.symm x : EuclideanSpace ℝ (Fin 4)) ≤ 1 / 2})
    (hbd : ∀ w, w ∈ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier ↔
      normSq₂ (CGP.UnitBall.s3Diffeo.symm (j₁ w) : EuclideanSpace ℝ (Fin 4)) = 1 / 2) :
    ∃ (o : Manifold.Orientation (𝓡 2) planeWithoutOrigin)
      (ι : planeWithoutOrigin × ℝ → H.toBordismB.carrier),
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ ι ∧ Injective ι ∧
      (Skein.thickenedOrientation o).Preserves H.toBordismB.orientation ι ∧
      range ι = ((𝓡∂ (2 + 1)).boundary H.toBordismB.carrier)ᶜ := by
  have hfact := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  let φ : planeWithoutOrigin × ℝ → (BordismB.sphere 2).carrier :=
    CGP.UnitBall.s3Diffeo ∘ point
  have hφ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ φ := fun q =>
    (isLocalDiffeomorph_point q).comp _ _ (CGP.UnitBall.s3Diffeo.isLocalDiffeomorph _)
  have hφn : ∀ q, normSq₂ (CGP.UnitBall.s3Diffeo.symm (φ q) : EuclideanSpace ℝ (Fin 4)) < 1 / 2 :=
    fun q => by simpa [φ] using normSq₂_point q
  have hmem : ∀ q, φ q ∈ range j₁ := fun q => by rw [hr]; exact (hφn q).le
  choose ι hι using hmem
  have hιb : ∀ q, ι q ∉ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier := fun q h =>
    (hφn q).ne (hι q ▸ (hbd _).1 h)
  have hloc : ∀ q, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₁ (ι q) ∧
      H.toBordismB.orientation.PreservesAt (BordismB.sphere 2).orientation j₁ (ι q) := fun q =>
    hG.1.2.2.2.1 _ fun h => hιb q (H.toBordismB.boundary_eq ▸ Or.inr h)
  have hinj : Injective j₁ := hG.1.2.1.1
  have hιd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ ι := fun q => by
    obtain ⟨Ψ, hq, heq⟩ := (hloc q).1
    have hΨ : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ Ψ.invFun (φ q) :=
      ⟨Ψ.symm, by rw [← hι q, heq hq]; exact Ψ.map_source hq, fun _ _ => rfl⟩
    have hev : ι =ᶠ[nhds q] (Ψ.invFun ∘ φ) := by
      filter_upwards [hφ.contMDiff.continuous.continuousAt.preimage_mem_nhds
        (Ψ.open_target.mem_nhds (show φ q ∈ Ψ.target by
          rw [← hι q, heq hq]; exact Ψ.map_source hq))] with y hy
      refine hinj ?_
      rw [hι y, Function.comp_apply]
      exact ((heq (Ψ.map_target hy)).trans (Ψ.right_inv hy)).symm
    exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ((hφ q).comp _ _ hΨ) hev.symm
  have hιi : Injective ι := fun a b h => by
    have h' : φ a = φ b := by rw [← hι, ← hι, h]
    have e := congrArg (fun x => back (CGP.UnitBall.s3Diffeo.symm x : EuclideanSpace ℝ (Fin 4))) h'
    simp only [φ, Function.comp_apply, Diffeomorph.symm_apply_apply, back_point] at e
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e :)) (congrArg Prod.snd e :)
  have hrange : range ι = ((𝓡∂ (2 + 1)).boundary H.toBordismB.carrier)ᶜ := by
    refine Subset.antisymm (range_subset_iff.2 hιb) fun w hw => ?_
    have hle : normSq₂ (CGP.UnitBall.s3Diffeo.symm (j₁ w) : EuclideanSpace ℝ (Fin 4)) ≤ 1 / 2 := by
      have h := mem_range_self (f := j₁) w
      rwa [hr] at h
    obtain ⟨q, hq⟩ := point_back (hle.lt_of_ne fun h => hw ((hbd w).2 h))
    refine ⟨q, hinj ?_⟩
    rw [hι, show φ q = CGP.UnitBall.s3Diffeo (point q) from rfl, hq,
      Diffeomorph.apply_symm_apply]
  have hι1 : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) 1 ι :=
    hιd.contMDiff.of_le (by norm_num)
  have hι2 : ∀ x, Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ι x) :=
    fun x => (hιd.mfderivToContinuousLinearEquiv (by norm_num) x).bijective
  have hconn : PreconnectedSpace planeWithoutOrigin :=
    Subtype.preconnectedSpace
      (isConnected_compl_singleton_of_one_lt_rank (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0).isPreconnected
  let o₀ := (Manifold.Orientation.euclidean 2).restrictOpens planeWithoutOrigin
  rcases Manifold.Orientation.eq_or_eq_neg (Skein.thickenedOrientation o₀)
      (H.toBordismB.orientation.comap ι hι1 hι2) with h | h
  · exact ⟨o₀, ι, hιd, hιi, (Manifold.Orientation.preserves_iff_eq_comap hι1 hι2).2 h, hrange⟩
  · refine ⟨-o₀, ι, hιd, hιi, (Manifold.Orientation.preserves_iff_eq_comap hι1 hι2).2 ?_,
      hrange⟩
    rw [Skein.thickenedOrientation, Manifold.Orientation.neg_prod]
    exact (congrArg Neg.neg h).trans (Manifold.Orientation.neg_neg _)

open SolidTorusModel in
/-- The solid torus model is homeomorphic to the standard handlebody of genus one. -/
theorem exists_solidTorusModel_handlebody :
    ∃ (o : Manifold.Orientation (𝓡 2) planeWithoutOrigin)
      (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (ι : planeWithoutOrigin × ℝ → H.toBordismB.carrier),
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ ι ∧ Injective ι ∧
      (Skein.thickenedOrientation o).Preserves H.toBordismB.orientation ι ∧
      range ι = ((𝓡∂ (2 + 1)).boundary H.toBordismB.carrier)ᶜ ∧
      ∃ (N : ExtendedBordismB flatTorusExtended ExtendedSurface.empty)
        (j₁ : H.toBordismB.carrier → (BordismB.sphere 2).carrier)
        (j₂ : N.toBordismB.carrier → (BordismB.sphere 2).carrier),
        H.IsGluing N ⟨BordismB.sphere 2, 0⟩ j₁ j₂ ∧
          Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody 1) := by
  obtain ⟨H, N, j₁, j₂, hG, -, hr, hbd⟩ := exists_torusGluing
  obtain ⟨o, ι, hιd, hιi, ho, hrange⟩ := exists_solidTorusInside hG hr hbd
  have hinj : Injective j₁ := hG.1.2.1.1
  have hH : Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody 1) := by
    obtain ⟨c, hc⟩ := exists_homeomorph_sphere_complexSphere
    obtain ⟨d, -⟩ := Manifold3.exists_homeomorph_cliffordSolidTorus'_handlebody_one
    let k := CGP.UnitBall.s3Diffeo.symm.toHomeomorph.trans c
    have hk : ∀ x, x ∈ range j₁ ↔ ‖(k x : ℂ × ℂ).2‖ ≤ ‖(k x : ℂ × ℂ).1‖ := fun x => by
      rw [hr, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      have h := normSq_add (CGP.UnitBall.s3Diffeo.symm x)
      simp only [k, Homeomorph.trans_apply, hc, mem_ofPred_eq, normSq₂, normSq₁,
        Complex.sq_norm, Complex.normSq_mk, Diffeomorph.coe_toHomeomorph] at h ⊢
      constructor <;> intro h' <;> linarith
    exact ⟨((hG.1.1.1.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans
      (k.subtype hk)).trans d⟩
  exact ⟨o, H, ι, hιd, hιi, ho, hrange, N, j₁, j₂, hG, hH⟩

/-- A filling of the torus by a solid torus whose inside is, orientation included, the punctured
plane times a line, and which glues along the torus with another filling to the 3-sphere. -/
theorem exists_solidTorusModel :
    ∃ (o : Manifold.Orientation (𝓡 2) planeWithoutOrigin)
      (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (ι : planeWithoutOrigin × ℝ → H.toBordismB.carrier),
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ ι ∧ Injective ι ∧
      (Skein.thickenedOrientation o).Preserves H.toBordismB.orientation ι ∧
      range ι = ((𝓡∂ (2 + 1)).boundary H.toBordismB.carrier)ᶜ ∧
      ∃ (N : ExtendedBordismB flatTorusExtended ExtendedSurface.empty)
        (j₁ : H.toBordismB.carrier → (BordismB.sphere 2).carrier)
        (j₂ : N.toBordismB.carrier → (BordismB.sphere 2).carrier),
        H.IsGluing N ⟨BordismB.sphere 2, 0⟩ j₁ j₂ := by
  obtain ⟨o, H, ι, h₁, h₂, h₃, h₄, N, j₁, j₂, hG, -⟩ := exists_solidTorusModel_handlebody
  exact ⟨o, H, ι, h₁, h₂, h₃, h₄, N, j₁, j₂, hG⟩

end WRT

end
