import Canon.Other.Proofs.Lemmas.Knot.Genus.Isotopic
import Canon.Other.Proofs.Lemmas.Knot.Genus.LevelSurface
import Canon.Other.Proofs.Lemmas.Manifold.Collar.Isotopy
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Surface
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Children
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.CompetitorEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Start.ExteriorParts


/-!
# The first piece is taut

The edge of the exterior of a knot is a torus, so each part of the edge of the first piece has the
Euler characteristic of the sheet. A competitor is bounded by a parallel of the knot, a knot of
the same genus, so it has no greater Euler characteristic than a surface of least genus.

## Main results

* `Canon.Sutured.IsSurfaceExterior.eulerCharacteristic_sheet`
* `Canon.Sutured.IsSurfaceExterior.exists_parallel`
* `Canon.Sutured.IsSurfaceExterior.isTaut_firstPiece`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff Real

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Sutured

variable {K : Knot} {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E : Piece SphereThree} {φ : SphereThree → ℂ}

namespace IsSurfaceExterior

/-- The sheet of a surface of genus `h` has Euler characteristic `1 - 2h`. -/
theorem eulerCharacteristic_sheet (hX : IsSurfaceExterior F τ E φ) {h : ℕ} (hg : F.HasGenus h) :
    eulerCharacteristic (E.sheet φ) = 1 - 2 * (h : ℤ) := by
  obtain ⟨e⟩ := hX.nonempty_homeomorph_sheet
  exact ((SeifertSurface.hasEulerChar_carrier hg).of_homeomorph e.symm).eulerCharacteristic_eq

/-- A parallel of the knot in the tube is a knot of the same genus. -/
theorem exists_parallel (hX : IsSurfaceExterior F τ E φ) {h : ℕ} (hh : K.1.HasSeifertGenus h)
    {w₀ : ℂ} (hw : ‖w₀‖ < 2) :
    ∃ J : Knot, J.1.sphereImage = range (fun z => toSphereThree (τ (z, w₀))) ∧
      J.1.HasSeifertGenus h := by
  obtain ⟨hf, -⟩ := hX.isSeifertFramedTube
  set e : ℝ → Circle := fun t => Circle.exp (2 * π * t) with hedef
  have he : ∀ z : Circle, ∃ t, e t = z := fun z => by
    obtain ⟨a, ha⟩ : ∃ a, Circle.exp a = z := ⟨Complex.arg z, Circle.exp_arg z⟩
    exact ⟨a / (2 * π), by rw [hedef]; simp only; rw [mul_div_cancel₀ a (by positivity), ha]⟩
  have hes : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ e :=
    contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
  have hγ : ContDiff ℝ ∞ fun t => τ (e t, w₀) :=
    contMDiff_iff_contDiff.1 (hX.contMDiff.comp (hes.prodMk contMDiff_const))
  have hd : ∀ t, HasDerivAt (fun s => (e s : ℂ)) ((e t : ℂ) * ((2 * π : ℝ) * Complex.I)) t :=
    fun t => by
      simpa [hedef, Circle.coe_exp] using
        ((((hasDerivAt_id' t).const_mul (2 * π)).ofReal_comp).mul_const Complex.I).cexp
  have hreg : ∀ t, deriv (fun s => τ (e s, w₀)) t ≠ 0 := fun t h0 => by
    -- the tube has a smooth local inverse, which reads the angle off the curve
    have hl := hf.isLocalDiffeomorph (e t, w₀)
    let q : EuclideanSpace ℝ (Fin 3) → ℂ := fun v => ((hl.localInverse (toSphereThree v)).1 : ℂ)
    have hq : DifferentiableAt ℝ q (τ (e t, w₀)) := by
      refine MDifferentiableAt.differentiableAt ?_
      have h1 := hl.localInverse_contMDiffAt.comp (τ (e t, w₀))
        contMDiff_toSphereThree.contMDiffAt
      exact ((contMDiff_coe_sphere.comp contMDiff_fst).contMDiffAt.comp _ h1).mdifferentiableAt
        (by simp)
    have hev : (fun s => q (τ (e s, w₀))) =ᶠ[𝓝 t] fun s => (e s : ℂ) := by
      filter_upwards [(hes.continuous.prodMk continuous_const).tendsto t
        hl.localInverse_eventuallyEq_left] with s hs
      exact congrArg (fun p : Circle × ℂ => (p.1 : ℂ)) hs
    have h1 : HasDerivAt (fun s => q (τ (e s, w₀))) (fderiv ℝ q (τ (e t, w₀)) 0) t :=
      hq.hasFDerivAt.comp_hasDerivAt (f := fun s => τ (e s, w₀)) t
        (h0 ▸ (hγ.differentiable (by simp) t).hasDerivAt)
    rw [map_zero] at h1
    have := (h1.congr_of_eventuallyEq hev.symm).unique (hd t)
    simp [Real.pi_ne_zero] at this
  let J := Knot.ofCurve _ hγ (fun t => by
      show τ (e (t + 1), w₀) = τ (e t, w₀)
      simp [hedef, mul_add])
    hreg fun s t hst => by
      have h1 : e s = e t := congrArg Prod.fst (hX.isOpenEmbedding.injective hst)
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
      refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-m, ?_⟩)
      push_cast [zsmul_eq_mul]
      nlinarith [Real.pi_pos]
  have hJ : J.1.sphereImage = range fun z => toSphereThree (τ (z, w₀)) := by
    rw [Link.sphereImage, Knot.image_eq_range, ← range_comp]
    refine Set.ext fun x => ⟨fun ⟨t, ht⟩ => ⟨e t, ht⟩, fun ⟨z, hz⟩ => ?_⟩
    obtain ⟨t, rfl⟩ := he z
    exact ⟨t, hz⟩
  refine ⟨J, hJ, Knot.hasSeifertGenus_of_areAmbientIsotopic ?_ hh⟩
  have hiso := areAmbientIsotopic_core_section
    (f := (toSphereThree ∘ τ) ∘ ((Homeomorph.refl Circle).prodCongr
      (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero : ℂ ≃ₜ ℂ)))
    (hf.isOpenEmbedding.comp (Homeomorph.isOpenEmbedding _))
    (ContinuousMap.const Circle ((1 / 2 : ℝ) • w₀)) fun _ => by
      rw [ContinuousMap.const_apply, norm_smul]
      norm_num
      linarith
  rw [hJ, ← hf.range_core]
  simpa [comp_def, smul_smul] using hiso

/-- A cut of the exterior along the sheet of a surface of least genus whose one suture is a
parallel of the knot is taut, if spheres in it bound balls. -/
theorem isTaut_firstPiece (hX : IsSurfaceExterior F τ E φ) {h : ℕ} (hh : K.1.HasSeifertGenus h)
    (hg : F.HasGenus h) {ε : ℝ} {P₀ : Piece SphereThree}
    (hadm : E.IsAdmissibleWidth φ ε) (hheight : P₀.height = E.cutHeight φ ε)
    (hsign : ∀ x ∈ P₀.edge, (0 < P₀.sign x ↔ 0 < E.cutSign φ x) ∧
      (P₀.sign x = 0 ↔ E.cutSign φ x = 0))
    {w₀ : ℂ} (hw : ‖w₀‖ < 2) (hsut : P₀.sutures = range fun z => toSphereThree (τ (z, w₀)))
    (hb : Chartwise.SpheresBoundBalls {x | 0 < P₀.height x}) : P₀.IsTaut := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨hcp, hcm⟩ := hadm.eulerCharacteristic_cut hX.isSheet (ManifoldOrientation.sphere 3)
  rw [hX.eulerCharacteristic_rPlus, zero_add, hX.eulerCharacteristic_sheet hg] at hcp
  rw [← hX.balanced, hX.eulerCharacteristic_rPlus, zero_add, hX.eulerCharacteristic_sheet hg]
    at hcm
  have hedge : P₀.edge = {z | E.cutHeight φ ε z = 0} := by rw [← hheight]; rfl
  have hp : eulerCharacteristic P₀.rPlus = 1 - 2 * (h : ℤ) := by
    rw [show P₀.rPlus = {z | E.cutHeight φ ε z = 0 ∧ 0 ≤ E.cutSign φ z} from ?_, hcp]
    ext x
    refine ⟨fun hx => ⟨hedge.le hx.1, ?_⟩, fun hx => ⟨hedge.ge hx.1, ?_⟩⟩
    · rcases hx.2.lt_or_eq with h' | h'
      exacts [((hsign x hx.1).1.1 h').le, ((hsign x hx.1).2.1 h'.symm).ge]
    · rcases hx.2.lt_or_eq with h' | h'
      exacts [((hsign x (hedge.ge hx.1)).1.2 h').le, ((hsign x (hedge.ge hx.1)).2.2 h'.symm).ge]
  have hm : eulerCharacteristic P₀.rMinus = 1 - 2 * (h : ℤ) := by
    rw [show P₀.rMinus = {z | E.cutHeight φ ε z = 0 ∧ E.cutSign φ z ≤ 0} from ?_, hcm]
    ext x
    exact ⟨fun hx => ⟨hedge.le hx.1, not_lt.1 fun h' => hx.2.not_gt ((hsign x hx.1).1.2 h')⟩,
      fun hx => ⟨hedge.ge hx.1, not_lt.1 fun h' =>
        hx.2.not_gt ((hsign x (hedge.ge hx.1)).1.1 h')⟩⟩
  refine ⟨hb, hp.trans hm.symm, fun g hg' => ?_⟩
  rw [hp]
  obtain ⟨J, hJim, hJg⟩ := hX.exists_parallel hh hw
  have hJ : J.1.sphereImage = {x | P₀.height x = 0 ∧ g x = 0} := by
    rw [hJim, ← hsut]
    exact Set.ext fun x => and_congr_right fun hx => (hg'.zero_iff x hx).symm
  have hneg : P₀.height (toSphereThree (τ (1, 0))) < 0 := not_le.1 fun h0 => by
    have h1 : 0 < E.height (toSphereThree (τ (1, 0))) :=
      (E.cutHeight_nonneg_subset hadm.1 (hheight ▸ h0)).1
    rw [hX.height_tube 1 0 (by simp)] at h1
    norm_num at h1
  have hs : toSphereThree (τ (1, w₀)) ∈ P₀.sutures := hsut.ge ⟨1, rfl⟩
  have hconn : IsPreconnected P₀.sutures := hsut ▸ isPreconnected_range
    (continuous_toSphereThree.comp (hX.contMDiff.continuous.comp (by fun_prop)))
  obtain ⟨χ, hχ, hle⟩ := Knot.hasEulerChar_le_of_level hJg P₀.isCompactSide.contMDiff hg'.contMDiff
    hg'.regular hg'.transverse hJ hneg (hJim.ge ⟨1, rfl⟩)
  exact hg'.eulerCharacteristic_le_of_component isOrientableManifold_sphere hconn hs
    (hχ.eulerCharacteristic_eq.trans_le hle)

end IsSurfaceExterior

end Canon.Sutured

end
