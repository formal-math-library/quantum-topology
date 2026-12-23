/-
A solution of level one half with second homology of rank two.
-/
import Canon.Lemmas.FurtherTheory.RhoInvariant.BaseFilling
import Canon.Lemmas.FurtherTheory.RhoInvariant.BaseSurface
import Canon.Lemmas.Knot.HalfSolvable.Slice.Entry
import Canon.Lemmas.Knot.HalfSolvable.Slice.HandlebodyProd
import Canon.Lemmas.Knot.HalfSolvable.Slice.MeridianTubes
import Canon.Lemmas.Knot.HalfSolvable.Slice.Model
import Canon.Lemmas.Knot.HalfSolvable.Slice.Surfaces
import Canon.Lemmas.Knot.Solvable.SurfaceLagrangian
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# A `(0.5)`-solution with second homology of rank two

The knot on two plumbed bands, one of them without a twist, bounds a cut torus on which a meridian
has linking number zero with its push-off.  The four-ball and the solid torus times the circle,
glued along a band about this surface, are a `(0.5)`-solution for the zero surgery on the knot, with
second homology of rank two.

## Main results

* `MixedLemmas.HalfSolvable.exists_torusPoint_section`: smooth local inverses of the coordinates of
  the standard torus.
* `MixedLemmas.HalfSolvable.exists_meridianBand`: the band of meridians in these coordinates.
* `MixedLemmas.HalfSolvable.exists_isSolution_one_finrank_two`: the solution.
-/

open AlgebraicTopology CategoryTheory Filter Function Knot.HalfSolvable Metric Set Topology
open FarTopology.Rank.Base (axisDist axisHeight torusPoint torusPoint_mem torusPoint_zero_eq)
open Knot (Link Tube)
open Surface (StandardCut.carrier)
open Surface.StandardSolid (bandWidth bandWidth_pos meridianPoint meridianPoint_mem)
open scoped ContDiff Manifold

noncomputable section

namespace MixedLemmas.HalfSolvable

/-- Near a nonzero complex number there is a smooth choice of the angle. -/
theorem exists_contDiffAt_angle {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    ∃ A : ℂ → ℝ, ContDiffAt ℝ ∞ A z₀ ∧
      ∀ z, ‖z‖ * Real.cos (A z) = z.re ∧ ‖z‖ * Real.sin (A z) = z.im := by
  refine ⟨fun z => Complex.arg z₀ + (Complex.log (z / z₀)).im, ?_, fun z => ?_⟩
  · have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => Complex.log (z / z₀)) z₀ := by
      refine ContDiffAt.comp z₀ (g := Complex.log) ?_ (contDiffAt_id.div_const z₀)
      exact (Complex.contDiffAt_log (by simp [div_self hz₀])).restrict_scalars ℝ
    exact contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp z₀ h1)
  · have hn : (‖z₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz₀)
    have h1 : (‖z‖ : ℂ) * Complex.exp (((Complex.arg z₀ + (Complex.log (z / z₀)).im : ℝ) : ℂ) *
        Complex.I) = z := by
      rw [Complex.log_im, Complex.ofReal_add, add_mul, Complex.exp_add,
        show (‖z‖ : ℂ) = ‖z₀‖ * ‖z / z₀‖ by rw [norm_div]; push_cast; field_simp,
        mul_mul_mul_comm, Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I,
        mul_div_cancel₀ _ hz₀]
    rw [← Complex.exp_ofReal_mul_I_re, ← Complex.exp_ofReal_mul_I_im, ← Complex.re_ofReal_mul,
      ← Complex.im_ofReal_mul, h1]
    exact ⟨rfl, rfl⟩

/-- **The coordinates of the standard torus have smooth local inverses.** -/
theorem exists_torusPoint_section {q₀ : EuclideanSpace ℝ (Fin 3)} (hq₀ : q₀ ∈ Surface.standard 1) :
    ∃ Ψ : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ, ContDiffAt ℝ ∞ Ψ q₀ ∧
      ∀ q ∈ Surface.standard 1, torusPoint (Ψ q) = q := by
  let α : EuclideanSpace ℝ (Fin 3) → ℂ := fun q => q 1 - q 0 * Complex.I
  let r : EuclideanSpace ℝ (Fin 3) → ℝ := fun q => ‖α q‖
  let d : EuclideanSpace ℝ (Fin 3) → ℝ := fun q => √((1 + r q) * (r q + 1 / 3))
  let γ : EuclideanSpace ℝ (Fin 3) → ℂ := fun q =>
    ((3 * r q - 2 : ℝ) : ℂ) + ((3 * q 2 / d q : ℝ) : ℂ) * Complex.I
  have hr : ∀ q, r q ^ 2 = q 0 ^ 2 + q 1 ^ 2 := fun q => by
    simp only [r, α]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  have hd : ∀ q, 0 < (1 + r q) * (r q + 1 / 3) := fun q => by
    have := norm_nonneg (α q)
    positivity
  have hq : ∀ q ∈ Surface.standard 1, q 2 ^ 2 = (1 - r q ^ 2) * (r q ^ 2 - 1 / 9) := fun q h => by
    have h0 : Surface.holeCentre 1 (0 : Fin 1) = 0 ∧ Surface.holeRadius 1 = 1 / 3 := by
      constructor <;> norm_num [Surface.holeCentre, Surface.holeRadius]
    rw [Surface.mem_standard_iff, Fin.prod_univ_one, h0.1, h0.2] at h
    rw [h, hr]
    ring
  have hα : ∀ q ∈ Surface.standard 1, α q ≠ 0 := fun q h h0 => by
    have h1 := hq q h
    rw [show r q = 0 from norm_eq_zero.2 h0] at h1
    nlinarith [sq_nonneg (q 2)]
  have hγ : ∀ q ∈ Surface.standard 1, ‖γ q‖ = 1 := fun q h => by
    have h1 : ‖γ q‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, div_pow, mul_pow, hq q h,
        Real.sq_sqrt (hd q).le, show 3 ^ 2 * ((1 - r q ^ 2) * (r q ^ 2 - 1 / 9)) =
          9 * (1 - r q) * (r q - 1 / 3) * ((1 + r q) * (r q + 1 / 3)) by ring,
        mul_div_cancel_right₀ _ (hd q).ne']
      ring
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  obtain ⟨A, hA, hA'⟩ := exists_contDiffAt_angle (hα q₀ hq₀)
  obtain ⟨B, hB, hB'⟩ := exists_contDiffAt_angle
    (norm_ne_zero_iff.1 ((hγ q₀ hq₀).trans_ne one_ne_zero))
  refine ⟨fun q => (A (α q), B (γ q)), ?_, fun q h => ?_⟩
  · have hc : ∀ i, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => ((q i : ℝ) : ℂ) := fun i =>
      Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    have h1 : ContDiffAt ℝ ∞ α q₀ := ((hc 1).sub ((hc 0).mul contDiff_const)).contDiffAt
    have h2 : ContDiffAt ℝ ∞ r q₀ := h1.norm ℝ (hα q₀ hq₀)
    have h3 : ContDiffAt ℝ ∞ d q₀ := ((contDiffAt_const.add h2).mul (h2.add contDiffAt_const)).sqrt
      (hd q₀).ne'
    have h4 : ContDiffAt ℝ ∞ γ q₀ :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp q₀
        ((contDiffAt_const.mul h2).sub contDiffAt_const)).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp q₀ ((contDiffAt_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt).div h3
          (Real.sqrt_pos.2 (hd q₀)).ne')).mul contDiffAt_const)
    exact (hA.comp q₀ h1).prodMk (hB.comp q₀ h4)
  · obtain ⟨h1, h2⟩ := hA' (α q)
    obtain ⟨h3, h4⟩ := hB' (γ q)
    rw [hγ q h, one_mul] at h3 h4
    have h5 : axisDist (B (γ q)) = r q := by
      rw [axisDist, h3]
      simp [γ]
      ring
    ext i
    fin_cases i
    · show -(axisDist (B (γ q)) * Real.sin (A (α q))) = q 0
      rw [h5, h2]
      simp [α]
    · show axisDist (B (γ q)) * Real.cos (A (α q)) = q 1
      rw [h5, h1]
      simp [α]
    · show axisHeight (B (γ q)) = q 2
      have h6 : (γ q).im = 3 * q 2 / d q := by simp [γ]
      have h7 : d q ≠ 0 := (Real.sqrt_pos.2 (hd q)).ne'
      rw [axisHeight, h5, h4, h6]
      show 3 * q 2 / d q / 3 * d q = q 2
      field_simp

/-- **The band of meridians.**  A homeomorphism of the cut torus onto a surface that is an immersion
in the coordinates of the torus is one in those of the band of meridians. -/
theorem exists_meridianBand {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3))} (e : StandardCut.carrier 1 ≃ₜ F)
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ∀ p (hp : torusPoint p 0 < Surface.StandardCut.level 1),
      σ p = e ⟨torusPoint p, torusPoint_mem p, hp.le⟩ ∧ ContDiffAt ℝ ∞ σ p ∧
        Injective (fderiv ℝ σ p) ∧ σ p ∉ k.carrier) :
    ∃ τ : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3), (∀ i t, τ i (t, 0) = σ (0, t)) ∧
      ∀ i t w (hw : |w| < bandWidth 1),
        τ i (t, w) = e ⟨meridianPoint i t w, meridianPoint_mem i t hw.le⟩ ∧
        ContDiffAt ℝ ∞ (τ i) (t, w) ∧ Injective (fderiv ℝ (τ i) (t, w)) ∧
        τ i (t, w) ∉ k.carrier := by
  classical
  let τ : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun i p =>
    if h : |p.2| < bandWidth 1 then e ⟨meridianPoint i p.1 p.2, meridianPoint_mem i p.1 h.le⟩
      else 0
  have hτ : ∀ i t w (hw : |w| < bandWidth 1),
      τ i (t, w) = e ⟨meridianPoint i t w, meridianPoint_mem i t hw.le⟩ := fun i t w hw =>
    dif_pos hw
  -- a point of the band in the coordinates of the torus
  have key : ∀ i t w (hw : |w| < bandWidth 1) p, torusPoint p = meridianPoint i t w →
      σ p = τ i (t, w) ∧ ContDiffAt ℝ ∞ σ p ∧ Injective (fderiv ℝ σ p) ∧ σ p ∉ k.carrier :=
    fun i t w hw p hp => by
      have h := hσ p (by
        rw [hp]
        exact Surface.StandardSolid.discPoint_zero_lt_level i hw.le _)
      refine ⟨?_, h.2⟩
      rw [hτ i t w hw, h.1]
      simp only [hp]
  refine ⟨τ, fun i t => ?_, fun i t w hw => ⟨hτ i t w hw, ?_⟩⟩
  · obtain rfl := Subsingleton.elim i 0
    exact ((key 0 t 0 (by simpa using bandWidth_pos (0 : Fin 1)) _ (torusPoint_zero_eq t)).1).symm
  obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_torusPoint_section (meridianPoint_mem i t hw.le).1
  have hm := Surface.StandardSolid.contDiffAt_meridianPoint i (t := t) hw.le
  let φ : ℝ × ℝ → ℝ × ℝ := fun p => Ψ (meridianPoint i p.1 p.2)
  have hφ : ContDiffAt ℝ ∞ φ (t, w) := hΨ.comp (t, w) hm
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, w), torusPoint (φ p) = meridianPoint i p.1 p.2 ∧
      τ i p = σ (φ p) := by
    filter_upwards [(isOpen_lt continuous_snd.abs continuous_const).mem_nhds hw] with p hp
    have h1 := hΨ' _ (meridianPoint_mem i p.1 (le_of_lt hp)).1
    exact ⟨h1, ((key i p.1 p.2 hp _ h1).1).symm⟩
  obtain ⟨h1, h2, h3, h4⟩ := key i t w hw (φ (t, w)) hev.self_of_nhds.1
  have hτσ : τ i =ᶠ[𝓝 (t, w)] σ ∘ φ := hev.mono fun p hp => hp.2
  refine ⟨(h2.comp (t, w) hφ).congr_of_eventuallyEq hτσ, ?_, h1 ▸ h4⟩
  rw [hτσ.fderiv_eq, fderiv_comp _ (h2.differentiableAt (by simp)) (hφ.differentiableAt (by simp))]
  refine h3.comp fun u v huv => ?_
  refine Surface.StandardSolid.injective_fderiv_meridianPoint i (t := t) hw.le ?_
  have h5 : (fun p : ℝ × ℝ => meridianPoint i p.1 p.2) =ᶠ[𝓝 (t, w)] torusPoint ∘ φ :=
    hev.mono fun p hp => hp.1.symm
  rw [h5.fderiv_eq, fderiv_comp _
    (FarTopology.Rank.Base.contDiff_torusPoint.differentiable (by simp) _)
    (hφ.differentiableAt (by simp))]
  exact congrArg (fderiv ℝ torusPoint (φ (t, w))) huv

/-- **A half-solution of rank two**, for the zero surgery on a knot that bounds two plumbed bands,
one of them without a twist. -/
theorem exists_isSolution_one_finrank_two :
    ∃ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube K) (W : Type)
      (_ : TopologicalSpace W) (i : C(T.ZeroSurgerySpace, W)),
      T.IsZeroFramed ∧ TopManifold.IsSolution 1 i ∧
        Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) = 2 := by
  obtain ⟨k, F, ν, hor, e, σ₀, he, hσ₀, hlk⟩ := FurtherTheory.Rho.exists_twistedSurface 0 0
  obtain ⟨σ, hσ0, hσ⟩ := exists_meridianBand e hσ₀
  obtain ⟨T, δ, β, r, hT, hδ, hβ, hrim, htor, hQ, hinj⟩ :=
    FurtherTheory.Rho.exists_cutBand hor e he
  -- the band of meridians lies over the part `x ≤ 1/2`
  have hx : ∀ i t w (hw : |w| < bandWidth 1), meridianPoint (i : Fin 1) t w 0 ≤ 1 / 2 :=
    fun i t w hw => by
      obtain rfl := Subsingleton.elim i 0
      have h1 := Surface.StandardSolid.holeRadius_le_third (0 : Fin 1)
      rw [meridianPoint, Surface.StandardSolid.discPoint_zero, FarTopology.Rank.Base.holeCentre_one]
      unfold bandWidth at hw
      linarith [le_abs_self w]
  have hhalf : bandWidth 1 / 2 < bandWidth 1 := half_lt_self (bandWidth_pos (0 : Fin 1))
  have hband : ∀ p : F, (p : EuclideanSpace ℝ (Fin 3)) ∈ meridianBands σ →
      (e.symm p : EuclideanSpace ℝ (Fin 3)) 0 ≤ 1 / 2 := fun p hp => by
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, hpw⟩ := mem_iUnion.1 hp
    have hw' := (abs_le.2 hw).trans_lt hhalf
    rw [show p = e ⟨meridianPoint i t w, _⟩ from Subtype.ext (hpw.symm.trans (hσ i t w hw').1),
      e.symm_apply_apply]
    exact hx i t w hw'
  obtain ⟨K, Tk, ρ, τ, ⟨hρ, hρ0, hρb⟩, ⟨hτ, hτ0, hτb⟩, htube, -, hpar, -⟩ :=
    exists_meridianTubes (V := 0) hor e hσ (hlk.mono fun ε h i j => by
      simpa only [hσ0, Matrix.zero_apply] using h.1) hδ fun p q hp hq u v hu hv h => by
        have h1 := hinj (e.symm p) (e.symm q) (hband p hp) (hband q hq) u v hu hv (by simpa using h)
        exact ⟨e.symm.injective h1.1, h1.2⟩
  obtain ⟨W, _, j, j₂, ⟨hj, hj₂, hcov⟩, hglue, hmeet, ⟨hWc, hWman, hWconn, hWor⟩, hH1, ⟨e2⟩, i,
    hi, hirange, hisur⟩ :=
      exists_model (Surface.StandardSolid.nonempty_orientation_prodCircle 1) β hβ r hrim htor
  have : T2Space W := hWman.2.1
  have hρb' : ∀ x, ρ x ∈ Ioo (-bandWidth 1) (bandWidth 1) := fun x =>
    abs_lt.1 ((hρb 0 x).trans hhalf)
  obtain ⟨L, C, hL, hC, hLC, -⟩ := exists_surfaces_of_tubes β hj hj₂ hcov
    (fun x y hxy => by
      obtain ⟨a, s, ha, hb, -⟩ := hmeet x y hxy
      exact ⟨by rw [ha]; exact mem_sphere_zero_iff_norm.1 (β (a, (s : ℝ))).1.2,
        by rw [hb]; exact a.2.1⟩)
    (fun a s hs => hglue a ⟨s, abs_le.1 hs⟩) K Tk (fun a => by rw [hpar]; simp)
    (fun _ x => ⟨ρ x, hρb' x⟩)
    (fun _ => (isOpen_Ioo.isOpenEmbedding_subtypeVal.of_comp_iff _).1 hρ) (fun _ => hρ0)
    (fun _ y => ⟨τ y, abs_lt.1 (hτb y)⟩)
    (fun _ => (isOpen_Ioo.isOpenEmbedding_subtypeVal.of_comp_iff _).1 hτ) (fun _ => hτ0)
    (fun a t z => by
      rw [htube, (hσ a t _ (abs_lt.2 (hρb' z.re))).1]
      exact (hQ _ _ (hx a t _ (abs_lt.2 (hρb' z.re)))).symm)
  have hbij := bijective_zeroSurgery_of_surjective hT i hH1 hisur
  have : Module.Free ℤ ((singularChainComplexB ℤ W).homology 1) :=
    Module.Free.of_equiv hH1.some.symm
  refine ⟨k.toSphere, T, W, inferInstance, i, hT, TopManifold.isSolution_of_dualSurfaces i hWman
    hWor hi hirange hbij (fun a => hL a _) hC hLC (fun a b h => absurd (Subsingleton.elim a b) h)
    ⟨e2.trans (LinearEquiv.funCongrLeft ℤ ℤ finSumFinEquiv)⟩, ?_⟩
  rw [e2.finrank_eq]
  simp

end MixedLemmas.HalfSolvable
