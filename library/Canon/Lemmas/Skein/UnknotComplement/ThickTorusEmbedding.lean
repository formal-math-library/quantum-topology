/-
The complement of the great circle of the 3-sphere embeds in the thickened torus.
-/
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Skein.MeridianOperator.TubeCollar
import Canon.Lemmas.Skein.UnknotComplement.Twist
import Canon.Lemmas.Surface.TorusOrientation

/-!
# An embedding of the complement of the great circle in the thickened torus

The complement of the great circle `w = 0` of the 3-sphere is an open solid torus: in the solid
torus chart `(φ, x) ↦ (x, e^{iφ}) / √(1 + |x|²)` it is the product of the circle of the
coordinate `φ` and the plane of the coordinate `x`.  A plane embeds in an open annulus, by
`x ↦ (e^{i arctan (Im x)}, Re x)`, so the complement embeds in the thickened torus:
the point of the chart over `(φ, x)` goes to `((e^{iφ}, e^{i arctan (Im x)}), Re x)`.

The collar of the standard tube of the great circle sends the point `((a, b), t)` of the
thickened torus to the point of the chart over `(arg a, e^t b)`.  So the collar followed by the
embedding sends the point `((a, 1), t)` to `((a, 1), e^t)`: on the annulus `b = 1` it is the
push of the heights to the positive heights.  The embedding is a local diffeomorphism of a
connected manifold, so it preserves the orientations or reverses them; in the second case the
embedding followed by the symmetry `((a, b), t) ↦ ((a, b⁻¹), t)` of the thickened torus, which
fixes the annulus `b = 1`, preserves them.

## Main definitions and results

* `Skein.UnknotComplement.solidChart_arg_div`: the point of the complement with given coordinates
  `(z, w)` in the solid torus chart.
* `Skein.UnknotComplement.thickTorusEmbedding`: the embedding.
* `Skein.UnknotComplement.exists_embedding_thickTorus`: an orientation-preserving embedding of
  the complement in the thickened torus which is the push to the positive heights on the annulus
  `b = 1` of the collar.
-/

open Set Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Skein.UnknotComplement

open Knot.SphereTube (greatCircle zCoord wCoord tubeFun rho tube)
open Kirby (coTubeFun)
open Manifold3.UnknotSurgery (S3)

/-- A point `(z, w)` of the complement of the great circle `w = 0` is the point of the solid
torus chart with circle coordinate `arg w` and disc coordinate `z / |w|`. -/
theorem solidChart_arg_div (x : greatCircle.complement) :
    solidChart (Complex.arg (wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4))),
      zCoord ((x : S3) : EuclideanSpace ℝ (Fin 4)) /
        (‖wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4))‖ : ℂ)) = x := by
  set z := zCoord ((x : S3) : EuclideanSpace ℝ (Fin 4)) with hzdef
  set w := wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4)) with hwdef
  have hn : 0 < ‖w‖ := norm_pos_iff.2 (Manifold3.UnknotSurgery.wCoord_ne_zero x)
  have hρ : rho (Complex.arg w, z / (‖w‖ : ℂ)) = ‖w‖⁻¹ := by
    have h1 := Manifold3.UnknotSurgery.norm_sq_coords (x : S3)
    rw [← hzdef, ← hwdef] at h1
    rw [rho_mk, norm_div, Complex.norm_real, norm_norm, div_pow,
      show 1 + ‖z‖ ^ 2 / ‖w‖ ^ 2 = (‖w‖⁻¹) ^ 2 by
        rw [eq_sub_of_add_eq h1]
        field_simp
        ring,
      Real.sqrt_sq (inv_pos.2 hn).le]
  have hn' : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
  refine (eq_solidChart (Kirby.ext_zCoord_wCoord ?_ ?_)).symm
  · rw [Kirby.zCoord_coTubeFun, hρ, inv_inv, ← hzdef]
    field_simp
  · rw [Kirby.wCoord_coTubeFun, hρ, inv_inv, ← hwdef]
    exact (Complex.norm_mul_exp_arg_mul_I w).symm

/-- The solid torus chart is onto the complement of the great circle. -/
theorem surjective_solidChart : Surjective solidChart := fun x => ⟨_, solidChart_arg_div x⟩

/-- The solid torus chart is a local diffeomorphism. -/
theorem isLocalDiffeomorph_solidChart :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ solidChart := by
  intro p
  have hG : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ solidChart := contMDiff_solidChart_comp contDiff_id
  have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) solidChart p) :=
    injective_mfderiv_solidChart_comp contDiff_id p (by rw [fderiv_id]; exact injective_id)
  have hfin : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex,
      finrank_euclideanSpace_fin]
  have hbij : Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) solidChart p) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) solidChart p).toLinearMap) hfin).mp hinj⟩
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hG y) hbij

/-! ### The plane in the annulus -/

/-- The coordinates of the embedding: the point `(φ, x)` of the solid torus chart goes to
`((φ, arctan (Im x)), Re x)`, a point of the strip of the angles `(-π / 2, π / 2)` of the second
circle of the covering of the thickened torus. -/
def thickCoord (p : ℝ × ℂ) : (ℝ × ℝ) × ℝ :=
  ((p.1, Real.arctan p.2.im), p.2.re)

/-- A left inverse of the coordinates of the embedding. -/
def thickCoordInv (q : (ℝ × ℝ) × ℝ) : ℝ × ℂ :=
  (q.1.1, (⟨q.2, Real.tan q.1.2⟩ : ℂ))

/-- The coordinates of the embedding are recovered by their left inverse. -/
theorem thickCoordInv_thickCoord (p : ℝ × ℂ) : thickCoordInv (thickCoord p) = p := by
  refine Prod.ext rfl (Complex.ext rfl ?_)
  exact Real.tan_arctan p.2.im

/-- The coordinates of the embedding are smooth. -/
theorem contDiff_thickCoord : ContDiff ℝ ∞ thickCoord := by
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  exact (contDiff_fst.prodMk (Real.contDiff_arctan.comp him)).prodMk hre

/-- The left inverse of the coordinates of the embedding is differentiable at their values. -/
theorem differentiableAt_thickCoordInv (p : ℝ × ℂ) :
    DifferentiableAt ℝ thickCoordInv (thickCoord p) := by
  have htan : DifferentiableAt ℝ Real.tan (Real.arctan p.2.im) :=
    Real.differentiableAt_tan.2 (Real.cos_arctan_pos _).ne'
  have h1 : DifferentiableAt ℝ (fun q : (ℝ × ℝ) × ℝ => q.1.2) (thickCoord p) :=
    (differentiableAt_snd.comp _ differentiableAt_fst)
  have h2 : DifferentiableAt ℝ (fun q : (ℝ × ℝ) × ℝ => (q.2, Real.tan q.1.2)) (thickCoord p) :=
    differentiableAt_snd.prodMk
      (DifferentiableAt.comp (thickCoord p) (f := fun q : (ℝ × ℝ) × ℝ => q.1.2) htan h1)
  have h3 : DifferentiableAt ℝ (fun q : (ℝ × ℝ) × ℝ => (⟨q.2, Real.tan q.1.2⟩ : ℂ))
      (thickCoord p) :=
    (Complex.equivRealProdCLM.symm.differentiableAt).comp _ h2
  exact (differentiableAt_fst.comp _ differentiableAt_fst).prodMk h3

/-- The coordinates of the embedding followed by the covering of the thickened torus are a local
diffeomorphism. -/
theorem isLocalDiffeomorph_thickTorus_comp_thickCoord :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      (SmoothCover.thickTorus ∘ thickCoord) := by
  intro p
  have hG : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ thickCoord :=
    contDiff_thickCoord.contMDiff
  have hmf : mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, (ℝ × ℝ) × ℝ) thickCoord p = fderiv ℝ thickCoord p :=
    mfderiv_eq_fderiv
  have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, (ℝ × ℝ) × ℝ) thickCoord p) := by
    rw [hmf]
    exact injective_fderiv_of_leftInverse (contDiff_thickCoord.differentiable (by simp) p)
      (differentiableAt_thickCoordInv p) thickCoordInv_thickCoord
  have hfin : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ ((ℝ × ℝ) × ℝ) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
      Complex.finrank_real_complex]
  have hbij : Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, (ℝ × ℝ) × ℝ) thickCoord p) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, (ℝ × ℝ) × ℝ) thickCoord p).toLinearMap) hfin).mp hinj⟩
  have h : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      thickCoord p := by
    have h := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hG y) hbij
    rw [modelWithCornersSelf_prod (E := ℝ × ℝ), ← chartedSpaceSelf_prod (H := ℝ × ℝ),
      modelWithCornersSelf_prod (E := ℝ) (F := ℝ),
      ← chartedSpaceSelf_prod (H := ℝ) (H' := ℝ)] at h
    exact h
  have hthick : IsLocalDiffeomorph ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ SmoothCover.thickTorus :=
    IsLocalDiffeomorph.prodMap
      (IsLocalDiffeomorph.prodMap Manifold.isLocalDiffeomorph_circleExp
        Manifold.isLocalDiffeomorph_circleExp)
      (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
  exact IsLocalDiffeomorphAt.comp (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ) h
    (hthick _)

/-! ### The embedding -/

/-- **The embedding of the complement of the great circle in the thickened torus**: the point
`(z, w)` of the complement, which is the point of the solid torus chart over
`(φ, x) = (arg w, z / |w|)`, goes to `((e^{iφ}, e^{i arctan (Im x)}), Re x)`. -/
def thickTorusEmbedding (x : greatCircle.complement) : (Circle × Circle) × ℝ :=
  SmoothCover.thickTorus (thickCoord (Complex.arg (wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4))),
    zCoord ((x : S3) : EuclideanSpace ℝ (Fin 4)) /
      (‖wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4))‖ : ℂ)))

/-- The embedding in the solid torus chart: the point over `(φ, x)` goes to
`((e^{iφ}, e^{i arctan (Im x)}), Re x)`. -/
theorem thickTorusEmbedding_solidChart (p : ℝ × ℂ) :
    thickTorusEmbedding (solidChart p) =
      ((Circle.exp p.1, Circle.exp (Real.arctan p.2.im)), p.2.re) := by
  obtain ⟨h2, m, hm⟩ := solidChart_eq (solidChart_arg_div (solidChart p))
  have h1 : Circle.exp (Complex.arg (wCoord (((solidChart p : greatCircle.complement) : S3) :
      EuclideanSpace ℝ (Fin 4)))) = Circle.exp p.1 :=
    Circle.exp_eq_exp.2 ⟨m, by linarith [hm]⟩
  have h2' : zCoord (((solidChart p : greatCircle.complement) : S3) : EuclideanSpace ℝ (Fin 4)) /
      (‖wCoord (((solidChart p : greatCircle.complement) : S3) : EuclideanSpace ℝ (Fin 4))‖ : ℂ) =
      p.2 := h2
  rw [thickTorusEmbedding, SmoothCover.thickTorus_apply, thickCoord, h1, h2']

/-- The embedding is a local diffeomorphism. -/
theorem isLocalDiffeomorph_thickTorusEmbedding :
    IsLocalDiffeomorph (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ thickTorusEmbedding := by
  intro x
  obtain ⟨p, rfl⟩ := surjective_solidChart x
  exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (isLocalDiffeomorph_solidChart p)
    (isLocalDiffeomorph_thickTorus_comp_thickCoord p)
    (Filter.Eventually.of_forall fun u => thickTorusEmbedding_solidChart u)

/-- The embedding is injective. -/
theorem injective_thickTorusEmbedding : Injective thickTorusEmbedding := by
  intro x y h
  obtain ⟨p, rfl⟩ := surjective_solidChart x
  obtain ⟨q, rfl⟩ := surjective_solidChart y
  rw [thickTorusEmbedding_solidChart, thickTorusEmbedding_solidChart] at h
  have h1 : Circle.exp p.1 = Circle.exp q.1 := congrArg (fun z => z.1.1) h
  have h2 : Circle.exp (Real.arctan p.2.im) = Circle.exp (Real.arctan q.2.im) :=
    congrArg (fun z => z.1.2) h
  have h3 : p.2.re = q.2.re := congrArg Prod.snd h
  have hπ := Real.pi_pos
  have harg : ∀ s : ℝ, Complex.arg (Circle.exp (Real.arctan s) : ℂ) = Real.arctan s := fun s =>
    Circle.arg_exp (by linarith [Real.neg_pi_div_two_lt_arctan s])
      (by linarith [Real.arctan_lt_pi_div_two s])
  have h4 : p.2.im = q.2.im := by
    apply Real.arctan_injective
    rw [← harg p.2.im, ← harg q.2.im, h2]
  have h5 : p.2 = q.2 := Complex.ext h3 h4
  have h6 : Complex.exp (p.1 * Complex.I) = Complex.exp (q.1 * Complex.I) := by
    rw [← Circle.coe_exp, ← Circle.coe_exp, h1]
  calc solidChart p = solidChart (q.1, p.2) := solidChart_congr h6 p.2
    _ = solidChart q := by rw [h5]

/-- On the annulus `b = 1` of the collar of the standard tube of the great circle, the embedding
is the push of the heights to the positive heights: the point of the collar over `((a, 1), t)`
goes to `((a, 1), e^t)`. -/
theorem thickTorusEmbedding_tubeCollar (a : Circle) (t : ℝ) :
    thickTorusEmbedding (tubeCollar (tube 0) ((a, 1), t)) = ((a, 1), Real.exp t) := by
  rw [eq_solidChart_of_tubeFun (e := tubeCollar (tube 0)) (fun _ => rfl),
    thickTorusEmbedding_solidChart]
  simp only [Circle.coe_one, mul_one, Complex.ofReal_im, Complex.ofReal_re, Real.arctan_zero,
    Circle.exp_zero, Circle.exp_arg]

/-! ### The orientations -/

/-- The symmetry `((a, b), t) ↦ ((a, b⁻¹), t)` of the thickened torus reverses its orientation
at each point. -/
theorem preservesAt_neg_prodMap_inv (q : (Circle × Circle) × ℝ) :
    (thickenedOrientation Surface.torusOrientation).PreservesAt
      (-thickenedOrientation Surface.torusOrientation)
      (Prod.map (Prod.map (id : Circle → Circle) fun z : Circle => z⁻¹) (id : ℝ → ℝ)) q := by
  have hinv : MDifferentiableAt (𝓡 1) (𝓡 1) (fun z : Circle => z⁻¹) q.1.2 :=
    (contMDiff_inv (𝓡 1) 1).mdifferentiableAt one_ne_zero
  have h1 : Surface.torusOrientation.PreservesAt (-Surface.torusOrientation)
      (Prod.map (id : Circle → Circle) fun z : Circle => z⁻¹) q.1 := by
    rw [Surface.torusOrientation, ← Manifold.Orientation.prod_neg]
    exact Manifold.Orientation.PreservesAt.prodMap
      (Manifold.Orientation.preservesAt_id _ q.1.1) (Surface.reverses_circleOrientation_inv q.1.2)
      mdifferentiableAt_id hinv
  rw [thickenedOrientation, ← Manifold.Orientation.neg_prod]
  exact Manifold.Orientation.PreservesAt.prodMap h1 (Manifold.Orientation.preservesAt_id _ q.2)
    (mdifferentiableAt_id.prodMap hinv) mdifferentiableAt_id

/-- **The complement of the great circle embeds in the thickened torus.**  For each orientation
of the complement of the great circle of the 3-sphere there is a smooth injective
orientation-preserving map of the complement to the thickened torus, with its standard
orientation, which sends the point of the collar of the standard tube over `((a, 1), t)` to
`((a, 1), e^t)`: on the annulus `b = 1` of the collar it is the push of the heights to the
positive heights. -/
theorem exists_embedding_thickTorus (o : Manifold.Orientation (𝓡 3) greatCircle.complement) :
    ∃ j : greatCircle.complement → (Circle × Circle) × ℝ,
      ContMDiff (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ j ∧ Injective j ∧
      o.Preserves (thickenedOrientation Surface.torusOrientation) j ∧
      ∀ (a : Circle) (t : ℝ), j (tubeCollar (tube 0) ((a, 1), t)) = ((a, 1), Real.exp t) := by
  have hloc := isLocalDiffeomorph_thickTorusEmbedding
  have hconn : IsPreconnected (univ : Set greatCircle.complement) := by
    have h := (isPreconnected_univ (α := ℝ × ℂ)).image solidChart
      (contMDiff_solidChart_comp contDiff_id).continuous.continuousOn
    rwa [image_univ_of_surjective surjective_solidChart] at h
  set x₀ : greatCircle.complement := solidChart (0, 0)
  have hbij : Bijective
      (mfderiv (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) thickTorusEmbedding x₀) :=
    ((hloc x₀).mfderivToContinuousLinearEquiv (by simp)).bijective
  rcases Manifold.Orientation.preservesAt_or_neg o
    (thickenedOrientation Surface.torusOrientation) hbij with h | h
  · exact ⟨thickTorusEmbedding, hloc.contMDiff, injective_thickTorusEmbedding, fun x =>
      h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hconn (fun y _ => hloc y)
        (mem_univ x₀) (mem_univ x), thickTorusEmbedding_tubeCollar⟩
  · have hinv : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
        (Prod.map (Prod.map (id : Circle → Circle) fun z : Circle => z⁻¹) (id : ℝ → ℝ)) :=
      (contMDiff_id.prodMap (contMDiff_inv (𝓡 1) ∞)).prodMap contMDiff_id
    refine ⟨Prod.map (Prod.map (id : Circle → Circle) fun z : Circle => z⁻¹) (id : ℝ → ℝ) ∘
      thickTorusEmbedding, hinv.comp hloc.contMDiff, ?_, fun x => ?_, fun a t => ?_⟩
    · exact ((injective_id.prodMap inv_injective).prodMap injective_id).comp
        injective_thickTorusEmbedding
    · have h1 : o.PreservesAt (-thickenedOrientation Surface.torusOrientation)
          thickTorusEmbedding x :=
        h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hconn
          (fun y _ => hloc y) (mem_univ x₀) (mem_univ x)
      exact (preservesAt_neg_prodMap_inv (thickTorusEmbedding x)).of_neg_right.comp h1
        (hinv.mdifferentiableAt (by simp)) ((hloc x).mdifferentiableAt (by simp))
    · rw [comp_apply, thickTorusEmbedding_tubeCollar]
      simp

end Skein.UnknotComplement
