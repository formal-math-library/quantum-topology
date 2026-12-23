/-
The complement of the great circle of the 3-sphere is a thickened annulus.
-/
import Canon.Lemmas.Skein.UnknotComplement.ThickTorusEmbedding

/-!
# The complement of the great circle is a thickened annulus

The complement of the great circle `w = 0` of the 3-sphere is an open solid torus: in the solid
torus chart `(φ, x) ↦ (x, e^{iφ}) / √(1 + |x|²)` it is the product of the circle of the
coordinate `φ` and the plane of the coordinate `x`.  The plane is the product of the line of the
imaginary parts and the line of the real parts, so the complement is the thickened annulus: the
point of the chart over `(φ, x)` goes to `((e^{iφ}, Im x), Re x)`, and this map is a
diffeomorphism of the complement with the thickened annulus `(S¹ × ℝ) × ℝ`.

The collar of the standard tube of the great circle sends the point `((a, b), t)` of the
thickened torus to the point of the chart over `(arg a, e^t b)`.  So the collar followed by the
diffeomorphism sends the point `((a, 1), t)` to `((a, 0), e^t)`: it carries the annulus `b = 1`
of the collar to the positive heights over the core of the annulus.  The diffeomorphism
preserves the orientations or reverses them, the complement being connected; in the second case
the point over `(φ, x)` is sent to `((e^{iφ}, -Im x), Re x)` instead, which has the same values
on the annulus `b = 1` of the collar.

## Main definitions and results

* `Skein.UnknotComplement.thickAnnulusMap`: the diffeomorphisms, one for each sign.
* `Skein.UnknotComplement.exists_diffeomorph_thickAnnulus`: an orientation-preserving
  diffeomorphism of the complement with the thickened annulus which carries the annulus `b = 1`
  of the collar to the positive heights over the core.
-/

open Set Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Skein.UnknotComplement

open Knot.SphereTube (greatCircle zCoord wCoord tubeFun rho tube)
open Manifold3.UnknotSurgery (S3)

/-! ### The plane as a thickened line -/

/-- The coordinates of the diffeomorphism with the sign `ε`: the point `(φ, x)` of the solid
torus chart goes to `((φ, ε Im x), Re x)`. -/
def annulusCoord (ε : ℝ) (p : ℝ × ℂ) : (ℝ × ℝ) × ℝ :=
  ((p.1, ε * p.2.im), p.2.re)

/-- The inverse of the coordinates of the diffeomorphism, for a sign `ε`. -/
def annulusCoordInv (ε : ℝ) (q : (ℝ × ℝ) × ℝ) : ℝ × ℂ :=
  (q.1.1, (⟨q.2, ε * q.1.2⟩ : ℂ))

/-- For a sign `ε` the coordinates of the diffeomorphism are recovered by their inverse. -/
theorem annulusCoordInv_annulusCoord {ε : ℝ} (hε : ε * ε = 1) (p : ℝ × ℂ) :
    annulusCoordInv ε (annulusCoord ε p) = p := by
  refine Prod.ext rfl (Complex.ext rfl ?_)
  show ε * (ε * p.2.im) = p.2.im
  rw [← mul_assoc, hε, one_mul]

/-- The coordinates of the diffeomorphism are smooth. -/
theorem contDiff_annulusCoord (ε : ℝ) : ContDiff ℝ ∞ (annulusCoord ε) := by
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  exact (contDiff_fst.prodMk (contDiff_const.mul him)).prodMk hre

/-- The inverse of the coordinates of the diffeomorphism is differentiable. -/
theorem differentiable_annulusCoordInv (ε : ℝ) : Differentiable ℝ (annulusCoordInv ε) := by
  have h1 : Differentiable ℝ fun q : (ℝ × ℝ) × ℝ => (q.2, ε * q.1.2) :=
    differentiable_snd.prodMk ((differentiable_snd.comp differentiable_fst).const_mul ε)
  have h2 : Differentiable ℝ fun q : (ℝ × ℝ) × ℝ => (⟨q.2, ε * q.1.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.differentiable.comp h1
  exact (differentiable_fst.comp differentiable_fst).prodMk h2

/-- For a sign `ε` the coordinates of the diffeomorphism followed by the covering
`((φ, y), s) ↦ ((e^{iφ}, y), s)` of the thickened annulus are a local diffeomorphism. -/
theorem isLocalDiffeomorph_prodMap_circleExp_comp_annulusCoord {ε : ℝ} (hε : ε * ε = 1) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (Prod.map Circle.exp (id : ℝ → ℝ)) (id : ℝ → ℝ) ∘ annulusCoord ε) := by
  intro p
  have hG : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (annulusCoord ε) :=
    (contDiff_annulusCoord ε).contMDiff
  have hmf : mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (annulusCoord ε) p =
      fderiv ℝ (annulusCoord ε) p := mfderiv_eq_fderiv
  have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (annulusCoord ε) p) := by
    rw [hmf]
    exact injective_fderiv_of_leftInverse ((contDiff_annulusCoord ε).differentiable (by simp) p)
      (differentiable_annulusCoordInv ε _) (annulusCoordInv_annulusCoord hε)
  have hfin : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ ((ℝ × ℝ) × ℝ) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
      Complex.finrank_real_complex]
  have hbij : Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (annulusCoord ε) p) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (annulusCoord ε) p).toLinearMap) hfin).mp
        hinj⟩
  have h : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (annulusCoord ε) p := by
    have h := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hG y) hbij
    rw [modelWithCornersSelf_prod (E := ℝ × ℝ), ← chartedSpaceSelf_prod (H := ℝ × ℝ),
      modelWithCornersSelf_prod (E := ℝ) (F := ℝ),
      ← chartedSpaceSelf_prod (H := ℝ) (H' := ℝ)] at h
    exact h
  have hcover : IsLocalDiffeomorph ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (Prod.map Circle.exp (id : ℝ → ℝ)) (id : ℝ → ℝ)) :=
    IsLocalDiffeomorph.prodMap
      (IsLocalDiffeomorph.prodMap Manifold.isLocalDiffeomorph_circleExp
        (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph)
      (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
  exact IsLocalDiffeomorphAt.comp (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ) h
    (hcover _)

/-! ### The diffeomorphisms -/

/-- **The diffeomorphism of the complement of the great circle with the thickened annulus**, for
the sign `ε`: the point `(z, w)` of the complement, which is the point of the solid torus chart
over `(φ, x) = (arg w, z / |w|)`, goes to `((e^{iφ}, ε Im x), Re x)`. -/
def thickAnnulusMap (ε : ℝ) (x : greatCircle.complement) : (Circle × ℝ) × ℝ :=
  Prod.map (Prod.map Circle.exp (id : ℝ → ℝ)) (id : ℝ → ℝ)
    (annulusCoord ε (Complex.arg (wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4))),
      zCoord ((x : S3) : EuclideanSpace ℝ (Fin 4)) /
        (‖wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4))‖ : ℂ)))

/-- The diffeomorphism in the solid torus chart: the point over `(φ, x)` goes to
`((e^{iφ}, ε Im x), Re x)`. -/
theorem thickAnnulusMap_solidChart (ε : ℝ) (p : ℝ × ℂ) :
    thickAnnulusMap ε (solidChart p) = ((Circle.exp p.1, ε * p.2.im), p.2.re) := by
  obtain ⟨h2, m, hm⟩ := solidChart_eq (solidChart_arg_div (solidChart p))
  have h1 : Circle.exp (Complex.arg (wCoord (((solidChart p : greatCircle.complement) : S3) :
      EuclideanSpace ℝ (Fin 4)))) = Circle.exp p.1 :=
    Circle.exp_eq_exp.2 ⟨m, by linarith [hm]⟩
  have h2' : zCoord (((solidChart p : greatCircle.complement) : S3) : EuclideanSpace ℝ (Fin 4)) /
      (‖wCoord (((solidChart p : greatCircle.complement) : S3) : EuclideanSpace ℝ (Fin 4))‖ : ℂ) =
      p.2 := h2
  rw [thickAnnulusMap, annulusCoord, h2']
  exact Prod.ext (Prod.ext h1 rfl) rfl

/-- For a sign `ε` the map to the thickened annulus is a local diffeomorphism. -/
theorem isLocalDiffeomorph_thickAnnulusMap {ε : ℝ} (hε : ε * ε = 1) :
    IsLocalDiffeomorph (𝓡 3) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ (thickAnnulusMap ε) := by
  intro x
  obtain ⟨p, rfl⟩ := surjective_solidChart x
  exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (isLocalDiffeomorph_solidChart p)
    (isLocalDiffeomorph_prodMap_circleExp_comp_annulusCoord hε p)
    (Filter.Eventually.of_forall fun u => thickAnnulusMap_solidChart ε u)

/-- For a sign `ε` the map to the thickened annulus is a bijection. -/
theorem bijective_thickAnnulusMap {ε : ℝ} (hε : ε * ε = 1) : Bijective (thickAnnulusMap ε) := by
  refine ⟨fun x y h => ?_, fun q => ?_⟩
  · obtain ⟨p, rfl⟩ := surjective_solidChart x
    obtain ⟨q, rfl⟩ := surjective_solidChart y
    rw [thickAnnulusMap_solidChart, thickAnnulusMap_solidChart] at h
    have h1 : Circle.exp p.1 = Circle.exp q.1 := congrArg (fun z => z.1.1) h
    have h2 : ε * p.2.im = ε * q.2.im := congrArg (fun z => z.1.2) h
    have h3 : p.2.re = q.2.re := congrArg Prod.snd h
    have h4 : p.2.im = q.2.im := by
      have h := congrArg (fun s => ε * s) h2
      simpa only [← mul_assoc, hε, one_mul] using h
    have h5 : p.2 = q.2 := Complex.ext h3 h4
    have h6 : Complex.exp (p.1 * Complex.I) = Complex.exp (q.1 * Complex.I) := by
      rw [← Circle.coe_exp, ← Circle.coe_exp, h1]
    calc solidChart p = solidChart (q.1, p.2) := solidChart_congr h6 p.2
      _ = solidChart q := by rw [h5]
  · refine ⟨solidChart (Complex.arg (q.1.1 : ℂ), (⟨q.2, ε * q.1.2⟩ : ℂ)), ?_⟩
    rw [thickAnnulusMap_solidChart]
    refine Prod.ext (Prod.ext (Circle.exp_arg _) ?_) rfl
    show ε * (ε * q.1.2) = q.1.2
    rw [← mul_assoc, hε, one_mul]

/-- The map to the thickened annulus carries the annulus `b = 1` of the collar of the standard
tube of the great circle to the positive heights over the core of the annulus: the point of the
collar over `((a, 1), t)` goes to `((a, 0), e^t)`. -/
theorem thickAnnulusMap_tubeCollar (ε : ℝ) (a : Circle) (t : ℝ) :
    thickAnnulusMap ε (tubeCollar (tube 0) ((a, 1), t)) = ((a, 0), Real.exp t) := by
  rw [eq_solidChart_of_tubeFun (e := tubeCollar (tube 0)) (fun _ => rfl),
    thickAnnulusMap_solidChart]
  simp only [Circle.coe_one, mul_one, Complex.ofReal_im, Complex.ofReal_re, mul_zero,
    Circle.exp_arg]

/-! ### The orientations -/

/-- The symmetry `((a, y), s) ↦ ((a, -y), s)` of the thickened annulus reverses its orientation
at each point. -/
theorem preservesAt_neg_prodMap_neg (q : (Circle × ℝ) × ℝ) :
    (thickenedOrientation (Surface.circleOrientation.prod Manifold3.realLine)).PreservesAt
      (-thickenedOrientation (Surface.circleOrientation.prod Manifold3.realLine))
      (Prod.map (Prod.map (id : Circle → Circle) (Neg.neg : ℝ → ℝ)) (id : ℝ → ℝ)) q := by
  have hneg : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Neg.neg : ℝ → ℝ) q.1.2 :=
    differentiable_neg.mdifferentiable _
  have h0 : Manifold3.realLine.PreservesAt (-Manifold3.realLine) (Neg.neg : ℝ → ℝ) q.1.2 :=
    Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg (hasDerivAt_neg _)
      (by norm_num) _
  have h1 : (Surface.circleOrientation.prod Manifold3.realLine).PreservesAt
      (-(Surface.circleOrientation.prod Manifold3.realLine))
      (Prod.map (id : Circle → Circle) (Neg.neg : ℝ → ℝ)) q.1 := by
    rw [← Manifold.Orientation.prod_neg]
    exact Manifold.Orientation.PreservesAt.prodMap
      (Manifold.Orientation.preservesAt_id _ q.1.1) h0 mdifferentiableAt_id hneg
  rw [thickenedOrientation, ← Manifold.Orientation.neg_prod]
  exact Manifold.Orientation.PreservesAt.prodMap h1 (Manifold.Orientation.preservesAt_id _ q.2)
    (mdifferentiableAt_id.prodMap hneg) mdifferentiableAt_id

/-- **The complement of the great circle is a thickened annulus.**  For each orientation of the
complement of the great circle of the 3-sphere there is an orientation-preserving diffeomorphism
of the complement with the thickened annulus, with its standard orientation, which sends the
point of the collar of the standard tube over `((a, 1), t)` to `((a, 0), e^t)`: it carries the
annulus `b = 1` of the collar to the positive heights over the core of the annulus. -/
theorem exists_diffeomorph_thickAnnulus (o : Manifold.Orientation (𝓡 3) greatCircle.complement) :
    ∃ Ξ : greatCircle.complement → (Circle × ℝ) × ℝ,
      IsLocalDiffeomorph (𝓡 3) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ Ξ ∧ Bijective Ξ ∧
      o.Preserves (thickenedOrientation (Surface.circleOrientation.prod Manifold3.realLine)) Ξ ∧
      ∀ (a : Circle) (t : ℝ), Ξ (tubeCollar (tube 0) ((a, 1), t)) = ((a, 0), Real.exp t) := by
  have hloc := isLocalDiffeomorph_thickAnnulusMap (one_mul (1 : ℝ))
  have hconn : IsPreconnected (univ : Set greatCircle.complement) := by
    have h := (isPreconnected_univ (α := ℝ × ℂ)).image solidChart
      (contMDiff_solidChart_comp contDiff_id).continuous.continuousOn
    rwa [image_univ_of_surjective surjective_solidChart] at h
  set x₀ : greatCircle.complement := solidChart (0, 0)
  have hbij : Bijective
      (mfderiv (𝓡 3) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (thickAnnulusMap 1) x₀) :=
    ((hloc x₀).mfderivToContinuousLinearEquiv (by simp)).bijective
  rcases Manifold.Orientation.preservesAt_or_neg o
    (thickenedOrientation (Surface.circleOrientation.prod Manifold3.realLine)) hbij with h | h
  · exact ⟨thickAnnulusMap 1, hloc, bijective_thickAnnulusMap (one_mul 1), fun x =>
      h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hconn (fun y _ => hloc y)
        (mem_univ x₀) (mem_univ x), thickAnnulusMap_tubeCollar 1⟩
  · have hε : (-1 : ℝ) * -1 = 1 := by norm_num
    have hσ : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
        (Prod.map (Prod.map (id : Circle → Circle) (Neg.neg : ℝ → ℝ)) (id : ℝ → ℝ)) :=
      (contMDiff_id.prodMap contDiff_neg.contMDiff).prodMap contMDiff_id
    have hcomp : thickAnnulusMap (-1) =
        Prod.map (Prod.map (id : Circle → Circle) (Neg.neg : ℝ → ℝ)) (id : ℝ → ℝ) ∘
          thickAnnulusMap 1 := by
      funext x
      obtain ⟨p, rfl⟩ := surjective_solidChart x
      rw [comp_apply, thickAnnulusMap_solidChart, thickAnnulusMap_solidChart]
      simp
    refine ⟨thickAnnulusMap (-1), isLocalDiffeomorph_thickAnnulusMap hε,
      bijective_thickAnnulusMap hε, fun x => ?_, thickAnnulusMap_tubeCollar (-1)⟩
    have h1 : o.PreservesAt
        (-thickenedOrientation (Surface.circleOrientation.prod Manifold3.realLine))
        (thickAnnulusMap 1) x :=
      h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hconn
        (fun y _ => hloc y) (mem_univ x₀) (mem_univ x)
    rw [hcomp]
    exact (preservesAt_neg_prodMap_neg (thickAnnulusMap 1 x)).of_neg_right.comp h1
      (hσ.mdifferentiableAt (by simp)) ((hloc x).mdifferentiableAt (by simp))

end Skein.UnknotComplement
