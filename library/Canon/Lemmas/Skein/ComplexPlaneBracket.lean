/-
The skein algebra of the complex plane: the Kauffman bracket as a homomorphism of algebras.
-/
import Canon.Lemmas.Skein.Bracket.LinkingValue
import Canon.Lemmas.Skein.EuclideanSplit
import Canon.Lemmas.Skein.VerticalFraming
import Canon.Lemmas.Skein.CableVertical
import Canon.Lemmas.Skein.CurveClassInterior
import Canon.Lemmas.Skein.SurfaceChart
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.AlgebraAugmentation
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Manifold.Orientation.Pullback

/-!
# The skein algebra of the complex plane

The thickened complex plane `ℂ × ℝ` is identified with Euclidean 3-space by
`(z, t) ↦ (re z, im z, t)`.  For the orientation of the plane which this identification carries
to the standard orientation of `ℝ³`, the Kauffman bracket of `ℝ³` gives a linear form on the
skein algebra of the plane, for every parameter `A`.  The skein algebra of the plane is spanned
by its unit, so the linear form is a homomorphism of algebras: a representation of dimension
one.

At a twelfth root of unity the bracket of a framed link of `ℝ³` is computed from its number of
components and its total self-linking number.  The vertical band over a simple closed curve of
the plane has self-linking number zero, so the class of every simple closed curve is sent to
`-A² - A⁻²`, whatever the curve.

## Main definitions and results

* `Skein.ComplexPlane.toSpace`, `Skein.ComplexPlane.spaceDiffeomorph`: the identification.
* `Skein.ComplexPlane.exists_orientation_preserves`: an orientation of the plane for which the
  identification preserves orientation.
* `Skein.ComplexPlane.bracketHom`: the Kauffman bracket, a homomorphism of algebras from the
  skein algebra of the plane to the ring of coefficients.
* `Skein.ComplexPlane.eq_bracketHom_smul_one`: the skein algebra of the plane is spanned by its
  unit.
* `Skein.ComplexPlane.bracketHom_curveClass`: at a twelfth root of unity the class of a simple
  closed curve is sent to `-A² - A⁻²`.
* `Skein.ComplexPlane.bracketRep`: the representation on `ℂ` given by the bracket.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace ComplexPlane

open Knot (coords3 coords3_apply)

/-- The linear identification of the complex plane with the Euclidean plane, by the real and the
imaginary part. -/
def toPlane : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

/-- The first coordinate of the point of the Euclidean plane of a complex number is its real
part. -/
theorem toPlane_apply_zero (z : ℂ) : toPlane z 0 = z.re := rfl

/-- The second coordinate of the point of the Euclidean plane of a complex number is its
imaginary part. -/
theorem toPlane_apply_one (z : ℂ) : toPlane z 1 = z.im := rfl

/-- The identification of the thickened complex plane with `ℝ³`: the point at the height `t`
over `z` is sent to `(re z, im z, t)`. -/
def toSpace (p : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  joinEuclidean (toPlane p.1, p.2)

/-- The coordinates in `ℝ³` of a point of the thickened complex plane. -/
theorem coords3_toSpace (p : ℂ × ℝ) : coords3 (toSpace p) = (p.1.re, p.1.im, p.2) := by
  simp [toSpace, joinEuclidean, coords3_apply, toPlane_apply_zero, toPlane_apply_one]

/-- The identification of the thickened complex plane with `ℝ³` is smooth. -/
theorem contMDiff_toSpace : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ toSpace :=
  contMDiff_joinEuclidean.comp (toPlane.contDiff.contMDiff.prodMap contMDiff_id)

/-- The identification of the thickened complex plane with `ℝ³` is injective. -/
theorem injective_toSpace : Function.Injective toSpace :=
  injective_joinEuclidean.comp
    (Function.Injective.prodMap toPlane.injective Function.injective_id)

/-- The inverse of the identification of the thickened complex plane with `ℝ³`. -/
def ofSpace (q : EuclideanSpace ℝ (Fin 3)) : ℂ × ℝ :=
  (toPlane.symm !₂[q 0, q 1], q 2)

/-- The inverse of the identification of the thickened complex plane with `ℝ³` is smooth. -/
theorem contMDiff_ofSpace : ContMDiff (𝓡 3) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞ ofSpace := by
  have h : ContMDiff (𝓡 3) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (toPlane.symm : EuclideanSpace ℝ (Fin 2) → ℂ) (id : ℝ → ℝ) ∘
        fun p : EuclideanSpace ℝ (Fin 3) => ((!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)), p 2)) :=
    (toPlane.symm.contDiff.contMDiff.prodMap contMDiff_id).comp contMDiff_splitEuclidean
  exact h

/-- The identification of the thickened complex plane with `ℝ³`, as a diffeomorphism. -/
def spaceDiffeomorph :
    (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) where
  toFun := toSpace
  invFun := ofSpace
  left_inv p := by
    have h := split_joinEuclidean (toPlane p.1, p.2)
    have h1 : (!₂[toSpace p 0, toSpace p 1] : EuclideanSpace ℝ (Fin 2)) = toPlane p.1 :=
      (Prod.ext_iff.1 h).1
    have h2 : toSpace p 2 = p.2 := (Prod.ext_iff.1 h).2
    show (toPlane.symm !₂[toSpace p 0, toSpace p 1], toSpace p 2) = p
    rw [h1, h2, ContinuousLinearEquiv.symm_apply_apply]
  right_inv q := by
    show joinEuclidean (toPlane (toPlane.symm !₂[q 0, q 1]), q 2) = q
    rw [ContinuousLinearEquiv.apply_symm_apply, joinEuclidean_split]
  contMDiff_toFun := contMDiff_toSpace
  contMDiff_invFun := contMDiff_ofSpace

/-- The diffeomorphism of the thickened complex plane with `ℝ³` is the identification. -/
theorem coe_spaceDiffeomorph : (spaceDiffeomorph : ℂ × ℝ → EuclideanSpace ℝ (Fin 3)) = toSpace :=
  rfl

/-- **An orientation of the plane.**  For one of the two orientations of the complex plane, the
identification of the thickened plane with `ℝ³` preserves orientation. -/
theorem exists_orientation_preserves :
    ∃ o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ,
      (thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3) toSpace := by
  have hp : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ toPlane := toPlane.contDiff.contMDiff
  have hbij : ∀ x, Function.Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) toPlane x) := fun x =>
    ((toPlane.toDiffeomorph.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv
      (by simp)).bijective
  have h := Manifold.Orientation.preserves_comap (Manifold.Orientation.euclidean 2) toPlane
    (hp.of_le (by simp)) hbij
  refine ⟨(Manifold.Orientation.euclidean 2).comap toPlane (hp.of_le (by simp)) hbij,
    fun x => ?_⟩
  exact Manifold.Orientation.PreservesAt.comp (g := joinEuclidean)
    (f := Prod.map (toPlane : ℂ → EuclideanSpace ℝ (Fin 2)) (id : ℝ → ℝ))
    (preserves_joinEuclidean _)
    (preserves_prodMap_realLine h ((hp.of_le (m := 1) (by simp)).mdifferentiable one_ne_zero) x)
    ((contMDiff_joinEuclidean.of_le (m := 1) (by simp)).mdifferentiableAt one_ne_zero)
    (((hp.of_le (m := 1) (by simp)).prodMap contMDiff_id).mdifferentiableAt one_ne_zero)

variable {R : Type*} [CommRing R] (A : Rˣ) {o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ}

/-- The Kauffman bracket on the skein algebra of the complex plane, as a linear form: the
Kauffman bracket of `ℝ³` after the identification of the thickened plane with `ℝ³`. -/
def bracket (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) : SkeinAlgebra o R A →ₗ[R] R :=
  (SkeinModule.bracket A).comp
    (SkeinModule.map (thickenedOrientation o) (Manifold.Orientation.euclidean 3) R A toSpace)

variable (ho : (thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3) toSpace)

include ho in
/-- The bracket of the class of a framed link of the thickened plane is the Kauffman bracket of
its image in `ℝ³`. -/
theorem bracket_mk (L : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ)) :
    bracket A o (SkeinModule.mk (thickenedOrientation o) R A L) =
      ((L.map toSpace : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))).bracket A : R) := by
  unfold bracket
  rw [LinearMap.comp_apply, SkeinModule.map_mk contMDiff_toSpace injective_toSpace ho,
    SkeinModule.bracket_mk]

include ho in
/-- The bracket of the unit of the skein algebra of the plane is `1`. -/
theorem bracket_one : bracket A o (1 : SkeinAlgebra o R A) = 1 := by
  rw [SkeinAlgebra.one_def, bracket_mk A ho, FramedLink.map_empty, FramedLink.bracket_empty]

/-- Every element of the skein module of `ℝ³` is its Kauffman bracket times the class of the
empty link. -/
theorem eq_bracket_smul_mk_empty (y : SkeinModule (Manifold.Orientation.euclidean 3) R A) :
    y = SkeinModule.bracket A y • SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅ := by
  have h := (SkeinModule.bracketEquiv A).symm_apply_apply y
  have h' : (SkeinModule.bracketEquiv A).symm (SkeinModule.bracketEquiv A y) =
      SkeinModule.bracket A y • SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅ := rfl
  exact h.symm.trans h'

include ho in
/-- **The skein algebra of the plane is spanned by its unit**: every element is its bracket
times the unit. -/
theorem eq_bracket_smul_one (x : SkeinAlgebra o R A) :
    x = bracket A o x • (1 : SkeinAlgebra o R A) := by
  have hΦ : (thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3)
      spaceDiffeomorph := ho
  set m := SkeinModule.mapEquiv (R := R) (A := A) spaceDiffeomorph hΦ with hm
  have h1 : m x = SkeinModule.bracket A (m x) •
      SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅ :=
    eq_bracket_smul_mk_empty A (m x)
  have h2 : m.symm (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅) =
      (1 : SkeinAlgebra o R A) := by
    show SkeinModule.map (Manifold.Orientation.euclidean 3) (thickenedOrientation o) R A
      spaceDiffeomorph.symm (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅) = 1
    rw [SkeinModule.map_mk spaceDiffeomorph.symm.contMDiff spaceDiffeomorph.symm.injective
      hΦ.diffeomorph_symm, FramedLink.map_empty, SkeinAlgebra.one_def]
  have h3 := congrArg m.symm h1
  rw [LinearEquiv.symm_apply_apply, map_smul, h2] at h3
  exact h3

include ho in
/-- The bracket of the skein algebra of the plane is multiplicative. -/
theorem bracket_mul (x y : SkeinAlgebra o R A) :
    bracket A o (x * y) = bracket A o x * bracket A o y := by
  have hx := eq_bracket_smul_one A ho x
  have hy := eq_bracket_smul_one A ho y
  have h : x * y = (bracket A o x * bracket A o y) • (1 : SkeinAlgebra o R A) := by
    conv_lhs => rw [hx, hy]
    rw [smul_mul_smul_comm, mul_one]
  rw [h, map_smul, bracket_one A ho, smul_eq_mul, mul_one]

/-- **The Kauffman bracket of the plane**: the homomorphism of algebras from the skein algebra
of the complex plane to the ring of coefficients which sends the class of a framed link to the
Kauffman bracket of its image in `ℝ³`. -/
def bracketHom : SkeinAlgebra o R A →ₐ[R] R :=
  AlgHom.ofLinearMap (bracket A o) (bracket_one A ho) (bracket_mul A ho)

/-- The Kauffman bracket of the plane on the class of a framed link. -/
theorem bracketHom_mk (L : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ)) :
    bracketHom A ho (SkeinModule.mk (thickenedOrientation o) R A L) =
      ((L.map toSpace : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))).bracket A : R) :=
  bracket_mk A ho L

/-- Every element of the skein algebra of the plane is its Kauffman bracket times the unit. -/
theorem eq_bracketHom_smul_one (x : SkeinAlgebra o R A) :
    x = bracketHom A ho x • (1 : SkeinAlgebra o R A) :=
  eq_bracket_smul_one A ho x

/-- **The class of a simple closed curve of the plane at a twelfth root of unity.**  If
`A ^ 12 = 1`, the Kauffman bracket of the plane sends the class of every simple closed curve,
framed vertically, to `-A² - A⁻²`: the vertical band over a plane curve has self-linking number
zero. -/
theorem bracketHom_curveClass (hA : A ^ 12 = 1) (γ : C(Circle, ℂ))
    (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) :
    bracketHom A ho (curveClass o R A (Set.range γ)) =
      -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by
  have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  set c : ℝ → ℂ := fun t => γ (Circle.exp (2 * Real.pi * t)) with hcdef
  have hlin : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => 2 * Real.pi * t) :=
    (contDiff_const.mul contDiff_id).contMDiff
  have hcc : c = (fun t : ℝ => γ (Circle.exp t)) ∘ (fun t : ℝ => 2 * Real.pi * t) := rfl
  have hcsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ c := hsm.comp hlin
  have hcp : Function.Periodic c 1 := fun t => by
    show γ (Circle.exp (2 * Real.pi * (t + 1))) = γ (Circle.exp (2 * Real.pi * t))
    rw [mul_add, mul_one, Circle.exp_add_two_pi]
  have hcreg : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) c t ≠ 0 := fun t h0 => by
    rw [hcc, mfderiv_comp t (hsm.mdifferentiableAt (by simp))
      (hlin.mdifferentiableAt (by simp))] at h0
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => γ (Circle.exp t)) (2 * Real.pi * t)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => 2 * Real.pi * t) t (1 : ℝ)) = 0 :=
      congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) _ => L (1 : ℝ)) h0
    have hd : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have h2' : fderiv ℝ (fun t : ℝ => 2 * Real.pi * t) t (1 : ℝ) = 2 * Real.pi :=
      fderiv_apply_one_eq_deriv.trans hd.deriv
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => 2 * Real.pi * t) t (1 : ℝ) =
        (2 * Real.pi) • (1 : ℝ) := by
      rw [mfderiv_eq_fderiv, smul_eq_mul, mul_one]
      exact h2'
    rw [h2] at h1
    have h3 : (2 * Real.pi) •
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => γ (Circle.exp t)) (2 * Real.pi * t) (1 : ℝ) = 0 :=
      ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => γ (Circle.exp t)) (2 * Real.pi * t)).map_smul
        (2 * Real.pi) (1 : ℝ)).symm.trans h1
    have h4 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => γ (Circle.exp t)) (2 * Real.pi * t)
        (1 : ℝ) = 0 := (smul_eq_zero.1 h3).resolve_left hπ.ne'
    exact hreg (2 * Real.pi * t) (ContinuousLinearMap.ext_ring h4)
  have hcinj : ∀ t t', c t = c t' → ∃ k : ℤ, t' = t + k := fun t t' h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hinj h)
    refine ⟨-m, ?_⟩
    have : 2 * Real.pi * (t' + m - t) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hπ.ne'
    · push_cast
      linarith
  have hrange : Set.range c = Set.range γ := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact ⟨_, rfl⟩
    · rintro _ ⟨z, rfl⟩
      obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
      refine ⟨t / (2 * Real.pi), ?_⟩
      show γ (Circle.exp (2 * Real.pi * (t / (2 * Real.pi)))) = γ (Circle.exp t)
      rw [mul_div_cancel₀ _ hπ.ne']
  obtain ⟨hb, hset⟩ := isBandFamily_verticalBand_standard (I := 𝓘(ℝ, ℂ)) hcsm hcp hcreg hcinj
    (fun _ => BoundarylessManifold.isInteriorPoint)
  rw [← hrange, curveClass_of_boundaryless, bracketHom_mk]
  set L : FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ) :=
    FramedLink.ofSet (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (Set.range c ×ˢ Set.Icc (-1 : ℝ) 1) with hL
  have hL' : ((L.map toSpace : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
      Set (EuclideanSpace ℝ (Fin 3))) =
      bandSet fun (_ : Fin 1) p => toSpace (verticalBand c (fun _ => 0) 1 p) := by
    rw [FramedLink.coe_map contMDiff_toSpace injective_toSpace ho, hset]
    exact (bandSet_comp toSpace _).symm
  have hz : totalLinkingIntegral
      (fun (_ : Fin 1) p => toSpace (verticalBand c (fun _ => 0) 1 p)) =
      4 * Real.pi * ((0 : ℤ) : ℝ) := by
    rw [totalLinkingIntegral_fin_one, Int.cast_zero, mul_zero]
    refine framingIntegral_of_vertical_of_le (c := fun t => ((c t).re, (c t).im, -1)) (u := 2)
      (M := 0) (fun s => ?_) (fun s => ?_) ?_ (fun t => ?_) (fun s t => ?_) (by norm_num)
    · rw [coords3_toSpace]
      simp [verticalBand]
    · rw [coords3_toSpace]
      simp [verticalBand]
      norm_num
    · have hc2 : ContDiff ℝ 2 c := (contMDiff_iff_contDiff.1 hcsm).of_le (by norm_cast)
      exact (Complex.reCLM.contDiff.comp hc2).prodMk
        ((Complex.imCLM.contDiff.comp hc2).prodMk contDiff_const)
    · simp only [hcp t]
    · simp
  rw [FramedLink.bracket_eq_linkingValue hA,
    linkingValue_of_totalLinkingIntegral R A
      (hb.comp_of_preserves contMDiff_toSpace injective_toSpace ho) hL' hz]
  simp

/-- **The representation of the skein algebra of the plane on `ℂ` given by the Kauffman
bracket**: the class of a framed link acts by the Kauffman bracket of its image in `ℝ³`. -/
def bracketRep (A : ℂˣ)
    (ho : (thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3) toSpace) :
    SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ ℂ :=
  (Algebra.ofId ℂ (Module.End ℂ ℂ)).comp (bracketHom A ho)

/-- The bracket representation of the skein algebra of the plane is irreducible: it has
dimension one. -/
theorem isIrreducible_bracketRep (A : ℂˣ) :
    Representation.IsIrreducible
      (bracketRep A ho : SkeinAlgebra o ℂ A →* Module.End ℂ ℂ) :=
  Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ)

/-- In the bracket representation at a twelfth root of unity, the class of every simple closed
curve of the plane acts by the scalar `-A² - A⁻²`. -/
theorem bracketRep_curveClass {A : ℂˣ} (hA : A ^ 12 = 1) (γ : C(Circle, ℂ))
    (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) :
    bracketRep A ho (curveClass o ℂ A (Set.range γ)) =
      (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) • (1 : Module.End ℂ ℂ) := by
  unfold bracketRep
  rw [AlgHom.comp_apply, bracketHom_curveClass A ho hA γ hinj hsm hreg, Algebra.ofId_apply,
    Algebra.algebraMap_eq_smul_one]

end ComplexPlane

end Skein
