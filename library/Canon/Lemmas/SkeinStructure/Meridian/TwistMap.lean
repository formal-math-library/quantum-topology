/-
Twists of the solid torus along a meridian disc.
-/
import Canon.Homfly.SolidTorusSkein
import Canon.Lemmas.SkeinStructure.SolidTorus.CollarAction
import Canon.Lemmas.Torus.Automorphism
import Canon.Lemmas.Homfly.FramedSkein.BoundaryAction

/-!
# Twists of the solid torus

Turning the disc over the angle `θ` of the solid torus by the angle `-j θ` is a diffeomorphism of
the solid torus.  On the skein it commutes with gluing onto the boundary up to the map of the
torus given by the matrix `!![1, 0; j, 1]`.

## Main definitions

* `SkeinStructure.Meridian.twistMatrix j`: the matrix of the twist on the boundary.
* `SkeinStructure.Meridian.twistMap j`: the twist.
* `SkeinStructure.Meridian.annulusTwist a z δ j`: the map of skeins it induces.

## Main results

* `SkeinStructure.Meridian.annulusTwist_boundaryAction`: twists and gluing onto the boundary.
-/

noncomputable section

namespace SkeinStructure.Meridian

open Homfly Skein Set Matrix
open scoped Manifold ContDiff

/-- The matrix of the twist with `j` turns on the boundary torus. -/
def twistMatrix (j : ℤ) : SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 0; j, 1], by simp [Matrix.det_fin_two]⟩

/-- The twist with `j` turns: over the point `l` of the circle the disc, with the coordinates
(across the annulus, height), is turned by `l ^ (-j)`. -/
def twistMap (j : ℤ) (x : (Circle × ℝ) × ℝ) : (Circle × ℝ) × ℝ :=
  ((x.1.1, ((x.1.1 ^ (-j) : Circle) : ℂ).re * x.1.2 - ((x.1.1 ^ (-j) : Circle) : ℂ).im * x.2),
    ((x.1.1 ^ (-j) : Circle) : ℂ).im * x.1.2 + ((x.1.1 ^ (-j) : Circle) : ℂ).re * x.2)

/-- Twists compose by adding their numbers of turns. -/
theorem twistMap_twistMap (j k : ℤ) (x : (Circle × ℝ) × ℝ) :
    twistMap j (twistMap k x) = twistMap (j + k) x := by
  have h : ((x.1.1 ^ (-(j + k)) : Circle) : ℂ) =
      ((x.1.1 ^ (-j) : Circle) : ℂ) * ((x.1.1 ^ (-k) : Circle) : ℂ) := by
    rw [← Circle.coe_mul, ← _root_.zpow_add, neg_add]
  simp only [twistMap, h, Complex.mul_re, Complex.mul_im]
  exact Prod.ext (Prod.ext rfl (by ring)) (by ring)

/-- The twist without turns is the identity. -/
theorem twistMap_zero : twistMap 0 = id := by
  funext x
  simp [twistMap]

/-- The twist is injective. -/
theorem injective_twistMap (j : ℤ) : Function.Injective (twistMap j) :=
  Function.LeftInverse.injective (g := twistMap (-j)) fun x => by
    rw [twistMap_twistMap, neg_add_cancel, twistMap_zero, id]

/-- The twist is smooth. -/
theorem contMDiff_twistMap (j : ℤ) :
    ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (twistMap j) := by
  have hl : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      fun x : (Circle × ℝ) × ℝ => ((x.1.1 ^ (-j) : Circle) : ℂ) :=
    PlanarDomain.contMDiff_coe_circle.comp
      ((Torus.contMDiff_circle_zpow (-j)).comp (contMDiff_fst.comp contMDiff_fst))
  have hre := Complex.reCLM.contDiff.contMDiff.comp hl
  have him := Complex.imCLM.contDiff.contMDiff.comp hl
  exact ((contMDiff_fst.comp contMDiff_fst).prodMk
    ((hre.mul (contMDiff_snd.comp contMDiff_fst)).sub (him.mul contMDiff_snd))).prodMk
    ((him.mul (contMDiff_snd.comp contMDiff_fst)).add (hre.mul contMDiff_snd))

/-- The twist preserves the orientation. -/
theorem preserves_twistMap (j : ℤ) :
    (thickenedOrientation annulusOrientation).Preserves (thickenedOrientation annulusOrientation)
      (twistMap j) := by
  intro x
  obtain ⟨q, rfl⟩ := (Lens.hasSmoothSections_solidCover (one_ne_zero (α := ℝ))).surjective x
  set G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p =>
    !₂[p 0, Real.cos (j * p 0) * p 1 + Real.sin (j * p 0) * p 2,
      -Real.sin (j * p 0) * p 1 + Real.cos (j * p 0) * p 2] with hGdef
  have hfun : twistMap j ∘ Lens.solidCover 1 = Lens.solidCover 1 ∘ G := by
    funext p
    have hl : ((Circle.exp (p 0) ^ (-j) : Circle) : ℂ) =
        Complex.exp (((-(j * p 0) : ℝ) : ℂ) * Complex.I) := by
      rw [Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_int_mul]
      push_cast
      ring_nf
    simp only [Function.comp_apply, Lens.solidCover_apply, twistMap, hGdef, one_mul, hl,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp
  have hc : ∀ i : Fin 3, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => x i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have ha := (hc 0).const_mul (j : ℝ)
  have h1 := (ha.cos.mul (hc 1)).add (ha.sin.mul (hc 2))
  have h2 := (ha.sin.neg.mul (hc 1)).add (ha.cos.mul (hc 2))
  set P : Fin 3 → (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := fun i => EuclideanSpace.proj i with hP
  set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![P 0,
        Real.cos (j * q 0) • P 1 + q 1 • -Real.sin (j * q 0) • (j : ℝ) • P 0 +
          (Real.sin (j * q 0) • P 2 + q 2 • Real.cos (j * q 0) • (j : ℝ) • P 0),
        -Real.sin (j * q 0) • P 1 + q 1 • -(Real.cos (j * q 0) • (j : ℝ) • P 0) +
          (Real.cos (j * q 0) • P 2 + q 2 • -Real.sin (j * q 0) • (j : ℝ) • P 0)]) with hD
  have hd : HasFDerivAt G D q := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
    intro i
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · exact (hc 0).congr_fderiv (by ext w; simp [hD, hP])
    · exact h1.congr_fderiv (by ext w; simp [hD, hP])
    · exact h2.congr_fderiv (by ext w; simp [hD, hP])
  have hdet : 0 < (fderiv ℝ G q).det := by
    rw [hd.fderiv, ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, hD, hP]
    nlinarith [Real.sin_sq_add_cos_sq ((j : ℝ) * q 0)]
  have hsolid := Lens.contMDiff_solidCover 1
  refine Manifold.Orientation.PreservesAt.of_comp_right
    (Lens.preserves_solidCover one_pos q) ?_ ((contMDiff_twistMap j).mdifferentiableAt (by simp))
    (hsolid.mdifferentiableAt (by simp))
  rw [hfun]
  exact Manifold.Orientation.PreservesAt.comp (Lens.preserves_solidCover one_pos _)
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ hdet)
    (hsolid.mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt

/-- On the shell the twist is the map of the torus. -/
theorem twistMap_shell (j : ℤ) (x : (Circle × Circle) × ℝ) :
    twistMap j (Lens.shell x) =
      Lens.shell (TorusPlacement.thickMatrix (twistMatrix j) x) := by
  simp only [twistMap, Lens.shell, TorusPlacement.thickMatrix, twistMatrix, of_apply, cons_val',
    cons_val_zero, cons_val_one, zpow_one, zpow_zero, mul_one, cons_val_fin_one]
  have h : ((x.1.1 ^ (-j) : Circle) : ℂ) = starRingEnd ℂ ((x.1.1 ^ j : Circle) : ℂ) := by
    rw [_root_.zpow_neg, Circle.coe_inv_eq_conj]
  simp only [h, Circle.coe_mul, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im]
  exact Prod.ext (Prod.ext rfl (by ring)) (by ring)

/-- The twist commutes with the shrinking along the shell. -/
theorem twistMap_shrink_shell (j : ℤ) (x : (Circle × ℝ) × ℝ) :
    twistMap j (Collar.shrink Lens.shell x) = Collar.shrink Lens.shell (twistMap j x) := by
  unfold Collar.shrink
  by_cases h : x ∈ range Lens.shell
  · obtain ⟨p, rfl⟩ := h
    rw [Collar.push_apply Lens.injective_shell, twistMap_shell, twistMap_shell,
      Collar.push_apply Lens.injective_shell]
    rfl
  · have h' : twistMap j x ∉ range Lens.shell := by
      rw [Lens.range_shell] at h ⊢
      simp only [mem_ofPred_eq, ne_eq, not_not, Prod.mk.injEq] at h ⊢
      simp [twistMap, h.1, h.2]
    rw [Collar.push_of_notMem_range h, Collar.push_of_notMem_range h']

variable {R : Type*} [CommRing R] (a z δ : R)

/-- The map of the skein of the solid torus induced by the twist with `j` turns. -/
def annulusTwist (j : ℤ) :
    FramedSkeinAlgebra annulusOrientation a z δ →ₗ[R] FramedSkeinAlgebra annulusOrientation a z δ :=
  FramedSkein.map (o := thickenedOrientation annulusOrientation)
    (o' := thickenedOrientation annulusOrientation) (j := twistMap j) a z δ
    (contMDiff_twistMap j) (injective_twistMap j) (preserves_twistMap j)

/-- **The twist and gluing onto the boundary.** -/
theorem annulusTwist_collarAction (j : ℤ)
    (x : FramedSkeinAlgebra Surface.torusOrientation a z δ)
    (c : FramedSkeinAlgebra annulusOrientation a z δ) :
    annulusTwist a z δ j (FramedSkein.collarAction a z δ Lens.isCollarOfEnd_shell x c) =
      FramedSkein.collarAction a z δ Lens.isCollarOfEnd_shell
        (TorusAlgebra.mappingClassMap a z δ (twistMatrix j) x) (annulusTwist a z δ j c) := by
  set A := FramedSkein.collarAction a z δ Lens.isCollarOfEnd_shell with hA
  suffices key : A.compr₂ (annulusTwist a z δ j) =
      A.compl₁₂ (TorusAlgebra.mappingClassMap a z δ (twistMatrix j)) (annulusTwist a z δ j) from
    LinearMap.congr_fun (LinearMap.congr_fun key x) c
  refine FramedSkein.hom_ext fun n b hb => FramedSkein.hom_ext fun n' b' hb' => ?_
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, hA, annulusTwist,
    TorusAlgebra.mappingClassMap, FramedSkein.map_mk]
  obtain ⟨_, h₁⟩ := collarAction_mk a z δ Lens.isCollarOfEnd_shell hb hb'
  obtain ⟨_, h₂⟩ := collarAction_mk a z δ Lens.isCollarOfEnd_shell
    (hb.comp_of_preserves (TorusPlacement.contMDiff_thickMatrix (twistMatrix j))
      (TorusPlacement.injective_thickMatrix _) (TorusPlacement.preserves_thickMatrix _))
    (hb'.comp_of_preserves (contMDiff_twistMap j) (injective_twistMap j) (preserves_twistMap j))
  rw [h₁, h₂, FramedSkein.map_mk]
  congr 1
  funext i p
  induction i using Fin.addCases with
  | left i => simp [Collar.outer, twistMap_shell, TorusPlacement.thickMatrix]
  | right i => simp [twistMap_shrink_shell]

/-- The twist and the action of the torus on the solid torus. -/
theorem annulusTwist_boundaryAction {K : Type*} [Field K] (v s : Kˣ) (j : ℤ)
    (x : TorusAlgebra v s) (c : FramedAnnulus.AnnulusAlgebra v s) :
    annulusTwist _ _ _ j (FramedAnnulus.boundaryAction v s x c) =
      FramedAnnulus.boundaryAction v s
        (TorusAlgebra.mappingClassMap _ _ _ (twistMatrix j) x) (annulusTwist _ _ _ j c) := by
  rw [FramedAnnulus.boundaryAction_eq_collarAction]
  exact annulusTwist_collarAction _ _ _ j x c

end SkeinStructure.Meridian
