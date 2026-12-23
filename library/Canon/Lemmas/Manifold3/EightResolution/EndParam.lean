/-
Flow coordinates on the planes of the resolution.
-/
import Canon.Lemmas.Manifold3.EightResolution.BaseStage
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Inversion
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Flow coordinates on the planes of the resolution

On the plane at the free end of an arm of length `m` the flow multiplies `a` by `exp (-m u)` and
`b` by `exp ((m + 1) u)`.  Away from `b = 0` it has the coordinates `(u, c, θ)` with
`a = exp (-m u) c` and `b = exp ((m + 1) u + i θ)`, in which it translates `u`.  The orientation
of the `(c, θ)`-space is fixed so that, behind the flow direction, it gives the complex
orientation for every `m`.

## Main definitions and results

* `Manifold3.EightResolution.endParam`: the flow coordinates.
* `Manifold3.EightResolution.sectionOrientation`: the orientation of `(c, θ)`-space.
* `Manifold3.EightResolution.isLocalDiffeomorph_endParam`,
  `Manifold3.EightResolution.preserves_endParam`.
* `Manifold3.EightResolution.shear`, with `isLocalDiffeomorphAt_shear` and `preservesAt_shear`:
  a shift of `u` by a function of `(c, θ)`.
-/

open Set Topology Filter Function Module Complex
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

namespace EightResolution

/-- The complex number made of the first two coordinates. -/
def planeCoord : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight Complex.I

/-- The complex number made of the first two coordinates, written out. -/
theorem planeCoord_apply (v : EuclideanSpace ℝ (Fin 3)) :
    planeCoord v = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I := by
  simp [planeCoord, Complex.real_smul]

/-- The point with given plane coordinate and angle. -/
def sectionPoint (c : ℂ) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[c.re, c.im, θ]

/-- The plane coordinate of a point so given. -/
@[simp]
theorem planeCoord_sectionPoint (c : ℂ) (θ : ℝ) : planeCoord (sectionPoint c θ) = c := by
  simp [planeCoord_apply, sectionPoint]

/-- The angle of a point so given. -/
@[simp]
theorem sectionPoint_two (c : ℂ) (θ : ℝ) : sectionPoint c θ 2 = θ := by
  simp [sectionPoint]

/-- The logarithm of `b` in flow coordinates. -/
def logCoord (m : ℕ) : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  (((m : ℝ) + 1) • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).smulRight (1 : ℂ) +
    ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))).smulRight Complex.I

/-- The logarithm of `b`, written out. -/
theorem logCoord_apply (m : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    logCoord m p = ((((m : ℝ) + 1) * p.1 : ℝ) : ℂ) + (p.2 2 : ℂ) * Complex.I := by
  simp [logCoord, Complex.real_smul]

/-- The flow coordinates `(u, c, θ)` of the plane of an arm of length `m`. -/
def endParam (m : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) : ℂ × ℂ :=
  (Real.exp (-(m : ℝ) * p.1) • planeCoord p.2, Complex.exp (logCoord m p))

/-- The flow translates `u`. -/
theorem scale_endParam (m : ℕ) (u : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    scale (-(m : ℤ)) (m + 1) u (endParam m (0, v)) = endParam m (u, v) := by
  simp only [scale, endParam, logCoord_apply, Complex.real_smul, Int.cast_neg, Int.cast_natCast,
    Int.cast_add, Int.cast_one, mul_zero, Real.exp_zero, Complex.ofReal_one, Complex.ofReal_zero,
    one_mul, zero_add, Prod.mk.injEq, true_and]
  rw [Complex.ofReal_exp, ← Complex.exp_add]

/-- The flow coordinates are smooth. -/
theorem contDiff_endParam (m : ℕ) : ContDiff ℝ ∞ (endParam m) := by
  refine ContDiff.prodMk ?_ ?_
  · exact ((contDiff_const.mul contDiff_fst).exp).smul (planeCoord.contDiff.comp contDiff_snd)
  · exact (logCoord m).contDiff.cexp

/-- The differential of the flow coordinates. -/
def endParamDeriv (m : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ :=
  (Real.exp (-(m : ℝ) * p.1) •
      planeCoord.comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))) +
    (Real.exp (-(m : ℝ) * p.1) •
      ((-(m : ℝ)) • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3)))).smulRight
        (planeCoord p.2)).prod
    (Complex.exp (logCoord m p) • logCoord m)

/-- The flow coordinates have the stated differential. -/
theorem hasFDerivAt_endParam (m : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (endParam m) (endParamDeriv m p) p := by
  refine HasFDerivAt.prodMk ?_ ?_
  · exact ((hasFDerivAt_fst.const_mul (-(m : ℝ))).exp).smul
      (planeCoord.hasFDerivAt.comp p hasFDerivAt_snd)
  · exact (logCoord m).hasFDerivAt.cexp

/-- The differential of the flow coordinates is bijective. -/
theorem bijective_endParamDeriv (m : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    Bijective (endParamDeriv m p) := by
  have hinj : Injective (endParamDeriv m p).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hv
    have h3 : logCoord m v = 0 := (mul_eq_zero.1 h2).resolve_left (Complex.exp_ne_zero _)
    rw [logCoord_apply, Complex.ext_iff] at h3
    simp at h3
    have hu : v.1 = 0 := h3.1.resolve_left (by positivity)
    have hc : planeCoord v.2 = 0 := by
      simp [hu] at h1
      exact h1
    rw [planeCoord_apply, Complex.ext_iff] at hc
    simp at hc
    refine Prod.ext hu (PiLp.ext fun i => ?_)
    fin_cases i
    · exact hc.1
    · exact hc.2
    · exact h3.2
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
  simp [Module.finrank_prod, finrank_self, Complex.finrank_real_complex]

/-- A map of `ℝ × ℝ³` into a vector space that is smooth at a point is smooth there as a map of
manifolds. -/
theorem contMDiffAt_of_contDiffAt_prod {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ × EuclideanSpace ℝ (Fin 3) → F} {p : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hg : ContDiffAt ℝ ∞ g p) : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F) ∞ g p := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact hg.contMDiffAt

/-- A differential of a map of `ℝ × ℝ³` into a vector space is a differential of a map of
manifolds. -/
theorem hasMFDerivAt_of_hasFDerivAt_prod {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ × EuclideanSpace ℝ (Fin 3) → F} {p : ℝ × EuclideanSpace ℝ (Fin 3)}
    {g' : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] F} (hg : HasFDerivAt g g' p) :
    HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F) g p g' := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact hasMFDerivAt_iff_hasFDerivAt.2 hg

/-- The flow coordinates as a map to the plane. -/
def planeParam (m : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) : Plane := Plane.mk (endParam m p)

/-- The flow coordinates are a smooth map to the plane. -/
theorem contMDiff_planeParam (m : ℕ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ (planeParam m) :=
  Plane.contMDiff_mk.comp fun _ =>
    contMDiffAt_of_contDiffAt_prod (contDiff_endParam m).contDiffAt

/-- The differential of the flow coordinates as a map of manifolds. -/
theorem hasMFDerivAt_endParam (m : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ × ℂ) (endParam m) p (endParamDeriv m p) :=
  hasMFDerivAt_of_hasFDerivAt_prod (hasFDerivAt_endParam m p)

/-- The flow coordinates are a local diffeomorphism into `ℂ²`. -/
theorem isLocalDiffeomorph_endParam (m : ℕ) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ (planeParam m) := fun p => by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun q => (contMDiff_planeParam m q)) ?_
  have hd := (hasMFDerivAt_endParam m p)
  have hmk : Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) Plane.mk (endParam m p)) :=
    (Plane.diffeomorph.symm.mfderivToContinuousLinearEquiv (by simp) (endParam m p)).bijective
  change Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) (Plane.mk ∘ endParam m) p)
  rw [mfderiv_comp p ((Plane.contMDiff_mk _).mdifferentiableAt (by simp)) hd.mdifferentiableAt,
    hd.mfderiv]
  exact hmk.comp (bijective_endParamDeriv m p)

/-- Two maps with the same value and differential at a point preserve orientation alike there. -/
theorem preservesAt_congr_of_mfderiv_eq {E E' H H' : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {M N : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J 1 N] {o : Manifold.Orientation I M}
    {o' : Manifold.Orientation J N} {f g : M → N} {x : M} (h : o.PreservesAt o' g x)
    (hx : f x = g x) (hd : ∀ v : E, (show E' from mfderiv I J f x v) = mfderiv I J g x v) :
    o.PreservesAt o' f x := by
  obtain ⟨A, hA, hAo⟩ := h
  refine ⟨A, fun v => (hA v).trans (hd v).symm, ?_⟩
  rw [hx]
  exact hAo

/-- A self-map whose differential has positive determinant preserves an orientation that is the
same at the point and at its image. -/
theorem preservesAt_of_det_pos {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    {f : M → M} {x : M} (T : E ≃ₗ[ℝ] E) (hT : ∀ v : E, T v = (show E from mfderiv I I f x v))
    (hdet : 0 < LinearMap.det (T : E →ₗ[ℝ] E))
    (ho : (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from o.toFun (f x)) = o.toFun x) :
    o.PreservesAt o f x := by
  refine ⟨T, hT, ?_⟩
  have h := (_root_.Orientation.map_eq_iff_det_pos
    (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from o.toFun x) T
    (Fintype.card_fin _)).2 hdet
  refine (Manifold.Orientation.reindex_finCongr_self (V := E) _ _).trans ?_
  exact h.trans ho.symm

/-- An orientation of `(c, θ)`-space for which the flow coordinates at length `0` are positive at
the origin exists. -/
theorem exists_sectionOrientation :
    ∃ o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
      (Manifold.lineOrientation.prod (Manifold.Orientation.ofModel (𝓡 3) o)).PreservesAt
        Plane.orientation (planeParam 0) 0 := by
  have hbij : Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) (planeParam 0) 0) :=
    (isLocalDiffeomorph_endParam 0 0).bijective_mfderiv (by simp)
  set o₀ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) := (Module.finBasis ℝ _).orientation with ho₀
  rcases Manifold.Orientation.preservesAt_or_neg
    (Manifold.lineOrientation.prod (Manifold.Orientation.ofModel (𝓡 3) o₀))
    Plane.orientation hbij with h | h
  · exact ⟨o₀, h⟩
  · refine ⟨-o₀, ?_⟩
    have h' : (Manifold.lineOrientation.prod
        (-Manifold.Orientation.ofModel (𝓡 3) o₀)).PreservesAt Plane.orientation (planeParam 0) 0 := by
      rw [Manifold.Orientation.prod_neg]
      exact Manifold.Orientation.preservesAt_neg_left_iff.2 h
    exact h'

/-- The orientation of `(c, θ)`-space as a real vector space. -/
def sectionVectorOrientation :=
  Classical.choose exists_sectionOrientation

/-- The orientation of `(c, θ)`-space. -/
def sectionOrientation : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  Manifold.Orientation.ofModel (𝓡 3) sectionVectorOrientation

/-- The flow coordinates preserve orientation, for every length. -/
theorem preserves_endParam (m : ℕ) :
    (Manifold.lineOrientation.prod sectionOrientation).Preserves Plane.orientation
      (planeParam m) := by
  intro p
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
    (by simp) isPreconnected_univ (fun x _ => isLocalDiffeomorph_endParam m x)
    (mem_univ (0 : ℝ × EuclideanSpace ℝ (Fin 3))) ?_ (mem_univ p)
  -- at the origin the differential is that of the flow coordinates at length `0` after
  -- multiplying `u` by `m + 1`
  let g : ℝ → ℝ := fun u => ((m : ℝ) + 1) * u
  have hg : HasDerivAt g ((m : ℝ) + 1) 0 := by
    simpa [g] using (hasDerivAt_id (0 : ℝ)).const_mul ((m : ℝ) + 1)
  have hS : (Manifold.lineOrientation.prod sectionOrientation).PreservesAt
      (Manifold.lineOrientation.prod sectionOrientation) (Prod.map g id)
      (0 : ℝ × EuclideanSpace ℝ (Fin 3)) :=
    Manifold.Orientation.PreservesAt.prodMap
      (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos hg (by positivity) _)
      (Manifold.Orientation.preservesAt_id _ _) hg.differentiableAt.mdifferentiableAt
      mdifferentiableAt_id
  have hS0 : Prod.map g id (0 : ℝ × EuclideanSpace ℝ (Fin 3)) = 0 := Prod.ext (mul_zero _) rfl
  have h0 : (Manifold.lineOrientation.prod sectionOrientation).PreservesAt Plane.orientation
      (planeParam 0) (Prod.map g id (0 : ℝ × EuclideanSpace ℝ (Fin 3))) := by
    rw [hS0]
    exact Classical.choose_spec exists_sectionOrientation
  have hgd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (Prod.map g id)
      (0 : ℝ × EuclideanSpace ℝ (Fin 3)) :=
    hg.differentiableAt.mdifferentiableAt.prodMap mdifferentiableAt_id
  refine preservesAt_congr_of_mfderiv_eq (h0.comp hS
    ((contMDiff_planeParam 0 _).mdifferentiableAt (by simp)) hgd) ?_ fun v => ?_
  · simp [planeParam, endParam, g, Prod.map, logCoord_apply]
  · have key : endParamDeriv m (0 : ℝ × EuclideanSpace ℝ (Fin 3)) =
        (endParamDeriv 0 (0 : ℝ × EuclideanSpace ℝ (Fin 3))).comp
          ((((m : ℝ) + 1) • ContinuousLinearMap.id ℝ ℝ).prodMap
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) := by
      refine ContinuousLinearMap.ext fun w => ?_
      simp [endParamDeriv, planeCoord_apply, logCoord_apply]
    have hgm : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (Prod.map g id)
        (0 : ℝ × EuclideanSpace ℝ (Fin 3))
        ((((m : ℝ) + 1) • ContinuousLinearMap.id ℝ ℝ).prodMap
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      refine hasMFDerivAt_iff_hasFDerivAt.2 ?_
      have h1 : HasFDerivAt g (((m : ℝ) + 1) • ContinuousLinearMap.id ℝ ℝ) 0 :=
        (hasFDerivAt_id (0 : ℝ)).const_mul ((m : ℝ) + 1)
      exact (h1.comp (0 : ℝ × EuclideanSpace ℝ (Fin 3)) hasFDerivAt_fst).prodMk hasFDerivAt_snd
    have hL := (hasMFDerivAt_endParam m (0 : ℝ × EuclideanSpace ℝ (Fin 3)))
    have hR := hasMFDerivAt_endParam 0 (Prod.map g id (0 : ℝ × EuclideanSpace ℝ (Fin 3)))
    have hmkd : ∀ w : ℂ × ℂ, MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) Plane.mk w :=
      fun w => (Plane.contMDiff_mk w).mdifferentiableAt (by simp)
    have hv : endParam m (0 : ℝ × EuclideanSpace ℝ (Fin 3)) =
        (endParam 0 ∘ Prod.map g id) (0 : ℝ × EuclideanSpace ℝ (Fin 3)) := by
      simp [endParam, g, Prod.map, logCoord_apply]
    change mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) (Plane.mk ∘ endParam m) 0 v =
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) (Plane.mk ∘ (endParam 0 ∘ Prod.map g id)) 0 v
    rw [mfderiv_comp _ (hmkd _) hL.mdifferentiableAt,
      mfderiv_comp _ (hmkd _) (hR.comp _ hgm).mdifferentiableAt, hL.mfderiv,
      (hR.comp _ hgm).mfderiv, hv, key]
    rw [show endParamDeriv 0 (Prod.map g id (0 : ℝ × EuclideanSpace ℝ (Fin 3))) =
      endParamDeriv 0 0 from congrArg (endParamDeriv 0) hS0]
    rfl

/-- The shift of `u` by a function of `(c, θ)`. -/
def shear (h : EuclideanSpace ℝ (Fin 3) → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    ℝ × EuclideanSpace ℝ (Fin 3) :=
  (p.1 + h p.2, p.2)

/-- The differential of a shift. -/
def shearDeriv (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :
    (ℝ × EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ] (ℝ × EuclideanSpace ℝ (Fin 3)) where
  toFun v := (v.1 + L v.2, v.2)
  invFun v := (v.1 - L v.2, v.2)
  map_add' v w := by ext <;> simp; ring
  map_smul' c v := by ext <;> simp; ring
  left_inv v := by simp
  right_inv v := by simp

/-- The determinant of the differential of a shift is `1`. -/
theorem det_shearDeriv (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :
    LinearMap.det ((shearDeriv L) :
      ℝ × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)) = 1 := by
  set b := (Basis.singleton (Fin 1) ℝ).prod (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, ← Matrix.fromBlocks_toBlocks (LinearMap.toMatrix b b _)]
  have h21 : (LinearMap.toMatrix b b ((shearDeriv L) :
      ℝ × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 3))).toBlocks₂₁ = 0 := by
    ext i j
    simp [Matrix.toBlocks₂₁, LinearMap.toMatrix_apply, b, shearDeriv]
  have h11 : (LinearMap.toMatrix b b ((shearDeriv L) :
      ℝ × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 3))).toBlocks₁₁ = 1 := by
    ext i j
    simp [Matrix.toBlocks₁₁, LinearMap.toMatrix_apply, b, shearDeriv, Matrix.one_apply,
      Subsingleton.elim i j]
  have h22 : (LinearMap.toMatrix b b ((shearDeriv L) :
      ℝ × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 3))).toBlocks₂₂ = 1 := by
    ext i j
    simp [Matrix.toBlocks₂₂, LinearMap.toMatrix_apply, b, shearDeriv, Matrix.one_apply,
      PiLp.single_apply]
  rw [h21, h11, h22, Matrix.det_fromBlocks_zero₂₁]
  simp

variable {h : EuclideanSpace ℝ (Fin 3) → ℝ} {p : ℝ × EuclideanSpace ℝ (Fin 3)}

/-- The differential of a shift by a smooth function. -/
theorem mfderiv_shear (hh : ContDiffAt ℝ ∞ h p.2) (v : ℝ × EuclideanSpace ℝ (Fin 3)) :
    (show ℝ × EuclideanSpace ℝ (Fin 3) from
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (shear h) p v) =
      shearDeriv (fderiv ℝ h p.2) v := by
  have h1 : HasFDerivAt (shear h)
      ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3)) +
        (fderiv ℝ h p.2).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))).prod
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))) p :=
    (hasFDerivAt_fst.add ((hh.differentiableAt (by simp)).hasFDerivAt.comp p
      hasFDerivAt_snd)).prodMk hasFDerivAt_snd
  have h2 : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (shear h) p =
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3)) +
        (fderiv ℝ h p.2).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))).prod
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))) := by
    refine HasMFDerivAt.mfderiv ?_
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hasMFDerivAt_iff_hasFDerivAt.2 h1
  rw [h2]
  rfl

/-- A shift by a function smooth near the point is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_shear (hh : ∀ᶠ w in 𝓝 p.2, ContDiffAt ℝ ∞ h w) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (shear h) p := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [continuousAt_snd.eventually hh] with q hq
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact ((contDiffAt_fst.add (hq.comp q contDiffAt_snd)).prodMk contDiffAt_snd).contMDiffAt
  · have e : (fun v : ℝ × EuclideanSpace ℝ (Fin 3) => (show ℝ × EuclideanSpace ℝ (Fin 3) from
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (shear h) p v)) =
        shearDeriv (fderiv ℝ h p.2) := funext (mfderiv_shear hh.self_of_nhds)
    show Bijective (fun v : ℝ × EuclideanSpace ℝ (Fin 3) => (show ℝ × EuclideanSpace ℝ (Fin 3) from
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (shear h) p v))
    rw [e]
    exact (shearDeriv (fderiv ℝ h p.2)).bijective

/-- A shift by a function smooth at the point preserves orientation. -/
theorem preservesAt_shear (hh : ContDiffAt ℝ ∞ h p.2) :
    (Manifold.lineOrientation.prod sectionOrientation).PreservesAt
      (Manifold.lineOrientation.prod sectionOrientation) (shear h) p :=
  preservesAt_of_det_pos _ (shearDeriv (fderiv ℝ h p.2)) (fun v => (mfderiv_shear hh v).symm)
    (by rw [det_shearDeriv]; exact one_pos) rfl

end EightResolution

end Manifold3
