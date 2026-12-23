/-
Open books of the three-sphere from a complex function turned by a flow of isometries.
-/
import Canon.Manifold3.Contact
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.Knot.HopfOpenBook
import Canon.Lemmas.Knot.TubeShrink
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold3.CircleFlow
import Canon.Lemmas.Manifold3.OrientedSurgery

/-!
# Open books of the three-sphere

A smooth function `P` of four-space whose zero set on the sphere is a link, which positive tubes
turn into the disc coordinate and which a flow of isometries multiplies by `exp (is)`, gives the
open book whose angle is the direction of `P`.

* `Manifold3.SphereBook.isOpenBook_direction`: this is an open book.
* `Manifold3.SphereBook.isOpenBook_hopf`: the positive Hopf link with the direction of `z₁ z₂`.
* `Manifold3.SphereBook.isOpenBook_disc`: the great circle with disc pages, moved by an isometry.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace Manifold3.SphereBook

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Four-space. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The three-sphere. -/
abbrev S3 : Type := sphere (0 : E4) 1

variable {n : ℕ} {L : Knot.Link (𝓡 3) S3 n} (P : E4 → ℂ)

/-- The direction of a function at a point of the sphere. -/
def direction (x : S3) : ℂ := ((‖P x‖)⁻¹ : ℝ) • P x

variable {P}

/-- The direction is a unit complex number where the function is not zero. -/
theorem norm_direction {x : S3} (h : P x ≠ 0) : ‖direction P x‖ = 1 := by
  rw [direction, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

/-- The direction is smooth where the function is not zero. -/
theorem contMDiffAt_direction (hP : ContDiff ℝ ∞ P) {x : S3} (h : P x ≠ 0) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (direction P) x := by
  have h1 : ContDiffAt ℝ ∞ (fun y => ((‖P y‖)⁻¹ : ℝ) • P y) (x : E4) :=
    ((hP.contDiffAt.norm ℝ h).inv (norm_ne_zero_iff.2 h)).smul hP.contDiffAt
  exact h1.contMDiffAt.comp x (contMDiff_coe_sphere x)

/-- The direction of a function that a flow of isometries turns at unit speed has no critical
point where the function is not zero. -/
theorem mfderiv_direction_ne_zero (hP : ContDiff ℝ ∞ P) (T : ℝ → E4 → E4)
    (hT : ContDiff ℝ ∞ fun q : ℝ × E4 => T q.1 q.2) (hnorm : ∀ s y, ‖T s y‖ = ‖y‖)
    (h0 : ∀ y, T 0 y = y) (hPT : ∀ s y, P (T s y) = (Circle.exp s : ℂ) * P y)
    {x : S3} (hx : P x ≠ 0) : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (direction P) x ≠ 0 := by
  intro hd
  let F : ℝ → S3 → S3 := fun s x => ⟨T s x, by
    rw [mem_sphere_zero_iff_norm, hnorm, mem_sphere_zero_iff_norm.1 x.2]⟩
  have hdir : ∀ s (x : S3), direction P (F s x) = (Circle.exp s : ℂ) * direction P x := by
    intro s x
    show ((‖P (T s x)‖)⁻¹ : ℝ) • P (T s x) = _
    rw [hPT, norm_mul, Circle.norm_coe, one_mul, direction, mul_smul_comm]
  have hF : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s => F s x :=
    (hT.comp (contDiff_id.prodMk contDiff_const)).contMDiff.codRestrict_sphere
      fun s => (F s x).2
  have hx0 : F 0 x = x := Subtype.ext (h0 x)
  have hdiff : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (direction P) (F 0 x) := by
    rw [hx0]
    exact (contMDiffAt_direction hP (hx)).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp (0 : ℝ) hdiff ((hF 0).mdifferentiableAt (by simp))
  have hcomp : direction P ∘ (fun s => F s x) =
      fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I) * direction P x := by
    funext s
    rw [Function.comp_apply, hdir, Circle.coe_exp]
  have hder : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I) * direction P x)
      (Complex.exp ((0 : ℝ) * Complex.I) * Complex.I * direction P x) 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).cexp.mul_const
      (direction P x) : HasDerivAt _ _ (0 : ℝ))
  rw [hcomp, mfderiv_eq_fderiv, hder.hasFDerivAt.fderiv] at h1
  have h2 := congrArg (fun A : ℝ →L[ℝ] ℂ => A 1) h1
  have h3 : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (direction P) (F 0 x)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => F s x) 0 (1 : ℝ)) = 0 := by
    generalize hv : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => F s x) 0 (1 : ℝ) = v
    revert v
    rw [hx0]
    intro v _
    rw [hd]
    rfl
  have h4 : Complex.exp ((0 : ℝ) * Complex.I) * Complex.I * direction P x = 0 :=
    (one_smul ℝ _).symm.trans (h2.trans h3)
  simp [← norm_eq_zero, norm_direction (hx)] at h4
  exact one_ne_zero (norm_one.symm.trans h4)

/-- The open book given by a function that a flow of isometries turns at unit speed. -/
theorem isOpenBook_direction (L : Knot.Link (𝓡 3) S3 n) (P : E4 → ℂ) (hP : ContDiff ℝ ∞ P)
    (hL : ∀ x : S3, P x = 0 ↔ x ∈ ⋃ i, range (L i))
    (T : ℝ → E4 → E4) (hT : ContDiff ℝ ∞ fun q : ℝ × E4 => T q.1 q.2)
    (hnorm : ∀ s y, ‖T s y‖ = ‖y‖) (h0 : ∀ y, T 0 y = y)
    (hadd : ∀ s t y, T s (T t y) = T (s + t) y)
    (hPT : ∀ s y, P (T s y) = (Circle.exp s : ℂ) * P y)
    (U : Knot.Tube L) (hU : U.PreservesOrientation (Manifold.sphereOrientation 3))
    (hangle : ∀ i t (w : ℂ), w ≠ 0 → ∃ c : ℝ, 0 < c ∧ P (U i (t, w)) = (c : ℂ) * w) :
    IsSupportingOpenBook.IsOpenBook (Manifold.sphereOrientation 3) L (direction P) := by
  have hne : ∀ x : S3, x ∉ ⋃ i, range (L i) → P x ≠ 0 := fun x hx h => hx ((hL x).1 h)
  let F : ℝ → S3 → S3 := fun s x => ⟨T s x, by
    rw [mem_sphere_zero_iff_norm, hnorm, mem_sphere_zero_iff_norm.1 x.2]⟩
  have hdir : ∀ s (x : S3), direction P (F s x) = (Circle.exp s : ℂ) * direction P x := by
    intro s x
    show ((‖P (T s x)‖)⁻¹ : ℝ) • P (T s x) = _
    rw [hPT, norm_mul, Circle.norm_coe, one_mul, direction, mul_smul_comm]
  refine ⟨fun x hx => ⟨contMDiffAt_direction hP (hne x hx), norm_direction (hne x hx),
    mfderiv_direction_ne_zero hP T hT hnorm h0 hPT (hne x hx)⟩, ?_, U, hU, fun i t w hw => ?_⟩
  · let X : Type := ↥((⋃ i, range (L i))ᶜ)
    let p : X → Circle := fun x =>
      ⟨direction P x.1, mem_sphere_zero_iff_norm.2 (norm_direction (hne x.1 x.2))⟩
    have hp : Continuous p := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x =>
      (contMDiffAt_direction hP (hne x.1 x.2)).continuousAt.comp
        continuous_subtype_val.continuousAt) _
    have hF' : ∀ s (x : X), F s x.1 ∈ (⋃ i, range (L i))ᶜ := fun s x h => by
      have := (hL _).2 h
      rw [show ((F s x.1 : S3) : E4) = T s x.1 from rfl, hPT] at this
      exact hne x.1 x.2 ((mul_eq_zero.1 this).resolve_left (Circle.coe_ne_zero _))
    refine ⟨p, fun x => rfl, isFiberBundle_of_flow p hp (fun s x => ⟨F s x.1, hF' s x⟩)
      (Continuous.subtype_mk (Continuous.subtype_mk (hT.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))) _) _)
      (fun x => Subtype.ext (Subtype.ext (h0 _))) (fun s t x => Subtype.ext (Subtype.ext
        (hadd _ _ _))) fun s x => Circle.ext ?_⟩
    exact hdir s x.1
  · obtain ⟨c, hc, h⟩ := hangle i t w hw
    rw [direction, h, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, Complex.real_smul]
    push_cast
    field_simp [Complex.ofReal_ne_zero.2 hc.ne']

/-- The exchange of the pairs of coordinates has positive determinant. -/
theorem det_swapPairs_pos :
    0 < LinearMap.det (Manifold.swapPairs.toLinearEquiv : E4 →ₗ[ℝ] E4) := by
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (Manifold.swapPairs.toLinearEquiv : E4 →ₗ[ℝ] E4) =
      !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, Manifold.swapPairs_apply]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- An isometry of positive determinant followed by a positive map from a model space is
positive. -/
theorem preserves_sphereDiffeomorph_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {o : Manifold.Orientation 𝓘(ℝ, E) E} (g : E4 ≃ₗᵢ[ℝ] E4)
    (hg : 0 < LinearMap.det (g.toLinearEquiv : E4 →ₗ[ℝ] E4)) {f : E → S3}
    (hf : o.Preserves (Manifold.sphereOrientation 3) f)
    (hd : MDifferentiable 𝓘(ℝ, E) (𝓡 3) f) :
    o.Preserves (Manifold.sphereOrientation 3) fun p => Manifold.sphereDiffeomorph (n := 3) g (f p) :=
  fun x => Manifold.Orientation.PreservesAt.comp
    ((Manifold.preserves_sphereEquiv_iff 3 g).2 hg (f x)) (hf x)
    (((Manifold.contMDiff_sphereEquiv (n := 3) g).mdifferentiable (by simp)) _) (hd x)

/-- A tube moved by a diffeomorphism. -/
def moveTube (U : Knot.Tube L) (D : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) : Knot.Tube (L.mapDiffeo D) where
  toFun i p := D (U i p)
  contMDiff' i := D.contMDiff.comp (U.contMDiff i)
  periodic' i t w := by rw [U.periodic]
  mfderiv_injective' i p := by
    have h := mfderiv_comp p ((D.contMDiff _).mdifferentiableAt (by simp))
      ((U.contMDiff i p).mdifferentiableAt (by simp))
    change Function.Injective (mfderiv _ _ (D ∘ U i) p)
    rw [h]
    exact (D.mfderivToContinuousLinearEquiv (by simp) _).injective.comp (U.mfderiv_injective i p)
  injective' i j s t w w' h := U.injective (D.injective h)
  core' i t := congrArg D (U.core i t)

/-- The diffeomorphism of the sphere given by an isometry. -/
def move (g : E4 ≃ₗᵢ[ℝ] E4) : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 where
  toEquiv := Manifold.sphereEquiv g
  contMDiff_toFun := (Manifold.contMDiff_sphereEquiv g).of_le le_top
  contMDiff_invFun := (Manifold.contMDiff_sphereEquiv g.symm).of_le le_top

/-- The second complex coordinate, read back along an isometry. -/
def discFun (g : E4 ≃ₗᵢ[ℝ] E4) (y : E4) : ℂ := Knot.OpenBook.z₂ (g.symm y)

/-- The rotation of both planes, conjugated by an isometry. -/
def turn (g : E4 ≃ₗᵢ[ℝ] E4) (a b s : ℝ) (y : E4) : E4 :=
  g (rotatePlanes (a * s) (b * s) (g.symm y))

/-- Conjugated rotations keep norms. -/
theorem norm_turn (g : E4 ≃ₗᵢ[ℝ] E4) (a b s : ℝ) (y : E4) : ‖turn g a b s y‖ = ‖y‖ := by
  simp [turn, norm_rotatePlanes]

/-- Conjugated rotations form a flow. -/
theorem turn_add (g : E4 ≃ₗᵢ[ℝ] E4) (a b s t : ℝ) (y : E4) :
    turn g a b s (turn g a b t y) = turn g a b (s + t) y := by
  simp [turn, rotatePlanes_add, mul_add]

/-- Conjugated rotations start at the identity. -/
theorem turn_zero (g : E4 ≃ₗᵢ[ℝ] E4) (a b : ℝ) (y : E4) : turn g a b 0 y = y := by
  simp [turn, rotatePlanes_zero]

/-- Conjugated rotations are smooth. -/
theorem contDiff_turn (g : E4 ≃ₗᵢ[ℝ] E4) (a b : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × E4 => turn g a b q.1 q.2 := by
  refine g.contDiff.comp ?_
  have hs : ContDiff ℝ ∞ fun q : ℝ × E4 => g.symm q.2 := g.symm.contDiff.comp contDiff_snd
  have hc := fun i : Fin 4 => (contDiff_euclidean.1 hs) i
  have := hc 0
  have := hc 1
  have := hc 2
  have := hc 3
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [rotatePlanes] <;> fun_prop

/-- A point with vanishing second coordinate lies on the great circle. -/
theorem mem_greatCircle_iff (x : S3) :
    x ∈ ⋃ i, range (Knot.SphereTube.greatCircle i) ↔ Knot.OpenBook.z₂ (x : E4) = 0 := by
  constructor
  · simp only [mem_iUnion, mem_range]
    rintro ⟨i, t, rfl⟩
    show Knot.OpenBook.z₂ (Knot.SphereTube.tubeFun 0 (t, 0)) = 0
    rw [Knot.SphereTube.tubeFun_zero]
    apply Complex.ext <;> simp
  · intro h
    have hn := Knot.OpenBook.sq_add_sq_of_mem_sphere x
    have h2 := congrArg Complex.re h
    have h3 := congrArg Complex.im h
    simp at h2 h3
    rw [h, norm_zero, Complex.sq_norm, Complex.normSq_apply] at hn
    simp at hn
    obtain ⟨t, hc, hs⟩ := Knot.HopfBook.exists_cos_sin (a := (x : E4) 0) (b := (x : E4) 1)
      (by linarith)
    refine mem_iUnion_of_mem 0 ⟨t, Subtype.ext ?_⟩
    show Knot.SphereTube.tubeFun 0 (t, 0) = (x : E4)
    rw [Knot.SphereTube.tubeFun_zero]
    ext j
    fin_cases j <;> simp [hc, hs, h2, h3]

/-- The complex coordinates of a point of a tube of the great circle. -/
theorem z_tubeFun (k : ℤ) (p : ℝ × ℂ) :
    Knot.OpenBook.z₁ (Knot.SphereTube.tubeFun k p) =
        ((Knot.SphereTube.rho p)⁻¹ : ℝ) * Complex.exp (p.1 * Complex.I) ∧
      Knot.OpenBook.z₂ (Knot.SphereTube.tubeFun k p) =
        ((Knot.SphereTube.rho p)⁻¹ : ℝ) * Knot.SphereTube.twist k p := by
  constructor <;> apply Complex.ext <;>
    simp [Knot.SphereTube.tubeFun, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The great circle with disc pages, moved by an isometry of positive determinant, is an open
book. -/
theorem isOpenBook_disc (g : E4 ≃ₗᵢ[ℝ] E4)
    (hg : 0 < LinearMap.det (g.toLinearEquiv : E4 →ₗ[ℝ] E4)) :
    IsSupportingOpenBook.IsOpenBook (Manifold.sphereOrientation 3)
      (Knot.SphereTube.greatCircle.mapDiffeo (move g)) (direction (discFun g)) :=
  isOpenBook_direction (Knot.SphereTube.greatCircle.mapDiffeo (move g)) (discFun g)
    (by
      have h := contDiff_euclidean.1 (g.symm.contDiff (n := ∞))
      exact (Complex.ofRealCLM.contDiff.comp (h 2)).add
        ((Complex.ofRealCLM.contDiff.comp (h 3)).mul contDiff_const))
    (fun x => by
      show Knot.OpenBook.z₂ (((move g).symm x : S3) : E4) = 0 ↔ _
      rw [← mem_greatCircle_iff]
      simp only [mem_iUnion, mem_range, Knot.Link.mapDiffeo_apply]
      refine exists_congr fun i => exists_congr fun t => ?_
      exact (move g).toEquiv.eq_symm_apply)
    (turn g 0 1) (contDiff_turn g 0 1) (norm_turn g 0 1) (turn_zero g 0 1) (turn_add g 0 1)
    (fun s y => by
      simp only [discFun, turn, LinearIsometryEquiv.symm_apply_apply]
      apply Complex.ext <;>
        simp [rotatePlanes, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im] <;> ring)
    (moveTube (Knot.SphereTube.tube 0) (move g))
    (fun i => preserves_sphereDiffeomorph_comp g hg
      (Knot.SphereTube.preserves_sphereOrientation 0 i)
      (((Knot.SphereTube.tube 0).contMDiff_self i).mdifferentiable (by simp)))
    fun i t w _ => ⟨(Knot.SphereTube.rho (t, w))⁻¹, inv_pos.2 (Knot.SphereTube.rho_pos _), by
      show Knot.OpenBook.z₂ (g.symm (g (Knot.SphereTube.tubeFun 0 (t, w)))) = _
      rw [LinearIsometryEquiv.symm_apply_apply, (z_tubeFun 0 (t, w)).2]
      simp [Knot.SphereTube.twist]⟩

/-- The change of the disc coordinate of a tube onto the open unit disc. -/
def shrinkMap (p : ℝ × ℂ) : ℝ × ℂ := (p.1, Knot.radialShrink 1 p.2)

/-- The change onto the unit disc is smooth. -/
theorem contDiff_shrinkMap : ContDiff ℝ ∞ shrinkMap :=
  contDiff_fst.prodMk
    (Knot.contDiff_radialShrink contDiff_const contDiff_snd fun _ => zero_le_one)

/-- A tube restricted to the open unit disc bundle and spread over all of it. -/
def shrinkTube (U : Knot.Tube L) : Knot.Tube L where
  toFun i := U i ∘ shrinkMap
  contMDiff' i := by
    have h := (U.contMDiff_self i).comp contDiff_shrinkMap.contMDiff
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
    exact h
  periodic' i t w := U.periodic i t _
  mfderiv_injective' i p := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    have hG : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) shrinkMap p :=
      (contDiff_shrinkMap.contMDiff p).mdifferentiableAt (by simp)
    rw [mfderiv_comp p ((U.contMDiff_self i _).mdifferentiableAt (by simp)) hG, mfderiv_eq_fderiv]
    exact (U.mfderiv_self_injective i _).comp
      (Knot.fderiv_prod_radialShrink_injective zero_le_one p)
  injective' i j s t w w' h := by
    obtain ⟨hij, hw, hk⟩ := U.injective h
    exact ⟨hij, Knot.radialShrink_injective zero_le_one hw, hk⟩
  core' i t := by
    show U i (t, Knot.radialShrink 1 0) = _
    rw [Knot.radialShrink_zero, U.core]

/-- Spreading the unit disc bundle keeps the orientation. -/
theorem preserves_shrinkTube (U : Knot.Tube L) (i : Fin n)
    {o : Manifold.Orientation (𝓡 3) S3} {w : _root_.Orientation ℝ (ℝ × ℂ)
      (Fin (Module.finrank ℝ (ℝ × ℂ)))}
    (h : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) w).Preserves o (U i)) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) w).Preserves o (shrinkTube U i) := by
  refine (shrinkTube U).preserves_of_preservesAt i (x₀ := (0, 0)) ?_
  have h0 : shrinkMap (0, 0) = (0, 0) := by simp [shrinkMap]
  have hd : HasFDerivAt shrinkMap (ContinuousLinearMap.id ℝ (ℝ × ℂ)) (0, 0) := by
    have h1 : HasFDerivAt (fun v : ℂ => (Real.sqrt (1 + 1 * Complex.normSq v))⁻¹ • v)
        (ContinuousLinearMap.id ℝ ℂ) 0 := by
      have hs : DifferentiableAt ℝ (fun v : ℂ => (Real.sqrt (1 + 1 * Complex.normSq v))⁻¹) 0 := by
        have h2 : DifferentiableAt ℝ (fun v : ℂ => 1 + 1 * Complex.normSq v) 0 :=
          (differentiableAt_const _).add ((differentiableAt_const _).mul
            (Knot.contDiff_normSq.differentiable (by simp) 0))
        exact (h2.sqrt (by simp)).inv (by simp)
      refine (hs.hasFDerivAt.smul (hasFDerivAt_id (0 : ℂ))).congr_fderiv ?_
      ext v <;> simp
    exact ((hasFDerivAt_id (0 : ℝ)).prodMap ((0 : ℝ), (0 : ℂ)) h1).congr_fderiv (by ext v <;> simp)
  refine Manifold.Orientation.PreservesAt.comp (o' := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) w)
    (f := shrinkMap) (g := U i) (h _) ?_ ((U.contMDiff_self i _).mdifferentiableAt (by simp))
    (hd.differentiableAt.mdifferentiableAt)
  refine ⟨LinearEquiv.refl ℝ (ℝ × ℂ), fun v => ?_, ?_⟩
  · show v = mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) shrinkMap (0, 0) v
    rw [hd.hasMFDerivAt.mfderiv]
    rfl
  · exact (congrArg _ (DFunLike.congr_fun
      (_root_.Orientation.map_refl (R := ℝ) (M := ℝ × ℂ) _) w)).trans
        (Manifold.Orientation.reindex_finCongr_self _ _)

/-- The tubes of the two circles of the positive Hopf link in which the angle is the product of
the complex coordinates. -/
def hopfTube : Knot.Tube (Knot.HopfBook.link 1) :=
  let T := shrinkTube (Knot.SphereTube.tube (-1))
  let T' := moveTube T (move Manifold.swapPairs)
  { toFun := fun i => if i = 0 then T 0 else T' 0
    contMDiff' := fun i => by
      fin_cases i
      · exact T.contMDiff 0
      · exact T'.contMDiff 0
    periodic' := fun i t w => by
      fin_cases i
      · exact T.periodic 0 t w
      · exact T'.periodic 0 t w
    mfderiv_injective' := fun i p => by
      fin_cases i
      · exact T.mfderiv_injective 0 p
      · exact T'.mfderiv_injective 0 p
    core' := fun i t => by
      apply Subtype.ext
      rw [Knot.HopfBook.link_apply]
      fin_cases i
      · show Knot.SphereTube.tubeFun (-1) (t, Knot.radialShrink 1 0) = _
        rw [Knot.radialShrink_zero, Knot.SphereTube.tubeFun_zero]
        simp [Knot.HopfBook.curve]
      · show Manifold.swapPairs (Knot.SphereTube.tubeFun (-1) (t, Knot.radialShrink 1 0)) = _
        rw [Knot.radialShrink_zero, Knot.SphereTube.tubeFun_zero, Manifold.swapPairs_apply]
        simp [Knot.HopfBook.curve]
    injective' := fun i j s t w w' h => by
      have hz : ∀ p q, Knot.SphereTube.tubeFun (-1) p =
          Manifold.swapPairs (Knot.SphereTube.tubeFun (-1) q) →
            ‖p.2‖ < 1 → ‖q.2‖ < 1 → False := by
        intro p q e hp1 hq1
        have e1 := congrArg (fun y => ‖Knot.OpenBook.z₁ y‖) e
        have e2 := congrArg (fun y => ‖Knot.OpenBook.z₂ y‖) e
        simp only [Knot.HopfBook.z_swapPairs, z_tubeFun, norm_mul, Complex.norm_real,
          Complex.norm_exp_ofReal_mul_I, Knot.SphereTube.norm_twist, mul_one,
          Real.norm_of_nonneg (inv_pos.2 (Knot.SphereTube.rho_pos _)).le] at e1 e2
        have hp := inv_pos.2 (Knot.SphereTube.rho_pos p)
        have hq := inv_pos.2 (Knot.SphereTube.rho_pos q)
        nlinarith [norm_nonneg p.2, norm_nonneg q.2]
      have hlt : ∀ v : ℂ, ‖Knot.radialShrink 1 v‖ < 1 := fun v => by
        have := Knot.mul_normSq_radialShrink_lt zero_le_one v
        rw [one_mul, Complex.normSq_eq_norm_sq] at this
        nlinarith [norm_nonneg (Knot.radialShrink 1 v)]
      fin_cases i <;> fin_cases j
      · exact ⟨rfl, (T.injective (i := 0) (j := 0) h).2⟩
      · exact (hz _ _ (congrArg Subtype.val h) (hlt w) (hlt w')).elim
      · exact (hz _ _ (congrArg Subtype.val h).symm (hlt w') (hlt w)).elim
      · exact ⟨rfl, (T'.injective (i := 0) (j := 0) h).2⟩ }

/-- The product of the complex coordinates. -/
def hopfFun (y : E4) : ℂ := Knot.OpenBook.z₁ y * Knot.OpenBook.z₂ y

/-- The positive Hopf link with annular pages is an open book. -/
theorem isOpenBook_hopf :
    IsSupportingOpenBook.IsOpenBook (Manifold.sphereOrientation 3) (Knot.HopfBook.link 1)
      (direction hopfFun) :=
  isOpenBook_direction (Knot.HopfBook.link 1) hopfFun
    (by
      have h : ∀ i : Fin 4, ContDiff ℝ ∞ fun y : E4 => ((y i : ℝ) : ℂ) := fun i =>
        Complex.ofRealCLM.contDiff.comp (contDiff_euclidean.1 contDiff_id i)
      exact ((h 0).add ((h 1).mul contDiff_const)).mul ((h 2).add ((h 3).mul contDiff_const)))
    (fun x => (Set.ext_iff.1 (Knot.HopfBook.carrier_link 1) x).symm)
    (turn (LinearIsometryEquiv.refl ℝ E4) 1 0) (contDiff_turn _ 1 0) (norm_turn _ 1 0)
    (turn_zero _ 1 0) (turn_add _ 1 0)
    (fun s y => by
      simp only [hopfFun, turn, LinearIsometryEquiv.coe_refl, id]
      rw [show (LinearIsometryEquiv.refl ℝ E4).symm y = y from rfl]
      apply Complex.ext <;>
        simp [rotatePlanes, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im] <;> ring)
    hopfTube
    (fun i => by
      fin_cases i
      · exact preserves_shrinkTube _ 0 (Knot.SphereTube.preserves_sphereOrientation (-1) 0)
      · exact preserves_sphereDiffeomorph_comp Manifold.swapPairs det_swapPairs_pos
          (preserves_shrinkTube _ 0 (Knot.SphereTube.preserves_sphereOrientation (-1) 0))
          (((shrinkTube (Knot.SphereTube.tube (-1))).contMDiff_self 0).mdifferentiable (by simp)))
    fun i t w _ => by
      let c := (Real.sqrt (1 + 1 * Complex.normSq w))⁻¹
      let r := (Knot.SphereTube.rho (t, Knot.radialShrink 1 w))⁻¹
      have hc : 0 < c := inv_pos.2 (Real.sqrt_pos.2 (by
        have := Complex.normSq_nonneg w; linarith))
      refine ⟨r * r * c, mul_pos (mul_pos (inv_pos.2 (Knot.SphereTube.rho_pos _))
        (inv_pos.2 (Knot.SphereTube.rho_pos _))) hc, ?_⟩
      have key : hopfFun (Knot.SphereTube.tubeFun (-1) (t, Knot.radialShrink 1 w)) =
          ((r * r * c : ℝ) : ℂ) * w := by
        have he : Complex.exp ((t : ℂ) * Complex.I) *
            Complex.exp (((-1 : ℤ) : ℂ) * (t : ℂ) * Complex.I) = 1 := by
          rw [← Complex.exp_add, show (t : ℂ) * Complex.I + ((-1 : ℤ) : ℂ) * (t : ℂ) * Complex.I =
            0 by push_cast; ring, Complex.exp_zero]
        rw [hopfFun, (z_tubeFun _ _).1, (z_tubeFun _ _).2, Knot.SphereTube.twist]
        show _ * ((r : ℂ) * (_ * ((c : ℝ) • w))) = _
        rw [Complex.real_smul]
        show (r : ℂ) * _ * ((r : ℂ) * (_ * _)) = _
        rw [Complex.ofReal_mul, Complex.ofReal_mul]
        linear_combination (r : ℂ) * (r : ℂ) * (c : ℂ) * w * he
      fin_cases i
      · exact key
      · show hopfFun (Manifold.swapPairs _) = _
        rw [hopfFun, (Knot.HopfBook.z_swapPairs _).1, (Knot.HopfBook.z_swapPairs _).2, mul_comm]
        exact key

end Manifold3.SphereBook
