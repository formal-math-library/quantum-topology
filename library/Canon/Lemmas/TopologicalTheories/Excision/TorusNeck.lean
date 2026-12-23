/-
A torus times the plane covering the flat four-torus.
-/
import Canon.Lemmas.Manifold.FlatTorusPiCircle

/-!
# Necks in the flat four-torus

The torus times the plane covers the flat four-torus: the plane by two of the coordinates and the
torus by the other two, in the order given by a permutation of the coordinates.  The differential
is bijective, so the tori and the planes give complementary directions everywhere.

## Main results

* `FarTopology.Excision.TorusNeck.neck`: the map, with its differential `mfderiv_neck_param` and
  `bijective_mfderiv_neck`.
-/

noncomputable section

namespace FarTopology.Excision.TorusNeck

open scoped Manifold ContDiff
open Set
open _root_.Manifold.FlatTorus (proj piCircle)

variable (e : Fin 4 ≃ Fin 4)

/-- The four angles of a point of the neck, the plane first. -/
def angles (q : (Circle × Circle) × ℂ) : Fin 4 → Circle :=
  ![Circle.exp (2 * Real.pi * q.2.re), Circle.exp (2 * Real.pi * q.2.im), q.1.1, q.1.2]

/-- The neck, its coordinates permuted by `e`. -/
def neck (q : (Circle × Circle) × ℂ) : Manifold.FlatTorus 4 :=
  piCircle.symm fun k => angles q (e k)

/-- The linear map underneath the parameters: the two angles in turns. -/
def anglePart : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ × ℝ :=
  ((2 * Real.pi) • EuclideanSpace.proj (e.symm 2)).prod
    ((2 * Real.pi) • EuclideanSpace.proj (e.symm 3))

/-- The point of the plane of a point of space. -/
def planePart : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (e.symm 0) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (e.symm 1) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).smulRight Complex.I

/-- The parameters of a point of space. -/
def param (x : EuclideanSpace ℝ (Fin 4)) : (Circle × Circle) × ℂ :=
  ((Circle.exp (anglePart e x).1, Circle.exp (anglePart e x).2), planePart e x)

/-- The angles are smooth. -/
theorem contMDiff_angles (k : Fin 4) :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 1) ∞
      fun q : (Circle × Circle) × ℂ => angles q k := by
  have h : ∀ f : ℂ →L[ℝ] ℝ, ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 1) ∞
      fun q : (Circle × Circle) × ℂ => Circle.exp (2 * Real.pi * f q.2) := fun f =>
    contMDiff_circleExp.comp (((2 * Real.pi) • f).contDiff.contMDiff.comp contMDiff_snd)
  fin_cases k
  exacts [h Complex.reCLM, h Complex.imCLM, contMDiff_fst.comp contMDiff_fst,
    contMDiff_snd.comp contMDiff_fst]

/-- The neck is smooth. -/
theorem contMDiff_neck : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ (neck e) :=
  piCircle.symm.contMDiff.comp
    (Manifold.contMDiff_pi (fun _ : Fin 4 => 𝓡 1)
      (f := fun (q : (Circle × Circle) × ℂ) k => angles q (e k)) fun k => contMDiff_angles (e k))

/-- The neck of the parameters of a point is its class. -/
theorem neck_param (x : EuclideanSpace ℝ (Fin 4)) : neck e (param e x) = proj x := by
  refine (congrArg piCircle.symm ?_).trans (piCircle.symm_apply_apply (proj x))
  funext k
  rw [Manifold.FlatTorus.piCircle_proj]
  have h : ∀ m, angles (param e x) m = Circle.exp (2 * Real.pi * x (e.symm m)) := fun m => by
    fin_cases m <;> simp [angles, param, anglePart, planePart]
  simpa using h (e k)

/-- Every point of the neck has parameters. -/
theorem param_surjective : Function.Surjective (param e) := by
  rintro ⟨⟨a, b⟩, u⟩
  obtain ⟨s, rfl⟩ := Circle.exp_surjective a
  obtain ⟨t, rfl⟩ := Circle.exp_surjective b
  refine ⟨WithLp.toLp 2 fun k => ![u.re, u.im, s / (2 * Real.pi), t / (2 * Real.pi)] (e k), ?_⟩
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp [param, anglePart, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  · simp [param, anglePart, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  · simp [param, planePart, Complex.re_add_im]

/-- The differential of the parameters. -/
theorem mfderiv_param (x v : EuclideanSpace ℝ (Fin 4)) :
    (mfderiv (𝓡 4) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (param e) x v).2 = planePart e v ∧
      (anglePart e v = 0 →
        (mfderiv (𝓡 4) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (param e) x v).1 = 0) := by
  have hE : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ)) ((𝓡 1).prod (𝓡 1))
      (fun p : ℝ × ℝ => (Circle.exp p.1, Circle.exp p.2)) (anglePart e x) :=
    (((contMDiff_circleExp (m := ∞)).comp contDiff_fst.contMDiff).prodMk
      ((contMDiff_circleExp (m := ∞)).comp contDiff_snd.contMDiff) _).mdifferentiableAt (by simp)
  have h := (hE.hasMFDerivAt.comp x (anglePart e).hasFDerivAt.hasMFDerivAt).prodMk
    (planePart e).hasFDerivAt.hasMFDerivAt
  have hv := DFunLike.congr_fun h.mfderiv v
  refine ⟨(congrArg Prod.snd hv).trans rfl, fun h0 => (congrArg Prod.fst hv).trans ?_⟩
  show mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1))
    (fun p : ℝ × ℝ => (Circle.exp p.1, Circle.exp p.2)) (anglePart e x) (anglePart e v) = 0
  rw [h0]
  exact map_zero _

/-- The differential of the neck takes the differential of the parameters to the vector itself. -/
theorem mfderiv_neck_param (x v : EuclideanSpace ℝ (Fin 4)) :
    mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4) (neck e) (param e x)
      (mfderiv (𝓡 4) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (param e) x v) = v := by
  have hp : MDifferentiableAt (𝓡 4) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (param e) x :=
    ((((contMDiff_circleExp (m := ∞)).comp
        ((contDiff_fst.comp (anglePart e).contDiff).contMDiff)).prodMk
      ((contMDiff_circleExp (m := ∞)).comp
        ((contDiff_snd.comp (anglePart e).contDiff).contMDiff))).prodMk
      (planePart e).contDiff.contMDiff x).mdifferentiableAt (by simp)
  have h := mfderiv_comp x ((contMDiff_neck e _).mdifferentiableAt (by simp)) hp
  rw [show neck e ∘ param e = proj from funext (neck_param e),
    Manifold.FlatTorus.mfderiv_proj] at h
  exact (DFunLike.congr_fun h v).symm

/-- The differential of the neck is bijective. -/
theorem bijective_mfderiv_neck (q : (Circle × Circle) × ℂ) :
    Function.Bijective (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4) (neck e) q) := by
  obtain ⟨x, rfl⟩ := param_surjective e q
  let L : ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℂ) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 4) :=
    (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4) (neck e) (param e x)).toLinearMap
  have hs : Function.Surjective L := fun v => ⟨_, mfderiv_neck_param e x v⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L)
    (by simp [Module.finrank_prod])).2 hs, hs⟩

end FarTopology.Excision.TorusNeck

end
