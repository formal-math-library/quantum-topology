import Canon.Lemmas.Surface.SpinStructureChart
import Canon.Manifold.Models.ClosedBallOutward
import Canon.Manifold.Models.ClosedBallRoundCircle
import Canon.Manifold.PuncturedTangentBundle
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# The round collar of the closed disc

The collar `(z, t) ↦ (1 - t/2) z` at the boundary circle of the closed unit disc: it is an
embedding, its circle at height `0` is the boundary, its circles are regular, and the boundary
circle, run counterclockwise, has the boundary orientation of the standard orientation, the
outward vector first.
-/

noncomputable section

open scoped Manifold ContDiff RealInnerProductSpace
open Module Manifold

namespace Manifold.ClosedBall


/-- The point `(1 - t/2) e^{is}` of the plane. -/
def collarVec (x : ℝ × unitInterval) : EuclideanSpace ℝ (Fin 2) :=
  (1 - (x.2 : ℝ) / 2) • ClosedBall.planeEquiv (Circle.exp x.1 : ℂ)

theorem norm_collar (z : Circle) (t : unitInterval) :
    ‖(1 - (t : ℝ) / 2) • ClosedBall.planeEquiv (z : ℂ)‖ = 1 - (t : ℝ) / 2 := by
  rw [norm_smul, LinearIsometryEquiv.norm_map, Circle.norm_coe, mul_one, Real.norm_of_nonneg]
  linarith [t.2.2]

/-- The round annulus at the boundary of the closed disc. -/
def collar (x : Circle × unitInterval) : ClosedBall 2 :=
  ClosedBall.mk ((1 - (x.2 : ℝ) / 2) • ClosedBall.planeEquiv (x.1 : ℂ))
    (by rw [norm_collar]; linarith [x.2.2.1])

theorem injective_collar : Function.Injective collar := by
  intro a b h
  have hv := congrArg ClosedBall.val h
  simp only [collar, ClosedBall.val_mk] at hv
  have hn := congrArg (‖·‖) hv
  simp only [norm_collar] at hn
  have ht : a.2 = b.2 := Subtype.ext (by linarith)
  rw [ht] at hv
  have hpos : (1 - (b.2 : ℝ) / 2) ≠ 0 := by linarith [b.2.2.2]
  exact Prod.ext (Subtype.ext (ClosedBall.planeEquiv.injective
    (smul_right_injective _ hpos hv))) ht

theorem contMDiff_collarVec :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ collarVec := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun x : ℝ × unitInterval => (x.2 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_snd
  have hg : ContDiff ℝ ∞ (fun s : ℝ => 1 - s / 2) := by fun_prop
  have h2 : ContDiff ℝ ∞ (fun s : ℝ => ClosedBall.planeEquiv (Circle.exp s : ℂ)) := by
    simp only [Circle.coe_exp]
    exact ClosedBall.planeEquiv.contDiff.comp
      (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const))
  exact (hg.comp_contMDiff h1).smul (h2.comp_contMDiff contMDiff_fst)

/-- The velocity in the plane of the circle at height `t`. -/
theorem hasDerivAt_collarVec (t : unitInterval) (s : ℝ) :
    HasDerivAt (fun s => collarVec (s, t))
      ((1 - (t : ℝ) / 2) • ClosedBall.planeEquiv (Complex.I * Circle.exp s)) s := by
  have h : HasDerivAt (fun s : ℝ => (Circle.exp s : ℂ)) (Complex.I * Circle.exp s) s := by
    simp only [Circle.coe_exp]
    simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I).cexp
  have h2 : HasDerivAt (fun s : ℝ => ClosedBall.planeEquiv (Circle.exp s : ℂ))
      (ClosedBall.planeEquiv (Complex.I * Circle.exp s)) s :=
    (ClosedBall.planeEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
      ).comp_hasDerivAt s h
  exact h2.const_smul (1 - (t : ℝ) / 2)

theorem contMDiff_collarCircle (t : unitInterval) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun s => collar (Circle.exp s, t) :=
  ClosedBall.contMDiff_mk (m := ⊤) (contMDiff_collarVec.comp (contMDiff_id.prodMk contMDiff_const))
    fun s => by
      show ‖(1 - (t : ℝ) / 2) • ClosedBall.planeEquiv (Circle.exp s : ℂ)‖ ≤ 1
      rw [norm_collar]
      linarith [t.2.1]

/-- The image in the plane of the velocity of the circle at height `t`. -/
theorem mvfderiv_val_velocity (t : unitInterval) (s : ℝ) :
    mvfderiv (𝓡∂ 2) ClosedBall.val (collar (Circle.exp s, t))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => collar (Circle.exp s, t)) s (1 : ℝ)) =
      (1 - (t : ℝ) / 2) • ClosedBall.planeEquiv (Complex.I * Circle.exp s) := by
  have hc := mfderiv_comp s
    ((ClosedBall.contMDiff_val (collar (Circle.exp s, t))).mdifferentiableAt (by simp))
    ((contMDiff_collarCircle t s).mdifferentiableAt (by simp))
  have he : (ClosedBall.val ∘ fun s => collar (Circle.exp s, t)) =
      fun s => collarVec (s, t) := rfl
  rw [he, (hasDerivAt_collarVec t s).hasFDerivAt.hasMFDerivAt.mfderiv] at hc
  have h1 := congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) s →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (1 : ℝ)) hc
  refine Eq.trans ?_ (h1.symm.trans ((ContinuousLinearMap.toSpanSingleton_apply ℝ _ _).trans
    (one_smul ℝ _)))
  rfl

theorem collar_velocity_ne_zero (t : unitInterval) (s : ℝ) :
    (1 - (t : ℝ) / 2) • ClosedBall.planeEquiv (Complex.I * Circle.exp s) ≠ 0 :=
  smul_ne_zero (by linarith [t.2.2]) (by
    rw [Ne, LinearIsometryEquiv.map_eq_zero_iff]
    exact mul_ne_zero Complex.I_ne_zero (Circle.coe_ne_zero _))

theorem det_pos_of_inner_pos (a : EuclideanSpace ℝ (Fin 2)) (w : ℂ)
    (h : 0 < ⟪a, ClosedBall.planeEquiv w⟫) :
    0 < a 0 * ClosedBall.planeEquiv (Complex.I * w) 1 -
      a 1 * ClosedBall.planeEquiv (Complex.I * w) 0 := by
  simp [ClosedBall.planeEquiv, Complex.orthonormalBasisOneI_repr_apply, PiLp.inner_apply,
    Fin.sum_univ_two] at h ⊢
  linarith

theorem isClosedEmbedding_collar : Topology.IsClosedEmbedding collar :=
  Continuous.isClosedEmbedding (Continuous.subtype_mk (by fun_prop) _) injective_collar

/-- The collar is smooth in the angle and the height. -/
theorem contMDiff_collar :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (𝓡∂ 2) ∞
      fun x : ℝ × unitInterval => collar (Circle.exp x.1, x.2) :=
  contMDiff_mk (m := ⊤) contMDiff_collarVec _

/-- The circle at height `0` is the boundary. -/
theorem range_collar_zero :
    (Set.range fun z => collar (z, 0)) = (𝓡∂ 2).boundary (ClosedBall 2) := by
  rw [boundary_eq]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    show ‖(1 - ((0 : unitInterval) : ℝ) / 2) • ClosedBall.planeEquiv (z : ℂ)‖ = 1
    rw [norm_collar]
    simp
  · intro hx
    refine ⟨⟨ClosedBall.planeEquiv.symm x.val, by
      simp only [Submonoid.unitSphere, Submonoid.mem_mk]
      simpa [Submonoid.unitSphere] using hx⟩, ClosedBall.ext ?_⟩
    simp [collar, ClosedBall.val_mk]

/-- The circles of the collar are regular. -/
theorem mfderiv_collarCircle_ne_zero (t : unitInterval) (s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => collar (Circle.exp s, t)) s ≠ 0 := fun h =>
  collar_velocity_ne_zero t s (by
    rw [← mvfderiv_val_velocity t s, h]
    exact map_zero _)

theorem orientation_of_reindex {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] (h : m = 2)
    (c : Basis (Fin m) ℝ V) (b : Basis (Fin 2) ℝ V)
    (he : (c.reindex (finCongr h)).orientation = b.orientation) :
    c.orientation = _root_.Orientation.reindex ℝ V (finCongr h.symm) b.orientation := by
  subst h
  simpa using he

theorem eq_of_reindex_self {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] (h : m = m)
    (o o' : _root_.Orientation ℝ V (Fin m))
    (he : _root_.Orientation.reindex ℝ V (finCongr h) o = o') : o = o' := by
  simpa using he

/-- At a boundary point an outward vector followed by the counterclockwise velocity is a
positive basis. -/
theorem orientation_eq_of_collar (z : Circle)
    (c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (TangentSpace (𝓡∂ 2) (collar (z, 0))))
    (hout : IsOutwardPointing (𝓡∂ 2) (collar (z, 0))
      (c (Fin.cast finrank_euclideanSpace_fin.symm 0)))
    (hvel : (c (Fin.cast finrank_euclideanSpace_fin.symm 1) : EuclideanSpace ℝ (Fin 2)) =
      (PuncturedTangentBundle.circleVelocity (I := 𝓡∂ 2) (fun w => collar (w, 0)) z).2) :
    c.orientation = (orientation 2).toFun (collar (z, 0)) := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  have hz : ‖(collar (Circle.exp s, 0)).val‖ = 1 := by
    show ‖(1 - ((0 : unitInterval) : ℝ) / 2) • ClosedBall.planeEquiv (Circle.exp s : ℂ)‖ = 1
    rw [norm_collar]
    simp
  have hin := (ClosedBall.isOutwardPointing_iff_inner_pos hz _).1 hout
  have hp : (collar (Circle.exp s, 0)).val = ClosedBall.planeEquiv (Circle.exp s : ℂ) := by
    simp [collar, ClosedBall.val_mk]
  rw [hp] at hin
  have hv := mvfderiv_val_velocity 0 s
  rw [← mfderiv_circle_mul_exp (fun w => collar (w, 0))
    ((contMDiff_collarCircle 0).of_le (by simp)) s] at hv
  have hdet := det_pos_of_inner_pos _ _ hin
  obtain ⟨A, hA, hAo⟩ := ClosedBall.preserves_val (n := 2) (collar (Circle.exp s, 0))
  have h0 : (A (c (Fin.cast finrank_euclideanSpace_fin.symm 1)) : EuclideanSpace ℝ (Fin 2)) =
      ClosedBall.planeEquiv (Complex.I * Circle.exp s) := by
    rw [hA]
    refine Eq.trans ?_ (hv.trans (by simp))
    exact congrArg _ hvel
  let b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (c.map A).reindex (finCongr finrank_euclideanSpace_fin)
  have ha : b 0 = mvfderiv (𝓡∂ 2) ClosedBall.val (collar (Circle.exp s, 0))
      (c (Fin.cast finrank_euclideanSpace_fin.symm 0)) := by
    show (((c.map A).reindex (finCongr finrank_euclideanSpace_fin)) 0 :
      EuclideanSpace ℝ (Fin 2)) = _
    rw [Basis.reindex_apply, Basis.map_apply, hA]
    rfl
  have hb : b 1 = ClosedBall.planeEquiv (Complex.I * Circle.exp s) := by
    refine Eq.trans ?_ h0
    show (((c.map A).reindex (finCongr finrank_euclideanSpace_fin)) 1 :
      EuclideanSpace ℝ (Fin 2)) = _
    rw [Basis.reindex_apply, Basis.map_apply]
    rfl
  have hb0 : b.orientation = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation := by
    refine ((Basis.orientation_eq_iff_det_pos _ _).2 ?_).symm
    simp only [Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rw [ha, hb]
    linarith
  have h2 := orientation_of_reindex finrank_euclideanSpace_fin (c.map A)
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis hb0
  have h3 := eq_of_reindex_self _ _ _ hAo
  refine (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) A).injective ?_
  exact (Basis.orientation_map c A).symm.trans (h2.trans h3.symm)

end Manifold.ClosedBall

end
