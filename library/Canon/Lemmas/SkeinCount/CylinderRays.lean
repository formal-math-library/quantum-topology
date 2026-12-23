/-
The rays of the flaps over a round cylinder.
-/
import Canon.Lemmas.SkeinCount.CylinderModel
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# The rays of the flaps

The two flaps over a round cylinder start along `±i` times the vector field along the third
coordinate, and so along the covectors `±g(ξ, ·)` of this field for the Euclidean metric.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Cylinder

open Flat

/-- The flaps start along `±i` times the vector field, up to vectors tangent to the cylinder. -/
theorem exists_inward (ρ : ℝ) (m : space ⊕ space) (u : EuclideanSpace ℝ (Fin 4))
    (hν : Manifold.IsOutwardPointing (𝓡∂ 4) (boundaryParam m) u) :
    ∃ (r : ℝ) (w : EuclideanSpace ℝ (Fin 3)), 0 < r ∧
      -(show Fin 3 → ℂ from
          mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (chainMap ρ) (boundaryParam m) u) =
        (Sum.elim (fun _ => 1) (fun _ => -1) m * r) • mulI (show Fin 3 → ℂ from
          mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (cylinderMap ρ) (Sum.elim id id m) field) +
        (show Fin 3 → ℂ from
          mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (cylinderMap ρ) (Sum.elim id id m) w) := by
  have hν0 := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hν).2
  refine ⟨-u 0, -base u, neg_pos.2 hν0, ?_⟩
  have key : ∀ (x : space) (e : ℝ),
      -(show Fin 3 → ℂ from
          mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (fun v : halfDomain => flapFun ρ e v.1.val) (edge x) u) =
        (e * -u 0) • mulI (show Fin 3 → ℂ from
            mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (cylinderMap ρ) x field) +
          (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (cylinderMap ρ) x (-base u)) := by
    intro x e
    have h1 := mfderiv_flap ρ e (edge x) u
    have h2 := mfderiv_cylinderMap ρ x field
    have h3 := mfderiv_cylinderMap ρ x (-base u)
    rw [fderiv_cylinderFun_axis ρ x.2] at h2
    rw [map_neg] at h3
    have hb : base (edge x).1.val = x.1 := base_edgeLinear x.1
    rw [hb] at h1
    refine ((congrArg Neg.neg h1).trans ?_).trans
      (congrArg₂ (fun p q => (e * -u 0) • mulI p + q) h2 h3).symm
    show -((fderiv ℝ (cylinderFun ρ) x.1 (base u) : Fin 3 → ℂ) + (e * u 0) • mulI (real field)) =
      (e * -u 0) • mulI (real field) + -(fderiv ℝ (cylinderFun ρ) x.1 (base u) : Fin 3 → ℂ)
    rw [neg_add_rev, mul_neg, neg_smul]
  have hc : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) ∞ (chainMap ρ) :=
    (contMDiff_chainMap_prod (fun _ => ρ) contDiff_const).comp
      (contMDiff_const.prodMk contMDiff_id : ContMDiff (𝓡∂ 4) _ ∞ fun w : Chain => ((0 : ℝ), w))
  rcases m with x | x
  · have hd : mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (chainMap ρ) (Sum.inl (edge x)) u =
        mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (fun v : halfDomain => flapFun ρ 1 v.1.val) (edge x) u := by
      have h1 := mfderiv_comp (edge x) (hc.mdifferentiable (by norm_num) (Sum.inl (edge x)))
        (ContMDiff.inl.mdifferentiable (n := ∞) (by norm_num) (edge x))
      rw [mfderiv_sumInl (q := edge x) (p := Sum.inl (edge x))] at h1
      exact (DFunLike.congr_fun h1 u).symm
    exact (congrArg Neg.neg hd).trans (key x 1)
  · have hd : mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (chainMap ρ) (Sum.inr (edge x)) u =
        mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ)
          (fun v : halfDomain => flapFun ρ (-1) v.1.val) (edge x) u := by
      have h1 := mfderiv_comp (edge x) (hc.mdifferentiable (by norm_num) (Sum.inr (edge x)))
        (ContMDiff.inr.mdifferentiable (n := ∞) (by norm_num) (edge x))
      rw [mfderiv_sumInr (q' := edge x)] at h1
      exact (DFunLike.congr_fun h1 u).symm
    exact (congrArg Neg.neg hd).trans (key x (-1))

/-- The Euclidean metric of the punctured space. -/
def metric : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    fun x : space => TangentSpace (𝓡 3) x where
  inner x := Flat.metric.inner x.1
  symm x v w := Flat.metric.symm x.1 v w
  pos x v hv := Flat.metric.pos x.1 v hv
  isVonNBounded x := Flat.metric.isVonNBounded x.1
  contMDiff := by
    intro x
    have h := (Flat.metric.contMDiff x.1)
    rw [Bundle.contMDiffAt_totalSpace] at h
    refine Bundle.contMDiffAt_totalSpace.2 ⟨contMDiffAt_id, ?_⟩
    have h' := h.2.comp x (contMDiff_subtype_val (I := 𝓡 3) (n := ∞) x)
    refine h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp only [Function.comp_apply, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
    have hy' : y.1 ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x.1).source := trivial
    have hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x).source := by
      rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
      exact trivial
    have hs : (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) x).symmL ℝ y =
        (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) x.1).symmL ℝ y.1 := by
      rw [TangentBundle.symmL_trivializationAt_eq_core hy,
        TangentBundle.symmL_trivializationAt_eq_core hy']
      have e : achart (EuclideanSpace ℝ (Fin 3)) x = achart (EuclideanSpace ℝ (Fin 3)) y :=
        Subtype.ext rfl
      refine ContinuousLinearMap.ext fun u => ?_
      rw [TangentBundle.coordChange_model_space, e]
      exact (tangentBundleCore (𝓡 3) space).coordChange_self _ y (mem_achart_source _ y) u
    have hb : y ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (fun z : space => TangentSpace (𝓡 3) z →L[ℝ] ℝ) x).baseSet := ⟨hy, mem_univ _⟩
    have hb' : y.1 ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (fun z : EuclideanSpace ℝ (Fin 3) => TangentSpace (𝓡 3) z →L[ℝ] ℝ) x.1).baseSet :=
      ⟨hy', mem_univ _⟩
    ext v w
    simp only [ContinuousLinearMap.comp_apply,
      Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hb,
      Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hb', hom_trivializationAt_apply,
      ContinuousLinearMap.inCoordinates, hs]
    rfl

/-- The third real coordinate of a tangent vector of the cylinder. -/
theorem fderiv_cylinderFun_two (ρ : ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : planar x ≠ 0)
    (w : EuclideanSpace ℝ (Fin 3)) : (fderiv ℝ (cylinderFun ρ) x w 2).re = w 2 := by
  have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) 2).hasFDerivAt.comp x
    ((contDiffAt_cylinderFun ρ hx).differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have e : (fun y => cylinderFun ρ y 2) =
      ⇑(Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) := by
    funext y
    simp [cylinderFun]
  have h' : fderiv ℝ (fun y => cylinderFun ρ y 2) x w = fderiv ℝ (cylinderFun ρ) x w 2 :=
    DFunLike.congr_fun h w
  rw [e, ContinuousLinearMap.fderiv] at h'
  rw [← h']
  simp

/-- The rays of the cylinder are dual to the vector field for the Euclidean metric. -/
theorem symplectic_dual (ρ : ℝ) (x : space) (w : TangentSpace (𝓡 3) x) :
    symplectic.toFun (cylinderMap ρ x) ![mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (cylinderMap ρ) x w,
      complexStructure (cylinderMap ρ x)
        (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (cylinderMap ρ) x field)] = metric.inner x field w := by
  have h2 := mfderiv_cylinderMap ρ x field
  rw [fderiv_cylinderFun_axis ρ x.2] at h2
  refine (congrArg₂ (fun a b : Fin 3 → ℂ => form ![a, mulI b]) (mfderiv_cylinderMap ρ x w) h2).trans
    ?_
  refine ((form_mulI_field _).trans (fderiv_cylinderFun_two ρ x.2 w)).trans ?_
  show (show EuclideanSpace ℝ (Fin 3) from w) 2 =
    inner ℝ field (show EuclideanSpace ℝ (Fin 3) from w)
  exact ((EuclideanSpace.inner_single_left (2 : Fin 3) (1 : ℝ) _).trans (by simp)).symm

/-- They start along the covectors of the vector field and its negative. -/
theorem exists_covector {ρ : ℝ} (hρ : 0 < ρ) (m : space ⊕ space) (u : EuclideanSpace ℝ (Fin 4))
    (hν : Manifold.IsOutwardPointing (𝓡∂ 4) (boundaryParam m) u) :
    ∃ r : ℝ, 0 < r ∧ ∀ w : EuclideanSpace ℝ (Fin 3),
      form ![mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (cylinderMap ρ) (Sum.elim id id m) w,
        -mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (chainMap ρ) (boundaryParam m) u] =
      Sum.elim (fun _ => 1) (fun _ => -1) m * r * metric.inner (Sum.elim id id m) field w := by
  obtain ⟨r, v, hr, hv⟩ := exists_inward ρ m u hν
  have key (a b c : Fin 3 → ℂ) (t : ℝ) :
      form ![a, t • b + c] = t * form ![a, b] + form ![a, c] := by
    have h (v : Fin 3 → ℂ) : (![a, v] : Fin 2 → Fin 3 → ℂ) = Function.update ![a, 0] 1 v := by
      ext i; fin_cases i <;> rfl
    rw [h, form.map_update_add, form.map_update_smul, ← h, ← h, smul_eq_mul]
  refine ⟨r, hr, fun w => (congrArg (fun a : Fin 3 → ℂ => form ![_, a]) hv).trans
    ((key _ _ _ _).trans ((congrArg₂ (· + ·) (congrArg _ (symplectic_dual ρ _ w))
      ((isLagrangian hρ).2.2 _ w v)).trans (add_zero _)))⟩

end SkeinsOnBranes.Cylinder
