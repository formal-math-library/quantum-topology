/-
Symplectic forms of embedded manifolds, in the coordinates of the surrounding vector space.
-/
import Canon.Geometry.Manifold.CotangentBundle
import Canon.Lemmas.Geometry.Conifold.ChartForms
import Canon.Lemmas.Manifold.KahlerKoszul

/-!
# Symplectic forms of embedded manifolds

Let a manifold be embedded in a vector space, as a smooth retract of an open set.  Then covectors of
the manifold become functionals of the vector space, and a symplectic form turns these smoothly into
tangent vectors.

## Main definition

* `SymplecticForm.pullbackAt`: the pull-back of a symplectic form by a map of a vector space.

## Main results

* `SymplecticForm.exists_sharp`: the isomorphism of the cotangent and tangent spaces.
* `Manifold.contMDiff_covector_comp_mfderiv`: the functional of a covector.
-/

open Module Topology Bundle
open scoped Manifold ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace SymplecticForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  (σ : SymplecticForm 𝓘(ℝ, E) X)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The pull-back of a symplectic form by a map of a vector space. -/
def pullbackAt (ρ : V → X) (y : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  let α : E [⋀^Fin 2]→L[ℝ] ℝ := σ.toFun (ρ y)
  let D : V →L[ℝ] E := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ρ y
  ConifoldTransition.pullbackBilinear D α

theorem pullbackAt_apply (ρ : V → X) (y v w : V) : σ.pullbackAt ρ y v w =
    σ.toFun (ρ y) ![mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ρ y v, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ρ y w] :=
  ConifoldTransition.pullbackBilinear_apply _ _ _ _

/-- The pull-back by a smooth map is smooth. -/
theorem contDiffAt_pullbackAt {ρ : V → X} {y : V} (hρ : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ ρ y) :
    ContDiffAt ℝ ∞ (σ.pullbackAt ρ) y := by
  let A : V → (V →L[ℝ] E) :=
    inTangentCoordinates 𝓘(ℝ, V) 𝓘(ℝ, E) id ρ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ρ) y
  have hA : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V →L[ℝ] E) ∞ A y := hρ.mfderiv_const le_rfl
  let Q : X → (E [⋀^Fin 2]→L[ℝ] ℝ) := fun x =>
    Manifold.localTwoForm 𝓘(ℝ, E) X σ.toFun (ρ y) (extChartAt 𝓘(ℝ, E) (ρ y) x)
  have hQ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ) ∞ Q (ρ y) :=
    σ.contMDiffAt_localTwoForm_extChartAt (ρ y)
  have h1 : ContDiffAt ℝ ∞ (fun z => ConifoldTransition.pullbackBilinear (A z) (Q (ρ z))) y :=
    ((ConifoldTransition.contDiff_pullbackBilinear (V := E) (X := V)).contDiffAt.comp y
      hA.contDiffAt).clm_apply (hQ.comp y hρ).contDiffAt
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hρ.continuousAt.preimage_mem_nhds
    ((chartAt E (ρ y)).open_source.mem_nhds (mem_chart_source E (ρ y)))] with z hz
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  rw [ConifoldTransition.pullbackBilinear_apply, pullbackAt_apply,
    σ.apply_eq_localTwoForm (ρ y) hz]
  have hA' (v : V) : A z v =
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (ρ y) ⟨ρ z, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ρ z v⟩).2 := by
    refine (congrFun ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (ρ y)).coe_linearMapAt_of_mem
      (R := ℝ) hz) _).trans ?_
    rw [TangentBundle.symmL_model_space]
    rfl
  exact congrArg₂ (fun a b : E => Q (ρ z) ![a, b]) (hA' v).symm (hA' w).symm

/-- **A symplectic form as an isomorphism of tangent and cotangent spaces**, in the coordinates of a
vector space in which the manifold is embedded as a retract. -/
theorem exists_sharp [FiniteDimensional ℝ E] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {e : X → V} {ρ : V → X}
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ e) (hρ : ∀ x, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ ρ (e x))
    (hρe : ∀ x, ρ (e x) = x) :
    ∃ N : V → (V →L[ℝ] ℝ) →L[ℝ] V, ∀ x, ContDiffAt ℝ ∞ N (e x) ∧
      ∀ (η : V →L[ℝ] ℝ) (w : TangentSpace 𝓘(ℝ, E) x),
        σ.toFun x ![w, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ρ (e x) (N (e x) η)] =
          η (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x w) := by
  let P : V → V →L[ℝ] V := fun y => .id ℝ V - fderiv ℝ (e ∘ ρ) y
  let g : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  let B : V → V →L[ℝ] V →L[ℝ] ℝ := fun y =>
    (σ.pullbackAt ρ y).flip + (g.comp (P y)).flip.comp (P y)
  refine ⟨fun y => (B y).inverse, fun x => ?_⟩
  let De : E →L[ℝ] V := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) e x
  let Dρ : V →L[ℝ] E := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ρ (e x)
  have he' : ∀ z, z = x → HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, V) e z De := by
    rintro _ rfl
    exact (he.mdifferentiable (by simp) _).hasMFDerivAt
  have hρ' : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, E) ρ (e x) Dρ :=
    ((hρ x).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 (w : E) : Dρ (De w) = w := by
    have h := (hρ'.comp x (he' x rfl)).mfderiv
    rw [show ρ ∘ e = id from funext hρe, mfderiv_id] at h
    exact (DFunLike.congr_fun h w).symm
  have h3 (v : V) : P (e x) v = v - De (Dρ v) := by
    have h := ((he' _ (hρe x)).comp (e x) hρ').mfderiv
    rw [mfderiv_eq_fderiv] at h
    exact congrArg (v - ·) (DFunLike.congr_fun h v)
  have h4 (a b : V) : B (e x) b a = (σ.toFun x : E [⋀^Fin 2]→L[ℝ] ℝ) ![Dρ a, Dρ b] +
      inner ℝ (P (e x) a) (P (e x) b) := by
    have h (z : X) (hz : z = x) (u v : E) : (σ.toFun z : E [⋀^Fin 2]→L[ℝ] ℝ) ![u, v] =
        (σ.toFun x : E [⋀^Fin 2]→L[ℝ] ℝ) ![u, v] := by rw [hz]
    exact congrArg (· + _) ((σ.pullbackAt_apply ρ (e x) a b).trans (h _ (hρe x) _ _))
  have h5 (w : E) : P (e x) (De w) = 0 := by rw [h3, h2, sub_self]
  have hB : ContDiffAt ℝ ∞ B (e x) := by
    have hP : ContDiffAt ℝ ∞ P (e x) := contDiffAt_const.sub
      ((((he.contMDiffAt (x := ρ (e x))).comp (e x) (hρ x)).contDiffAt).fderiv_right (by simp))
    have hf : ContDiff ℝ ∞ fun C : V →L[ℝ] V →L[ℝ] ℝ => C.flip :=
      (ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).contDiff
    exact (hf.contDiffAt.comp _ (σ.contDiffAt_pullbackAt (hρ x))).add
      ((hf.contDiffAt.comp _ (contDiffAt_const.clm_comp hP)).clm_comp hP)
  have hBi : LinearMap.ker (B (e x)).toLinearMap = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun b (hb : B (e x) b = 0) => ?_
    have h6 : P (e x) b = 0 := by
      have h7 : Dρ (P (e x) b) = 0 := by rw [h3, map_sub, h2, sub_self]
      have h8 : P (e x) (P (e x) b) = P (e x) b := by rw [h3 (P (e x) b), h7, map_zero, sub_zero]
      have h := h4 (P (e x) b) b
      rw [hb, h7, h8, ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2) rfl, zero_add] at h
      exact inner_self_eq_zero.1 h.symm
    have h7 : Dρ b = 0 := by
      refine σ.nondegenerate x (Dρ b) fun (w : E) => ?_
      have h := h4 (De w) b
      rw [hb, h2, h5, inner_zero_left, add_zero] at h
      refine ((ConifoldTransition.pullbackBilinear_apply (.id ℝ E) _ _ _).symm.trans
        (ConifoldTransition.pullbackBilinear_antisymm _ _ _ _)).trans (neg_eq_zero.2 ?_)
      exact (ConifoldTransition.pullbackBilinear_apply (.id ℝ E) _ _ _).trans h.symm
    have h8 := h3 b
    rw [h6, h7, map_zero, sub_zero] at h8
    exact h8.symm
  have hfr : finrank ℝ V = finrank ℝ (V →L[ℝ] ℝ) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := V)).symm.trans
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V) (F' := ℝ)).finrank_eq
  let B' : V ≃L[ℝ] (V →L[ℝ] ℝ) := ContinuousLinearEquiv.ofBijective (B (e x)) hBi
    ((LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank hfr).1 hBi)
  have hB' : (B' : V →L[ℝ] V →L[ℝ] ℝ) = B (e x) := ContinuousLinearEquiv.coe_ofBijective _ _ _
  refine ⟨(hB' ▸ contDiffAt_map_inverse B').comp _ hB, fun η (w : E) => ?_⟩
  have h : B (e x) ((B (e x)).inverse η) = η := by
    rw [← hB', ContinuousLinearMap.inverse_equiv]
    exact B'.apply_symm_apply η
  have h6 := h4 (De w) ((B (e x)).inverse η)
  rw [h, h2, h5, inner_zero_left, add_zero] at h6
  exact h6.symm

end SymplecticForm

namespace Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The extension of a covector by the derivative of a retraction depends smoothly on it. -/
theorem contMDiff_covector_comp_mfderiv {j : M → V} {r : V → M} (hj : ContMDiff I 𝓘(ℝ, V) ∞ j)
    (hr : ∀ m, ContMDiffAt 𝓘(ℝ, V) I ∞ r (j m)) (hrj : ∀ m, r (j m) = m) :
    ContMDiff (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, V →L[ℝ] ℝ) ∞ fun p : CotangentBundle I M =>
      (show F →L[ℝ] ℝ from p.2).comp (show V →L[ℝ] F from mfderiv 𝓘(ℝ, V) I r (j p.1)) := by
  intro p₀
  have h1 := ((contMDiffAt_hom_bundle (F₁ := F) (E₁ := (TangentSpace I : M → Type _)) (F₂ := ℝ)
    (E₂ := Bundle.Trivial M ℝ) (IM := I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (IB := I) (n := ∞)
    (x₀ := p₀) (id : CotangentBundle I M → CotangentBundle I M)).1 contMDiffAt_id).2
  have hπ : ContMDiffAt (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) I ∞
    (fun r : CotangentBundle I M => r.proj) p₀ := Bundle.contMDiffAt_proj _
  have h2 : ContMDiffAt I 𝓘(ℝ, V →L[ℝ] F) ∞
      (inTangentCoordinates 𝓘(ℝ, V) I j (fun m => r (j m))
        (fun m => mfderiv 𝓘(ℝ, V) I r (j m)) p₀.proj) p₀.proj := by
    refine ContMDiffAt.mfderiv (fun _ => r) j (n := ∞) ?_ (hj _) le_rfl
    exact (hr p₀.proj).comp (p₀.proj, j p₀.proj) contMDiffAt_snd
  refine (h1.clm_comp (h2.comp p₀ hπ)).congr_of_eventuallyEq ?_
  filter_upwards [hπ.continuousAt
    ((trivializationAt F (TangentSpace I) p₀.proj).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' p₀.proj))] with p hp
  refine ContinuousLinearMap.ext fun w => ?_
  have key (m m' : M) (hm : m = p₀.proj) (hm' : m' = p.proj) (v : F) :
      (trivializationAt F (TangentSpace I) p₀.proj).symmL ℝ p.proj
        ((trivializationAt F (TangentSpace I) m).continuousLinearMapAt ℝ m' v) = v := by
    subst hm hm'
    exact Trivialization.symmL_continuousLinearMapAt (trivializationAt F (TangentSpace I) p₀.proj)
      hp (show TangentSpace I p.proj from v)
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, Function.comp_apply, id_eq, TangentBundle.symmL_model_space,
    Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_apply]
  exact congrArg (p.2 : F →L[ℝ] ℝ) (key _ _ (hrj _) (hrj _) _).symm

end Manifold
