/-
The real space in ℂ³ and the points of its four-chain.
-/
import Canon.Lemmas.Manifold.Orientation.ModelDet
import Canon.Lemmas.Manifold.Orientation.PositiveFrame
import Canon.Lemmas.SkeinCount.FlatModel

/-!
# The chain of the flat brane

The two half-spaces of the chain are immersed in `{y₁ = y₂ = 0}` and cover every point of it off
`ℝ³` once.

## Main statements

* `SkeinsOnBranes.Flat.preservesAt_coordinates`: the coordinates preserve the orientation of `ℝ³`.
* `SkeinsOnBranes.Flat.injective_mfderiv_chainMap`: the chain is immersed.
* `SkeinsOnBranes.Flat.preservesAt_chainMap`: both halves induce the orientation of `ℝ³`.
* `SkeinsOnBranes.Flat.existsUnique_chainMap`: it covers the points off `ℝ³` once.
-/

open Module Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.Flat

/-- The flat Lagrangian is where the imaginary parts vanish. -/
theorem mem_range_real {x : Fin 3 → ℂ} : x ∈ range real ↔ ∀ k, (x k).im = 0 :=
  ⟨fun ⟨_, h⟩ _ => h ▸ Complex.ofReal_im _, fun h => ⟨WithLp.toLp 2 fun k => (x k).re,
    funext fun k => Complex.ext rfl (h k).symm⟩⟩

/-- The coordinates of `ℝ³` preserve its orientation. -/
theorem preservesAt_coordinates (m : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, Fin 3 → ℝ)
      ((Pi.basisFun ℝ (Fin 3)).reindex (finCongr (finrank_fin_fun ℝ).symm)).orientation)
      (fun v => v.ofLp) m := by
  let A := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ
  have key (h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = finrank ℝ (Fin 3 → ℝ)) :
      _root_.Orientation.reindex ℝ (Fin 3 → ℝ) (finCongr h)
        (_root_.Orientation.map _ A.toLinearEquiv
          ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
            (finCongr finrank_euclideanSpace_fin.symm)).orientation) =
        ((Pi.basisFun ℝ (Fin 3)).reindex (finCongr (finrank_fin_fun ℝ).symm)).orientation := by
    rw [← Basis.orientation_map, ← Basis.orientation_reindex]
    congr 1
    ext i a
    simp [A, Pi.single_apply]
  rw [Basis.orientation_reindex (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis] at key
  exact ⟨A.toLinearEquiv, fun v =>
    (DFunLike.congr_fun A.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.mfderiv v).symm, key _⟩

/-- The first two coordinates are real on the chain. -/
theorem im_chainMap (w : Chain) : (chainMap w 0).im = 0 ∧ (chainMap w 1).im = 0 := by
  rcases w with v | v <;> simp [chainMap, halfLinear_apply]

/-- The chain is immersed. -/
theorem injective_mfderiv_chainMap (w : Chain) :
    Function.Injective (mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) chainMap w) := by
  rcases w with v | v
  · exact fun a b h => halfLinear_injective one_ne_zero
      ((mfderiv_chainMap_inl v a).symm.trans (h.trans (mfderiv_chainMap_inl v b)))
  · exact fun a b h => halfLinear_injective (by norm_num)
      ((mfderiv_chainMap_inr v a).symm.trans (h.trans (mfderiv_chainMap_inr v b)))

/-- The coordinates of a half-space of the chain, the first one reversed. -/
def halfCoord : EuclideanSpace ℝ (Fin 4) →L[ℝ] Fin 4 → ℝ := ContinuousLinearMap.pi
  ![-EuclideanSpace.proj 0, EuclideanSpace.proj 1, EuclideanSpace.proj 2, EuclideanSpace.proj 3]

theorem contMDiff_halfCoord :
    ContMDiff (𝓡∂ 4) 𝓘(ℝ, Fin 4 → ℝ) ∞ fun v : EuclideanHalfSpace 4 => halfCoord v.val :=
  halfCoord.contMDiff.comp (ModelWithCorners.contMDiff (I := 𝓡∂ 4))

/-- On both halves of the chain these are `(-|y₃|, x₁, x₂, x₃)`. -/
theorem sumElim_halfCoord :
    Sum.elim (fun v : EuclideanHalfSpace 4 => halfCoord v.val) (fun v => halfCoord v.val) =
      fun v => ![-|(chainMap v 2).im|, (chainMap v 0).re, (chainMap v 1).re,
        (chainMap v 2).re] := by
  funext v k
  rcases v with v | v <;> fin_cases k <;>
    simp [chainMap, halfLinear_apply, halfCoord, abs_of_nonneg v.2]

/-- Both halves of the chain induce the orientation of `ℝ³`, outward vector first. -/
theorem preservesAt_chainMap (w : Chain) :
    chainOrientation.PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, Fin 4 → ℝ)
      ((Pi.basisFun ℝ (Fin 4)).reindex (finCongr (finrank_fin_fun ℝ).symm)).orientation)
      (fun v => ![-|(chainMap v 2).im|, (chainMap v 0).re, (chainMap v 1).re, (chainMap v 2).re])
      w := by
  have hd (v : EuclideanHalfSpace 4) (ν : EuclideanSpace ℝ (Fin 4)) : mfderiv (𝓡∂ 4)
      𝓘(ℝ, Fin 4 → ℝ) (fun v : EuclideanHalfSpace 4 => halfCoord v.val) v ν = halfCoord ν :=
    DFunLike.congr_fun (halfCoord.hasFDerivAt (x := v.val) |>.hasMFDerivAt.comp v
      ((𝓡∂ 4).hasMFDerivAt (x := v))).mfderiv ν
  have hdF (ν : EuclideanSpace ℝ (Fin 4)) : mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 4 → ℝ) (Sum.elim
      (fun v : EuclideanHalfSpace 4 => halfCoord v.val) fun v => halfCoord v.val) w ν =
      halfCoord ν := by
    have hb := (contMDiff_halfCoord.sumElim contMDiff_halfCoord).mdifferentiable (by norm_num) w
    rcases w with v | v
    · have h1 := mfderiv_comp v hb (ContMDiff.inl.mdifferentiable (n := ∞) (by norm_num) v)
      rw [mfderiv_sumInl (q := v) (p := Sum.inl v)] at h1
      exact (DFunLike.congr_fun h1 ν).symm.trans (hd v ν)
    · have h1 := mfderiv_comp v hb (ContMDiff.inr.mdifferentiable (n := ∞) (by norm_num) v)
      rw [mfderiv_sumInr (q' := v)] at h1
      exact (DFunLike.congr_fun h1 ν).symm.trans (hd v ν)
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.unitsSMul (Function.update 1 0 (-1))
  rw [← sumElim_halfCoord]
  refine (Manifold.Orientation.preservesAt_ofModel_iff_det_pos finrank_euclideanSpace_fin
    (finrank_fin_fun ℝ) b ?_ (Pi.basisFun ℝ (Fin 4))).2 ?_
  · rw [Basis.orientation_reindex, Basis.orientation_neg_single, _root_.Orientation.reindex_neg]
    rcases w with v | v <;> rfl
  · refine one_pos.trans_eq ?_
    rw [← (Pi.basisFun ℝ (Fin 4)).det_self]
    refine congrArg _ (funext fun i => Eq.trans ?_ (hdF (b i)).symm)
    funext k
    fin_cases i <;> fin_cases k <;> simp [halfCoord, b, Basis.unitsSMul_apply]

/-- The coordinates `(|y₃|, x₁, x₂, x₃)` of the chain, with an inward vector first, are negative. -/
theorem not_preservesAt_chainMap {w : Chain} {f : Chain → Fin 4 → ℝ}
    (hf : f =ᶠ[𝓝 w] fun v => ![|(chainMap v 2).im|, (chainMap v 0).re, (chainMap v 1).re,
      (chainMap v 2).re]) :
    ¬ chainOrientation.PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, Fin 4 → ℝ)
      ((Pi.basisFun ℝ (Fin 4)).reindex (finCongr (finrank_fin_fun ℝ).symm)).orientation) f w := by
  intro h
  let R : (Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ :=
    (Matrix.toLin' (Matrix.diagonal ![-1, 1, 1, 1])).toContinuousLinearMap
  have hR : (fun v => ![|(chainMap v 2).im|, (chainMap v 0).re, (chainMap v 1).re,
      (chainMap v 2).re]) = R ∘ fun v => ![-|(chainMap v 2).im|, (chainMap v 0).re,
        (chainMap v 1).re, (chainMap v 2).re] := by
    funext v k
    fin_cases k <;> simp [R, Matrix.mulVec_diagonal]
  have h1 := Manifold.Orientation.det_pos_of_preservesAt_ofModel
    ((preservesAt_chainMap w).of_comp_right (ψ := R) (hR ▸ h.congr_of_eventuallyEq hf)
      R.mdifferentiableAt (sumElim_halfCoord ▸ (contMDiff_halfCoord.sumElim
        contMDiff_halfCoord).mdifferentiable (by norm_num) w))
  rw [R.fderiv] at h1
  simp [R, ContinuousLinearMap.det, LinearMap.det_toLin', Fin.prod_univ_four] at h1
  linarith

/-- The half of the chain on which `y₃` has the sign of `e`. -/
theorem halfLinear_eq_iff {x : Fin 3 → ℂ} (h0 : (x 0).im = 0) (h1 : (x 1).im = 0) {e : ℝ}
    (he : e * e = 1) {v : EuclideanSpace ℝ (Fin 4)} :
    halfLinear e v = x ↔ v = WithLp.toLp 2 ![e * (x 2).im, (x 0).re, (x 1).re, (x 2).re] := by
  have key : halfLinear e (WithLp.toLp 2 ![e * (x 2).im, (x 0).re, (x 1).re, (x 2).re]) = x := by
    rw [halfLinear_apply]
    funext k
    apply Complex.ext <;> fin_cases k <;> simp [h0, h1, mul_right_comm, he]
  exact ⟨fun h => halfLinear_injective (left_ne_zero_of_mul_eq_one he) (h.trans key.symm),
    fun h => h ▸ key⟩

/-- The chain covers every point with `y₁ = y₂ = 0` off `ℝ³` once. -/
theorem existsUnique_chainMap {x : Fin 3 → ℂ} (hx : x ∉ range real) (h0 : (x 0).im = 0)
    (h1 : (x 1).im = 0) : ∃! w, chainMap w = x := by
  have h2 : (x 2).im ≠ 0 := fun h2 => hx (mem_range_real.2 fun k => by fin_cases k <;> assumption)
  have hp : ∀ v, halfLinear 1 v = x ↔ _ := fun v => halfLinear_eq_iff h0 h1 (one_mul 1)
  have hn : ∀ v, halfLinear (-1) v = x ↔ _ := fun v => halfLinear_eq_iff h0 h1 (by norm_num)
  rcases lt_or_gt_of_ne h2 with h | h
  · refine ⟨Sum.inr ⟨_, by simpa using h.le⟩, (hn _).2 rfl, ?_⟩
    rintro (v | v) hv
    · have h3 := v.2
      rw [(hp _).1 hv] at h3
      exact absurd h (by simpa using h3)
    · exact congrArg Sum.inr (Subtype.ext ((hn _).1 hv))
  · refine ⟨Sum.inl ⟨_, by simpa using h.le⟩, (hp _).2 rfl, ?_⟩
    rintro (v | v) hv
    · exact congrArg Sum.inl (Subtype.ext ((hp _).1 hv))
    · have h3 := v.2
      rw [(hn _).1 hv] at h3
      exact absurd h (by simpa using h3)

end SkeinsOnBranes.Flat
