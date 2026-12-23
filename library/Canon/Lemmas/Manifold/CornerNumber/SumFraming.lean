/-
Framings of the two ends of a cobordism.
-/
import Canon.Lemmas.Manifold.FramingSum
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Manifold.FramingNumber

/-!
# Framings of the ends of a cobordism

A cobordism from `S` to `M` is bounded by `S` reversed and `M`.  A framing `σ` of `S`, reversed,
and a framing `τ` of `M` form a framing of the boundary.

## Main results

* `Manifold.IsFraming.neg_sum`, `Manifold.isLocalFrameOn_neg_sum`.
-/

open Module Set Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S]
  [IsManifold (𝓡 3) ∞ S]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Orientation (𝓡 3) S} {o' : Orientation (𝓡 3) M}
  {σ : (p : S) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The reversed framing of `S` and the framing of `M` are positive and continuous, for the
opposite orientation of `S`. -/
theorem IsFraming.neg_sum (hσ : IsFraming o σ) (hτ : IsFraming o' τ) :
    IsFraming ((-o).sum o') (sumFraming (fun p => (LinearEquiv.neg ℝ).trans (σ p)) τ) := by
  refine ⟨?_, ?_⟩
  · have hl : Continuous fun q : S × EuclideanSpace ℝ (Fin 3) =>
        (⟨Sum.inl q.1, σ q.1 (-q.2)⟩ : TangentBundle (𝓡 3) (S ⊕ M)) :=
      continuous_totalSpace_inl.comp (hσ.1.comp (continuous_fst.prodMk continuous_snd.neg))
    have hr : Continuous fun q : M × EuclideanSpace ℝ (Fin 3) =>
        (⟨Sum.inr q.1, τ q.1 q.2⟩ : TangentBundle (𝓡 3) (S ⊕ M)) :=
      continuous_totalSpace_inr.comp hτ.1
    exact continuous_sum_prod_dom hl hr
  · rintro (x | x)
    · have hdet : LinearMap.det ((LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] _) :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) < 0 := by
        have h : ((LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] _) :
            EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
              (-1 : ℝ) • LinearMap.id := LinearMap.ext fun v => by simp
        rw [h, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
        norm_num
      refine (_root_.Manifold.Orientation.map_trans_apply _ (σ x) _).trans ?_
      refine (congrArg _ ((_root_.Orientation.map_eq_neg_iff_det_neg _ _ (Fintype.card_fin _)).2
        hdet)).trans ((_root_.Orientation.map_neg _ _).trans ?_)
      exact congrArg Neg.neg (hσ.2 x)
    · exact hτ.2 x

/-- The reversed framing of `S` and the framing of `M` are smooth. -/
theorem isLocalFrameOn_neg_sum
    (hσ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => σ q (EuclideanSpace.single i 1)) univ)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ) :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => sumFraming (fun p => (LinearEquiv.neg ℝ).trans (σ p)) τ q
        (EuclideanSpace.single i 1)) univ := by
  set F := sumFraming (fun p => (LinearEquiv.neg ℝ).trans (σ p)) τ
  have hb : ∀ p, (fun i => F p (EuclideanSpace.single i 1)) =
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (F p) : Fin 3 → _) :=
    fun p => funext fun i => by simp
  refine ⟨fun {p} _ => ?_, fun {p} _ => ?_, fun i => ?_⟩
  · rw [hb]
    exact Basis.linearIndependent _
  · rw [hb]
    exact (Basis.span_eq _).symm.le
  · have hi : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x : S =>
        (⟨x, σ x (EuclideanSpace.single i 1)⟩ : TangentBundle (𝓡 3) S) :=
      contMDiffOn_univ.1 (hσ.contMDiffOn i)
    have hi' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x : M =>
        (⟨x, τ x (EuclideanSpace.single i 1)⟩ : TangentBundle (𝓡 3) M) :=
      contMDiffOn_univ.1 (hτ.contMDiffOn i)
    have hl := ((ContMDiff.inl (n := ∞) (I := 𝓡 3) (M := S) (M' := M)).contMDiff_tangentMap
      (m := ∞) (by simp)).comp hi.neg_section
    have hr := ((ContMDiff.inr (n := ∞) (I := 𝓡 3) (M := S) (M' := M)).contMDiff_tangentMap
      (m := ∞) (by simp)).comp hi'
    refine ((hl.sumElim hr).congr ?_).contMDiffOn
    rintro (x | x)
    · refine congrArg (TotalSpace.mk _) (Eq.trans ?_
        (DFunLike.congr_fun (mfderiv_sumInl (p := Sum.inl x)) _).symm)
      exact map_neg (σ x) _
    · refine congrArg (TotalSpace.mk _) (Eq.trans ?_
        (DFunLike.congr_fun (mfderiv_sumInr (q' := x)) _).symm)
      rfl

end Manifold

end
