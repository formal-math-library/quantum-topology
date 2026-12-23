import Canon.Lemmas.VonNeumann.ConnesFusion.Functoriality
import Canon.Lemmas.VonNeumann.AdjunctionTriangle

/-!
# Adjoints and unitary equivalence

A bimodule unitarily equivalent to an adjoint of `X` is an adjoint of `X`.

## Main results

* `VonNeumannAlgebra.Bimodule.Adjunction.nonempty_congr`: transport along a unitary.
-/

universe u

open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

open StandardForm

variable {H K L : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}

namespace RelativeTensorProduct

/-- A fusion with the second bimodule replaced by a unitarily equivalent one. -/
def congrSecond {S : StandardForm N} {X : Bimodule M N} {Y Y' : Bimodule N P}
    (F : RelativeTensorProduct S X Y) (W : Y.space ≃ₗᵢ[ℂ] Y'.space)
    (hl : ∀ n v, W (Y.left n v) = Y'.left n (W v))
    (hr : ∀ z v, W ((Y.right z).unop v) = (Y'.right z).unop (W v)) :
    RelativeTensorProduct S X Y' where
  toBimodule := F.toBimodule
  tmul ξ η := F.tmul ξ (W.symm η)
  inner_tmul ξ ξ' η η' := by
    rw [F.inner_tmul, ← W.inner_map_map, hl, W.apply_symm_apply, W.apply_symm_apply]
  dense_span := F.dense_span.mono (Submodule.span_mono (by
    rintro _ ⟨⟨ξ, η⟩, rfl⟩
    exact ⟨(ξ, W η), congrArg (F.tmul ξ) (W.symm_apply_apply η)⟩))
  left_tmul x ξ ξ' η h := F.left_tmul x ξ ξ' (W.symm η) h
  tmul_right z ξ η := by
    rw [F.tmul_right]
    refine congrArg (F.tmul ξ) (W.injective ?_)
    rw [hr, W.apply_symm_apply, W.apply_symm_apply]

/-- A fusion with the first bimodule replaced by a unitarily equivalent one. -/
def congrFirst {S : StandardForm N} {X X' : Bimodule M N} {Y : Bimodule N P}
    (F : RelativeTensorProduct S X Y) (W : X.space ≃ₗᵢ[ℂ] X'.space)
    (hl : ∀ m v, W (X.left m v) = X'.left m (W v))
    (hr : ∀ y v, W ((X.right y).unop v) = (X'.right y).unop (W v)) :
    RelativeTensorProduct S X' Y where
  toBimodule := F.toBimodule
  tmul ξ η := F.tmul ⟨(W.symm : X'.space →L[ℂ] X.space) ∘L ξ.1,
    mem_boundedVectors.2 fun y => ContinuousLinearMap.ext fun v => W.injective <| by
      show W (W.symm (ξ.1 ((S.right y).unop v))) = W ((X.right y).unop (W.symm (ξ.1 v)))
      rw [W.apply_symm_apply, hr, W.apply_symm_apply]
      exact DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 y) v⟩ η
  inner_tmul ξ ξ' η η' := by
    rw [F.inner_tmul]
    refine congrArg (fun n => ⟪η, Y.left n η'⟫_ℂ) (S.rep_injective ?_)
    refine ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun v => ?_
    rw [inner_rep_innerN, inner_rep_innerN]
    exact W.symm.inner_map_map _ _
  dense_span := F.dense_span.mono (Submodule.span_mono (by
    rintro _ ⟨⟨ξ, η⟩, rfl⟩
    refine ⟨(⟨(W : X.space →L[ℂ] X'.space) ∘L ξ.1, mem_boundedVectors.2 fun y =>
      ContinuousLinearMap.ext fun v => ?_⟩, η), ?_⟩
    · show W (ξ.1 ((S.right y).unop v)) = (X'.right y).unop (W (ξ.1 v))
      rw [← hr]
      exact congrArg W (DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 y) v)
    · exact congrArg (fun ζ => F.tmul ζ η) (Subtype.ext <| ContinuousLinearMap.ext fun v =>
        W.symm_apply_apply (ξ.1 v))))
  left_tmul x ξ ξ' η h := F.left_tmul x _ _ η <| by
    refine ContinuousLinearMap.ext fun v => W.injective ?_
    show W (W.symm (ξ'.1 v)) = W (X.left x (W.symm (ξ.1 v)))
    rw [h, hl, W.apply_symm_apply, W.apply_symm_apply]
    rfl
  tmul_right z ξ η := F.tmul_right z _ η

end RelativeTensorProduct

namespace Bimodule.Adjunction

/-- **Transport of an adjoint along a unitary.** -/
theorem nonempty_congr {S : StandardForm M} {T : StandardForm N} {X : Bimodule M N}
    {Y Y' : Bimodule N M} (a : Adjunction S T X Y) (W : Y.space ≃ₗᵢ[ℂ] Y'.space)
    (hl : ∀ n v, W (Y.left n v) = Y'.left n (W v))
    (hr : ∀ m v, W ((Y.right m).unop v) = (Y'.right m).unop (W v)) :
    Nonempty (Adjunction S T X Y') := by
  refine ⟨.ofTriangle (a.fusion.congrSecond W hl hr) (a.fusion'.congrFirst W hl hr) a.unit
    a.counit ?_ ?_⟩
  · intro ξ
    obtain ⟨Z, hZ, hZs⟩ := a.triangle ξ
    exact ⟨Z, fun η m x hm => hZ _ m x fun w => hm w, hZs⟩
  · intro η
    obtain ⟨Z, hZ, hZs⟩ := a.triangle' ⟨(W.symm : Y'.space →L[ℂ] Y.space) ∘L η.1,
      mem_boundedVectors.2 fun y => ContinuousLinearMap.ext fun v => W.injective <| by
        show W (W.symm (η.1 ((S.right y).unop v))) = W ((Y.right y).unop (W.symm (η.1 v)))
        rw [W.apply_symm_apply, hr, W.apply_symm_apply]
        exact DFunLike.congr_fun (mem_boundedVectors.1 η.2 y) v⟩
    refine ⟨(W : Y.space →L[ℂ] Y'.space) ∘L Z, fun ξ n y hn => ?_, fun w => ?_⟩
    · show W (Z (a.fusion.tmul ξ (W.symm y))) = Y'.left n y
      rw [hZ ξ n (W.symm y) fun v => hn v, hl, W.apply_symm_apply]
    · exact (congrArg W (hZs w)).trans (W.apply_symm_apply _)

end Bimodule.Adjunction

end VonNeumannAlgebra
