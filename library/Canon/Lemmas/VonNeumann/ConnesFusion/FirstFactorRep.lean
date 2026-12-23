/-
Representations and isometries carried to a fusion from its first factor.
-/
import Canon.Lemmas.VonNeumann.AdjunctionExpectation
import Canon.Lemmas.VonNeumann.ConnesFusion.Invertible
import Canon.Lemmas.VonNeumann.DualizableIndex

/-!
# The first factor of a fusion

A normal representation on the first factor that commutes with the right action gives a normal
representation on the fusion. An isometry of the first factor into the standard space that keeps
the right action carries the fusion isometrically into the second factor.

## Main results

* `VonNeumannAlgebra.RelativeTensorProduct.exists_rep_first`: this representation.
* `VonNeumannAlgebra.RelativeTensorProduct.exists_isometry_of_standard`: this isometry.
-/

universe u

open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra.RelativeTensorProduct

open StandardForm

variable {H₀ H K L : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}
  {S : StandardForm N} {X : Bimodule M N} {Y : Bimodule N P} (F : RelativeTensorProduct S X Y)

/-- **A representation on the first factor acts on the fusion.** -/
theorem exists_rep_first {Q : VonNeumannAlgebra H₀}
    (π : Q.toStarSubalgebra →⋆ₐ[ℂ] (X.space →L[ℂ] X.space)) (hπ : IsNormalMap fun a => π a)
    (hc : ∀ a y, π a ∘L (X.right y).unop = (X.right y).unop ∘L π a) :
    ∃ Φ : Q.toStarSubalgebra →⋆ₐ[ℂ] (F.toBimodule.space →L[ℂ] F.toBimodule.space),
      IsNormalMap (fun a => Φ a) ∧ ∀ a (ξ ξ' : S.boundedVectors X) η,
        (ξ'.1 : S.space →L[ℂ] X.space) = π a ∘L ξ.1 →
          Φ a (F.tmul ξ η) = F.tmul ξ' η := by
  let Φ : Q.toStarSubalgebra →⋆ₐ[ℂ] (F.toBimodule.space →L[ℂ] F.toBimodule.space) :=
    { toFun := fun a => F.mapFirst F (π a) (hc a)
      map_one' := (F.mapFirst_congr F (map_one π) (hc 1) fun y => rfl).trans (F.mapFirst_one _)
      map_mul' := fun a b => (F.mapFirst_congr F (map_mul π a b) (hc _)
        (fun y => by rw [← map_mul]; exact hc _ y)).trans (F.mapFirst_mul _ _ (hc a) (hc b) _)
      map_zero' := (F.mapFirst_congr F (map_zero π) (hc 0) fun y => by
        rw [← map_zero π]; exact hc 0 y).trans (F.mapFirst_zero F _)
      map_add' := fun a b => (F.mapFirst_congr F (map_add π a b) (hc _)
        (fun y => by rw [← map_add]; exact hc _ y)).trans (F.mapFirst_add F _ _ (hc a) (hc b) _)
      commutes' := fun c => (F.mapFirst_congr F (show π (algebraMap ℂ _ c) = c • 1 by
          rw [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one]) (hc _)
          (fun y => by
            rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]; rfl)).trans
        ((F.mapFirst_smul F c 1 (fun y => rfl) _).trans
          ((congrArg (c • ·) (F.mapFirst_one _)).trans (Algebra.algebraMap_eq_smul_one c).symm))
      map_star' := fun a => ((F.adjoint_mapFirst F (π a) (hc a)).trans
        (F.mapFirst_congr F (by rw [← ContinuousLinearMap.star_eq_adjoint, map_star]) _ _)).symm }
  refine ⟨Φ, F.isNormalMap_mapFirst hπ hc, fun a ξ ξ' η h => ?_⟩
  show F.mapFirst F (π a) (hc a) (F.tmul ξ η) = _
  rw [mapFirst_tmul]
  exact congrArg (F.tmul · η) (Subtype.ext h.symm)

/-- **An isometry into the standard space carries the fusion into the second factor.** An operator
of the first factor that the isometry turns into an element of the middle algebra goes to the
action of that element, and operators of the second factor that commute with the middle algebra
are kept. -/
theorem exists_isometry_of_standard (v : X.space →L[ℂ] S.space)
    (hv : ContinuousLinearMap.adjoint v ∘L v = 1)
    (hr : ∀ y, v ∘L (X.right y).unop = (S.right y).unop ∘L v) :
    ∃ Ψ : F.toBimodule.space →ₗᵢ[ℂ] Y.space,
      (∀ (a : X.space →L[ℂ] X.space) (n : N.toStarSubalgebra) (ξ ξ' : S.boundedVectors X) η,
        (ξ'.1 : S.space →L[ℂ] X.space) = a ∘L ξ.1 → v ∘L a = S.rep n ∘L v →
          Ψ (F.tmul ξ' η) = Y.left n (Ψ (F.tmul ξ η))) ∧
      ∀ (b : Y.space →L[ℂ] Y.space), (∀ n, b ∘L Y.left n = Y.left n ∘L b) →
        ∀ ξ η, Ψ (F.tmul ξ (b η)) = b (Ψ (F.tmul ξ η)) := by
  let U : S.space ≃ₗᵢ[ℂ] S.toBimodule.space := LinearIsometryEquiv.refl ℂ S.space
  have hU : ∀ y w, U ((S.right y).unop w) = (S.toBimodule.right y).unop (U w) := fun _ _ => rfl
  let G : RelativeTensorProduct S S.toBimodule Y := ofUnitaryFirst U hU Y
  let v' : X.space →L[ℂ] S.toBimodule.space := v
  have hr' : ∀ y, v' ∘L (X.right y).unop = (S.toBimodule.right y).unop ∘L v' := hr
  let f : F.toBimodule.space →L[ℂ] Y.space := F.mapFirst G v' hr'
  have hf : ∀ ξ η, f (F.tmul ξ η) =
      Y.left (S.coord U hU (S.boundedVectorsComp v' hr' ξ)) η :=
    fun ξ η => F.mapFirst_tmul G v' hr' ξ η
  have hff : ContinuousLinearMap.adjoint f ∘L f = 1 := by
    refine F.ext_tmul fun ξ η => ?_
    show ContinuousLinearMap.adjoint (F.mapFirst G v' hr') (F.mapFirst G v' hr' (F.tmul ξ η)) =
      F.tmul ξ η
    rw [F.adjoint_mapFirst G v' hr', mapFirst_tmul, mapFirst_tmul]
    refine congrArg (F.tmul · η) (Subtype.ext ?_)
    show ContinuousLinearMap.adjoint v ∘L (v ∘L ξ.1) = ξ.1
    rw [← ContinuousLinearMap.comp_assoc, hv]
    exact ContinuousLinearMap.id_comp _
  let Ψ : F.toBimodule.space →ₗᵢ[ℂ] Y.space :=
    { toLinearMap := f.toLinearMap
      norm_map' := (f.norm_map_iff_adjoint_comp_self).2 hff }
  refine ⟨Ψ, fun a n ξ ξ' η hξ han => ?_, fun b hb ξ η => ?_⟩
  · show f (F.tmul ξ' η) = Y.left n (f (F.tmul ξ η))
    rw [hf, hf, ← mul_apply_eq_comp, ← map_mul]
    refine congrArg (fun m => Y.left m η) (S.coord_eq U hU fun w => ?_)
    rw [map_mul, mul_apply_eq_comp]
    show S.rep n (U (S.rep _ w)) = v (ξ'.1 w)
    rw [S.apply_coord U hU, hξ]
    exact (DFunLike.congr_fun han (ξ.1 w)).symm
  · show f (F.tmul ξ (b η)) = b (f (F.tmul ξ η))
    rw [hf, hf]
    exact (DFunLike.congr_fun (hb _) η).symm

end VonNeumannAlgebra.RelativeTensorProduct
