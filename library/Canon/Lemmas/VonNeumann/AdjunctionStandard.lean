import Canon.Lemmas.VonNeumann.AdjunctionTriangle
import Canon.Lemmas.VonNeumann.StandardForm.Uniqueness

/-!
# Adjunctions and the choice of standard forms

An adjunction over one pair of standard forms gives one over any other pair.

## Main results

* `VonNeumannAlgebra.Bimodule.Adjunction.nonempty_congrStandard`: the change of standard forms.
-/

universe u

open scoped InnerProductSpace
open CategoryTheory

noncomputable section

namespace VonNeumannAlgebra

open StandardForm

variable {H K L : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}

namespace RelativeTensorProduct

/-- A fusion over another standard form of the middle algebra, along a unitary that commutes
with both actions. -/
def congrStandard {T T' : StandardForm N} {X : Bimodule M N} {Y : Bimodule N P}
    (F : RelativeTensorProduct T X Y) (u : T.space ≃ₗᵢ[ℂ] T'.space)
    (hl : ∀ n v, u (T.rep n v) = T'.rep n (u v))
    (hr : ∀ n v, u ((T.right n).unop v) = (T'.right n).unop (u v)) :
    RelativeTensorProduct T' X Y where
  toBimodule := F.toBimodule
  tmul ξ η := F.tmul ⟨ξ.1 ∘L (u : T.space →L[ℂ] T'.space),
    mem_boundedVectors.2 fun y => ContinuousLinearMap.ext fun v =>
      (congrArg ξ.1 (hr y v)).trans (DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 y) (u v))⟩ η
  inner_tmul ξ ξ' η η' := by
    rw [F.inner_tmul]
    refine congrArg (fun n => ⟪η, Y.left n η'⟫_ℂ) (T.rep_injective ?_)
    refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
    rw [inner_rep_innerN, ← u.inner_map_map w (T.rep _ v), hl, inner_rep_innerN]
    rfl
  dense_span := F.dense_span.mono (Submodule.span_mono (by
    rintro _ ⟨⟨ξ, η⟩, rfl⟩
    refine ⟨(⟨ξ.1 ∘L (u.symm : T'.space →L[ℂ] T.space),
      mem_boundedVectors.2 fun y => ContinuousLinearMap.ext fun v => ?_⟩, η), ?_⟩
    · obtain ⟨w, rfl⟩ := u.surjective v
      show ξ.1 (u.symm ((T'.right y).unop (u w))) = (X.right y).unop (ξ.1 (u.symm (u w)))
      rw [← hr, u.symm_apply_apply, u.symm_apply_apply]
      exact DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 y) w
    · exact congrArg (fun ζ => F.tmul ζ η) (Subtype.ext <| ContinuousLinearMap.ext fun v =>
        congrArg ξ.1 (u.symm_apply_apply v))))
  left_tmul x ξ ξ' η h := F.left_tmul x _ _ η <| by
    show ξ'.1 ∘L _ = X.left x ∘L (ξ.1 ∘L _)
    rw [h, ContinuousLinearMap.comp_assoc]
  tmul_right z ξ η := F.tmul_right z _ η

end RelativeTensorProduct

namespace Bimodule.Adjunction

variable {X : Bimodule M N} {Y : Bimodule N M} {S S' : StandardForm M} {T T' : StandardForm N}

/-- **An adjunction does not depend on the standard forms.** -/
theorem nonempty_congrStandard (a : Adjunction S T X Y) (S' : StandardForm M)
    (T' : StandardForm N) : Nonempty (Adjunction S' T' X Y) := by
  obtain ⟨v, hvl, -, hvr, -⟩ := S.exists_unitary S'
  obtain ⟨u, hul, -, hur, -⟩ := T.exists_unitary T'
  let us : T'.toBimodule ⟶ T.toBimodule :=
    (Bimodule.isoOfUnitary (X := T.toBimodule) (X' := T'.toBimodule) u hul hur).inv
  let r : (a.fusion.congrStandard u hul hur).toBimodule ⟶ S'.toBimodule :=
    a.counit ≫ (Bimodule.isoOfUnitary (X := S.toBimodule) (X' := S'.toBimodule) v hvl hvr).hom
  let s : T'.toBimodule ⟶ (a.fusion'.congrStandard v hvl hvr).toBimodule := us ≫ a.unit
  refine ⟨.ofTriangle (a.fusion.congrStandard u hul hur) (a.fusion'.congrStandard v hvl hvr)
    s r ?_ ?_⟩
  · intro ξ
    obtain ⟨Z, hZ, hZs⟩ := a.triangle ⟨ξ.1 ∘L (u : T.space →L[ℂ] T'.space),
      mem_boundedVectors.2 fun y => ContinuousLinearMap.ext fun w =>
        (congrArg ξ.1 (hur y w)).trans (DFunLike.congr_fun (mem_boundedVectors.1 ξ.2 y) (u w))⟩
    refine ⟨Z, fun η m x hm => hZ _ m x fun w => v.injective ?_, fun w => ?_⟩
    · rw [hvl]
      exact hm (v w)
    · exact (hZs (u.symm w)).trans (congrArg ξ.1 (u.apply_symm_apply w))
  · intro η
    obtain ⟨Z, hZ, hZs⟩ := a.triangle' ⟨η.1 ∘L (v : S.space →L[ℂ] S'.space),
      mem_boundedVectors.2 fun y => ContinuousLinearMap.ext fun w =>
        (congrArg η.1 (hvr y w)).trans (DFunLike.congr_fun (mem_boundedVectors.1 η.2 y) (v w))⟩
    refine ⟨Z, fun ξ n y hn => hZ _ n y fun w => u.injective ?_, fun w => ?_⟩
    · rw [hul]
      refine (hn (u w)).trans ?_
      refine (DFunLike.congr_fun (ContinuousLinearMap.adjoint_comp a.unit.toCLM
        (u.symm : T'.space →L[ℂ] T.space)) _).trans ?_
      exact DFunLike.congr_fun (LinearIsometryEquiv.adjoint_eq_symm u.symm) _
    · refine (congrArg Z ((DFunLike.congr_fun (ContinuousLinearMap.adjoint_comp
        (v : S.space →L[ℂ] S'.space) a.counit.toCLM) w).trans
          (congrArg (ContinuousLinearMap.adjoint a.counit.toCLM)
            (DFunLike.congr_fun (LinearIsometryEquiv.adjoint_eq_symm v) w)))).trans ?_
      exact (hZs (v.symm w)).trans (congrArg η.1 (v.apply_symm_apply w))

end Bimodule.Adjunction

end VonNeumannAlgebra

end
