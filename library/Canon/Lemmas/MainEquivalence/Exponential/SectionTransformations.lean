import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.InfinityCat.CoCartesianSectionsInitial
import Canon.Lemmas.InfinityCat.FamilyMemberTransport
import Canon.Lemmas.InfinityCat.InnerFibrationInverse

/-!
# Invertible maps of sections

An invertible morphism between coCartesian sections over a parameter space is an invertible homotopy
between the maps that these sections are.

## Main results

* `InfinityCat.exists_transformation_of_isInvertibleEdge`
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace InfinityCat

variable {X S K : SSet.{u}} {q : X ⟶ S} {G : K ⊗ NFin.{u} ⟶ S}

/-- **An invertible map of sections** is an invertible homotopy of the families. -/
theorem exists_transformation_of_isInvertibleEdge
    {x y : (underlying (coCartesianSectionsProj q G) : SSet.{u}) _⦋0⦌} (j : Edge x y)
    (hj : IsInvertibleEdge j) :
    ∃ h : K ⊗ Δ[1] ⟶ X,
      ι₀ ≫ h = (homVertexEquiv K X).symm x.1.1.1 ∧ ι₁ ≫ h = (homVertexEquiv K X).symm y.1.1.1 ∧
        h ≫ q = fst _ _ ≫ lift (𝟙 K) (SSet.const (NFin.pt.{u} 1)) ≫ G ∧
        IsInvertibleTransformation h := by
  let c := coCartesianSectionsProj q G
  let j' := j.map (underlying c).ι
  have hc : c.app _ j'.edge = NFin.{u}.σ 0 (NFin.pt.{u} 1) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp c (NFin.pt.{u} 1)) _)
      j.edge).trans (const_app_one _ _)
  refine ⟨MonoidalClosed.uncurry (SSet.yonedaEquiv.symm j'.edge ≫
    (coCartesianSections q G).ι ≫ fst _ _), ?_, ?_, ?_, fun v => ?_⟩
  · change lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ _ = _
    rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry,
      NatTrans.comp_app_apply, yonedaEquiv_symm_app_zero, j'.src_eq]
    rfl
  · change lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ _ = _
    rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry,
      NatTrans.comp_app_apply, yonedaEquiv_symm_app_one, j'.tgt_eq]
    rfl
  · have hc' : SSet.yonedaEquiv.symm j'.edge ≫ (coCartesianSections q G).ι ≫ snd _ _ =
          SSet.const (NFin.pt.{u} 1) := by
      refine (yonedaEquiv_symm_app (q := c) j'.edge).trans
        ((congrArg SSet.yonedaEquiv.symm hc).trans ?_)
      exact SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
        (congrArg (fun t : ⦋1⦌ ⟶ ⦋0⦌ => NFin.{u}.map t.op (NFin.pt.{u} 1))
          (Subsingleton.elim _ _)))
    rw [uncurry_coCartesianFamilies_comp, hc']
    simp only [← Category.assoc]
    congr 1
  · refine isInvertibleEdge_of_edge_eq ?_ (IsInvertibleEdge.map (IsInvertibleEdge.map hj
      (underlying c).ι) (coCartesianSectionsEval q G v))
    change _ = SSet.yonedaEquiv _
    rw [MonoidalClosed.uncurry_natural_left, ← comp_lift_const_assoc, ← coCartesianSectionsEval,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl

end InfinityCat

end
