import Canon.Lemmas.MainEquivalence.Deformations.Proofs.FullSheaves
import Canon.Lemmas.MainEquivalence.HighestParts.DegreeParts

/-!
# Maps of graded representations of one degree

The maps of two graded representations of the same degree are those of the representations without
the grading.  So are the maps of their sheaves on the classifying stack.

## Main results

* `MainEquivalence.exists_map_corestrict_eq`: maps of representations.
* `MainEquivalence.exists_map_label_eq`: maps of sheaves.
-/

universe u

open CategoryTheory HopfAlgebra FDComod DerivedGeometry SatakeTheory.MainEquivalence WithConv
open scoped TensorProduct

noncomputable section

namespace MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {V W : FDComod k (H ⊗[k] AddMonoidAlgebra k ℤ)} {w : ℤ}

/-- The functionals of a representation of one degree depend only on their values in this degree. -/
theorem act_eq_of_degree (hV : HasWeight (degreeCocharacter k H) w V)
    (φ : H ⊗[k] AddMonoidAlgebra k ℤ →ₗ[k] k) : act φ V = act (φ ∘ₗ (ofDegree k H w).toLinearMap)
      (corestrictObj (graphHom (.id k H) 1).toCoalgHom V) := by
  let δ := weightFunctional (degreeCocharacter k H) w
  let q := (graphHom (BialgHom.id k H) 1).toCoalgHom
  let φ' := (φ ∘ₗ (ofDegree k H w).toLinearMap) ∘ₗ q.toLinearMap
  have hδ (x : V) : act δ V x = x := (act_weightFunctional_eq _ V (hV x) w).trans (if_pos rfl)
  have h₁ : φ ∘ₗ (ofDegree k H w).toLinearMap = φ' ∘ₗ (ofDegree k H w).toLinearMap :=
    LinearMap.ext fun a => congrArg (fun b => φ (ofDegree k H w b))
      (graphHom_one_ofDegree (j := BialgHom.id k H) a).symm
  refine LinearMap.ext fun x => ?_
  have h₂ := LinearMap.congr_fun (congrArg (fun φ => act (ofConv φ) V)
    (convMul_degreeCocharacter h₁)) x
  have h₃ := LinearMap.congr_fun (act_comp_act φ δ V) x
  have h₄ := LinearMap.congr_fun (act_comp_act δ φ' V) x
  have h₅ := h₃.trans (h₂.trans h₄.symm)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hδ, hδ] at h₅
  rw [act_corestrictObj]
  exact h₅

/-- **Maps of representations of one degree** are graded. -/
theorem exists_map_corestrict_eq (hV : HasWeight (degreeCocharacter k H) w V)
    (hW : HasWeight (degreeCocharacter k H) w W)
    (f : (corestrict (graphHom (.id k H) 1).toCoalgHom).obj V ⟶ (corestrict _).obj W) :
    ∃ g : V ⟶ W, (corestrict _).map g = f := by
  let q := (graphHom (BialgHom.id k H) 1).toCoalgHom
  let f' : V →ₗ[k] W := Hom.toLinearMap (M := corestrictObj q V) (N := corestrictObj q W) f
  refine ⟨ofHom f' (mem_homSubmodule_of_forall_act_comm _ fun φ => ?_), rfl⟩
  rw [act_eq_of_degree hV, act_eq_of_degree hW]
  exact act_comm _ f

/-- **Maps of the sheaves of two labels** of the same degree come from maps of the labels. -/
theorem exists_map_label_eq [CharZero k] [Algebra.FiniteType k H] {BG : Prestack k}
    {η : classifyingPoints k H ⟶ BG.obj} {G : _} (hG : IsRealisation η G)
    {ψ : H →ₐc[k] AddMonoidAlgebra k ℤ} {A B : (levelRepresentations ψ).FullSubcategory}
    (hA : HasWeight (degreeCocharacter k H) w A.obj)
    (hB : HasWeight (degreeCocharacter k H) w B.obj) :
    let V := (levelRepresentations ψ).ι ⋙ corestrict (graphHom (.id k H) 1).toCoalgHom ⋙ hG.sheaves
    ∀ f : V.obj A ⟶ V.obj B, ∃ g : A ⟶ B, V.map g = f := by
  intro V f
  have := hG.full_sheaves
  obtain ⟨f, rfl⟩ := hG.sheaves.map_surjective f
  obtain ⟨g, rfl⟩ := exists_map_corestrict_eq hA hB f
  exact ⟨(levelRepresentations ψ).homMk g, rfl⟩

end MainEquivalence
