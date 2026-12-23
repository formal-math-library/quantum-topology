import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.InitialVertexEdges
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoconeFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FunctorHomotopy

/-!
# Comparisons of colimit cocones

A homotopy between two colimit cylinders which keeps the diagram moves the cone point along an
equivalence.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace SSet

variable {K X : SSet.{u}} {F : K ⟶ X} {k k' : K ⊗ Δ[1] ⟶ X} {z z' : X _⦋0⦌}

/-- A homotopy of colimit cylinders constant on the diagram moves the cone point along an
equivalence. -/
theorem IsColimitCylinder.isEquivalenceEdge (hk : IsColimitCylinder k z)
    (hk' : IsColimitCylinder k' z') (L : Homotopy k k') (e : Edge z z')
    (h₀ : ι₀ ▷ Δ[1] ≫ L.h = fst _ _ ≫ F)
    (h₁ : ι₁ ▷ Δ[1] ≫ L.h = snd _ _ ≫ yonedaEquiv.symm e.edge) : IsEquivalenceEdge_o e := by
  obtain ⟨F₀, H, hH, hη⟩ := hk
  obtain ⟨F₁, H', hH', hη'⟩ := hk'
  let S : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ (K ⊗ Δ[1]) ⊗ Δ[1] :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)
  have g₀ : ι₀ ≫ S ≫ L.h = fst _ _ ≫ F := by
    rw [← Category.assoc, show ι₀ ≫ S = ι₀ ▷ Δ[1] from
      SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl, h₀]
  have g₁ : ι₁ ≫ S ≫ L.h = snd _ _ ≫ yonedaEquiv.symm e.edge := by
    rw [← Category.assoc, show ι₁ ≫ S = ι₁ ▷ Δ[1] from
      SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl, h₁]
  let σ := coconeSpace_o.ofCylinder (yonedaEquiv.symm e.edge) (S ≫ L.h) g₀ g₁
  obtain rfl : F₀ = F := by
    rw [← H.h₀, hH, ← L.h₀, ← ι₀_comp_assoc, h₀]
    exact ι₀_fst_assoc _ _
  obtain rfl : F₁ = F₀ := by
    rw [← H'.h₀, hH', ← L.h₁, ← ι₁_comp_assoc, h₀]
    exact ι₁_fst_assoc _ _
  have hsrc : (coconeSpace_o F₁).δ 1 (σ.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 _))) =
      coconeSpace_o.ofHomotopy H := by
    rw [← δ_naturality_apply]
    refine CoconeSimplex.ext ((yonedaEquiv_symm_app_objEquiv_symm _ _).trans e.src_eq) ?_
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨p, q⟩, ε⟩ ↦ ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hH.symm m)
      ((p, ε) : (K ⊗ Δ[1]).obj m))
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app L.h₀ m)
      ((p, ε) : (K ⊗ Δ[1]).obj m))
    refine congrArg (L.h.app m) (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))
    ext i
    exact congrArg (fun y ↦ ((SimplexCategory.δ (1 : Fin 2)).toOrderHom y : ℕ))
      (Subsingleton.elim (α := Fin 1) _ 0)
  have htgt : (coconeSpace_o F₁).δ 0 (σ.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 _))) =
      coconeSpace_o.ofHomotopy H' := by
    rw [← δ_naturality_apply]
    refine CoconeSimplex.ext ((yonedaEquiv_symm_app_objEquiv_symm _ _).trans e.tgt_eq) ?_
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨p, q⟩, ε⟩ ↦ ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hH'.symm m)
      ((p, ε) : (K ⊗ Δ[1]).obj m))
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app L.h₁ m)
      ((p, ε) : (K ⊗ Δ[1]).obj m))
    refine congrArg (L.h.app m) (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))
    ext i
    exact congrArg (fun y ↦ ((SimplexCategory.δ (0 : Fin 2)).toOrderHom y : ℕ))
      (Subsingleton.elim (α := Fin 1) _ 0)
  refine isEquivalenceEdge_of_edge_eq ?_
    ((isEquivalenceEdge_of_isInitialVertex hη hη' (Edge.mk _ hsrc htgt)).map
      fun I ↦ I.map (coconeSpace_o.apex F₁))
  exact (yonedaEquiv_symm_app_objEquiv_symm e.edge (𝟙 _)).trans (X.map_id_apply _ _)

end SSet
