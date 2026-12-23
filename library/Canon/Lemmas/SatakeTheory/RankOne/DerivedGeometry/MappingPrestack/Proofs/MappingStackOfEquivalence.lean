import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingStack
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.MappingPrestack.Proofs.ProductHomologyCriterion

/-!
# Maps into a derived stack form a derived stack

Let `k` be a `ℚ`-algebra over which semifree dg algebras model all animated algebras.  Coproduct
with a fixed algebra is the tensor product with a semifree model `Q` on models, so it keeps finite
products and étale faithfully flat maps.  Hence the prestack of maps from a prestack into a
derived stack is a derived stack.

## Main results

* `DerivedGeometry.isProductDiagram_translation`: coproduct with an algebra keeps products.
* `DerivedGeometry.isDerivedStack_mappingFibration_of_isEquivalence`: the mapping stack.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat SatakeTheory.RankOne.InfinityCat
  InfinityCat.LeftLocalization SimplicialCategory CommDGAlgCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Coproduct with a fixed algebra keeps finite products.** -/
theorem isProductDiagram_translation (hE : InfinityCat.IsEquivalence (toAnimated k))
    (s : (animatedAlgebras k) _⦋0⦌)
    (τ : animatedAlgebras k ⟶ pointTriples s (Over.mk (𝟙 (animatedAlgebras k))))
    (hτ : τ ≫ pointTriples.base s (Over.mk (𝟙 _)) = 𝟙 _)
    (hinit : ∀ a, IsInitialOver (pointTriples.base s (Over.mk (𝟙 _))) (τ.app _ a))
    {n : ℕ} {F : nerve (ProductShape.{u} n)ᵒᵖ ⟶ animatedAlgebras k} (hF : IsProductDiagram F) :
    IsProductDiagram (F ≫ τ ≫ pointTriples.hom s (Over.mk (𝟙 _))) := by
  have hp : ∀ v, (pointTriples.point s).app (op ⦋0⦌) (τ.app _ v) = v :=
    fun v => ConcreteCategory.congr_hom (NatTrans.congr_app hτ _) v
  obtain ⟨Q, ⟨q⟩⟩ := exists_model hE s
  obtain ⟨R, ⟨r⟩⟩ := exists_model hE ((pointTriples.point s).app _ (τ.app _
    (F.app _ (nerveEquiv.symm (op (WithTerminal.star : ProductShape.{u} n))))))
  choose S hS using fun i : Fin n => exists_model hE ((pointTriples.point s).app _ (τ.app _
    (F.app _ (nerveEquiv.symm
      (op (WithTerminal.incl.obj (Discrete.mk ⟨i⟩) : ProductShape.{u} n))))))
  let r' := fun i => (hS i).some
  let E := fun i : Fin n => (productLeg F ⟨i⟩).map τ
  choose φ hφ using fun i : Fin n => exists_modelledMap_eq hE
    (r.inv ≫ homotopyHom ((E i).map (pointTriples.point s)) ≫ (r' i).hom)
  have hsq : ∀ i, homotopyHom ((E i).map (pointTriples.point s)) ≫ (r' i).hom =
      r.hom ≫ modelledMap (φ i) := fun i => by rw [hφ, Iso.hom_inv_id_assoc]
  have hhom := (isProductDiagram_iff_bijective_homologyModuleMap hE F
    (eqToIso (congrArg homotopyObj (hp _).symm) ≪≫ r)
    (fun i => eqToIso (congrArg homotopyObj (hp _).symm) ≪≫ r' i) φ fun i => by
      refine (Category.assoc _ _ _).symm.trans (((congrArg (· ≫ (r' i).hom)
        (homMk_comp_eqToHom (productLeg F ⟨i⟩) ((E i).map (pointTriples.point s)) (hp _).symm
          (hp _).symm
          (ConcreteCategory.congr_hom (NatTrans.congr_app hτ _) _).symm)).trans
            (Category.assoc _ _ _)).trans ?_)
      exact (congrArg (_ ≫ ·) (hsq i)).trans (Category.assoc _ _ _).symm).1 hF
  obtain ⟨θ, hθ, hθl⟩ := exists_iso_tensor hE q (hinit _) r
  choose θ' hθ' hθl' using fun i => exists_iso_tensor hE q (hinit _) (r' i)
  have hnat := fun i => iso_tensor_natural q (hinit _) (E i) (φ i) (hsq i) hθ hθl (hθ' i) (hθl' i)
  have hleg : ∀ i : Fin n,
      productLeg (F ≫ τ ≫ pointTriples.hom s (Over.mk (𝟙 (animatedAlgebras k)))) ⟨i⟩ =
        (E i).map (pointTriples.hom s (Over.mk (𝟙 (animatedAlgebras k)))) := fun i =>
    SSet.Edge.ext rfl
  exact (isProductDiagram_iff_bijective_homologyModuleMap hE
    (F ≫ τ ≫ pointTriples.hom s (Over.mk (𝟙 (animatedAlgebras k))))
    (S := fun i => tensorObj (S i) Q) θ θ' (fun i => tensorMap (φ i) (𝟙 Q.1))
    fun i => by rw [hleg]; exact hnat i).2 fun d =>
      bijective_homologyModuleMap_tensor φ Q.2 hhom d

/-- **Maps into a derived stack form a derived stack.** -/
theorem isDerivedStack_mappingFibration_of_isEquivalence
    (hE : InfinityCat.IsEquivalence (toAnimated k)) {Z W : Over (animatedAlgebras k)}
    (hZ : SSet.leftFibrations Z.hom) (hW : IsDerivedStack W) :
    IsDerivedStack (mappingFibration Z W) :=
  isDerivedStack_mappingFibration hE hZ hW fun s τ hτ hinit =>
    ⟨fun _ _ hF => isProductDiagram_translation hE s τ hτ hinit hF,
      fun _ _ f he hff => isEtale_and_isFaithfullyFlat_translation f hE s τ hτ hinit he hff⟩

end SatakeTheory.RankOne.DerivedGeometry

end
