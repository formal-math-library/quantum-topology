import Canon.Lemmas.InfinityCat.CatInftyTimes.Proofs.AlgebraFamilies
import Canon.Lemmas.InfinityCat.Proofs.MonicAlgebras
import Canon.Lemmas.InfinityCat.Proofs.PresheafOperad.MonicPresheaves
import Canon.Lemmas.InfinityCat.Proofs.SplitOpposite
import Canon.Lemmas.InfinityCat.Proofs.SuboperadAlgebras
import Canon.Lemmas.Supplements.PresentableMorita.Presentable
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.AlgebraFamilies
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.CategoriesCore
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.SplitCategories

/-!
# Idempotent complete rigid braided categories and their presheaves

The presheaves on a rigid braided category are an algebra with two compatible multiplications among
the presentable infinity-categories.  The rigid braided categories in which all idempotents split
are determined by these algebras, with their equivalences.

## Main result

* `Supplements.isComponentEquivalence_presheafAlgebras`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet HigherCat
  InfinityCat HigherFusion

noncomputable section

namespace Supplements

variable {S : PrLModel} (F : PresheafFunctor S.proj S.toPrL)
  {f : nerve RigidBraided ⟶ (InfinityCat.core
    (algebraSections CatInftyTimes.symmetricMonoidal.{0} 2 : SSet.{1}) : SSet.{1})}
  (hf : AreNaturallyEquivalent (f ▷ _ ≫ algebraFamily _ 2 ≫ CatInftyTimes.product)
    (smallCategories (RigidBraided.categories ⋙
      (Functor.whiskeringRight _ _ _).obj CatObj.strictOpposite)))

include hf

/-- The algebras that rigid braided categories are, with their equivalences, are a union of path
components of all algebras. -/
theorem isComponentEquivalence_categoryAlgebras : IsComponentEquivalence f := by
  have : Quasicategory CatInfty.{0} := quasicategory_catInfty
  refine (isComponentEquivalence_algebraSections (C := CatInftyTimes.symmetricMonoidal.{0}) 2
    CatInftyTimes.isCartesianStructure_product).1.comp_iff.1
      (RigidBraided.isComponentEquivalence_of_oppositeCategories ?_)
  have e : (f ≫ coreMap ((algebraSections CatInftyTimes.symmetricMonoidal.{0} 2).ι ≫
      (ihom (NDelta.{1} 2)).map CatInftyTimes.product)) ▷ _ ≫ coreFamily =
        f ▷ _ ≫ algebraFamily _ 2 ≫ CatInftyTimes.product := by
    rw [whiskerRight_comp_coreFamily, Category.assoc, coreMap_ι, ← Category.assoc,
      ← Category.assoc, MonoidalClosed.uncurry_natural_right, Category.assoc,
      MonoidalClosed.uncurry_natural_left, Category.assoc, Category.assoc]
    exact (BraidedCategory.braiding_naturality_left_assoc f _ _).symm
  rwa [e]

/-- The underlying infinity-category of the algebra of a rigid braided category in which all
idempotents split is one in which all idempotents split. -/
theorem splitsIdempotents_categoryAlgebra {C : RigidBraided} (hC : splitIdempotents C) :
    SplitsIdempotents (CatInfty.obj (CatInftyTimes.product.app (op ⦋0⦌)
      (((homVertexEquiv _ _).symm (f.app (op ⦋0⦌) (nerveEquiv.symm C)).1.1).app _
        (NDelta.corolla 2)))) := by
  let x : (nerve RigidBraided) _⦋0⦌ := nerveEquiv.symm C
  have e : ((homVertexEquiv _ _).symm (f.app (op ⦋0⦌) x).1.1).app (op ⦋0⦌) (NDelta.corolla 2) =
      (f ▷ _ ≫ algebraFamily _ 2).app (op ⦋0⦌) (x, NDelta.corolla 2) := by
    refine (congrArg (fun t => t.app (op ⦋0⦌) (NDelta.corolla 2))
      (homVertexEquiv_symm_app_eq_lift_comp_uncurry (f ≫ (InfinityCat.core _).ι ≫
        (algebraSections CatInftyTimes.symmetricMonoidal.{0} 2).ι) x)).trans ?_
    rw [MonoidalClosed.uncurry_natural_left]
    exact congrArg (fun z => (MonoidalClosed.uncurry ((InfinityCat.core _).ι ≫
      (algebraSections CatInftyTimes.symmetricMonoidal.{0} 2).ι)).app (op ⦋0⦌)
        (NDelta.corolla 2, f.app _ z)) (const_app_zero x (NDelta.corolla 2))
  refine (congrArg (fun v => SplitsIdempotents
    (CatInfty.obj (CatInftyTimes.product.app (op ⦋0⦌) v))) e).mpr ?_
  obtain ⟨H, h₀, h₁, hH⟩ := hf
  have hi : InfinityCat.IsInvertibleEdge (MapEdge.component H h₀ h₁ (x, NDelta.corolla 2)) :=
    isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hH (x, NDelta.corolla 2))
  have hI : ![⦋1⦌, ⦋1⦌] = fun _ : Fin 2 => ⦋1⦌ := by
    ext i
    fin_cases i <;> rfl
  have hs := (splitIdempotents_iff_categories C).1 hC
  rw [hI] at hs
  obtain ⟨hc, hd, k, hk₁, hk₂⟩ := CatTransfer.isEquivalence_functor hi
  exact SplitsIdempotents.of_isEquivalence (f := k) ⟨hd, hc, _, hk₂.symm, hk₁.symm⟩
    hs.strictOpposite

/-- **The rigid braided categories in which all idempotents split are determined by their algebras
of presheaves**, with their equivalences. -/
theorem isComponentEquivalence_presheafAlgebras
    {Ψ : (algebraSections CatInftyTimes.symmetricMonoidal.{0} 2 : SSet.{1}) ⟶
      (algebraSections ⟨S.V, S.proj, S.isSymmetricMonoidal⟩ 2 : SSet.{1})}
    (hΨ : Ψ ≫ (algebraSections _ 2).ι = (algebraSections _ 2).ι ≫ (ihom _).map F.functor) :
    IsComponentEquivalence (nerveMap splitIdempotents.ι ≫ f ≫ coreMap Ψ) := by
  have hι : IsComponentEquivalence (nerveMap splitIdempotents.ι) :=
    ⟨_, 𝟙 _, _, Category.id_comp _, HigherCat.isWeakEquivalence_id _,
      isPathComponentInclusion_nerveMap_ι fun g => splitIdempotents_iff g⟩
  have hg := (isComponentEquivalence_categoryAlgebras hf).comp_iff.2 hι
  have hp := CatInftyTimes.symmetricMonoidal.{0}.isSymmetricMonoidal
  have hq := S.isSymmetricMonoidal
  rw [← Category.assoc]
  refine IsMonic.isComponentEquivalence_comp_coreMap (b := NDelta.cut 2)
    (E := {e | NDelta.IsInertEdge e}) F.functor_proj (F.isMonic S.isEquivalence)
    Checks.SymmetricMonoidalOperad.isInfinityOperad Checks.SymmetricMonoidalOperad.isInfinityOperad
    F.isCoCartesianEdge hΨ hg fun x k => ?_
  obtain ⟨C, rfl⟩ := nerveEquiv.symm.surjective x
  have hs := sectionsWith_vertex (P := fun A => ∀ e, NDelta.IsInertEdge e →
    IsCoCartesianEdge CatInftyTimes.proj (A.app _ e)) (m := NDelta.cut 2)
      (f.app (op ⦋0⦌) (nerveEquiv.symm C.obj)).1
  exact app_mem_fullSuboperad_of_corolla hs.1 hs.2 (c := ⟨_, (vertex_mem_fibre_iff _ _ _).2
    ((congrArg (fun t => t.app (op ⦋0⦌) (NDelta.corolla 2)) hs.1).trans (NDelta.cut_corolla 2))⟩)
      rfl (splitsIdempotents_categoryAlgebra hf C.property) k

end Supplements

end
