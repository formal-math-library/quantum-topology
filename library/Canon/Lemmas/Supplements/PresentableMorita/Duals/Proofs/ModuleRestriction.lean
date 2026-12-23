import Canon.Lemmas.InfinityCat.RestrictionSegal
import Canon.Lemmas.InfinityCat.SegalHomotopyAction
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.WordFibres

/-!
# The objects of a family of modules are left tensored

Leaving out the last letter of the words `(1, …, 1, 2)` takes the objects of a family of modules to
those of the algebra, and the objects of the modules are left tensored over these.

## Main result

* `Supplements.exists_isPointRestriction`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.HomotopyAction CategoryTheory.SegalAction

noncomputable section

namespace Supplements

variable {S : PrLModel} {F : PresheafFunctor S.proj S.toPrL}
  {N₀ : NDelta.over.{1} (fun _ : Fin 1 => ⦋1⦌) ⟶ CatInftyTimes.{0}}
  {Φ : NDelta.over.{1} DeltaN.two ⊗ Δ[1] ⟶ S.V}

/-- The values of the modules map to those of the algebra. -/
abbrev valuesCylinder (Φ : NDelta.over.{1} DeltaN.two ⊗ Δ[1] ⟶ S.V) :
    (NDelta.{1} 1 ⊗ Δ[1]) ⊗ Δ[1] ⟶ S.V :=
  lift (fst _ _ ▷ Δ[1] ≫ moduleCylinder) (fst _ _ ≫ snd _ _) ≫ Φ

/-- It starts at the values of the modules. -/
theorem ι₀_valuesCylinder : ι₀ ≫ valuesCylinder Φ = moduleValues Φ := by
  rw [← Category.assoc]
  refine congrArg (· ≫ Φ) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [Category.assoc, lift_fst, ι₀_comp_assoc]
    exact (congrArg (fst _ _ ≫ ·) (ι₀_nerveHomotopy moduleToAlgebra)).trans
      (whiskerRight_fst _ _).symm
  · rw [Category.assoc, lift_snd, ι₀_fst_assoc]
    exact (whiskerRight_snd _ _).symm

/-- It ends at the values of the algebra. -/
theorem ι₁_valuesCylinder
    (hN : NDelta.overMap (fun _ : Fin 1 => SimplexCategory.δ (n := 1) 2) ▷ Δ[1] ≫ Φ =
      fst _ _ ≫ N₀ ≫ F.functor) : ι₁ ≫ valuesCylinder Φ = fst _ _ ≫ algebraValues F N₀ := by
  have e : ι₁ ≫ valuesCylinder Φ = nerveMap algebraWords ▷ Δ[1] ≫
      NDelta.overMap (fun _ : Fin 1 => SimplexCategory.δ (n := 1) 2) ▷ Δ[1] ≫ Φ := by
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ Φ) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, lift_fst, ι₁_comp_assoc]
      exact (congrArg (fst _ _ ≫ ·) (ι₁_nerveHomotopy moduleToAlgebra)).trans rfl
    · rw [Category.assoc, lift_snd, ι₁_fst_assoc]
      rfl
  rw [e, hN, whiskerRight_fst_assoc]
  rfl

/-- **The objects of a family of modules are left tensored** over those of the algebra. -/
theorem exists_isPointRestriction
    (hΦ' : ∀ k, IsWordAlgebra S.proj (lift (𝟙 _) (SSet.const k) ≫ Φ))
    (hN : NDelta.overMap (fun _ : Fin 1 => SimplexCategory.δ (n := 1) 2) ▷ Δ[1] ≫ Φ =
      fst _ _ ≫ N₀ ≫ F.functor) :
    ∃ r ρ, IsPointRestriction F N₀ Φ r ρ ∧ IsTensored (baseFunctor (algebraPointsProj F N₀))
      (toBaseHo r) (ordinal 0) IsLastVertex := by
  have hw : IsCoCartesianFibration S.totalProj := isCoCartesianFibration_catElementsProj _
  have := S.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory S.V := quasicategory_of_innerFibration S.proj
  have : Quasicategory (Δ[1] : SSet.{1}) := SSet.ChainColimit.quasicategory_stdSimplex 1
  have : Quasicategory (NDelta.{1} 1) := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨ρ, hρ, hρ₀, hρc⟩ := hw.exists_coCartesian_homotopy
    (pullback.fst S.totalProj (moduleValues Φ)) (modulePointsProj Φ ▷ Δ[1] ≫ valuesCylinder Φ)
    (by rw [ι₀_comp_assoc, ι₀_valuesCylinder, pullback.condition])
  have h₁ : (ι₁ ≫ ρ) ≫ S.totalProj = (modulePointsProj Φ ≫ fst _ _) ≫ algebraValues F N₀ := by
    rw [Category.assoc, hρ, ι₁_comp_assoc, ι₁_valuesCylinder hN, Category.assoc]
  let r : modulePoints Φ ⟶ algebraPoints F N₀ := pullback.lift (ι₁ ≫ ρ) _ h₁
  have hr : r ≫ algebraPointsProj F N₀ = modulePointsProj Φ ≫ fst _ _ := pullback.lift_snd _ _ _
  have hρ₁ : ι₁ ≫ ρ = r ≫ pullback.fst _ _ := (pullback.lift_fst _ _ _).symm
  have hP : lift (r ≫ algebraPointsProj F N₀) (modulePointsProj Φ ≫ snd _ _) =
      modulePointsProj Φ := by
    rw [hr]
    exact CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _)
  have hA := IsPullback.of_hasPullback S.totalProj (algebraValues F N₀)
  have hM₀ := IsPullback.of_hasPullback S.totalProj (moduleValues Φ)
  have hM : IsPullback (pullback.fst S.totalProj (moduleValues Φ))
      (lift (r ≫ algebraPointsProj F N₀) (modulePointsProj Φ ≫ snd _ _)) S.totalProj
      (moduleValues Φ) := hP.symm ▸ hM₀
  refine ⟨r, ρ, ⟨hr, hρ₀, hρ₁, hρ.trans ?_, hρc⟩, isTensored_homotopy_of_segal (hw.of_isPullback hA)
    (hr.symm ▸ (hw.of_isPullback hM₀).comp (isCoCartesianFibration_fst_of_quasicategory _ _))
    (fun e he => isCoCartesianEdge_app_of_restriction hw hM hA hρ₀ hρ₁ hρc he) fun n =>
      exists_segal_of_restriction hw hM hA hρ₀ hρ₁ hρc (hP.symm ▸ hρ) ι₀_valuesCylinder
        (ι₁_valuesCylinder hN) (NDelta.lastVertexEdge n)
        fun k {x y₀ y₁} α β hα hβ T₀ T₁ h₀ h₁ =>
          isEquivalence_lift_modulePart (hΦ' k) n (hα.trans ?_) (hβ.trans ?_) h₀ h₁⟩
  · rw [← Category.assoc]
    refine congrArg (· ≫ Φ) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp
    · simp
  · have e : lift (SSet.const ((NDelta.pt fun _ => ⦋n⦌, k) :
        (NDelta.{1} 1 ⊗ Δ[1] : SSet.{1}) _⦋0⦌)) (𝟙 Δ[1]) ≫ valuesCylinder Φ =
          lift (lift (SSet.const (NDelta.pt fun _ => ⦋n⦌)) (𝟙 Δ[1]) ≫ moduleCylinder)
            (SSet.const k) ≫ Φ := by
      rw [← Category.assoc]
      refine congrArg (· ≫ Φ) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · rw [Category.assoc, lift_fst, lift_fst, lift_whiskerRight_assoc]
        rfl
      · rw [Category.assoc, lift_snd, lift_snd, lift_fst_assoc]
        rfl
    rw [e]
    refine (SSet.yonedaEquiv_comp _ _).trans (congrArg (Φ.app (op ⦋1⦌)) (Prod.ext ?_ ?_))
    · exact component_nerveHomotopy moduleToAlgebra (ordinal n)
    · exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => (Δ[1] : SSet.{1}).map r.op k) (Subsingleton.elim _ _)
  · refine congrArg (Φ.app (op ⦋1⦌)) (Prod.ext ?_ ?_)
    · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    · exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => (Δ[1] : SSet.{1}).map r.op k) (Subsingleton.elim _ _)

end Supplements

end
