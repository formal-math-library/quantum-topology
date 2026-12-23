import Canon.Lemmas.InfinityCat.PrLExchange.AdjointableGenerators
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.BarDetection
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.CartesianObjects
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ObjectActions

/-!
# The squares of the bar construction of a small module

Let `N` be the module of presheaves on a small module `N₀` over a small monoidal infinity-category
whose objects have duals.  The functors `N ⊗ S ⊗ ⋯ ⊗ S ⊗ L ⟶ N ⊗ S ⊗ ⋯ ⊗ S ⊗ L` of the bar
construction then have right adjoints that commute with the maps of modules `L ⟶ L'`.

## Main results

* `Supplements.isRightAdjointableSquare_bar`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open HigherCat InfinityCat InfinityCat.HomotopyAction InfinityCat.Operators
open InfinityCat.DeltaN (barOver)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace Supplements

/-- **The squares of the bar construction** of a small module `N₀` over a monoidal
infinity-category with duals are right adjointable. -/
theorem isRightAdjointableSquare_bar {S : PrLModel} (F : PresheafFunctor S.proj S.toPrL)
    {N₀ : NDelta.over.{1} (fun _ : Fin 1 => ⦋1⦌) ⟶ CatInftyTimes.{0}}
    (hN₀ : IsWordAlgebra CatInftyTimes.proj N₀)
    (hr : IsRigid (lastEndWords ⋙ liftDiagram smallPointsProj N₀))
    {Φ : NDelta.over.{1} DeltaN.two ⊗ Δ[1] ⟶ S.V} (hΦ : Φ ≫ S.proj =
      fst _ _ ≫ NDelta.overProj DeltaN.two ≫ NDelta.cut 1)
    (hΦ' : ∀ k, IsWordAlgebra S.proj (lift (𝟙 _) (SSet.const k) ≫ Φ))
    (hN : NDelta.overMap (fun _ : Fin 1 => SimplexCategory.δ (n := 1) 2) ▷ Δ[1] ≫ Φ =
      fst _ _ ≫ N₀ ≫ F.functor)
    {G : (NDelta.{1} 1 ⊗ Δ[1]) ⊗ Δ[1] ⟶ S.V} (hG₀ : ι₀ ≫ G = barWords ▷ Δ[1] ≫ Φ)
    {D : NDelta.{1} 1 ⊗ Δ[1] ⟶ (underlying S.proj : SSet.{1})}
    (hG₁ : ι₁ ≫ G = D ≫ (underlying S.proj).ι)
    (hG : ∀ k, IsCoCartesianEdge S.proj (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G)) ∧
      ∃ m, S.proj.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G)) =
        (NFin.fold m).edge)
    (a : (NDelta.{1} 1) _⦋1⦌) :
    IsRightAdjointableSquare S.objectsProj (SSet.yonedaEquiv.symm a ▷ Δ[1] ≫ D) := by
  have hq : IsCoCartesianFibration S.objectsProj := isCoCartesianFibration_catElementsProj _
  have hq' := S.isCoCartesianFibration_op_objectsProj
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory S.V :=
    have := S.isSymmetricMonoidal.isCoCartesianFibration.1
    quasicategory_of_innerFibration S.proj
  have : Quasicategory (underlying S.proj : SSet.{1}) :=
    have := S.isSymmetricMonoidal.isCoCartesianFibration.1
    quasicategory_fibre S.proj _
  let J := underlyingFamilies S.monoidal Δ[1]
  obtain ⟨H, h₀, h₁, hH⟩ := exists_barFolds hΦ hG₀ hG₁ hG
  -- the last member
  let L := wordObject hΦ (moduleWords.obj (ordinal 0))
  have hL : S.families.proj.app _ L = NFin.pt 1 :=
    (vertex_mem_fibre_iff _ _ _).1 ((mem_fibre_iff S.families _).2
      (homotopyIndex_obj_word (k := 1) S.families (pointwiseDiagram_proj hΦ)
        (moduleWords.obj (ordinal 0)).unop.hom))
  obtain ⟨l, hl⟩ : ∃ l, J.app _ l = L := by
    obtain ⟨l, hl⟩ := exists_comp_underlyingFamilies S.monoidal Δ[1] (SSet.const L : Δ[0] ⟶ _)
      (by rw [SSet.const_comp, hL])
    refine ⟨SSet.yonedaEquiv l, ?_⟩
    rw [← SSet.yonedaEquiv_comp, hl]
    exact SSet.const_app_vertex L (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{1})))
  have inj {m : SimplexCategoryᵒᵖ} : Function.Injective (J.app m) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app J).1 inferInstance m)
  -- maps that keep the last vertex
  have keep {X X' : DeltaN.{1} 1} (f : X' ⟶ X) (hf : (f 0).toOrderHom (Fin.last _) = Fin.last _) :
      IsAdjointableArrow S.objectsProj ((nerve.edgeMk f.op).map
        (MonoidalClosed.curry ((β_ _ _).hom ≫ D))) := by
    refine isAdjointableArrow_bar hΦ' hN h₀ h₁ hH hl hq' f fun {w e} he => ?_
    obtain ⟨w', he'⟩ := he.exists_comp_of_last F hΦ hΦ' hN f hf
    refine ⟨w', _, Edge.id l, Edge.id L, he', ?_,
      IsAdjointableArrow.of_isInvertibleEdge hq (isInvertibleEdge_id l), ?_⟩
    · exact (congrArg (S.families.total.σ 0) hl.symm).trans (σ_naturality_apply J 0 l).symm
    · exact ((congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans (Category.id_comp _)).symm
  refine isRightAdjointableSquare_of_generators hq hq' rfl (fun {n} i => ?_) (fun {n} i => ?_) a
  · rcases eq_or_ne i (Fin.last _) with rfl | hi
    · refine isAdjointableArrow_bar hΦ' hN h₀ h₁ hH hl hq' (lastBarFace n) fun {w e} he => ?_
      obtain ⟨w', e', he', h⟩ := he.exists_comp F hΦ hΦ' hN (lastBarFace n)
      obtain ⟨s, u, u', hu, hu', h'⟩ := he.exists_isObjectAction F hΦ hN
      have e₁ : (arrowFamilies (underlying S.proj : SSet.{1})).δ 1 u = l := inj (by
        rw [δ_naturality_apply, ← hu', u'.src_eq, hl])
      have e₀ : (arrowFamilies (underlying S.proj : SSet.{1})).δ 0 u = l := inj (by
        rw [δ_naturality_apply, ← hu', u'.tgt_eq, hl])
      exact ⟨w', e', Edge.mk u e₁ e₀, u', he', hu',
        IsObjectAction.isAdjointableArrow hN₀ hr hΦ' hN _ hu, h.trans (congrArg (· ≫ e') h')⟩
    · exact keep (X' := DeltaN.of fun _ => ⦋n⦌) (X := nextOrdinal n) (fun _ => SimplexCategory.δ i)
        (Fin.succAbove_ne_last_last hi)
  · exact keep (X' := nextOrdinal n) (X := DeltaN.of fun _ => ⦋n⦌) (fun _ => SimplexCategory.σ i)
      (Fin.predAbove_right_last)

end Supplements

end
