import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.InfinityCat.RelativeAdjoint.Triangles
import Canon.Lemmas.SatakeTheory.Existence.FinalSources

/-!
# The counit of an adjunction over a base consists of final arrows

Let a map of families over the nerve of a category have a section of final vertical arrows.  The
source of the section is a right adjoint, and on homotopy categories the arrows of the section are
natural and final among the arrows over identities.

## Main results

* `SatakeTheory.isFinalFrom_counit`: counits of adjunctions over a base.
* `SatakeTheory.exists_natTrans_isFinalFrom`: the arrows of a section.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Functor
open InfinityCat InfinityCat.vertArrows
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

/-- **The counit of an adjunction over a base** consists of final arrows. -/
theorem isFinalFrom_counit {𝒴 ℳ 𝒮 : Type*} [Category* 𝒴] [Category* ℳ] [Category* 𝒮]
    {Q : 𝒴 ⥤ 𝒮} {M : ℳ ⥤ 𝒮} {F : 𝒴 ⥤ ℳ} {G : ℳ ⥤ 𝒴} (adj : F ⊣ G) (hF : F ⋙ M = Q)
    (hG : G ⋙ Q = M) (hu : ∀ b, Q.IsHomLift (𝟙 (Q.obj b)) (adj.unit.app b))
    (hc : ∀ y, M.IsHomLift (𝟙 (M.obj y)) (adj.counit.app y)) (y : ℳ) :
    IsFinalFrom Q M F (M.obj y) (adj.counit.app y) := by
  refine ⟨hc y, fun b d hd => ⟨adj.homEquiv b y d, ⟨?_, ?_⟩, fun ψ ⟨_, hψ⟩ => ?_⟩⟩
  · have hb : Q.obj b = M.obj y := by
      subst hF
      exact IsHomLift.domain_eq M (𝟙 _) d
    have hGd : Q.IsHomLift (𝟙 (M.obj y)) (G.map d) := by
      subst hG
      exact isHomLift_map_of_comp G Q (𝟙 _) d
    have hub : Q.IsHomLift (𝟙 (M.obj y)) (adj.unit.app b) := hb ▸ hu b
    exact (adj.homEquiv_unit b y d) ▸ IsHomLift.comp_of_lift_id Q (M.obj y) _ _
  · exact (adj.homEquiv_counit ..).symm.trans ((adj.homEquiv b y).symm_apply_apply d)
  · exact (Equiv.symm_apply_eq _).1 ((adj.homEquiv_counit ..).trans hψ)

variable {D : Type u} [Category.{v} D]

/-- The components of a transformation over the base lie over identities. -/
theorem isHomLift_component {A B : SSet.QCat.{max u v}} {f g : A ⟶ B} {r : B.obj ⟶ nerve D}
    {h : A.obj ⊗ Δ[1] ⟶ B.obj} (h₀ : ι₀ ≫ h = f.hom) (h₁ : ι₁ ≫ h = g.hom) {t : A.obj ⟶ nerve D}
    (ht : h ≫ r = fst _ _ ≫ t) (x : A.obj _⦋0⦌) :
    (indexFunctor r).IsHomLift (𝟙 (nerveEquiv (t.app _ x))) (HoCat.component h h₀ h₁ x) := by
  refine isHomLift_homMk r _ _ ?_
  refine (SSet.yonedaEquiv_comp (lift (SSet.const x) (𝟙 Δ[1]) ≫ h) r).symm.trans ?_
  rw [Category.assoc, ht]
  refine (component_fst_comp t x).trans ((congrArg ((nerve D).σ 0)
    (nerveEquiv.symm_apply_apply (t.app _ x)).symm).trans ?_)
  exact congrArg Edge.edge (nerve.edgeMk_id (nerveEquiv (t.app _ x))).symm

variable {R T : SSet.{max u v}} {p : R ⟶ nerve D} {p' : T ⟶ nerve D} {F : R ⟶ T}

/-- **The arrows of a section of final vertical arrows** are natural and final on homotopy
categories. -/
theorem exists_natTrans_isFinalFrom (hF : F ≫ p' = p) [InnerFibration p] [InnerFibration p']
    {σ : T ⟶ vertArrows p' F (𝟙 T)} (hσ₁ : σ ≫ π₁ p' F (𝟙 T) = 𝟙 T) {G : T ⟶ R}
    (hσ₀ : σ ≫ π₀ p' F (𝟙 T) = G) (hσ : ∀ y, IsFinalOver (π₁ p' F (𝟙 T)) (σ.app _ y)) :
    ∃ c : mapHomotopyCategory ((truncation 2).map G) ⋙ mapHomotopyCategory ((truncation 2).map F) ⟶
        𝟭 _,
      ∀ y, IsFinalFrom (indexFunctor p) (indexFunctor p')
        (mapHomotopyCategory ((truncation 2).map F)) ((indexFunctor p').obj y) (c.app y) := by
  have := quasicategory_of_innerFibration p
  have := quasicategory_of_innerFibration p'
  obtain ⟨η, η₀, η₁, hη, ⟨a, ha, a₂, a₀, a₁⟩, c, hc, c₂, c₀, c₁⟩ :=
    exists_unit_of_isFinalOver σ hσ₁ hσ
  have ε₀ := ι₀_counit σ
  rw [hσ₀] at c₂ c₀ c₁ ε₀
  let C : SSet.QCat := ⟨R, inferInstance⟩
  let E : SSet.QCat := ⟨T, inferInstance⟩
  let L : C ⟶ E := ObjectProperty.homMk F
  let G' : E ⟶ C := ObjectProperty.homMk G
  let adj : InfinityCat.Adjunction L G' :=
    { unit := η
      counit := counit σ
      ι₀_unit := η₀
      ι₁_unit := η₁.trans (congrArg (F ≫ ·) hσ₀)
      ι₀_counit := ε₀
      ι₁_counit := ι₁_counit hσ₁
      left_triangle := ⟨a, a₂, a₀, a₁⟩
      right_triangle := ⟨c, c₂, c₀, c₁⟩ }
  have hG : G ≫ p = p' := by
    rw [← hσ₀, ← hF, Category.assoc]
    exact source_comp_proj hσ₁
  refine ⟨adj.homotopyCategoryAdjunction.counit, isFinalFrom_counit adj.homotopyCategoryAdjunction
    ((mapHomotopyCategory_comp_indexFunctor p' F).trans (congrArg indexFunctor hF))
    ((mapHomotopyCategory_comp_indexFunctor p G).trans (congrArg indexFunctor hG))
    (fun b => ?_) fun y => ?_⟩
  · obtain ⟨b, rfl⟩ := HomotopyCategory.mk_surjective b
    rw [hF] at hη
    exact isHomLift_component (f := 𝟙 C) (g := L ≫ G') adj.ι₀_unit adj.ι₁_unit hη b
  · obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective y
    exact isHomLift_component (f := G' ≫ L) (g := 𝟙 E) adj.ι₀_counit adj.ι₁_counit
      (counit_comp_proj hσ₁) y

end SatakeTheory
