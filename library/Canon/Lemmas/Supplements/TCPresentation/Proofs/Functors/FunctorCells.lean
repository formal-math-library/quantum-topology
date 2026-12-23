/-
The 2-morphisms of the part on the finite tensor categories are the bimodule functors.
-/
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Functors.Cylinders
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Functors.TransformationDiagrams
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Functors.TwoMorphisms
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Labelling.BimoduleFunctors
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Transformations.FunctorTransformations

/-!
# Bimodule functors as 2-morphisms

Let a natural family of maps write strings.  Every 2-morphism between the images of two bimodule
categories is homotopic to the image of a bimodule functor.

## Main results

* `Supplements.π₀_mk_eq_of_iso`: 2-morphisms whose transformations are isomorphic are homotopic.
* `Supplements.WritesStrings.curry_twoDiagram`: the diagram of the image of a bimodule functor.
* `Supplements.WritesStrings.exists_functor`: the 2-morphisms are bimodule functors.
-/

universe w

noncomputable section

open CategoryTheory Opposite Simplicial SSet InfinityCat HigherCat HigherCat.Bridge MonoidalCategory
open CartesianMonoidalCategory (fst)
open CobordismLow.DualLink (IsComponentInclusion)
open Canon.GammaSpace Canon.MultiSimplicialSpace Published2.DuskinNerve
open Canon (MultiSimplicialSpace)
open BraidedDualizability.BrTensModel.Small (UTrans)
open ComparisonTheorems.TCPresentation ComparisonTheorems.TCPresentation.Points
open ComparisonTheorems.TCPresentation.Diagrams (restrictFunctor)

namespace Supplements

variable {k : Type w} [Field k]

/-- The maps of pointed finite sets below the 1-cells of the diagram of a map to the rows. -/
theorem mk₁_baseMap_homEquiv_symm {S : SSet.{w + 2}} (l : (Fin 1 → SimplexCategory)ᵒᵖ)
    (v : S ⟶ duskinNerve (Chains (RexOp.{w} k) (l.unop 0))) {a b : S _⦋0⦌} (e : Edge a b) :
    ComposableArrows.mk₁ (baseMap (RexOp.proj k)
      (Functor.obj ((Diagram.homEquiv.symm v).map e) 0)) =
        ((rowsProj (RexOp.proj k)).app l).app _ (v.app _ e.edge) := by
  obtain ⟨X, rfl⟩ := Diagram.homEquiv.surjective v
  rw [Equiv.symm_apply_apply]
  exact (rowsProj_app_cellEdge (RexOp.proj k) l _).symm.trans (congrArg _ (toHom_app_edge X e).symm)

variable {Y T : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1} (hι : IsAlgRowsEmbedding (rexProj k) ι)

section

include hι

/-- The 1-cells of the diagrams of points lie over maps of pointed finite sets that depend on the
multi-index alone. -/
theorem mk₁_baseMap_pointDiagram {K : Fin (1 + 1 + 1) → SimplexCategory}
    (y : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌) {a b : (cellShape K) _⦋0⦌} (e : Edge a b) :
    ComposableArrows.mk₁ (baseMap (RexOp.proj k)
      (Functor.obj ((pointDiagram (ι.app (1 : ℕ)) y).map e) 0)) =
        ((cellIncl K).hom ≫ fst _ _ ≫ valueBase (1 : ℕ) _).app _ e.edge := by
  refine Eq.trans (mk₁_baseMap_homEquiv_symm (op ((dropFunctor (1 + 1) 1).obj K))
    ((cellIncl K).hom ≫ pointValue (((ι.app (1 : ℕ)).app (op K)).app _ y)) e) ?_
  have h := pointValue_comp_proj (π := rexProj k) (RexOp.isSymmetricMonoidal_rowsProj k) hι y
  exact congrArg (fun φ => ((cellIncl K).hom ≫ φ).app _ e.edge) h

/-- The 1-cells of the diagrams of 2-morphisms lie over the same maps of pointed finite sets. -/
theorem mk₁_baseMap_twoDiagram_eq {X : MultiSimplicialSpace.{w + 2} 3} (j : X ⟶ Y.obj (1 : ℕ))
    {x y : X.Object} {f g : (Hom x y).Object} (z z' : (Hom f g).Object)
    {a b : (cellShape (double ⦋1⦌ ⦋1⦌)) _⦋0⦌} (e : Edge a b) :
    ComposableArrows.mk₁ (baseMap (RexOp.proj k) ((twoDiagram (j ≫ ι.app (1 : ℕ)) z).map e)) =
      ComposableArrows.mk₁
        (baseMap (RexOp.proj k) ((twoDiagram (j ≫ ι.app (1 : ℕ)) z').map e)) := by
  have h := mk₁_baseMap_pointDiagram hι ((j.app _).app _ ((twoIncl f g).app _ z)) e
  have h' := mk₁_baseMap_pointDiagram hι ((j.app _).app _ ((twoIncl f g).app _ z')) e
  exact h.trans h'.symm

/-- Two 2-morphisms are homotopic if a modification that is an identity at the ends joins their
transformations. -/
theorem π₀_mk_eq_of_iso {i : T ⟶ Y} (hi : ∀ K, IsComponentInclusion ((i.app (1 : ℕ)).app K))
    {x y : ((toGammaSpace T).level 1).Object} {f g : (Hom x y).Object} {z z' : (Hom f g).Object}
    {X X' : Diagrams (chainShape.{w + 2} 1) (RexOp k)} {σ τ : X ⟶ X'}
    (hσ : curry (twoDiagram (levelMap i ≫ ι.app (1 : ℕ)) z) = arrowDiagram σ)
    (hτ : curry (twoDiagram (levelMap i ≫ ι.app (1 : ℕ)) z') = arrowDiagram τ) (β : σ ≅ τ)
    (hβ : ∀ p, ∃ h, (restrictFunctor (endMap p) _ _).map β.hom = eqToHom h) :
    SSet.π₀.mk z = SSet.π₀.mk z' := by
  obtain ⟨Z, h₀, h₁, hZ, h₂, h₃, h₄⟩ := exists_cylinder β hσ hτ
  obtain ⟨e, he⟩ := exists_edge_of_diagram (K := double ⦋1⦌ ⦋1⦌) hι hi
    (h₀.trans (constDiagram_eval _)) (h₁.trans (constDiagram_eval _)) hZ
  refine π₀_mk_eq_of_edge (z := z) (z' := z') e (fun p => ?_) fun p => ?_
  · have hw := (hasConstantEnds_twoIncl f g).1.map_eq (leftMap (SimplexCategory.δ p)) rfl z z'
    have : IsIso ((leftMap (a := ⦋1⦌) (b := ⦋1⦌) (SimplexCategory.δ p)) 2) :=
      inferInstanceAs (IsIso (𝟙 ⦋0⦌))
    rw [toGammaSpace_level_map] at hw ⊢
    exact he (leftMap (SimplexCategory.δ p)) (Chains.constDiagram ⦋0⦌ _) hw
      ((congrArg (fun φ => Z.comap (φ ▷ Δ[1])) (cellShapeMap_leftMap p)).trans
        (h₄ (endMap p) (comap_endMap_twoDiagram_eq _ z z' p) (hβ p)))
  · have hw := (hasConstantEnds_twoIncl f g).2.map_eq (rightMap (SimplexCategory.δ p)) rfl z z'
    have : IsIso ((rightMap (a := ⦋1⦌) (b := ⦋1⦌) (SimplexCategory.δ p)) 2) :=
      inferInstanceAs (IsIso (𝟙 ⦋0⦌))
    rw [toGammaSpace_level_map] at hw ⊢
    obtain ⟨Z', hZ'⟩ : ∃ Z', Z.comap (cellShapeMap (rightMap (SimplexCategory.δ p)) ▷ Δ[1]) =
        Diagram.comap (fst _ _) Z' := by
      fin_cases p
      · exact exists_comap_whiskerRight_eq cellShapeMap_rightMap.2 h₃
      · exact exists_comap_whiskerRight_eq cellShapeMap_rightMap.1 h₂
    exact he (rightMap (SimplexCategory.δ p)) Z' hw hZ'

end

variable {C D : Canon.FiniteTensorCat.{w, w, w + 1} k}
  {M N : Canon.FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}

/-- The chain of strings of a bimodule functor. -/
abbrev functorString (F : Canon.BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier) :
    Fin ((⦋0⦌ : SimplexCategory).len + 1) ⥤
      (Canon.moritaCondition k).StringsWith ![M.moritaLevel, N.moritaLevel] :=
  ComposableArrows.mk₀ (Canon.LevelString.ofHomFunctor
    (W := fun i => (![M.moritaLevel, N.moritaLevel] i).1).obj ((moritaHom M N).obj F))

namespace WritesStrings

variable [PerfectField k] {U : UTrans (normalMorita k).stringSpace.anchored (toGammaSpace Y)}
  (hU : WritesStrings ι U)

include hU

/-- The diagram of the image of a bimodule functor is that of its transformation. -/
theorem curry_twoDiagram
    (F : ULift.{w + 2} (Canon.BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier)) :
    curry (twoDiagram (levelMap (tensorPart.inclusion ι) ≫ ι.app (1 : ℕ))
      ((((hU.cellImages hι).2 C D).2 M N).1 F)) = arrowDiagram ((functorTrans M N).obj F.down) := by
  have h : functorString F.down ⋙
      Canon.LevelCondition.stringIncl ![M.moritaLevel, N.moritaLevel] =
        stringChain ((normalMoritaCellData k).cells.anchor.functor F.down).1.1.1 :=
    ComposableArrows.ext₀ rfl
  have hn : ∀ i, IsNormal ((functorString F.down).obj i) :=
    isNormal_of_comp_eq (K := double ⦋1⦌ ⦋1⦌) (X := functorString F.down) h
  exact curry_eval_of_curry ((congrArg curry (hU.partDiagram_eq hι (K := double ⦋1⦌ ⦋1⦌)
    ((normalMoritaCellData k).cells.anchor.functor F.down).1.1 h hn)).trans
      (curry_stringDiagramOver (chainPlaces 1) (functorString F.down) hn)) 0

/-- **The 2-morphisms** between the images of two bimodule categories are homotopic to the images of
bimodule functors. -/
theorem exists_functor (z : (Hom (((hU.cellImages hι).2 C D).1 M)
      (((hU.cellImages hι).2 C D).1 N)).Object) :
    ∃ F, SSet.π₀.mk ((((hU.cellImages hι).2 C D).2 M N).1 F) = SSet.π₀.mk z := by
  obtain ⟨F₀⟩ := nonempty_bimoduleFunctor M N
  have h₀ := hU.curry_twoDiagram hι (M := M) (N := N) ⟨F₀⟩
  obtain ⟨σ, hσ, hσ'⟩ := exists_curry_eq_of_ends h₀ (comap_inclAt_twoDiagram_eq _ z _ 0)
    (comap_inclAt_twoDiagram_eq _ z _ 1)
  obtain ⟨F, β, hβ⟩ := exists_bimoduleFunctor (keepsIndices_of_curry hσ h₀
    (fun x => mk₁_baseMap_twoDiagram_eq hι _ z _ _) (keepsIndices_levelTrans _ _)) fun i =>
      let ⟨h, h'⟩ := exists_restrictMap_moritaHom_eq F₀ i
      ⟨h, (hσ' (endMap i) (comap_endMap_twoDiagram_eq _ z _ i)).trans h'⟩
  exact ⟨⟨F⟩, π₀_mk_eq_of_iso hι (isComponentInclusion_tensorPart ι (1 : ℕ))
    (hU.curry_twoDiagram hι ⟨F⟩) hσ β hβ⟩

end WritesStrings

end Supplements
