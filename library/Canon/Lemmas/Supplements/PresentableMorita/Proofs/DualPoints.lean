import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Comparison.UliftWeakEquivalence
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.DualEndomorphisms
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.KeptEndomorphisms
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.Pointing
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.RigidPoints
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.SegalPoints
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.SourceMonoidal
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.SplitIdempotents
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.TargetMonoidal

/-!
# The points with duals of the algebra of presheaves

The 2-endomorphisms of the algebra of presheaves on a rigid braided category are the chains of its
points.  In the part with duals they are those chains whose points have all iterated adjoints.  So
they are the category itself as soon as each such point is an object of the category.

## Main results

* `Supplements.PresheafObjects.range_b_eq_adjointableCells`
* `Supplements.PresheafObjects.areWeaklyEquivalent_of_representable`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat InfinityCat
  CobordismLurie.DualizablePart
open CobordismProgram (AreWeaklyEquivalent)
open CobordismGeneral.FirstVertex (firstObject)
open CobordismLow.DualLink (IsComponentInclusion)

noncomputable section

namespace Supplements

/-- Equivalences of rigid braided categories are weak equivalences of the lifted diagrams. -/
theorem isWeakEquivalence_liftedDiagram_map {C C' : RigidBraided} (f : C ⟶ C') (K) :
    IsWeakEquivalence ((liftedDiagram.map f).app K) :=
  CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map (f.2 K)

/-- An inclusion of path components is an equivalence onto path components. -/
theorem isComponentEquivalence_of_isComponentInclusion {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : IsComponentInclusion f) : IsComponentEquivalence f :=
  ⟨X, 𝟙 X, f, Category.id_comp f, isWeakEquivalence_id X, hf.1, hf.2⟩

/-- The faces of a cell with adjointable 2-morphisms are such cells. -/
theorem mapπ₀_map_mem_adjointableCells {X : NUpleSimplicialSpace.{u} 3}
    {K L : (Fin 3 → SimplexCategory)ᵒᵖ} {c : SSet.π₀ (X.obj K)} (hc : c ∈ adjointableCells X K)
    (f : K ⟶ L) : SSet.mapπ₀ (X.map f) c ∈ adjointableCells X L := fun θ => by
  rw [← SSet.mapπ₀_comp_apply, ← Functor.map_comp]
  exact hc _

/-- Along equivalences the values of a transformation can be tested at the end. -/
theorem mem_range_mapπ₀_of_map {J : Type*} [Category* J] {M L : J ⥤ NUpleSimplicialSpace.{u} 3}
    (b : M ⟶ L) {x y : J} (t : x ⟶ y) {K} (hM : IsWeakEquivalence ((M.map t).app K))
    (hL : IsWeakEquivalence ((L.map t).app K)) {c : SSet.π₀ ((L.obj x).obj K)}
    (hc : SSet.mapπ₀ ((L.map t).app K) c ∈ Set.range (SSet.mapπ₀ ((b.app y).app K))) :
    c ∈ Set.range (SSet.mapπ₀ ((b.app x).app K)) := by
  obtain ⟨m, hm⟩ := hc
  obtain ⟨m, rfl⟩ := hM.bijective_mapπ₀.2 m
  refine ⟨m, hL.bijective_mapπ₀.1 (Eq.trans ?_ hm)⟩
  rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, ← NatTrans.comp_app, ← NatTrans.comp_app,
    b.naturality]

/-- The first vertex of a chain of objects. -/
def toFirstVertex {A : Type*} [Category* A] (x : (nerve A).Elements) :
    x ⟶ ⟨op ⦋0⦌, nerveEquiv.symm ((firstObject A).obj x)⟩ :=
  ⟨(SimplexCategory.const ⦋0⦌ x.1.unop 0).op, ComposableArrows.ext₀ rfl⟩

namespace PresheafObjects

variable {S : PrLModel} {T : CatInfty.{1} ⟶ CatInfty.{1}} {P : PresentableMorita S T}
  (hT : IsOpposite T) (X : PresheafObjects P)

/-- The diagrams of rigid braided categories are locally constant. -/
theorem isWeakEquivalence_M_map {x y : (nerve RigidBraided).Elements} (f : x ⟶ y) (K) :
    IsWeakEquivalence ((X.M.map f).app K) :=
  IsWeakEquivalence.of_comp_right (X.isWeakEquivalence_a y K)
    ((congrArg IsWeakEquivalence (NatTrans.congr_app (X.a.naturality f) K)).mpr
      ((X.isWeakEquivalence_a x K).comp (isWeakEquivalence_liftedDiagram_map _ K)))

include hT

/-- **Points are objects when those with adjoints are.**  If the points with all iterated adjoints
of the algebra of presheaves on `C` are objects of `C`, then the chains of such points are chains
in `C`. -/
theorem range_b_eq_adjointableCells (x : (nerve RigidBraided).Elements)
    (hx : ∀ z : (((chainLifts (X.r ▷ _ ≫ P.values) (S.pointsProj T)).obj
      ⟨op ⦋0⦌, ((firstObject RigidBraided).obj x).vertex⟩).obj (op ![⦋1⦌, ⦋1⦌, ⦋0⦌])) _⦋0⦌,
        SSet.π₀.mk z ∈ adjointableCells _ _ →
          SSet.π₀.mk z ∈ Set.range (SSet.mapπ₀ ((X.b.app _).app (op ![⦋1⦌, ⦋1⦌, ⦋0⦌])))) (K) :
    Set.range (SSet.mapπ₀ ((X.b.app x).app K)) =
      adjointableCells ((chainLifts (X.r ▷ _ ≫ P.values) (S.pointsProj T)).obj x) K := by
  refine (X.range_b_subset_adjointableCells x K).antisymm fun c hc => ?_
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
  refine X.isFull_b x K.unop z fun f => ?_
  have hx' : ∀ c ∈ adjointableCells ((chainLifts (X.r ▷ _ ≫ P.values) (S.pointsProj T)).obj
      ⟨op ⦋0⦌, ((firstObject RigidBraided).obj x).vertex⟩) (op ![⦋1⦌, ⦋1⦌, ⦋0⦌]),
        c ∈ Set.range (SSet.mapπ₀ ((X.b.app _).app (op ![⦋1⦌, ⦋1⦌, ⦋0⦌]))) := fun c hc => by
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
    exact hx z hc
  exact mem_range_mapπ₀_of_map X.b (toFirstVertex x) (X.isWeakEquivalence_M_map _ _)
    (P.isWeakEquivalence_chainLifts_map (S.isPointing hT) X.r _ _)
    (hx' _ (mapπ₀_mem_adjointableCells _ (mapπ₀_map_mem_adjointableCells hc f.op)))

/-- The 2-endomorphisms of the algebras of presheaves are the chains of their points. -/
theorem areWeaklyEquivalent_twoEndomorphismFamilies {K : SSet.{1}} (i : K ⟶ nerve RigidBraided) :
    AreWeaklyEquivalent
      (Functor.uncurry.obj (CategoryOfElements.map (i ≫ X.r ≫ P.completion.app _) ⋙
        twoEndomorphismFamilies (P.functor.app (1 : ℕ))))
      (Functor.uncurry.obj (CategoryOfElements.map i ⋙
        chainLifts (X.r ▷ _ ≫ P.values) (S.pointsProj T))) :=
  have h : AreWeaklyEquivalent
      (Functor.uncurry.obj (CategoryOfElements.map (i ≫ X.r) ⋙
        twoEndomorphismFamilies P.forgetFold))
      (Functor.uncurry.obj (CategoryOfElements.map (i ≫ X.r ≫ P.completion.app _) ⋙
        twoEndomorphismFamilies (P.functor.app (1 : ℕ)))) :=
    .rel _ _ ⟨Functor.uncurry.map (Functor.whiskerLeft (CategoryOfElements.map (i ≫ X.r))
      (twoEndomorphismFamilies.postcomp P.completion (P.targetCompletion.app (1 : ℕ))
        (congrArg (fun t => t.app (1 : ℕ)) P.comp_functor).symm)), fun x =>
          P.isWeakEquivalence_twoEndomorphismFamilies (S.isPointing hT) _ x.2⟩
  (h.symm _ _).trans _ _ _ ((P.areWeaklyEquivalent_chainLifts_restrict (S.isPointing hT)
    X.r).whiskerLeft ((CategoryOfElements.map i).prod (𝟭 _)))

/-- **The 2-endomorphisms of the algebra of presheaves in the part with duals** are the category, if
the points with all iterated adjoints are its objects. -/
theorem areWeaklyEquivalent_of_representable
    (hkey : ∀ C : RigidBraided, splitIdempotents C →
      ∀ z : (((chainLifts (X.r ▷ _ ≫ P.values) (S.pointsProj T)).obj
        ⟨op ⦋0⦌, C.vertex⟩).obj (op ![⦋1⦌, ⦋1⦌, ⦋0⦌])) _⦋0⦌,
          SSet.π₀.mk z ∈ adjointableCells _ _ →
            SSet.π₀.mk z ∈ Set.range (SSet.mapπ₀ ((X.b.app _).app (op ![⦋1⦌, ⦋1⦌, ⦋0⦌]))))
    (θ : nerve splitIdempotents.FullSubcategory ⟶ (P.E.obj (1 : ℕ)).core)
    (hθ : θ ≫ ((dualPartIncl P.source).app (1 : ℕ)).app _ =
      nerveMap splitIdempotents.ι ≫ X.r ≫ P.completion.app _) :
    AreWeaklyEquivalent
      (Functor.uncurry.obj (CategoryOfElements.map θ ⋙ twoEndomorphismFamilies (P.π.app (1 : ℕ))))
      (Functor.uncurry.obj (CategoryOfElements.map (nerveMap splitIdempotents.ι) ⋙
        firstObject RigidBraided ⋙ liftedDiagram)) := by
  have hP := S.isPointing hT
  have hC := P.isSymmetricMonoidalComplete_source hP one_le_two
  have hD := P.isSymmetricMonoidalComplete_target hP one_le_two
  have h := X.areWeaklyEquivalent_twoEndomorphismFamilies hT (nerveMap splitIdempotents.ι)
  rw [← hθ] at h
  refine (areWeaklyEquivalent_of_adjointableCells
    (F := CategoryOfElements.map (θ ≫ ((dualPartIncl P.source).app (1 : ℕ)).app _) ⋙
      twoEndomorphismFamilies (P.functor.app (1 : ℕ)))
    (fun x K => (isNUpleSegal_twoEndomorphismFamilies _ (hC.2 _).1.1 (hD.2 _).1.1 _).kanComplex_obj
      0 K.unop)
    (fun x K => P.kanComplex_chainLifts hP X.r _ K) h
    (Functor.whiskerLeft (CategoryOfElements.map θ) (twoEndomorphismFamilies.postcomp
      ((dualPartIncl P.source).app (1 : ℕ)) ((dualPartIncl P.target).app (1 : ℕ))
        (congrArg (fun t => t.app (1 : ℕ)) (dualPartMap_comp_dualPartIncl P.functor))))
    (Functor.whiskerLeft (CategoryOfElements.map (nerveMap splitIdempotents.ι)) X.b)
    (fun x K => isComponentEquivalence_of_isComponentInclusion
      (isComponentInclusion_twoEndomorphismFamilies_postcomp _
        (isComponentInclusion_dualPartIncl _ _) (isComponentInclusion_dualPartIncl _ _) _ K))
    (fun x K => X.isComponentEquivalence_b _ K)
    (fun x K => range_twoEndomorphismFamilies_dualPartIncl hC hD P.functor _ K)
    fun x K => X.range_b_eq_adjointableCells hT
      ((CategoryOfElements.map (nerveMap splitIdempotents.ι)).obj x)
      (hkey ((firstObject _).obj x).obj ((firstObject _).obj x).property) K).trans
      _ _ _ (.rel _ _ ⟨Functor.uncurry.map (Functor.whiskerLeft
        (CategoryOfElements.map (nerveMap splitIdempotents.ι)) X.a), fun x =>
          X.isWeakEquivalence_a _ x.2⟩)

end PresheafObjects

end Supplements

end
