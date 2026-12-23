import Canon.Lemmas.PrTensor.CenteredZero
import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.HomFrames
import Canon.Lemmas.PrTensor.Proofs.GridCells.Exhaustion
import Canon.Lemmas.PrTensor.Proofs.GridCells.HighCells
import Canon.Lemmas.PrTensor.Proofs.Labelling.Cells

/-!
# Braided tensor categories exhaust the algebras in `Pr`

Let `X` be the space of algebras with two compatible multiplications in the finite families of
locally presentable categories, of their maps and of chains of these.  Cells of `X` that are
labelled by those of `BrTens` exhaust `X` when their diagrams are the diagrams of the planes of
their labels.

## Main definitions and results

* `PrTensor.HasPlaneDiagrams`: labelled cells with the diagrams of their planes.
* `PrTensor.HasPlaneDiagrams.isExhaustive`: they exhaust the space.
-/

universe u v w w'

noncomputable section

open CategoryTheory Simplicial Opposite InfinityCat Published2.DuskinNerve
open HigherCat HigherCat.Bridge CobordismLow.DualLink Canon.MultiSimplicialSpace
open Canon (MultiSimplicialSpace)
open Canon.Bridge.PrTensorCells
open BraidedDualizability.BrTensModel
open ComparisonTheorems.TCPresentation hiding KeepsIndices
open PrTensor.AlgebraPoints

namespace PrTensor

/-- The diagram of a 2-morphism as an object of the space of morphisms between two 1-morphisms. -/
theorem objectDiagram_homHomFrame {B : Type v} [Bicategory.{w, w'} B]
    {X : MultiSimplicialSpace.{max v w w'} 4} (j : X ⟶ (rowsAmbient (rows B) 2).obj (1 : ℕ))
    {x y : X.Object} {f g : (Hom x y).Object} (z : (Hom.{max v w w'} f g).Object) :
    objectDiagram j (((CellSpace.refl X).hom x y).hom f g) (homHomFrame f g) z =
      twoDiagram j z := by
  have h : (homHomFrame f g).algebra.app (Canon.MultiSimplex.zero 2) = squareIndexIso := by
    ext i
    fin_cases i <;> rfl
  exact congrArg (fun γ => algebraDiagram j γ _ _) h

variable {k : Type u} [Field k]

namespace PlaneDiagrams

variable (W : PlaneDiagrams k)

section

variable {I : Fin 2 → SimplexCategory} {A B : PlaneData k (I 0) (I 1)}
  {X Y : Diagrams (NDelta.over.{u + 2} I) (PrOp2.{u} k)} (hX : X = W.obj A) (hY : Y = W.obj B)

/-- The diagram of the transformation of a morphism of planes. -/
theorem arrowDiagram_between (F : PlaneHom A B) :
    arrowDiagram ((W.between hX hY).obj F) = arrowDiagram ((W.hom A B).obj F) := by
  subst hX hY
  rfl

/-- The diagram of the modification of an icon. -/
theorem arrowDiagram_ofChain_between {F G : PlaneHom A B} (t : F ⟶ G) :
    arrowDiagram (Chains.ofChain (ComposableArrows.mk₁ ((W.between hX hY).map t))) =
      arrowDiagram (Chains.ofChain (ComposableArrows.mk₁ ((W.hom A B).map t))) := by
  subst hX hY
  rfl

end

variable {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u + 2} (2 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (PrOp2.{u} k)) 2} (hι : IsAlgRowsEmbedding (rowsProj (PrOp2.proj k)) ι)
  {T : MultiSimplicialSpace.{u + 2} 4} {j : T ⟶ Y.obj (1 : ℕ)} {x y : T.Object}
  {f g : (Hom x y).Object} {z z' : (Hom f g).Object}

include hι

/-- The components of the spaces of 4-morphisms are contractible. -/
theorem isWeakEquivalence_component (hj : ∀ K, Mono (j.app K)) {F G : (Hom z z').Object}
    (t : (Hom F G).Object) : Canon.IsWeakEquivalence
      (Limits.terminal.from (Canon.componentsSubcomplex _ {SSet.π₀.mk t} : SSet)) :=
  Supplements.isWeakEquivalence_component ((((CellSpace.refl T).hom x y).hom f g).exists_eq_const
    (homHomFrame f g) (j := j ≫ ι.app (1 : ℕ))
      (fun K => have := (hι (1 : ℕ) K.unop).1; mono_comp _ _) F G) t

variable {A B : BrTensCat k} {C D : CentralAlg A B} {M N : CenteredBimod C D}
  (hz : twoDiagram (j ≫ ι.app (1 : ℕ)) z = W.obj (I := squareShape) (bimodPlane M))
  (hz' : twoDiagram (j ≫ ι.app (1 : ℕ)) z' = W.obj (I := squareShape) (bimodPlane N))
  {S : (M ⟶ N) → (Hom z z').Object}
  (hS : ∀ F, curry (morphismDiagram (j ≫ ι.app (1 : ℕ)) (((CellSpace.refl T).hom x y).hom f g)
    (homHomFrame f g) (S F)) = arrowDiagram ((W.hom (I := squareShape) (bimodPlane M)
      (bimodPlane N)).obj ((centeredPlaneHomFunctor M N).obj F)))

include hz hz' hS

/-- Functors of centered bimodule categories reach every component of 3-morphisms. -/
theorem surjective_of_morphismDiagram_eq (hj : ∀ K, IsComponentInclusion (j.app K)) :
    Function.Surjective fun F => SSet.π₀.mk (S F) := by
  intro z
  obtain ⟨z, rfl⟩ := z.mk_surjective
  have h := (objectDiagram_homHomFrame (j ≫ ι.app (1 : ℕ)) _).trans hz
  have h' := (objectDiagram_homHomFrame (j ≫ ι.app (1 : ℕ)) _).trans hz'
  have hS' F := (hS F).trans (W.arrowDiagram_between h h' _).symm
  obtain ⟨F, hF⟩ := W.exists_functor hι _ (homHomFrame f g) h h' hj
    (hS' (PrTensorLemmas.zeroCenteredHom M N)) z
  exact ⟨F, hF _ (hS' F)⟩

/-- Transformations of functors of centered bimodule categories are the components of
4-morphisms. -/
theorem bijective_of_topDiagram_eq (hj : ∀ K, Mono (j.app K)) {F G : M ⟶ N}
    {R : (F ⟶ G) → (Hom (S F) (S G)).Object}
    (hR : ∀ t, curry (topDiagram (j ≫ ι.app (1 : ℕ)) (((CellSpace.refl T).hom x y).hom f g)
      (homHomFrame f g) (R t)) = arrowDiagram (Chains.ofChain (ComposableArrows.mk₁
        ((W.hom (I := squareShape) (bimodPlane M) (bimodPlane N)).map
          ((centeredPlaneHomFunctor M N).map t))))) :
    Function.Bijective fun t => SSet.π₀.mk (R t) := by
  have h := (objectDiagram_homHomFrame (j ≫ ι.app (1 : ℕ)) _).trans hz
  have h' := (objectDiagram_homHomFrame (j ≫ ι.app (1 : ℕ)) _).trans hz'
  have hS' F := (hS F).trans (W.arrowDiagram_between h h' _).symm
  exact W.bijective_transformation hι _ (homHomFrame f g) h h' hj (hS' F) (hS' G) fun t =>
    (hR t).trans (W.arrowDiagram_ofChain_between h h' _).symm

end PlaneDiagrams

/-- Cells of a space of algebras that are labelled by those of `BrTens` *have the diagrams of their
planes*. -/
structure HasPlaneDiagrams (W : PlaneDiagrams k) {T : MultiSimplicialSpace.{u + 2} 4}
    (j : T ⟶ (rowsAmbient (rows (PrOp2.{u} k)) 2).obj (1 : ℕ))
    (c : Cells (Labelling.labels (⊤ : SubBrTens k)) T) : Prop where
  /-- The object of a braided tensor category. -/
  zero (A) : zeroDiagram j (c.1 A) = W.obj (I := pointShape) (objPlane A.1 (Fin 1))
  /-- The 1-morphism of a central algebra. -/
  one {A B} (C) : oneDiagram j ((c.2 A B).1 C) = W.obj (I := sideShape 1) (onePlane C.1)
  /-- The 2-morphism of a centered bimodule category. -/
  two {A B C D} (M) : twoDiagram j (((c.2 A B).2 C D).1 M) =
    W.obj (I := squareShape) (bimodPlane M.1)
  /-- The 3-morphism of a functor. -/
  three {A B C D M N} (F) : curry (morphismDiagram j (((CellSpace.refl T).hom _ _).hom _ _)
      (homHomFrame _ _) ((((c.2 A B).2 C D).2 M N).1 F)) =
    arrowDiagram ((W.hom (I := squareShape) (bimodPlane M.1) (bimodPlane N.1)).obj
      ((centeredPlaneHomFunctor M.1 N.1).obj F.down.1))
  /-- The 4-morphism of a transformation. -/
  four {A B C D M N F G} (t) : curry (topDiagram j (((CellSpace.refl T).hom _ _).hom _ _)
      (homHomFrame _ _) (((((c.2 A B).2 C D).2 M N).2 F G) t)) =
    arrowDiagram (Chains.ofChain (ComposableArrows.mk₁ ((W.hom (I := squareShape)
      (bimodPlane M.1) (bimodPlane N.1)).map ((centeredPlaneHomFunctor M.1 N.1).map t.down))))

/-- **Cells with the diagrams of their planes exhaust the algebras in `Pr`.** -/
theorem HasPlaneDiagrams.isExhaustive {W : PlaneDiagrams k}
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u + 2} (2 + 1 + 1)}
    {ι : Y ⟶ rowsAmbient (rows (PrOp2.{u} k)) 2}
    (hι : IsAlgRowsEmbedding (rowsProj (PrOp2.proj k)) ι) {T : MultiSimplicialSpace.{u + 2} 4}
    {j : T ⟶ Y.obj (1 : ℕ)} (hj : ∀ K, IsComponentInclusion (j.app K))
    {c : Cells (Labelling.labels (⊤ : SubBrTens k)) T}
    (hc : HasPlaneDiagrams W (j ≫ ι.app (1 : ℕ)) c) : c.IsExhaustive := by
  have hπ := PrOp2.isSymmetricMonoidal_rowsProj k
  have hj' (K) : Mono (j.app K) :=
    have := fun l => (mono_iff_injective _).2 ((hj K).injective l)
    NatTrans.mono_of_mono_app _
  refine ⟨?_, fun A B => ⟨?_, fun C D => ⟨?_, fun M N => ⟨?_, fun F G => ⟨?_, fun t => ?_⟩⟩⟩⟩⟩
  · exact (surjective_of_zeroDiagram_eq hπ hι hj fun A => hc.zero ⟨A, trivial⟩).of_comp
  · exact (surjective_of_oneDiagram_eq hπ hι hj (hc.zero A) (hc.zero B)
      fun C => hc.one ⟨C, trivial⟩).of_comp
  · exact (surjective_of_twoDiagram_eq hπ hι hj (hc.zero A) (hc.zero B) (hc.one C) (hc.one D)
      fun M => hc.two ⟨M, trivial⟩).of_comp
  · exact (W.surjective_of_morphismDiagram_eq hι (hc.two M) (hc.two N)
      (fun F => hc.three ⟨⟨F, trivial⟩⟩) hj).of_comp
  · have h := W.bijective_of_topDiagram_eq hι (hc.two M) (hc.two N)
      (fun F => hc.three ⟨⟨F, trivial⟩⟩) hj' fun t => hc.four (F := F) (G := G) ⟨t⟩
    exact h.comp Equiv.ulift.bijective
  · exact PlaneDiagrams.isWeakEquivalence_component hι hj' _

end PrTensor
