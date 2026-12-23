/-
The 2-morphisms and the 3-morphisms of the Morita category of presentable tensor categories.
-/
import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.MorphismBases
import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.TopMorphisms
import Canon.Lemmas.PrTensor.Proofs.GridCells.SquareSides
import Canon.Lemmas.PrTensor.Proofs.LineCells.Functors
import Canon.Lemmas.PrTensor.Proofs.PrOp2.SymmetricMonoidal
import Canon.PrTensor.Presentation.Proofs.Model.MoritaCellData

/-!
# Functors of bimodule categories as morphisms of algebras

Consider a space of algebras with one multiplication in the rows of `Pr`.  Let the diagrams of two
1-morphisms be those of two bimodule categories.  Then every 2-morphism between them is homotopic to
those with the diagram of a functor, and the 3-morphisms between two such 2-morphisms are the
transformations.

## Main results

* `PrTensor.exists_functor_of_morphism`: the 2-morphisms.
* `PrTensor.bijective_transformation`: the 3-morphisms.
-/

universe u v w w'

noncomputable section

open CategoryTheory Simplicial InfinityCat HigherCat HigherCat.Bridge Published2.DuskinNerve
open BraidedDualizability.TensModel BraidedDualizability.TensModel.TensorCatBimodule
open BraidedDualizability.BrTensModel.Universe
open Canon.Bridge.PrTensorCells Canon.MultiSimplicialSpace
open Canon (MultiSimplicialSpace)
open CobordismLow.DualLink (IsComponentInclusion)
open ComparisonTheorems.TCPresentation hiding KeepsIndices
open ComparisonTheorems.TCPresentation.Diagrams (restrictMap)
open ComparisonTheorems.TCPresentation.Points (chainPlaces)
open PrTensor.AlgebraPoints

namespace PrTensor

section Ends

/-- The ends of an edge are sides. -/
theorem isSide_end (p : Fin 2) : IsSide (0 : Fin 1)
    (fun _ => SimplexCategory.δ p : (fun _ : Fin 1 => ⦋0⦌) ⟶ fun _ => ⦋1⦌) :=
  ⟨rfl, fun i hi => absurd (Subsingleton.elim i 0) hi⟩

/-- The sides of an edge factor through its ends. -/
theorem exists_shapeMap_eq_comp_endMap {i : Fin 1} {I : Fin 1 → SimplexCategory}
    {f : I ⟶ fun _ => ⦋1⦌} (hf : IsSide i f) :
    ∃ (p : Fin 2) (q : NDelta.over I ⟶ chainShape.{u} 0), shapeMap f = q ≫ endMap p := by
  obtain rfl : i = 0 := Subsingleton.elim i 0
  obtain ⟨p, t, ht⟩ := Supplements.exists_comp_δ_eq hf.1 (f 0)
  let q : I ⟶ fun _ : Fin 1 => ⦋0⦌ := fun i => match i with | 0 => t
  have h : f = q ≫ fun _ => SimplexCategory.δ p := funext fun i => match i with | 0 => ht.symm
  exact ⟨p, shapeMap q, (congrArg shapeMap h).trans ((NDelta.overFunctor 1).map_comp _ _)⟩

variable {B : Type v} [Bicategory.{w, w'} B] {T : NUpleSimplicialSpace.{max v w w'} (1 + 1 + 1)}
  (j : T ⟶ (rowsAmbient (rows B) 1).obj (1 : ℕ)) {Z : MultiSimplicialSpace.{max v w w'} 2}
  (c : CellSpace T Z) (φ : Frame c.index fun _ : Fin 1 => ⦋1⦌) {x y : Z.Object}

/-- A morphism between two algebras with given diagrams is a transformation that is an identity at
the ends. -/
theorem exists_trans_of_morphism {A A' : Diagrams (chainShape.{max v w w'} 1) B}
    (hx : objectDiagram j c φ x = A) (hy : objectDiagram j c φ y = A') (z : (Hom x y).Object) :
    ∃ σ : A ⟶ A', curry (morphismDiagram j c φ z) = arrowDiagram σ ∧
      ∀ i, ∃ h, restrictMap (endMap i) σ = eqToHom h := by
  subst hx hy
  obtain ⟨σ, hσ, hs⟩ := exists_curry_morphismDiagram_eq j c φ z
  exact ⟨σ, hσ, fun p => hs 0 (fun h => one_ne_zero (congrArg SimplexCategory.len h)) _
    (isSide_end p)⟩

end Ends

variable {k : Type u} [Field k] {C D : TensCat k} {M N : BimodCatB C D}
  {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (PrOp2.{u} k)) 1} (hι : IsAlgRowsEmbedding (rowsProj (PrOp2.proj k)) ι)
  {T : NUpleSimplicialSpace.{u + 2} (1 + 1 + 1)} {j : T ⟶ Y.obj (1 : ℕ)}
  {Z : MultiSimplicialSpace.{u + 2} 2} (c : CellSpace T Z) (φ : Frame c.index fun _ : Fin 1 => ⦋1⦌)
  {x y : Z.Object}

include hι

/-- **The 2-morphisms** between the images of two bimodule categories are homotopic to the images of
functors. -/
theorem exists_functor_of_morphism (hj : ∀ K, IsComponentInclusion (j.app K))
    (hx : objectDiagram (j ≫ ι.app (1 : ℕ)) c φ x =
      levelDiagram (chainPlaces 1) (moritaLevel (bimod M)).1)
    (hy : objectDiagram (j ≫ ι.app (1 : ℕ)) c φ y =
      levelDiagram (chainPlaces 1) (moritaLevel (bimod N)).1) (z : (Hom x y).Object) :
    ∃ F : M ⟶ N, ∀ z' : (Hom x y).Object, curry (morphismDiagram (j ≫ ι.app (1 : ℕ)) c φ z') =
      arrowDiagram ((levelTrans (chainPlaces 1) (moritaLevel (bimod M)).1
        (moritaLevel (bimod N)).1).obj ((moritaHom (bimod M) (bimod N)).obj (toBimHom F))) →
          SSet.π₀.mk z' = SSet.π₀.mk z := by
  obtain ⟨σ, hσ, hs⟩ := exists_trans_of_morphism (j ≫ ι.app (1 : ℕ)) c φ hx hy z
  have hσ' : KeepsIndices σ := fun s i => map_val_eq_of_mk₁_eq
    (mk₁_baseMap_app_eq (PrOp2.isSymmetricMonoidal_rowsProj k) hι j c φ hσ s) rfl
  obtain ⟨F, β, hβ⟩ := exists_moritaHom_levelTrans_iso hσ' hs
  refine ⟨ofBimHom F, fun z' hz' => π₀_mk_eq_of_curry (PrOp2.isSymmetricMonoidal_rowsProj k) hι hj
    c φ hz' hσ β fun i _ I f hf => ?_⟩
  obtain ⟨p, q, h⟩ := exists_shapeMap_eq_comp_endMap hf
  rw [h]
  exact exists_restrictFunctor_comp_eq (hβ p) q

/-- **The components of the space of 3-morphisms** between the images of two functors are the
transformations. -/
theorem bijective_transformation (hj : ∀ K, Mono (j.app K)) {F G : M ⟶ N} {z z' : (Hom x y).Object}
    (hz : curry (morphismDiagram (j ≫ ι.app (1 : ℕ)) c φ z) =
      arrowDiagram ((levelTrans (chainPlaces 1) (moritaLevel (bimod M)).1
        (moritaLevel (bimod N)).1).obj ((moritaHom (bimod M) (bimod N)).obj (toBimHom F))))
    (hz' : curry (morphismDiagram (j ≫ ι.app (1 : ℕ)) c φ z') =
      arrowDiagram ((levelTrans (chainPlaces 1) (moritaLevel (bimod M)).1
        (moritaLevel (bimod N)).1).obj ((moritaHom (bimod M) (bimod N)).obj (toBimHom G))))
    {S : (F ⟶ G) → (Hom z z').Object}
    (hS : ∀ t, curry (topDiagram (j ≫ ι.app (1 : ℕ)) c φ (S t)) = arrowDiagram (Chains.ofChain
      (ComposableArrows.mk₁ ((levelTrans (chainPlaces 1) (moritaLevel (bimod M)).1
        (moritaLevel (bimod N)).1).map ((moritaHom (bimod M) (bimod N)).map
          (toBimHomTransformation t)))))) :
    Function.Bijective fun t => SSet.π₀.mk (S t) :=
  bijective_π₀_mk c φ PrOp2.exists_isUniversalCell hι hj hz hz' hS fun _ h => by
    obtain ⟨t, ht, ht'⟩ := existsUnique_moritaHom_levelTrans_map fun p =>
      h 0 (fun h => one_ne_zero (congrArg SimplexCategory.len h)) _ (isSide_end p)
    exact ⟨toBimHomTransformation.symm t, ht, fun t' h =>
      (Equiv.eq_symm_apply _).2 (ht' (toBimHomTransformation t') h)⟩

end PrTensor
