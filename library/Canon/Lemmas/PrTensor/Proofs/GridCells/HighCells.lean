import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.MorphismBases
import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.TopMorphisms
import Canon.Lemmas.PrTensor.Proofs.GridCells.Functors
import Canon.Lemmas.PrTensor.Proofs.GridCells.SquareSides
import Canon.Lemmas.PrTensor.Proofs.PrOp2.SymmetricMonoidal

/-!
# Functors of centered bimodule categories as morphisms of algebras

Consider a space of algebras with two compatible multiplications in the rows of `Pr`.  Let the
diagrams of two 2-morphisms be those of two centered bimodule categories.  Then every 3-morphism
between them is homotopic to those with the diagram of a functor, and the 4-morphisms between two
such 3-morphisms are the transformations.

## Main results

* `PrTensor.PlaneDiagrams.exists_functor`: the 3-morphisms.
* `PrTensor.PlaneDiagrams.bijective_transformation`: the 4-morphisms.
-/

universe u

noncomputable section

open CategoryTheory Simplicial SSet InfinityCat Published2.DuskinNerve
open HigherCat HigherCat.Bridge CobordismLow.DualLink
open Canon.Bridge.PrTensorCells Canon.MultiSimplicialSpace
open Canon (MultiSimplicialSpace)
open BraidedDualizability.BrTensModel
open ComparisonTheorems.TCPresentation hiding KeepsIndices IsUnitCell exists_edge_of_diagram
open ComparisonTheorems.TCPresentation.Diagrams
open Supplements (HasInverse)
open PrTensor.AlgebraPoints

namespace PrTensor

/-- The 1-cells of a transformation have inverses over the parts where it is an identity. -/
theorem hasInverse_app_of_restrictMap_eq {K K' : SSet.{u}} {B : Type*} [Bicategory B]
    {X Y : Diagrams K B} {σ : X ⟶ Y} {m : K' ⟶ K} (h : ∃ h, restrictMap m σ = eqToHom h)
    (s : K' _⦋0⦌) : HasInverse (σ.app (m.app _ s)) := by
  obtain ⟨h, hσ⟩ := h
  have key {V V' : Diagrams K' B} (h : V = V') {τ : V ⟶ V'} (hτ : τ = eqToHom h) :
      HasInverse (τ.app s) := by
    subst h hτ
    exact ⟨𝟙 _, ⟨Bicategory.leftUnitor _⟩, ⟨Bicategory.leftUnitor _⟩⟩
  exact key h hσ

namespace PlaneDiagrams

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B} {M N : CenteredBimod C D}
  (W : PlaneDiagrams k)

section Sides

variable {X Y : Diagrams (NDelta.over.{u + 2} squareShape) (PrOp2.{u} k)}
  (hX : X = W.obj (bimodPlane M)) (hY : Y = W.obj (bimodPlane N))

/-- A transformation between the diagrams of two centered bimodule categories that keeps the indices
and is an identity over the sides, as that of some functor is, is that of a functor, up to an
isomorphism that is an identity over the sides. -/
theorem exists_functor_iso_of_sides {σ : X ⟶ Y} (hσ : KeepsIndices σ)
    (h : ∀ t, ∃ h, restrictMap (shapeMap (side t)) σ = eqToHom h) (F₀ : M ⟶ N)
    (h₀ : ∀ t, ∃ h, restrictMap (shapeMap (side t))
      ((W.between hX hY).obj ((centeredPlaneHomFunctor M N).obj F₀)) = eqToHom h) :
    ∃ (F : M ⟶ N) (β : (W.between hX hY).obj ((centeredPlaneHomFunctor M N).obj F) ≅ σ),
      ∀ t, ∃ h, (restrictFunctor (shapeMap (side t)) X Y).map β.hom = eqToHom h := by
  obtain ⟨G₀, ⟨α₀⟩⟩ : ∃ G₀, Nonempty ((W.between hX hY).obj G₀ ≅ σ) := by
    subst hX hY
    refine W.exists_iso hσ fun s ⟨i, hi⟩ => ?_
    obtain ⟨p, s, rfl⟩ := exists_side_eq hi
    exact hasInverse_app_of_restrictMap_eq (h (i, p)) s
  exact W.exists_functor_iso hX hY α₀ F₀ fun t => (h t).elim fun _ e => (h₀ t).elim fun _ e₀ =>
    e.trans e₀.symm

/-- The modifications between the transformations of two functors that are identities over all sides
are those of transformations, each of exactly one. -/
theorem existsUnique_map_eq_of_sides {F G : M ⟶ N}
    {γ : (W.between hX hY).obj ((centeredPlaneHomFunctor M N).obj F) ⟶
      (W.between hX hY).obj ((centeredPlaneHomFunctor M N).obj G)}
    (hγ : ∀ i, squareShape i ≠ ⦋0⦌ → ∀ ⦃I : Fin 2 → SimplexCategory⦄ (f : I ⟶ squareShape),
      IsSide i f → ∃ h, (restrictFunctor (shapeMap f) X Y).map γ = eqToHom h) :
    ∃! t : F ⟶ G, (W.between hX hY).map ((centeredPlaneHomFunctor M N).map t) = γ :=
  W.existsUnique_map_eq hX hY fun t => hγ t.1 (squareShape_ne _) _ (isSide_side t)

end Sides

variable {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u + 2} (2 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (PrOp2.{u} k)) 2} (hι : IsAlgRowsEmbedding (rowsProj (PrOp2.proj k)) ι)
  {T : NUpleSimplicialSpace.{u + 2} (2 + 1 + 1)} {j : T ⟶ Y.obj (1 : ℕ)}
  {Z : MultiSimplicialSpace.{u + 2} 2} (c : CellSpace T Z) (φ : Frame c.index squareShape)
  {x y : Z.Object} (hx : objectDiagram (j ≫ ι.app (1 : ℕ)) c φ x = W.obj (bimodPlane M))
  (hy : objectDiagram (j ≫ ι.app (1 : ℕ)) c φ y = W.obj (bimodPlane N))

include hι

/-- **The 3-morphisms** between the images of two centered bimodule categories are homotopic to the
images of functors. -/
theorem exists_functor (hj : ∀ K, IsComponentInclusion (j.app K)) {F₀ : M ⟶ N}
    {z₀ : (Hom x y).Object} (h₀ : curry (morphismDiagram (j ≫ ι.app (1 : ℕ)) c φ z₀) =
      arrowDiagram ((W.between hx hy).obj ((centeredPlaneHomFunctor M N).obj F₀)))
    (z : (Hom x y).Object) :
    ∃ F : M ⟶ N, ∀ z' : (Hom x y).Object, curry (morphismDiagram (j ≫ ι.app (1 : ℕ)) c φ z') =
      arrowDiagram ((W.between hx hy).obj ((centeredPlaneHomFunctor M N).obj F)) →
        SSet.π₀.mk z' = SSet.π₀.mk z := by
  obtain ⟨σ, hσ, hs⟩ := exists_curry_morphismDiagram_eq (j ≫ ι.app (1 : ℕ)) c φ z
  obtain ⟨σ₀, hσ₀, hs₀⟩ := exists_curry_morphismDiagram_eq (j ≫ ι.app (1 : ℕ)) c φ z₀
  obtain rfl := Supplements.arrowDiagram_injective (hσ₀.symm.trans h₀)
  have hσ' : KeepsIndices σ := fun s i => map_val_eq_of_mk₁_eq
    (mk₁_baseMap_app_eq (PrOp2.isSymmetricMonoidal_rowsProj k) hι j c φ hσ s) rfl
  obtain ⟨F, β, hβ⟩ := W.exists_functor_iso_of_sides hx hy hσ'
    (fun t => hs t.1 (squareShape_ne _) _ (isSide_side t)) F₀
      fun t => hs₀ t.1 (squareShape_ne _) _ (isSide_side t)
  exact ⟨F, fun z' hz' => π₀_mk_eq_of_curry (PrOp2.isSymmetricMonoidal_rowsProj k) hι hj c φ hz'
    hσ β fun _ _ _ _ hf => exists_restrictFunctor_map_eq_of_sides hβ hf⟩

/-- **The components of the space of 4-morphisms** between the images of two functors are the
transformations. -/
theorem bijective_transformation (hj : ∀ K, Mono (j.app K)) {F G : M ⟶ N}
    {z z' : (Hom x y).Object} (hz : curry (morphismDiagram (j ≫ ι.app (1 : ℕ)) c φ z) =
      arrowDiagram ((W.between hx hy).obj ((centeredPlaneHomFunctor M N).obj F)))
    (hz' : curry (morphismDiagram (j ≫ ι.app (1 : ℕ)) c φ z') =
      arrowDiagram ((W.between hx hy).obj ((centeredPlaneHomFunctor M N).obj G)))
    {S : (F ⟶ G) → (Hom z z').Object}
    (hS : ∀ t, curry (topDiagram (j ≫ ι.app (1 : ℕ)) c φ (S t)) = arrowDiagram (Chains.ofChain
      (ComposableArrows.mk₁ ((W.between hx hy).map ((centeredPlaneHomFunctor M N).map t))))) :
    Function.Bijective fun t => SSet.π₀.mk (S t) :=
  bijective_π₀_mk c φ PrOp2.exists_isUniversalCell hι hj hz hz' hS fun _ h =>
    W.existsUnique_map_eq_of_sides hx hy h

end PlaneDiagrams

end PrTensor
