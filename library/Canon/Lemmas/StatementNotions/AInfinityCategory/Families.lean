/-
Actions of the families of embeddings of the unit interval.
-/
import Canon.Lemmas.StatementNotions.CoherentAction
import Canon.Lemmas.StatementNotions.OneBall.Contraction
import Canon.Lemmas.StatementNotions.OneBall.Ends
import Canon.StatementNotions.AInfinityCategory

/-!
# Actions of the families of embeddings

Since the embeddings of the unit interval in itself contract to the identity, an action of the
chains on their families is determined up to homotopy, and one with given values on the single
embeddings exists as soon as these values are homotopic to the identity.
-/

open CategoryTheory MonoidalCategory Set Simplicial
open ChainFactorization StatementNotions.SimplicialMonoid StatementNotions.ChainPairing

universe w

noncomputable section

namespace PLBlob

variable {K : Type w} [CommRing K] {X : ChainComplex (ModuleCat.{w} K) ℕ}

/-- An action of the families of embeddings in which the identity acts as the identity is homotopic
to the trivial one, also after restriction along a map of simplicial monoids. -/
theorem nonempty_homotopy_trivialAction {T : Set (Icc (0 : ℝ) 1)}
    {e : (embeddingChains K T).X ⊗ X ⟶ X} (he : vertexChain K 1 ▷ X ≫ e = (λ_ X).hom)
    {S : SimplicialObject MonCat.{0}} (i : S ⟶ embeddings T) :
    Nonempty (Homotopy (((chainAlgebra K).map i).hom ▷ X ≫ e)
      (trivialAction X (simplices.obj S))) :=
  ⟨(homotopyOfVertex (embeddingsContraction T) (simplices.map i) e
    (he.trans (Category.comp_id _).symm)).trans (Homotopy.ofEq (by rw [Category.comp_id]; rfl))⟩

/-- In an action of the families of embeddings in which the identity acts as the identity, every
embedding acts by a map homotopic to the identity. -/
theorem nonempty_homotopy_of_vertex {T : Set (Icc (0 : ℝ) 1)}
    {e : (embeddingChains K T).X ⊗ X ⟶ X} (he : vertexChain K 1 ▷ X ≫ e = (λ_ X).hom)
    {φ : (embeddings T) _⦋0⦌} {F : X ⟶ X} (hF : vertexChain K φ ▷ X ≫ e = (λ_ X).hom ≫ F) :
    Nonempty (Homotopy F (𝟙 X)) := by
  obtain ⟨h⟩ := nonempty_homotopy_trivialAction he (𝟙 (embeddings T))
  refine ⟨(Homotopy.ofEq ?_).trans ((h.compLeft ((λ_ X).inv ≫ vertexChain K φ ▷ X)).trans
    (Homotopy.ofEq ?_))⟩
  · rw [CategoryTheory.Functor.map_id, Mon.id_hom', id_whiskerRight, Category.id_comp,
      Category.assoc, hF, Iso.inv_hom_id_assoc]
  · exact (Category.assoc _ _ _).trans
      ((congrArg _ (unitHom_trivialAction _)).trans (Iso.inv_hom_id _))

/-- Actions in which the identity acts as the identity are compatible with gluing. -/
theorem actsOnPart_of_vertex {J : OneBall} (f : OneBall.unit ⟶ J) {T T' : Set (Icc (0 : ℝ) 1)}
    {P Z : ChainComplex (ModuleCat.{w} K) ℕ} {e : (embeddingChains K T).X ⊗ X ⟶ X}
    {e' : (embeddingChains K T').X ⊗ Z ⟶ Z} (he : vertexChain K 1 ▷ X ≫ e = (λ_ X).hom)
    (he' : vertexChain K 1 ▷ Z ≫ e' = (λ_ Z).hom) (g : X ⊗ P ⟶ Z) : ActsOnPart f e e' g := by
  intro S i j _
  obtain ⟨h⟩ := nonempty_homotopy_trivialAction he i
  obtain ⟨h'⟩ := nonempty_homotopy_trivialAction he' j
  exact ⟨(Homotopy.ofEq (by rw [tensorHom_def', Category.assoc])).trans
    ((h'.compLeft (_ ◁ g)).trans ((Homotopy.ofEq (whiskerLeft_whiskerRight_leftUnitor _ g)).trans
      (((whiskerRightHomotopy h P).compRight g).compLeft (α_ _ _ _).inv).symm))⟩

/-- There is an action of the families of embeddings, associative up to coherent homotopy, in which
embeddings `f d` act as given maps `val d` homotopic to the identity. -/
theorem exists_families {T : Set (Icc (0 : ℝ) 1)} {D : Type*} {J : D → OneBall}
    (f : ∀ d, OneBall.unit ⟶ J d) (val : D → (X ⟶ X))
    (hval : ∀ d, Nonempty (Homotopy (val d) (𝟙 X)))
    (huniq : ∀ d d', (∀ x, ((f d).1 x : ℝ) = (f d').1 x) → val d = val d') :
    ∃ e : (embeddingChains K T).X ⊗ X ⟶ X, IsCoherentAction e ∧
      ∀ (φ : (embeddings T) _⦋0⦌) (d : D),
        (∀ p (x : Icc (0 : ℝ) 1), ((φ.1 p x : Icc (0 : ℝ) 1) : ℝ) = (f d).1 x) →
          vertexChain K φ ▷ X ≫ e = (λ_ X).hom ≫ val d := by
  classical
  let r (φ : (embeddings T) _⦋0⦌) (d : D) : Prop :=
    ∀ p (x : Icc (0 : ℝ) 1), ((φ.1 p x : Icc (0 : ℝ) 1) : ℝ) = (f d).1 x
  obtain ⟨e, he, h⟩ := exists_coherentAction (embeddings T)
    (fun v => if hv : ∃ d, r v.down d then val hv.choose else 𝟙 X) fun v => by
      split_ifs
      · exact hval _
      · exact ⟨.refl _⟩
  refine ⟨e, he, fun φ d hd => (h ⟨φ⟩).trans ?_⟩
  have hφ : ∃ d, r φ d := ⟨d, hd⟩
  rw [dif_pos hφ, huniq _ d fun x => (hφ.choose_spec default x).symm.trans (hd default x)]

end PLBlob

end
