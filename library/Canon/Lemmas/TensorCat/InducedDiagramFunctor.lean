/-
Diagrams induced on composites of finite bimodule categories, through one functor.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.ScalarAction.InducedPair
import Canon.Lemmas.PrTensor.InducedDiagram

/-!
# Composition along an object as a functor

Let `c` and `c'` present `P` and `P'` as relative Deligne tensor products of `M`, `N` and of `M'`,
`N'`. The relative Deligne tensor product of bimodule functors and of transformations is a functor
`(M ⟶ M') × (N ⟶ N') ⥤ (P ⟶ P')`, and the diagrams that two diagrams of bimodule functors induce are
those isomorphic to the diagram of their products.

## Main results

* `TensorCat.SubThreeCat.nonempty_iso_of_isInducedDiagram`: induced diagrams are unique up to
  isomorphism.
* `TensorCat.SubThreeCat.isInducedDiagram_of_iso`: diagrams isomorphic to an induced one are induced.
* `TensorCat.SubThreeCat.exists_forall_isInducedDiagram_iff`: induced diagrams are composites with
  one functor.
-/

open CategoryTheory TensorCat.FinBimodCat

namespace TensorCat.SubThreeCat

universe w v u

section Unique

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, v, u} k} {M M' : FinBimodCat k A B}
  {N N' : FinBimodCat k B C} {P P' : FinBimodCat k A C} {J : Type*} [Category J]
  {c : Composite M N P} {c' : Composite M' N' P'} {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')}
  {Φ₃ Φ₃' : J ⥤ (P ⟶ P')}

/-- Two diagrams induced on composites by the same diagrams are isomorphic. -/
theorem nonempty_iso_of_isInducedDiagram (h : IsInducedDiagram c c' Φ₁ Φ₂ Φ₃)
    (h' : IsInducedDiagram c c' Φ₁ Φ₂ Φ₃') : Nonempty (Φ₃ ≅ Φ₃') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  choose θ hθ using fun j : J => (he (𝟙 j)).1.exists_hom (he' (𝟙 j)).1 (𝟙 _) (𝟙 _)
  replace hθ : ∀ j m n, (θ j).1.app ((c.functor.functor.obj m).obj n) =
      (e j m n).hom ≫ (e' j m n).inv := fun j m n => by
    rw [Iso.eq_comp_inv, hθ j m n]
    simp
  have hiso : ∀ j, IsIso (θ j) := fun j =>
    BimoduleFunctor.isIso_of_isIso_val (θ j) (c.isRelativeDeligneProduct.isIso_of_isIso_app
      c'.isRelativeDeligneProduct.abelian (BimoduleFunctor.isRightExactLinear _)
        (BimoduleFunctor.isRightExactLinear _) _ fun m n => by
          rw [hθ j m n]
          infer_instance)
  refine ⟨NatIso.ofComponents (fun j => asIso (θ j)) fun {i j} s => BimoduleFunctor.hom_ext
    (c.isRelativeDeligneProduct.natTrans_ext c'.isRelativeDeligneProduct.abelian
      (BimoduleFunctor.isRightExactLinear _) (BimoduleFunctor.isRightExactLinear _) fun m n => ?_)⟩
  have h₁ := (he s).2.2 m n
  have h₂ := (he' s).2.2 m n
  change (Φ₃.map s).1.app _ ≫ (θ j).1.app _ = (θ i).1.app _ ≫ (Φ₃'.map s).1.app _
  rw [hθ, hθ, reassoc_of% h₁, Category.assoc]
  congr 1
  rw [Iso.eq_inv_comp, ← reassoc_of% h₂, Iso.hom_inv_id, Category.comp_id]

end Unique

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, w, w + 1} k} {M M' : FinBimodCat k A B}
  {N N' : FinBimodCat k B C} {P P' : FinBimodCat k A C}

/-- A diagram isomorphic to one that two diagrams induce on composites is induced by them. -/
theorem isInducedDiagram_of_iso {J : Type*} [Category J] {c : Composite M N P}
    {c' : Composite M' N' P'} {Φ₁ : J ⥤ (M ⟶ M')} {Φ₂ : J ⥤ (N ⟶ N')} {Φ₃ Φ₃' : J ⥤ (P ⟶ P')} (η : Φ₃ ≅ Φ₃')
    (h : IsInducedDiagram c c' Φ₁ Φ₂ Φ₃) : IsInducedDiagram c c' Φ₁ Φ₂ Φ₃' := by
  obtain ⟨e, he⟩ := h
  choose e' he' hee' using fun j =>
    PrTensorLemmas.exists_isInducedFunctorIso_of_iso (η.app j) (he (𝟙 j)).1
  refine ⟨e', fun {i j} s => ⟨he' i, he' j, fun m n => ?_⟩⟩
  have hn : (Φ₃'.map s).1.app ((c.functor.functor.obj m).obj n) ≫
      (η.inv.app j).1.app ((c.functor.functor.obj m).obj n) =
      (η.inv.app i).1.app ((c.functor.functor.obj m).obj n) ≫
        (Φ₃.map s).1.app ((c.functor.functor.obj m).obj n) :=
    congrArg (fun t : Φ₃'.obj i ⟶ Φ₃.obj j => t.1.app ((c.functor.functor.obj m).obj n))
      (η.inv.naturality s)
  rw [hee', hee']
  change (Φ₃'.map s).1.app ((c.functor.functor.obj m).obj n) ≫
      (η.inv.app j).1.app ((c.functor.functor.obj m).obj n) ≫ (e j m n).hom =
    ((η.inv.app i).1.app ((c.functor.functor.obj m).obj n) ≫ (e i m n).hom) ≫ _
  rw [reassoc_of% hn, (he s).2.2 m n, Category.assoc]

/-- **Composition along an object is a functor of the two 2-morphisms.** For two composites there is
a functor of pairs of bimodule functors such that a diagram is induced by two others exactly when it
is isomorphic to the diagram of the values of that functor on them. -/
theorem exists_forall_isInducedDiagram_iff (c : Composite M N P) (c' : Composite M' N' P') :
    ∃ T : (M ⟶ M') × (N ⟶ N') ⥤ (P ⟶ P'), ∀ {J : Type*} [Category J] (Φ₁ : J ⥤ (M ⟶ M'))
      (Φ₂ : J ⥤ (N ⟶ N')) (Φ₃ : J ⥤ (P ⟶ P')),
      IsInducedDiagram c c' Φ₁ Φ₂ Φ₃ ↔ Nonempty (Φ₃ ≅ Φ₁.prod' Φ₂ ⋙ T) := by
  obtain ⟨T, ⟨e, he⟩, -⟩ := HigherFusion.exists_inducedPairFunctor c c'
  refine ⟨T, fun Φ₁ Φ₂ Φ₃ => ?_⟩
  have h : IsInducedDiagram c c' Φ₁ Φ₂ (Φ₁.prod' Φ₂ ⋙ T) :=
    ⟨fun j => e ((Φ₁.prod' Φ₂).obj j), fun s => he ((Φ₁.prod' Φ₂).map s)⟩
  exact ⟨fun h' => nonempty_iso_of_isInducedDiagram h' h, fun ⟨η⟩ =>
    isInducedDiagram_of_iso η.symm h⟩

end TensorCat.SubThreeCat
