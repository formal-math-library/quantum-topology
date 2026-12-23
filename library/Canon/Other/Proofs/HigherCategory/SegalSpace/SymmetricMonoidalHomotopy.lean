import Canon.Other.Proofs.Category.GammaCategory
import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.Product
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.WeakEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomotopyCategoryProduct

/-!
# The symmetric monoidal homotopy category of a symmetric monoidal Segal space

Taking homotopy categories of the levels of a symmetric monoidal Segal space gives a diagram of
categories over finite pointed sets whose Segal functors are equivalences, hence a symmetric
monoidal category. The functors induced by maps are in `Canon.HigherCategory.SegalSpace.HomotopyFunctor`.

## Main definitions

* `Canon.GammaSpace.homotopyGammaCategory`: the diagram of homotopy categories.
* `Canon.GammaSpace.HomotopyCategory`: its category at `⟨1⟩`.
-/

open CategoryTheory Limits Simplicial Opposite

namespace Canon

namespace GammaSpace

variable {A : GammaSpace.{0} 1}

/-- The levels of a Gamma-object in simplicial spaces, as simplicial spaces. -/
def segalSpaces (A : GammaSpace.{0} 1) : SegalGamma ⥤ SimplicialSpace.{0} where
  obj m := MultiSimplicialSpace.direction (A.levels.obj m) 0 fun _ ↦ ⦋0⦌
  map f := Functor.whiskerLeft _ (A.levels.map f)
  map_id m := by rw [A.levels.map_id]; rfl
  map_comp f g := by rw [A.levels.map_comp]; rfl

namespace IsSymmetricMonoidalNFoldSegalSpace

variable (hA : A.IsSymmetricMonoidalNFoldSegalSpace)

include hA in
theorem isSegalSpace_segalSpaces (m : SegalGamma) : (A.segalSpaces.obj m).IsSegalSpace :=
  ((hA.isNFold m.card).isSegal 0 fun _ ↦ ⦋0⦌)

include hA in
theorem isEquivalence_pi'_pathGroupoid (m : ℕ) (a : SimplexCategoryᵒᵖ) :
    haveI : ∀ l b, SSet.KanComplex ((A.segalSpaces.obj l).obj b) :=
      fun l ↦ (hA.isSegalSpace_segalSpaces l).isKan
    (Functor.pi' fun β : Fin m ↦
      PathGroupoid.map ((A.segalSpaces.map (SegalGamma.proj m β)).app a)).IsEquivalence := by
  have hK : ∀ l b, SSet.KanComplex ((A.segalSpaces.obj l).obj b) :=
    fun l ↦ (hA.isSegalSpace_segalSpaces l).isKan
  let K : Fin m → SSet.{0} := fun _ ↦ (A.segalSpaces.obj (SegalGamma.mk 1)).obj a
  have : ∀ β, SSet.KanComplex (K β) := fun _ ↦ hK _ a
  have : SSet.KanComplex (∏ᶜ K) := kanComplex_pi fun β ↦ hK _ a
  let f : (A.segalSpaces.obj (SegalGamma.mk m)).obj a ⟶ ∏ᶜ K :=
    Pi.lift fun β ↦ (A.segalSpaces.map (SegalGamma.proj m β)).app a
  have hf : IsWeakEquivalence f := hA.segal m _
  have := PathGroupoid.isEquivalence_map hf
  have := PathGroupoid.isEquivalence_pi' (K := K)
  have h : (Functor.pi' fun β : Fin m ↦
      PathGroupoid.map ((A.segalSpaces.map (SegalGamma.proj m β)).app a)) =
      PathGroupoid.map f ⋙ Functor.pi' fun β ↦ PathGroupoid.map (Pi.π K β) := by
    refine Functor.pi_ext _ _ fun β ↦ ?_
    rw [Functor.assoc, Functor.pi'_eval, Functor.pi'_eval, ← PathGroupoid.map_comp_eq]
    exact congrArg _ (Pi.lift_π (fun β ↦ (A.segalSpaces.map (SegalGamma.proj m β)).app a) β).symm
  rw [h]
  infer_instance

end IsSymmetricMonoidalNFoldSegalSpace

/-- The diagram over finite pointed sets of the homotopy categories of the levels of a symmetric
monoidal Segal space. Its underlying category is the homotopy category of the level at `⟨1⟩`, and
is symmetric monoidal: two objects are tensored by lifting them to `⟨2⟩` and folding.


-/
noncomputable def homotopyGammaCategory (A : GammaSpace.{0} 1)
    (hA : A.IsSymmetricMonoidalNFoldSegalSpace) : GammaCategory where
  diagram :=
    { obj := fun m ↦ Cat.of (SimplicialSpace.HomotopyCategory (A.segalSpaces.obj m)
        (hA.isSegalSpace_segalSpaces m))
      map := fun f ↦ (SimplicialSpace.HomotopyCategory.map (A.segalSpaces.map f)).toCatHom
      map_id := fun m ↦ by
        rw [A.segalSpaces.map_id, SimplicialSpace.HomotopyCategory.map_id]; rfl
      map_comp := fun {l m r} f g ↦ by
        rw [A.segalSpaces.map_comp,
          SimplicialSpace.HomotopyCategory.map_comp (hY := hA.isSegalSpace_segalSpaces m)]
        rfl }
  segal m :=
    haveI : ∀ l b, SSet.KanComplex ((A.segalSpaces.obj l).obj b) :=
      fun l ↦ (hA.isSegalSpace_segalSpaces l).isKan
    SimplicialSpace.HomotopyCategory.isEquivalence_pi' (hA.isSegalSpace_segalSpaces _)
      (fun _ ↦ hA.isSegalSpace_segalSpaces _) _ (hA.isEquivalence_pi'_pathGroupoid m _)
      (hA.isEquivalence_pi'_pathGroupoid m _)

/-- The homotopy category `h₁` of the Segal space at `⟨1⟩` of a symmetric monoidal Segal space,
as the category at `⟨1⟩` of `homotopyGammaCategory`; that diagram makes it symmetric monoidal.


-/
abbrev HomotopyCategory (A : GammaSpace.{0} 1) (hA : A.IsSymmetricMonoidalNFoldSegalSpace) :
    Type :=
  (A.homotopyGammaCategory hA).Underlying

end GammaSpace

end Canon
