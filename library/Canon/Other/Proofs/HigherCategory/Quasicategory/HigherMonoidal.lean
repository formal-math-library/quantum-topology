import Canon.Other.Proofs.HigherCategory.Quasicategory.ClassifyingDiagram
import Canon.Other.Proofs.HigherCategory.Quasicategory.PointedObjects
import Canon.Other.Proofs.HigherCategory.SegalSpace.Hom
import Canon.Other.Proofs.HigherCategory.SegalSpace.IteratedDelooping
import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidal
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.CategoryTheory.Functor.Currying

/-!
# Symmetric monoidal higher categories through their first rows

A symmetric monoidal `(∞, m + 1)`-category is presented by the quasicategories in its first
direction, one for each choice of the remaining indices and each finite pointed set. Their
classifying diagrams form the symmetric monoidal complete Segal space. This presentation allows
algebras and bimodules in such a category to be formed as in a monoidal quasicategory.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial

universe u

namespace SSet

/-- The restriction of a map to cores. -/
noncomputable def coreMap {X Y : SSet.{u}} (f : X ⟶ Y) :
    (SSet.core X : SSet.{u}) ⟶ (SSet.core Y : SSet.{u}) :=
  SSet.Subcomplex.lift ((SSet.core X).ι ≫ f) (fun a ↦ by
    rintro _ ⟨⟨s, hs⟩, rfl⟩
    exact SSet.core_le_preimage f a hs)

theorem coreMap_id (X : SSet.{u}) : coreMap (𝟙 X) = 𝟙 _ := rfl

theorem coreMap_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    coreMap (f ≫ g) = coreMap f ≫ coreMap g := rfl

end SSet

namespace Canon

/-- The classifying diagram, as a functor: maps act by postcomposition, on the cores. -/
noncomputable def classifyingDiagramFunctor : SSet.{u} ⥤ MultiSimplicialSpace.{u} 1 where
  obj := classifyingDiagram
  map F :=
    { app := fun v ↦ SSet.coreMap ((ihom (SSet.stdSimplex.obj (v.unop 0))).map F)
      naturality := fun _ _ g ↦
        (SSet.coreMap_comp _ _).symm.trans
          ((congrArg SSet.coreMap
            ((MonoidalClosed.pre (SSet.stdSimplex.map (g.unop 0))).naturality F).symm).trans
            (SSet.coreMap_comp _ _)) }
  map_id S := NatTrans.ext (funext fun v ↦
    (congrArg SSet.coreMap ((ihom (SSet.stdSimplex.obj (v.unop 0))).map_id S)).trans
      (SSet.coreMap_id _))
  map_comp F G := NatTrans.ext (funext fun v ↦
    (congrArg SSet.coreMap ((ihom (SSet.stdSimplex.obj (v.unop 0))).map_comp F G)).trans
      (SSet.coreMap_comp _ _))

/-- The classifying diagram taken levelwise in a diagram of quasicategories over finite pointed
sets and `m`-uple indices: at a finite pointed set and an index `(l, k)` it is the core of the
quasicategory of maps from the `l`-simplex into the value of the diagram at `k`, and maps of the
diagram act by composition.


-/
noncomputable def classifyingGamma {m : ℕ}
    (D : SegalGamma × (MultiSimplex m)ᵒᵖ ⥤ SSet.{u}) : GammaSpace.{u} (1 + m) :=
  Functor.prod'
      (Functor.prod' (CategoryTheory.Prod.fst _ _)
        (CategoryTheory.Prod.snd _ _ ⋙ (MultiSimplex.innerProj 1 m).op))
      (CategoryTheory.Prod.snd _ _ ⋙ (MultiSimplex.outerProj 1 m).op) ⋙
    Functor.uncurry.obj (D ⋙ classifyingDiagramFunctor)

/-- A symmetric monoidal `(∞, m + 1)`-category, presented by its first rows: a diagram `D` of
quasicategories over finite pointed sets and `m`-uple indices such that the functor
`classifyingGamma D`, from finite pointed sets to simplicial spaces in `m + 1` indices, is a
symmetric monoidal complete `(m + 1)`-fold Segal space. Every symmetric monoidal complete
`(m + 1)`-fold Segal space is levelwise weakly equivalent to such a functor, by
`GammaSpace.exists_firstRows`.


-/
structure SymmetricMonoidalHigherCategory (m : ℕ) where
  /-- The first rows. -/
  diagram : SegalGamma × (MultiSimplex m)ᵒᵖ ⥤ SSet.{u}
  /-- The first rows are quasicategories. -/
  isQuasicategory : ∀ p, SSet.Quasicategory (diagram.obj p)
  /-- Their classifying diagram is a symmetric monoidal complete Segal space. -/
  isSymmetricMonoidal : (classifyingGamma diagram).IsSymmetricMonoidalCompleteNFoldSegalSpace

namespace SymmetricMonoidalHigherCategory

variable {m : ℕ} (C : SymmetricMonoidalHigherCategory.{u} m)

/-- The underlying quasicategory: objects, morphisms and invertible higher morphisms. -/
abbrev underlying : SSet.{u} := C.diagram.obj (SegalGamma.mk 1, op (MultiSimplex.zero m))

/-- The tensor product `C⟨2⟩ ⟶ C⟨1⟩` of the underlying quasicategory. -/
def tensor : C.diagram.obj (SegalGamma.mk 2, op (MultiSimplex.zero m)) ⟶ C.underlying :=
  C.diagram.map (⟨fun _ ↦ some 0⟩, 𝟙 _)

/-- The arrow from `(⟨0⟩, [0], …, [0])`, which is initial among the indices. -/
def fromInitial (p : SegalGamma × (MultiSimplex m)ᵒᵖ) :
    (SegalGamma.mk 0, op (MultiSimplex.zero m)) ⟶ p :=
  (⟨fun i ↦ i.elim0⟩, (MultiSimplex.toZero p.2.unop).op)

theorem fromInitial_comp {p q : SegalGamma × (MultiSimplex m)ᵒᵖ} (f : p ⟶ q) :
    fromInitial p ≫ f = fromInitial q := by
  refine Prod.ext (SegalGamma.Hom.ext (funext fun i ↦ i.elim0))
    (Quiver.Hom.unop_inj (funext fun _ ↦ SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))))

/-- The units of all the rows, from a vertex `e` of the contractible `C⟨0⟩`: at every index the
image of `e` under the unique map to it. At `⟨1⟩` this is a unit of the tensor product, `C⟨0⟩`
being contractible; `e` is any vertex, the pointed objects not depending on it up to
equivalence. -/
noncomputable def unitPointing
    (e : (C.diagram.obj (SegalGamma.mk 0, op (MultiSimplex.zero m))) _⦋0⦌) :
    (Functor.const _).obj Δ[0] ⟶ C.diagram where
  app p := SSet.const ((C.diagram.map (fromInitial p)).app _ e)
  naturality p q f := by
    simp only [Functor.const_obj_map, SSet.const_comp]
    rw [← fromInitial_comp f, Functor.map_comp]
    rfl

end SymmetricMonoidalHigherCategory

end Canon
