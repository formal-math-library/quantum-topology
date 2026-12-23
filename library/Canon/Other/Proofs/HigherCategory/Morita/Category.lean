import Canon.Other.Proofs.HigherCategory.Morita.Space
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.Smash

/-!
# The higher Morita category of an `E_n`-monoidal quasicategory

The `(n + 1)`-uple simplicial space of composite algebras of an `E_n`-monoidal quasicategory and,
for a symmetric monoidal one, its diagram over finite pointed sets. The higher Morita category is
the completion of the underlying `(n + 1)`-fold Segal space.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

/-- The `(n + 1)`-uple simplicial space of composite algebras in an `E_n`-monoidal quasicategory.


-/
def EnMonoidalQuasicategory.moritaUple {n : ℕ} (C : EnMonoidalQuasicategory.{u} n) :
    MultiSimplicialSpace.{u} (n + 1) :=
  (Functor.curry.obj (moritaSpace ((Functor.const (Discrete PUnit.{1})).obj C.diagram))).obj ⟨⟨⟩⟩

namespace SymmetricMonoidalQuasicategory

/-- The diagrams `[k] ↦ C(⟨m⟩ ∧ ⟨k₁⟩ ∧ ⋯ ∧ ⟨kₙ⟩)` on `(Δ^op)^n`: for `m = 1` the underlying
`E_n`-monoidal quasicategory and in general its powers, functorially in `⟨m⟩`.

-/
noncomputable def gridDiagram (C : SymmetricMonoidalQuasicategory.{u}) (n : ℕ) :
    SegalGamma ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u} :=
  Functor.curry.obj ((𝟭 SegalGamma).prod (SegalGamma.ofSimplices n) ⋙ SegalGamma.smash ⋙ C.diagram)

/-- The diagram over finite pointed sets of `(n + 1)`-uple spaces of composite algebras in the
powers of a symmetric monoidal quasicategory; it carries the tensor product of algebras.


-/
noncomputable def moritaGamma (C : SymmetricMonoidalQuasicategory.{u}) (n : ℕ) :
    GammaSpace.{u} (n + 1) :=
  moritaSpace (C.gridDiagram n)

end SymmetricMonoidalQuasicategory

namespace EnAlgebra

/-- The map from `[k]` to `([0], …, [0])`, as an object of the maps into it. -/
def intoZero (n : ℕ) : MultiSimplex n ⥤ Over (MultiSimplex.zero n) where
  obj k := Over.mk (MultiSimplex.toZero k)
  map g := Over.homMk g (funext fun _ ↦ SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)))

/-- The `E_n`-algebra of an object of the space of composite algebras: its restriction along the
maps to `([0], …, [0])`.

-/
def ofObject {n : ℕ} {J : Type} [SmallCategory J] {F : J ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {j : J}
    (x : (moritaSpace F).obj (j, op (fun _ ↦ ⦋0⦌ : MultiSimplex (n + 1))) _⦋0⦌) : EnAlgebra (F.obj j) :=
  ⟨(x.1.atVertex 0 0).pullback (nerveMap (intoZero n).op),
    fun e _ he ↦ x.2.1 0 0 (e ⋙ (intoZero n).op)
      (isStronglyCocartesian_forget_op _ _) he⟩

end EnAlgebra

end Canon
