import Canon.StatementNotions.WebsterWilliamson.Charts.LocallyConstant
import Canon.StatementNotions.WebsterWilliamson.ConstantSheaf

/-!
# The Frobenius automorphism of a constant Weil sheaf of rank one

The Frobenius automorphism acts on a constant Weil sheaf of rank one by a unit.

## Main definitions

* `WebsterWilliamson.Weil.smulConstantIso`: a constant Weil sheaf with a multiple of its Frobenius
  isomorphism.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.Weil

open QuotientStack

section Multiples

/-- Algebras over an endofunctor with multiples of the same structure map. -/
def algebraIso {C R : Type*} [Category* C] [Preadditive C] [CommRing R] [Linear R C] (G : C ⥤ C)
    {X : C} {φ : G.obj X ⟶ X} {u v w : Rˣ} (h : v * u = w) :
    (⟨X, v • u • φ⟩ : Endofunctor.Algebra G) ≅ ⟨X, w • φ⟩ :=
  Endofunctor.Algebra.isoMk (Iso.refl X) (by simp [smul_smul, h])

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) {u v w : Rˣ}

theorem constantSystem_scalarAut_str : (constantSystem S F (scalarAut M u)).obj.str =
    u • Functor.whiskerLeft M (conjConstantSheaf _).hom :=
  NatTrans.ext <| funext fun m ↦ ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun p ↦
    ModuleCat.hom_ext <| LinearMap.ext fun
      (_ : LocallyConstant (PrimeSpectrum p.unop.ring) (M.obj m)) ↦ LocallyConstant.ext fun _ ↦ rfl

/-- A constant Weil sheaf with a multiple of its Frobenius isomorphism. -/
def smulConstantIso (h : v * u = w) (h') :
    (⟨⟨_, v • (constantSystem S F (scalarAut M u)).obj.str⟩, h'⟩ : WeilSystem S F R) ≅
      constantSystem S F (scalarAut M w) :=
  ObjectProperty.isoMk _ <| eqToIso (congrArg (fun φ ↦ (⟨M ⋙ constantSheaf S F R, v • φ⟩ :
    Endofunctor.Algebra (frobeniusPullback S F R))) (constantSystem_scalarAut_str S F M)) ≪≫
      algebraIso _ h ≪≫ eqToIso (congrArg (fun φ ↦ (⟨M ⋙ constantSheaf S F R, φ⟩ :
        Endofunctor.Algebra (frobeniusPullback S F R))) (constantSystem_scalarAut_str S F M).symm)

end Multiples

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {p : LisseEtale S F}
  (f : (LisseEtale.conj (FiniteField.frobeniusAlgEquivOfAlgebraic k F).symm).obj p ⟶ p)

/-- Maps of Weil sheaves commute with the Frobenius automorphism. -/
theorem app_frobenius {R : Type} [CommRing R] {V W : WeilSystem S F R} (φ : V ⟶ W) (m : ℕᵒᵖ)
    (s : (V.obj.a.obj m).obj.obj (.op p)) :
    (φ.hom.f.app m).hom.app (.op p) ((V.obj.str.app m).hom.app (.op p)
      ((V.obj.a.obj m).obj.map f.op s)) = (W.obj.str.app m).hom.app (.op p)
        ((W.obj.a.obj m).obj.map f.op ((φ.hom.f.app m).hom.app (.op p) s)) := by
  have h₁ := congr(($(φ.hom.h).app m).hom.app (.op p) ((V.obj.a.obj m).obj.map f.op s))
  have h₂ := congr($((φ.hom.f.app m).hom.naturality f.op) s)
  exact h₁.symm.trans (congrArg ((W.obj.str.app m).hom.app (.op p)) h₂)

end WebsterWilliamson.Weil
