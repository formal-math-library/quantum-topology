import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.Ulift
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.CubeSpaceFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.Factor
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.MappingSimplexTransport

/-!
# The maps factoring through parts

The maps to an object which factor through an arrow that can be cancelled form a copy of the maps
to its source. A monotone family of such parts whose mapping simplex models the space of maps
gives a subcomplex family which does in the cube space of that space, in every universe.

## Main definitions

* `Canon.coherentNerve.Sub.factorPart`

## Main results

* `Canon.coherentNerve.isWeakEquivalence_snd_cubePart_factorPart`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

universe v u

namespace Canon.coherentNerve

variable {C : Type v} [EnrichedCategory SSet.{0} C] {A B : C}

/-- Composition with an arrow to `B`. -/
def Sub.postcomp (D : Sub B) (A : C) : (A ⟶[SSet.{0}] D.obj) ⟶ (A ⟶[SSet.{0}] B) where
  app L := ↾fun ψ ↦ compAt ψ (constAt D.hom L)
  naturality L L' g := ConcreteCategory.hom_ext _ _ fun ψ ↦ by
    change compAt _ (constAt D.hom L') = (A ⟶[SSet.{0}] B).map g (compAt ψ (constAt D.hom L))
    rw [map_compAt, map_constAt]
    rfl

/-- The maps to `B` which factor through an arrow. -/
def Sub.factorPart (D : Sub B) (A : C) : (A ⟶[SSet.{0}] B).Subcomplex :=
  SSet.Subcomplex.range (D.postcomp A)

/-- The maps which factor through an arrow form a Kan complex when the maps to its source do. -/
theorem Sub.kanComplex_factorPart (D : Sub B) (A : C)
    [SSet.KanComplex (A ⟶[SSet.{0}] D.obj)] :
    SSet.KanComplex (D.factorPart A : SSet.{0}) := by
  have : ∀ L, Mono ((D.postcomp A).app L) := fun L ↦
    (mono_iff_injective _).2 (D.injective A L)
  have : Mono (D.postcomp A) := NatTrans.mono_of_mono_app _
  let f : (A ⟶[SSet.{0}] D.obj) ⟶ (D.factorPart A : SSet.{0}) :=
    Subfunctor.toRange (D.postcomp A)
  have : IsIso f := inferInstanceAs (IsIso (Subfunctor.toRange (D.postcomp A)))
  exact isFibrant_of_fibration (inv f)

/-- A Kan subcomplex stays one in a larger universe. -/
theorem kanComplex_uliftPart {K : SSet.{0}} (P : K.Subcomplex) [SSet.KanComplex (P : SSet.{0})] :
    SSet.KanComplex (P.uliftPart : SSet.{u}) := by
  have := SSet.kanComplex_uliftFunctor.{u} (P : SSet.{0})
  let e : SSet.uliftFunctor.{u, 0}.obj (P : SSet.{0}) ≅ (P.uliftPart : SSet.{u}) :=
    SSet.uliftSubcomplexIso (Iso.refl _) _ _ fun _ _ ↦ Iff.rfl
  exact isFibrant_of_fibration e.inv

/-- A monotone family of Kan subcomplexes whose mapping simplex models the Kan complex does in
the cube space, in every universe. -/
theorem isWeakEquivalence_snd_cubePart_uliftPart {M T : SSet.{0}} [SSet.KanComplex M]
    (P : T _⦋0⦌ → M.Subcomplex) (hP : ∀ e : T _⦋1⦌, P (T.δ 1 e) ≤ P (T.δ 0 e))
    (hK : ∀ t, SSet.KanComplex (P t : SSet.{0}))
    (h : IsWeakEquivalence ((SSet.mappingSimplex P).ι ≫ snd T M)) :
    IsWeakEquivalence ((SSet.mappingSimplex fun t : (SSet.uliftFunctor.{u, 0}.obj T) _⦋0⦌ ↦
      cubePart (P t.down).uliftPart).ι ≫
        snd (SSet.uliftFunctor.{u, 0}.obj T) (cubeSpace (SSet.uliftFunctor.{u, 0}.obj M))) := by
  have := SSet.kanComplex_uliftFunctor.{u} M
  refine isWeakEquivalence_snd_cubePart
    (fun t : (SSet.uliftFunctor.{u, 0}.obj T) _⦋0⦌ ↦ (P t.down).uliftPart)
    (fun e m x hx ↦ hP e.down m hx) (fun t ↦ ?_)
    (SSet.mappingSimplex.isWeakEquivalence_snd_ulift P h)
  have := hK t.down
  exact kanComplex_uliftPart _

/-- A monotone family of parts whose maps model the maps to `B` still does in the cube space of
those maps, in every universe. -/
theorem isWeakEquivalence_snd_cubePart_factorPart
    [∀ X Y : C, SSet.KanComplex (X ⟶[SSet.{0}] Y)] {T : SSet.{0}} (part : T _⦋0⦌ → Sub B)
    (hmono : ∀ e : T _⦋1⦌, (part (T.δ 1 e)).factorPart A ≤ (part (T.δ 0 e)).factorPart A)
    (h : IsWeakEquivalence ((SSet.mappingSimplex fun t ↦ (part t).factorPart A).ι ≫ snd T _)) :
    IsWeakEquivalence ((SSet.mappingSimplex fun t : (SSet.uliftFunctor.{u, 0}.obj T) _⦋0⦌ ↦
      cubePart ((part t.down).factorPart A).uliftPart).ι ≫
        snd (SSet.uliftFunctor.{u, 0}.obj T)
          (cubeSpace (SSet.uliftFunctor.{u, 0}.obj (A ⟶[SSet.{0}] B)))) :=
  @isWeakEquivalence_snd_cubePart_uliftPart.{u} (A ⟶[SSet.{0}] B) T inferInstance
    (fun t ↦ (part t).factorPart A) hmono (fun t ↦ (part t).kanComplex_factorPart A) h

end Canon.coherentNerve
