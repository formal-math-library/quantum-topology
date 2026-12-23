import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.Descent
import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.Equivariant

/-!
# Constructible Weil sheaves on a quotient stack and equivariant sheaves

Let an algebraic group `G` act on a variety `X` over a finite field. The constructible Weil sheaves
on the quotient stack `[X / G]` are the equivariant constructible `ℓ`-adic sheaves on `X`: the
sections of the equivariant sheaf are the sections of the Weil sheaf that the Frobenius map fixes.

## Main result

* `WebsterWilliamson.QuotientStack.exists_equivalence_equivariant`
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.QuotientStack

open SimplicialEtale

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) [S.IsAlgebraic] (F : Type) [Field F]
  [Algebra k F] [IsAlgClosure k F] (R : Type) [CommRing R] (ℓ : ℕ)

/-- **Constructible Weil sheaves on a quotient stack are equivariant sheaves.** Let an algebraic
group `G` act on a variety `X` over a finite field `k` with algebraic closure `F`. The constructible
Weil sheaves on the quotient stack `[X / G]` are equivalent to the constructible `ℓ`-adic sheaves on
the simplicial scheme `(G ^ n × X)_n` over `k`, which are the equivariant ones on `X`. The sections
of the equivariant sheaf on an étale scheme are the sections of the Weil sheaf on its base change to
`F` that the Frobenius map fixes. -/
theorem exists_equivalence_equivariant :
    ∃ e : (Charts.IsConstructible (S := S) (F := F) (R := R) ℓ).FullSubcategory ≌
        (SimplicialEtale.IsConstructible (R := R) S.simplicialScheme ℓ).FullSubcategory,
      Nonempty (e.functor ⋙ ObjectProperty.ι _ ≅ ObjectProperty.ι _ ⋙ fixedSections S F R ⋙
        (Functor.whiskeringRight ℕᵒᵖ _ _).obj ((lisseFunctor S).sheafPushforwardContinuous
          (ModuleCat.{0} R) (topology S.simplicialScheme) (lisseEtaleTopology S k))) := by
  obtain ⟨e, ⟨i⟩⟩ := exists_constructible_equivalence S F R ℓ
  obtain ⟨e', ⟨i'⟩⟩ := SimplicialEtale.exists_equivalence_equivariant S R ℓ
  let j : e.inverse ⋙ ObjectProperty.ι _ ≅ ObjectProperty.ι _ ⋙ fixedSections S F R :=
    Functor.isoWhiskerLeft (e.inverse ⋙ ObjectProperty.ι _)
        (asIso (toWeilSheafAdjunction S F R).unit) ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerLeft e.inverse i.symm ≪≫
        Functor.isoWhiskerRight e.counitIso (ObjectProperty.ι _)) (fixedSections S F R)
  let r := (lisseFunctor S).sheafPushforwardContinuous (ModuleCat.{0} R)
    (topology S.simplicialScheme) (lisseEtaleTopology S k)
  exact ⟨e.symm.trans e', ⟨Functor.isoWhiskerLeft e.inverse i' ≪≫
    Functor.isoWhiskerRight j ((Functor.whiskeringRight ℕᵒᵖ _ _).obj r)⟩⟩

end WebsterWilliamson.QuotientStack
