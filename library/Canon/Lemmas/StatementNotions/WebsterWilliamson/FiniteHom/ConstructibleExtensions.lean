import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiniteHom.Descent
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiniteHom.NoetherianRestrictions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiniteHom.Products

/-!
# Extensions of constructible sheaves on a quotient stack

## Main result

* `WebsterWilliamson.finite_ext_of_noetherian`: they are finite, if the extensions on the small
  étale sites of affine schemes are.
-/

universe w w'

open CategoryTheory Abelian AlgebraicGeometry

namespace WebsterWilliamson

open QuotientStack Supplements.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {R : Type} [CommRing R]
  [HasExt.{w} (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R))]
  [∀ p : LisseEtale S F, HasExt.{w'} (Sheaf p.spectrum.smallEtaleTopology (ModuleCat.{0} R))]
  {K L : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}

/-- The constructible sheaves on an algebraic quotient stack have only finitely many extensions, if
the noetherian sheaves on the small étale sites of affine schemes have. -/
theorem finite_ext_of_noetherian
    (h : ∀ (p : LisseEtale S F) (A B : Sheaf p.spectrum.smallEtaleTopology (ModuleCat.{0} R))
      [IsNoetherianObject A] [IsNoetherianObject B] (n : ℕ), Finite (Ext A B n))
    (hK : constructibleSheaf S F R K) (hL : constructibleSheaf S F R L) (n : ℕ) :
    Finite (Ext K L n) := by
  obtain ⟨ι, _, p, hp⟩ := exists_finite_schemes S F
  refine finite_ext_of_extendedRestriction LisseEtale.exists_product (X := p) (fun q ↦ ?_)
    (fun q n ↦ ?_) n
  · let T : Sieve q :=
      { arrows q' _ := ∃ i, Nonempty (q' ⟶ p i)
        downward_closed := fun ⟨i, ⟨f⟩⟩ g ↦ ⟨i, ⟨g ≫ f⟩⟩ }
    exact ⟨T, fun P ↦ let ⟨q', f, i, g, hf, hP⟩ := hp q P; ⟨q', f, ⟨i, ⟨g⟩⟩, hf, hP⟩, fun _ _ h ↦ h⟩
  · have := isNoetherianObject_smallRestriction hK q
    have := isNoetherianObject_smallRestriction hL q
    exact hK.1.finite_ext (h q _ _ n)

end WebsterWilliamson
