import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.ConstructibleToWeil
import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.FixedByFrobenius
import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.FixedSections
import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.InverseImageNatural
import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.Variety

/-!
# `ℓ`-adic sheaves on a variety over a finite field

Let `X` be a separated scheme of finite type over a finite field `k`, and let `F` be the algebraic
closure of `k`. An `ℓ`-adic sheaf on `X` gives an `ℓ`-adic sheaf `M` on the base change of `X` to
`F` with a Frobenius map `F* : Fr^* M ≅ M`. This is an equivalence of categories, since these pairs
are the constructible Weil sheaves on `X` (Beilinson, Bernstein and Deligne, *Faisceaux pervers*,
the remark after 5.1.2).

## Main results

* `WebsterWilliamson.SmallSite.nonempty_toFrobeniusPair_iso`: the pair `(M, F*)` of an `ℓ`-adic
  sheaf on `X` is the one of its Weil sheaf.
* `WebsterWilliamson.SmallSite.isEquivalence_withFrobenius`
* `WebsterWilliamson.SmallSite.exists_weilSheaf_equivalence`: the constructible Weil sheaves on `X`
  are the `ℓ`-adic sheaves on `X`, with the same Frobenius maps.
-/

open CategoryTheory AlgebraicGeometry EtaleDuality

noncomputable section

namespace WebsterWilliamson.SmallSite

open QuotientStack

variable {k : Type} [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [IsSeparated X.hom] [QuasiCompact X.hom]
  (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F] (R : Type) [CommRing R] (ℓ : ℕ)

/-- The constructible Weil sheaf of an `ℓ`-adic sheaf on a variety, regarded as an `ℓ`-adic sheaf on
the base change with a Frobenius map, is the inverse image with its map `F*`. -/
theorem nonempty_toFrobeniusPair_iso :
    Nonempty (constructibleToWeil (schemeStack X) F R ℓ ⋙ toFrobeniusPair p X F R ℓ ≅
      restrictVarietySystem X R ℓ ⋙ withFrobenius p X F ℓ R) := by
  let α := pullVarietyIso X F R
  refine ⟨(NatIso.ofComponents (fun K ↦ ObjectProperty.isoMk _ (Endofunctor.Algebra.isoMk
    (α.app K.obj) (NatTrans.ext (funext fun m ↦ ?_)))) fun f ↦ ?_).symm⟩
  · refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
      (frobeniusMap_comp p ((α.hom.app K.obj).app m) _ ?_).symm
    have h : (EtaleSheaf.pullPushAdj R (baseChangeFst X F)).homEquiv _ _
        ((α.hom.app K.obj).app m) = toPush F K.obj m.unop := Equiv.apply_symm_apply _ _
    rw [h]
    exact toPush_comp_frobenius K.obj m.unop
  · exact ObjectProperty.hom_ext _ (Endofunctor.Algebra.ext (α.hom.naturality f.hom))

/-- **The `ℓ`-adic sheaves on a variety over a finite field** are the `ℓ`-adic sheaves on its base
change to the algebraic closure with a Frobenius map. -/
theorem isEquivalence_withFrobenius [∀ m : ℕ, Finite (R ⧸ Ideal.span {(ℓ : R)} ^ m)] :
    (withFrobenius p X F ℓ R).IsEquivalence := by
  have := isEquivalence_restrictVarietySystem X R ℓ
  have := isEquivalence_toFrobeniusPair p X F R ℓ
  obtain ⟨e⟩ := nonempty_toFrobeniusPair_iso p X F R ℓ
  have := Functor.isEquivalence_of_iso e
  exact Functor.isEquivalence_of_comp_left (restrictVarietySystem X R ℓ) _

/-- **Constructible Weil sheaves on a variety over a finite field** are equivalent to the `ℓ`-adic
sheaves on the variety. The `ℓ`-adic sheaf and its Weil sheaf give the same `ℓ`-adic sheaf on the
base change to the algebraic closure, with the same Frobenius map. -/
theorem exists_weilSheaf_equivalence [∀ m : ℕ, Finite (R ⧸ Ideal.span {(ℓ : R)} ^ m)] :
    ∃ e : (ellAdicSheaf ℓ R X.left).FullSubcategory ≌
        (Charts.IsConstructible (S := schemeStack X) (F := F) (R := R) ℓ).FullSubcategory,
      Nonempty (e.functor ⋙ toFrobeniusPair p X F R ℓ ≅ withFrobenius p X F ℓ R) := by
  have := isEquivalence_withFrobenius p X F R ℓ
  have := isEquivalence_toFrobeniusPair p X F R ℓ
  exact ⟨(withFrobenius p X F ℓ R).asEquivalence.trans
    (toFrobeniusPair p X F R ℓ).asEquivalence.symm, ⟨Functor.isoWhiskerLeft _
      (toFrobeniusPair p X F R ℓ).asEquivalence.counitIso⟩⟩

end WebsterWilliamson.SmallSite
