import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance

/-!
# Invariance of symmetric monoidal Segal spaces under isomorphism

An isomorphic copy of a Kan complex is one, and one of a symmetric monoidal `n`-fold Segal space
is one.
-/

open CategoryTheory Limits Simplicial Opposite HomotopicalAlgebra SSet.modelCategoryQuillen

universe u

namespace Canon

/-- Being a Kan complex passes along isomorphisms. -/
theorem kanComplex_of_iso {X Y : SSet.{u}} (e : X ≅ Y) [SSet.KanComplex X] :
    SSet.KanComplex Y := by
  rw [SSet.KanComplex, isFibrant_iff, fibration_iff]
  exact ((fibrations SSet.{u}).arrow_mk_iso_iff
    (Arrow.isoMk e (Iso.refl _) (terminal.hom_ext _ _))).1 (mem_fibrations (terminal.from X))

/-- Being a symmetric monoidal Segal space passes along isomorphisms. -/
theorem GammaSpace.IsSymmetricMonoidalNFoldSegalSpace.of_iso {n : ℕ} {A B : GammaSpace.{u} n}
    (Φ : A ≅ B)
    (hA : A.IsSymmetricMonoidalNFoldSegalSpace) : B.IsSymmetricMonoidalNFoldSegalSpace where
  isNFold m := (hA.isNFold m).of_levelwise (F := (Functor.curry.map Φ.hom).app (SegalGamma.mk m))
    (fun k ↦ IsWeakEquivalence.of_isIso (Φ.hom.app (SegalGamma.mk m, k)))
    (fun k ↦ haveI : SSet.KanComplex (A.obj (SegalGamma.mk m, k)) := (hA.isNFold m).isKan k
      kanComplex_of_iso (Φ.app (SegalGamma.mk m, k)))
  segal m k := by
    let q : Fin m → ((A.level 1).obj k ≅ (B.level 1).obj k) :=
      fun _ ↦ Φ.app (SegalGamma.mk 1, k)
    let p : ∀ _ : Fin m, (A.level 1).obj k ⟶ (B.level 1).obj k := fun β ↦ (q β).hom
    have h : (Φ.app (SegalGamma.mk m, k)).hom ≫ B.segalMap m k =
        A.segalMap m k ≫ Limits.Pi.map p :=
      Pi.hom_ext _ _ fun β ↦ by
        refine ((Category.assoc _ _ _).trans (congrArg _ (Pi.lift_π _ β))).trans ?_
        refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg _ (Limits.Pi.map_π p β)).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p β) (Pi.lift_π _ β))))).symm
        exact (Φ.hom.naturality _).symm
    refine (IsWeakEquivalence.comp_iff_right
      (@IsWeakEquivalence.of_isIso _ _ _ (Iso.isIso_hom (Φ.app (SegalGamma.mk m, k))))).1 ?_
    rw [h]
    exact (hA.segal m k).comp
      (@IsWeakEquivalence.of_isIso _ _ (Limits.Pi.map p) (Iso.isIso_hom (Limits.Pi.mapIso q)))

end Canon
