import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Product
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.LevelOneComplete
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Segal
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.UnderlyingFold.Existence

/-!
# Underlying fold Segal spaces of symmetric monoidal uple Segal spaces

Finite products of injectively fibrant `n`-fold Segal spaces are of that kind and underlying fold
Segal spaces are unique, so passing to them in every level keeps the Segal maps invertible: an
injectively fibrant diagram of `n`-uple Segal spaces with invertible Segal maps gives a symmetric
monoidal `n`-fold Segal space.

## Main results

* `Canon.GammaSpace.exists_underlying`
-/

open CategoryTheory Simplicial Opposite Limits

universe u

namespace Canon

namespace MultiSimplicialSpace

variable {n : ℕ}

/-- A finite product of injectively fibrant `n`-fold Segal spaces is one. -/
theorem IsNFoldSegalSpace.pi {m : ℕ} {F : Fin m → MultiSimplicialSpace.{u} n}
    (h : ∀ β, (F β).IsNFoldSegalSpace) (hF : ∀ β, IsInjectivelyFibrant (F β)) :
    (∏ᶜ F).IsNFoldSegalSpace := by
  have hk := (isInjectivelyFibrant_pi hF).kanComplex_obj
  refine ⟨⟨hk, fun i k ↦ ?_⟩, fun i k hk ↦ ?_⟩
  · let e := PreservesProduct.iso
      ((Functor.whiskeringLeft _ _ SSet.{u}).obj (directionFunctor i k).op) F
    exact (SimplicialSpace.isSegalSpace_pi fun β ↦ (h β).isSegal i k).of_levelwise (F := e.inv)
      (fun a ↦ IsWeakEquivalence.of_isIso (e.app a).inv) fun _ ↦ hk _
  have e : (∏ᶜ F).map (toZeroAbove i k).op ≫ (piObjIso F (op k)).hom =
      (piObjIso F (op (zeroAbove i k))).hom ≫
        Limits.Pi.map fun β ↦ (F β).map (toZeroAbove i k).op :=
    Pi.hom_ext _ _ fun β ↦ by
      rw [Category.assoc, Category.assoc, piObjIso_hom_comp_π, Limits.Pi.map_π,
        piObjIso_hom_comp_π_assoc, NatTrans.naturality]
  refine (IsWeakEquivalence.comp_iff_left (.of_isIso (piObjIso F (op k)).hom)).1 ?_
  rw [e]
  exact (IsWeakEquivalence.of_isIso _).comp
    (isWeakEquivalence_piMap _ fun β ↦ (h β).essentiallyConstant i k hk)

end MultiSimplicialSpace

namespace GammaSpace

open MultiSimplicialSpace

variable {n : ℕ}

/-- The Segal maps between underlying fold Segal spaces are weak equivalences when those of the
given spaces are. -/
theorem isWeakEquivalence_segalMap_of_isUnderlyingNFold {U X : GammaSpace.{u} n} {ι : U ⟶ X}
    (h : GammaSpace.IsUnderlyingNFold ι) (hs : ∀ m k, IsWeakEquivalence (X.segalMap m k))
    (m : ℕ) (k : (MultiSimplex n)ᵒᵖ) : IsWeakEquivalence (U.segalMap m k) := by
  let S (A : GammaSpace.{u} n) : A.level m ⟶ ∏ᶜ fun _ : Fin m ↦ A.level 1 :=
    Pi.lift fun β ↦ A.levelMap (SegalGamma.proj m β)
  let η (a : ℕ) : U.level a ⟶ X.level a :=
    Functor.whiskerLeft (Prod.sectR (SegalGamma.mk a) (MultiSimplex n)ᵒᵖ) ι
  let P := ∏ᶜ fun _ : Fin m ↦ U.level 1
  have hU : ∀ a, IsInjectivelyFibrant (U.level a) := fun a ↦ (h.level a).fibrant_source
  have hX : ∀ a, IsInjectivelyFibrant (X.level a) := fun a ↦ (h.level a).fibrant_target
  have hP : IsInjectivelyFibrant P := isInjectivelyFibrant_pi fun _ ↦ hU 1
  have hPf : P.IsNFoldSegalSpace :=
    IsNFoldSegalSpace.pi (fun _ ↦ (h.level 1).isNFold) fun _ ↦ hU 1
  have sq : S U ≫ Limits.Pi.map (fun _ : Fin m ↦ η 1) = η m ≫ S X :=
    Pi.hom_ext _ _ fun β ↦ by
      rw [Category.assoc, Category.assoc, Limits.Pi.map_π, Pi.lift_π, Pi.lift_π_assoc]
      exact NatTrans.ext (funext fun v ↦ ι.naturality _)
  have hpost : ∀ W : MultiSimplicialSpace.{u} n, W.IsNFoldSegalSpace →
      IsWeakEquivalence (mapSpace.postcomp W (S U)) := fun W hW ↦ by
    refine (IsWeakEquivalence.comp_iff_left (mapSpace.isWeakEquivalence_postcomp_piMap W
      (fun _ : Fin m ↦ η 1) fun _ ↦ (h.level 1).universal W hW)).1 ?_
    rw [← mapSpace.postcomp_comp, sq, mapSpace.postcomp_comp]
    exact ((h.level m).universal W hW).comp (mapSpace.isWeakEquivalence_postcomp_of_levelwise
      (isLevelwiseWeakEquivalence_toPower m (hs m)) (hX m)
      (isInjectivelyFibrant_pi fun _ ↦ hX 1) W)
  have hw := mapSpace.isLevelwiseWeakEquivalence_of_postcomp (S U) (hU m) hP
    (hpost _ (h.level m).isNFold) (hpost _ hPf)
  have e : U.segalMap m k = (S U).app k ≫ (piObjIso (fun _ : Fin m ↦ U.level 1) k).hom :=
    Pi.hom_ext _ _ fun β ↦ by
      rw [Category.assoc, piObjIso_hom_comp_π, ← NatTrans.comp_app, Pi.lift_π]
      exact Pi.lift_π _ _
  rw [e]
  exact (hw k).comp (IsWeakEquivalence.of_isIso _)

/-- A diagram of `n`-uple Segal spaces over finite pointed sets with invertible Segal maps has,
after an injectively fibrant replacement, a diagram of underlying `n`-fold Segal spaces, which is
symmetric monoidal. -/
theorem exists_underlying (Y : GammaSpace.{u} n) (h : ∀ k, (Y.level k).IsNUpleSegalSpace)
    (hs : ∀ k v, IsWeakEquivalence (Y.segalMap k v)) :
    ∃ (X U : GammaSpace.{u} n) (j : Y ⟶ X) (ι : U ⟶ X),
      IsLevelwiseWeakEquivalence j ∧ GammaSpace.IsUnderlyingNFold ι ∧
        U.IsSymmetricMonoidalNFoldSegalSpace := by
  have hY : ∀ p, SSet.KanComplex (Y.obj p) := fun p ↦ (h p.1.card).isKan p.2
  obtain ⟨X, j, -, hX, hj⟩ := InjectiveReplacement.exists_replacement hY
  obtain ⟨U, ι, -, hι, -, -⟩ := vertexProducts.exists_underlying hX fun a ↦
    (h a.card).of_levelwise (F := Functor.whiskerLeft (Prod.sectR a _) j) (fun _ ↦ hj _)
      fun _ ↦ hX.kanComplex_obj _
  have hu : GammaSpace.IsUnderlyingNFold ι := ⟨fun a ↦ (h a).of_levelwise
    (F := Functor.whiskerLeft (Prod.sectR (SegalGamma.mk a) _) j) (fun _ ↦ hj _)
      fun _ ↦ hX.kanComplex_obj _, fun a ↦ hι (SegalGamma.mk a)⟩
  exact ⟨X, U, j, ι, hj, hu, fun a ↦ (hu.level a).isNFold,
    isWeakEquivalence_segalMap_of_isUnderlyingNFold hu fun m k ↦
      isWeakEquivalence_segalMap_of_levelwise hj hY hX.kanComplex_obj m k (hs m k)⟩

end GammaSpace

end Canon
