import Canon.Other.Proofs.HigherCategory.SegalSpace.Dualizable
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointComposite.Completion
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.SymmetricMonoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.DeloopFibrant
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Segal

/-!
# Duals of a completion from adjoints of the images

A completion of a symmetric monoidal `n`-fold Segal space has a pointed injectively fibrant model,
whose delooping is injectively fibrant. If the images of the objects and of the `k`-morphisms have
adjoints in injectively fibrant spaces, that model has duals, so every object of the completion is
fully dualisable.

## Main results

* `Canon.GammaSpace.IsCompletion.isFullyDualizable_of_images`
-/

open CategoryTheory Simplicial Opposite Limits

namespace Canon.GammaSpace

open MultiSimplicialSpace

variable {n : ℕ}

/-- The level at `⟨0⟩` of a symmetric monoidal `n`-fold Segal space is contractible. -/
theorem IsSymmetricMonoidalNFoldSegalSpace.isWeakEquivalence_level_zero {A : GammaSpace.{0} n}
    (hA : A.IsSymmetricMonoidalNFoldSegalSpace) (k : (MultiSimplex n)ᵒᵖ) :
    IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from ((A.level 0).obj k)) := by
  have hT : IsTerminal (∏ᶜ fun _ : Fin 0 ↦ (A.level 1).obj k) :=
    IsTerminal.ofUniqueHom (fun _ ↦ Pi.lift fun β ↦ β.elim0)
      fun _ _ ↦ Pi.hom_ext _ _ fun β ↦ β.elim0
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from _)
    (A.segalMap 0 k ≫ (hT.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀).hom)]
  exact (hA.segal 0 k).comp (IsWeakEquivalence.of_isIso _)

/-- A symmetric monoidal complete `n`-fold Segal space has a pointed injectively fibrant one
receiving a levelwise weak equivalence from it. -/
theorem IsSymmetricMonoidalCompleteNFoldSegalSpace.exists_pointed_model {B : GammaSpace.{0} n}
    (hB : B.IsSymmetricMonoidalCompleteNFoldSegalSpace) :
    ∃ (P : GammaSpace.{0} n) (j : B ⟶ P), IsLevelwiseWeakEquivalence j ∧
      IsInjectivelyFibrant P ∧ P.IsSymmetricMonoidalCompleteNFoldSegalSpace ∧
      ∀ k l, Nonempty (Unique (((P.level 0).obj k).obj l)) := by
  have move : ∀ {C : GammaSpace.{0} n} (j : B ⟶ C), IsLevelwiseWeakEquivalence j →
      IsInjectivelyFibrant C → C.IsSymmetricMonoidalCompleteNFoldSegalSpace := fun {C} j hj hC ↦
    ⟨hB.toIsSymmetricMonoidalNFoldSegalSpace.of_levelwise hj hC.kanComplex_obj, fun m ↦
      (hB.isComplete m).of_levelwise (F := (Functor.curry.map j).app (SegalGamma.mk m))
        (fun k ↦ hj (SegalGamma.mk m, k)) fun _ ↦ hC.kanComplex_obj _⟩
  obtain ⟨C, i, -, hC, hi⟩ :=
    InjectiveReplacement.exists_replacement (Y := B) fun p ↦ (hB.isNFold p.1.card).isKan p.2
  obtain ⟨P, r, hP, hr, h0⟩ := GammaSpace.exists_pointed_model hC
    (move i hi hC).toIsSymmetricMonoidalNFoldSegalSpace.isWeakEquivalence_level_zero
  have hj : IsLevelwiseWeakEquivalence (i ≫ r) := fun p ↦ (hi p).comp (hr p)
  exact ⟨P, i ≫ r, hj, hP, move _ hj hP, h0⟩

/-- Every object of a completion of a symmetric monoidal `(n + 1)`-fold Segal space is fully
dualisable when every object gives a `1`-morphism with both adjoints in injectively fibrant
deloopings, and every `k`-morphism, `1 ≤ k ≤ n`, has both adjoints after mapping to an injectively
fibrant space. -/
theorem IsCompletion.isFullyDualizable_of_images {A B : GammaSpace.{0} (n + 1)} {η : A ⟶ B}
    (hη : IsCompletion η) (hA : A.IsSymmetricMonoidalNFoldSegalSpace)
    (hobj : ∀ (P : GammaSpace.{0} (n + 1)) (φ : A ⟶ P), IsInjectivelyFibrant P →
      IsInjectivelyFibrant P.deloop → ∀ x : A.Object,
        HasAdjointsAt 1 P.deloop (mapObject φ x))
    (hcell : ∀ (R : MultiSimplicialSpace.{0} (n + 1)) (Φ : A.level 1 ⟶ R),
      IsInjectivelyFibrant R → ∀ k, 1 ≤ k → k < n + 1 →
        ∀ c, HasAdjointsAt k R ((Φ.app (op (MultiSimplex.cell k (n + 1)))).app _ c))
    (x : B.Object) : B.IsFullyDualizable x := by
  have hB := hη.isSymmetricMonoidalCompleteNFoldSegalSpace hA
  obtain ⟨P, j, hj, hP, hPs, h0⟩ := hB.exists_pointed_model
  -- at `⟨1⟩` the model is a completion
  let η₀ : A.level 1 ⟶ B.level 1 := (Functor.curry.map η).app (SegalGamma.mk 1)
  let j₁ : B.level 1 ⟶ P.level 1 := (Functor.curry.map j).app (SegalGamma.mk 1)
  let η₁ : A.level 1 ⟶ P.level 1 := (Functor.curry.map (η ≫ j)).app (SegalGamma.mk 1)
  have hP₁ := hP.gammaLevel (SegalGamma.mk 1)
  have hη₀ : MultiSimplicialSpace.IsCompletion η₀ := hη.level 1
  have hη₁ : MultiSimplicialSpace.IsCompletion η₁ := by
    have e : η₁ = η₀ ≫ j₁ := NatTrans.ext (funext fun v ↦ rfl)
    rw [e]
    exact hη₀.comp_levelwise (r := j₁) (fun v ↦ hj (SegalGamma.mk 1, v)) hP₁
  have hd := isInjectivelyFibrant_deloop hP h0
  have hobjects : P.HasStrictDualsForObjects := fun a b f ↦ by
    refine HasAdjointsAt.exists_adjoints hd ?_
    obtain ⟨z, hz⟩ := hη₁.exists_object hP₁ f.1
    exact ⟨HoldsAt.congr hz (hobj P (η ≫ j) hP hd z).1,
      HoldsAt.congr hz (hobj P (η ≫ j) hP hd z).2⟩
  have hadj : (P.level 1).HasAdjoints :=
    hasAdjoints_of_forall hP₁ (hPs.isNFold 1) fun k _ _ c ↦ by
      refine hη₁.hasAdjointsAt hP₁ (fun k x ↦ ?_) k c
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact ⟨trivial, trivial⟩
      rcases Nat.lt_or_ge k (n + 1) with hk' | hk'
      · exact hcell (P.level 1) η₁ hP₁ k hk hk' x
      · exact ⟨holdsAt_of_le hP₁ (hPs.isNFold 1) hk' _, holdsAt_of_le hP₁ (hPs.isNFold 1) hk' _⟩
  exact ⟨hB, P, j, P, 𝟙 P, mapObject j x, hj, hP, hPs,
    ⟨P, 𝟙 P, fun _ ↦ IsWeakEquivalence.id _, hP, hobjects, hadj⟩, rfl⟩

end Canon.GammaSpace
