import Canon.Other.Proofs.HigherCategory.Bordism.ExtendedFieldTheory
import Canon.Other.Proofs.HigherCategory.Bordism.OrdinaryFieldTheory
import Canon.Other.Proofs.HigherCategory.SegalSpace.Completion
import Canon.Other.Proofs.HigherCategory.Bordism.Point.Proofs
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OfDim.Segal
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.BordCompletion
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.Comparison
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.LoopingComparison
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.Transport
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.DualsFromImages
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.HomotopyGamma
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.SymmetricMonoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomotopyInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Segal
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Transport

/-!
# Proof: a fully extended field theory restricts to an ordinary one
-/

open CategoryTheory Simplicial Opposite

namespace Canon

open Bordism GammaSpace

-- the theorem repeats the statement, whose instances are found with fewer imports in scope
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver in
/-- A fully extended field theory restricts to an ordinary one.

Route: follows Calaque and Scheimbauer, Remark 10.2 through Proposition 8.20. Segal structures:
`isSymmetricMonoidalNFoldSegalSpace_pBordOfDim`,
`GammaSpace.isSymmetricMonoidal_symmetricMonoidalLoops`.
Proposition 8.20, for a functor from `nCob` sending a manifold to a thickening:
`exists_isBordismCompatible`. The functor to the loops, regarding families as higher morphisms:
`exists_isLoopingCompatible`. Passage to the completion: `IsBordismCompatible.of_id`,
`IsLoopingCompatible.of_id`. The fibrant model of a target has the same loops:
`GammaSpace.isLevelwiseWeakEquivalence_symmetricMonoidalLoopsMap`. Departures: an element with
thickened ends is cut at third points and its bordism is kept along paths of elements by fibrewise
retractions, in place of the embedding spaces and parametrised Morse theory of the source; spaces of
embeddings are connected by fresh coordinates; the comparison with the loops is a prism from a
family to the loop of its looping, in place of Corollary 7.7. -/
theorem fullyExtendedFieldTheory_restricts_proved (d : ℕ) :
    ((∃ (B : GammaSpace.{0} (d + 1)) (η : PBord (d + 1) ⟶ B), GammaSpace.IsCompletion η) ∧
      (∀ (B : GammaSpace.{0} (d + 1)) (η : PBord (d + 1) ⟶ B), GammaSpace.IsCompletion η →
        B.IsSymmetricMonoidalCompleteNFoldSegalSpace) ∧
      (∃ (B₁ : GammaSpace.{0} 1) (η₁ : PBordOfDim (d + 1) 1 ⟶ B₁), GammaSpace.IsCompletion η₁) ∧
      ∀ C : SymmetricMonoidalInfinityNCategory.{0} (d + 1),
        ∃ (C' : SymmetricMonoidalInfinityNCategory.{0} (d + 1)) (u : C.space ⟶ C'.space),
          IsLevelwiseWeakEquivalence u ∧ IsInjectivelyFibrant C'.space ∧
          ∀ c : (C.space.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌,
            ∃ (hc : (symmetricMonoidalLoops (k := d) (n := 1) C.space
                c).IsSymmetricMonoidalNFoldSegalSpace)
              (hc' : (symmetricMonoidalLoops (k := d) (n := 1) C'.space
                ((u.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) c)
                ).IsSymmetricMonoidalNFoldSegalSpace),
              (homotopyFunctor (hA := hc) (hB := hc')
                (symmetricMonoidalLoopsMap (k := d) (n := 1) u c)).toFunctor.IsEquivalence) ∧
    ∀ (C : SymmetricMonoidalInfinityNCategory.{0} (d + 1)) (hCf : IsInjectivelyFibrant C.space)
      (Z : ExtendedFieldTheory (BordismType.unoriented (n := d + 1)) C hCf) (B₁ : GammaSpace.{0} 1)
      (η₁ : PBordOfDim (d + 1) 1 ⟶ B₁), GammaSpace.IsCompletion η₁ →
    ∀ e : ((PBord (d + 1)).obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌,
    let η : PBord (d + 1) ⟶ (BordismType.unoriented (n := d + 1)).bord :=
      BordismType.unoriented.toBord
    let eB := (η.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e
    ∃ (h₁ : B₁.IsSymmetricMonoidalNFoldSegalSpace)
      (hB :
        (symmetricMonoidalLoops (k := d) (n := 1) (BordismType.unoriented (n := d + 1)).bord
          eB).IsSymmetricMonoidalNFoldSegalSpace)
      (hC : (symmetricMonoidalLoops (k := d) (n := 1) C.space
          ((Z.functor.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) eB)
        ).IsSymmetricMonoidalNFoldSegalSpace)
      (G : UnorientedBord d ⥤ B₁.HomotopyCategory h₁) (_ : G.Braided)
      (K : B₁.HomotopyCategory h₁ ⥤
        (symmetricMonoidalLoops (k := d) (n := 1) (BordismType.unoriented (n := d + 1)).bord
          eB).HomotopyCategory hB) (_ : K.Braided)
      (T : LaxBraidedFunctor (UnorientedBord d) ((symmetricMonoidalLoops (k := d) (n := 1) C.space
        ((Z.functor.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) eB)).HomotopyCategory hC)),
      (G.IsEquivalence ∧ IsBordismComparison η₁ G) ∧
        IsLoopingComparison η₁ η e K ∧
        T = LaxBraidedFunctor.of (G ⋙ K ⋙ (homotopyFunctor (hA := hB) (hB := hC)
          (symmetricMonoidalLoopsMap (k := d) (n := 1) Z.functor eB)).toFunctor) ∧
        IsIso (Functor.LaxMonoidal.ε T.toFunctor) ∧
        ∀ M N, IsIso (Functor.LaxMonoidal.μ T.toFunctor M N) := by
  have hP := (bordism_symmetricMonoidalCompleteNFoldSegalSpace_proved (d + 1)).2
  have hA := isSymmetricMonoidalNFoldSegalSpace_pBordOfDim d 1
  refine ⟨⟨hP.2.1, hP.2.2, GammaSpace.exists_isCompletion hA.isNFold, fun C ↦
    have ⟨P, j, hj, hP', hPs, _⟩ := C.symmetricMonoidal.exists_pointed_model
    have hC := C.symmetricMonoidal.toIsSymmetricMonoidalNFoldSegalSpace
    have hPS := hPs.toIsSymmetricMonoidalNFoldSegalSpace
    ⟨⟨P, hPs⟩, j, hj, hP', fun c ↦ ⟨isSymmetricMonoidal_symmetricMonoidalLoops hC c,
      isSymmetricMonoidal_symmetricMonoidalLoops hPS _,
      SimplicialSpace.isEquivalence_map_of_levelwise _ _ _ fun a ↦
        isLevelwiseWeakEquivalence_symmetricMonoidalLoopsMap (k := d) j hj
          (fun p ↦ (hC.isNFold p.1.card).isKan p.2) (fun p ↦ (hPS.isNFold p.1.card).isKan p.2) c
          (SegalGamma.mk 1, _)⟩⟩⟩, fun C _ Z B₁ η₁ hη₁ e ↦
    ?_⟩
  intro η eB
  obtain ⟨F⟩ := Z
  have hη : GammaSpace.IsCompletion η := BordismType.isCompletion_toBord hP.1.isNFold
  have hBc := hη.isSymmetricMonoidalCompleteNFoldSegalSpace hP.1
  have h₁ :=
    (hη₁.isSymmetricMonoidalCompleteNFoldSegalSpace hA).toIsSymmetricMonoidalNFoldSegalSpace
  have hB' := hBc.toIsSymmetricMonoidalNFoldSegalSpace
  have hB := isSymmetricMonoidal_symmetricMonoidalLoops hB' eB
  have := hη₁.isEquivalence_homotopyMap (hA := hA) (hB := h₁)
  obtain ⟨G₀, hG₀, iG, hGc₀⟩ := exists_isBordismCompatible hA
  obtain ⟨K₀, iK, hK₀⟩ := exists_isLoopingCompatible η e hB' hA hB
  obtain ⟨I, iI, u, -, hu, -⟩ := hη₁.exists_braided_inverse (hA := hA) (hB := h₁)
  have : NatTrans.IsMonoidal u.symm.hom := inferInstanceAs (NatTrans.IsMonoidal u.inv)
  have hGc := hGc₀.of_id (η₁ := η₁) (h₁ := h₁)
  have hK := hK₀.of_id (η₁ := η₁) (h₁ := h₁)
    (I := I) u.symm
  have hC := isSymmetricMonoidal_symmetricMonoidalLoops
    C.symmetricMonoidal.toIsSymmetricMonoidalNFoldSegalSpace
      ((F.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) eB)
  let Φ := homotopyMap (hA := hB) (hB := hC) (symmetricMonoidalLoopsMap (k := d) (n := 1) F eB)
  let G := G₀ ⋙ homotopyMap (hA := hA) (hB := h₁) η₁
  exact ⟨h₁, hB, hC, G, inferInstance, I ⋙ K₀, inferInstance,
    LaxBraidedFunctor.of (G ⋙ (I ⋙ K₀) ⋙ Φ), ⟨inferInstance, hη₁, hGc⟩, ⟨hη₁, hη, hK⟩, rfl,
    inferInstanceAs (IsIso (Functor.LaxMonoidal.ε (G ⋙ (I ⋙ K₀) ⋙ Φ))),
    fun M N ↦ inferInstanceAs (IsIso (Functor.LaxMonoidal.μ (G ⋙ (I ⋙ K₀) ⋙ Φ) M N))⟩

end Canon
