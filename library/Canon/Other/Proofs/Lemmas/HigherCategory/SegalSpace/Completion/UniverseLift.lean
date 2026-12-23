import Canon.Other.Proofs.Lemmas.Category.LiftingUnderFunctor
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.GammaMappingSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.UliftCells

/-!
# Completions in a larger universe

A completion in the lowest universe keeps its universal property in a larger one: it is compared
with one built from cells, whose cells are the same in every universe.

## Main results

* `Canon.MultiSimplicialSpace.IsCompletion.isWeakEquivalence_precomp_ulift`
* `Canon.GammaSpace.IsCompletion.exists_extension_ulift`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits

universe u

namespace Canon

/-- The structure maps of levelwise weak equivalences of Kan complexes in a larger universe. -/
theorem IsLevelwiseWeakEquivalence.ulift {J : Type} [SmallCategory J] {X Y : J ⥤ SSet.{0}}
    {f : X ⟶ Y} (hf : IsLevelwiseWeakEquivalence f) (hX : ∀ j, SSet.KanComplex (X.obj j))
    (hY : ∀ j, SSet.KanComplex (Y.obj j)) :
    IsLevelwiseWeakEquivalence (Functor.whiskerRight f SSet.uliftFunctor.{u, 0}) := fun j ↦
  haveI := hX j
  haveI := hY j
  IsWeakEquivalence.ulift (hf j)

namespace MultiSimplicialSpace

variable {n : ℕ} {X Y : MultiSimplicialSpace.{0} n}

/-- Composites of cells are composites of cells in a larger universe. -/
theorem llp_rlp_completionCells_ulift {f : X ⟶ Y} (hf : (completionCells.{0} n).rlp.llp f) :
    (completionCells.{u} n).rlp.llp (Functor.whiskerRight f SSet.uliftFunctor.{u, 0}) := by
  refine MorphismProperty.llp_rlp_le_inverseImage.{0} (completionCells.{0} n)
    ((Functor.whiskeringRight (MultiSimplex n)ᵒᵖ _ _).obj SSet.uliftFunctor.{u, 0}) _ ?_ _ hf
  rintro _ _ _ ⟨x⟩
  obtain ⟨e⟩ := nonempty_arrowIso_ulift_completionCell.{u} x.down
  exact ((completionCells.{u} n).rlp.llp.arrow_mk_iso_iff e).2
    (MorphismProperty.le_llp_rlp _ _ (completionCell_mem x.down))

/-- A completion stays universal in a larger universe. -/
theorem IsCompletion.isWeakEquivalence_precomp_ulift {η : X ⟶ Y} (hη : IsCompletion η)
    {Z : MultiSimplicialSpace.{u} n} (hZ : Z.IsCompleteNFoldSegalSpace)
    (hZ' : IsInjectivelyFibrant Z) :
    IsWeakEquivalence
      (mapSpace.precomp (Functor.whiskerRight η SSet.uliftFunctor.{u, 0}) Z) := by
  obtain ⟨L, ν, hν⟩ := exists_completion_functor.{0} n
  let θ : X ⟶ L.obj X := ν.app X
  have hL : (L.obj X).IsCompleteNFoldSegalSpace :=
    isCompleteNFoldSegalSpace_of_completionCells (hν X).2
  have hθ : IsCompletion θ := isCompletion_of_completionCells hη.isNFold (hν X).1 (hν X).2
  obtain ⟨Q, q, -, hQ, hq⟩ := InjectiveReplacement.exists_replacement hL.isKan
  obtain ⟨R, r, -, hR, hr⟩ := InjectiveReplacement.exists_replacement hη.isComplete.isKan
  have hQc := hL.of_levelwise hq hQ.kanComplex_obj
  have hRc := hη.isComplete.of_levelwise hr hR.kanComplex_obj
  have hθq : ∀ W : MultiSimplicialSpace.{0} n, W.IsCompleteNFoldSegalSpace →
      IsInjectivelyFibrant W → IsWeakEquivalence (mapSpace.precomp (θ ≫ q) W) := fun W hW hW' ↦ by
    rw [mapSpace.precomp_comp]
    exact (mapSpace.isWeakEquivalence_precomp_of_levelwise hq hW').comp (hθ.universal W hW hW')
  have hηr : ∀ W : MultiSimplicialSpace.{0} n, W.IsCompleteNFoldSegalSpace →
      IsInjectivelyFibrant W → IsWeakEquivalence (mapSpace.precomp (η ≫ r) W) := fun W hW hW' ↦ by
    rw [mapSpace.precomp_comp]
    exact (mapSpace.isWeakEquivalence_precomp_of_levelwise hr hW').comp (hη.universal W hW hW')
  obtain ⟨c, hc⟩ := (hθq R hRc hR).bijective_mapπ₀.2 (SSet.π₀.mk (mapSpace.ofHom (η ≫ r)))
  obtain ⟨φ, rfl⟩ := c.mk_surjective
  obtain ⟨g, rfl⟩ := mapSpace.ofHom_surjective φ
  rw [SSet.mapπ₀_mk, mapSpace.precomp_ofHom] at hc
  have hg : IsLevelwiseWeakEquivalence g := by
    have hloc : ∀ W : MultiSimplicialSpace.{0} n, W.IsCompleteNFoldSegalSpace →
        IsInjectivelyFibrant W → IsWeakEquivalence (mapSpace.precomp g W) := fun W hW hW' ↦ by
      obtain ⟨H, h₀, h₁⟩ := mapSpace.exists_homotopy_of_π₀_eq hR hc
      have hh : IsHomotopic (mapSpace.precomp ((θ ≫ q) ≫ g) W) (mapSpace.precomp (η ≫ r) W) :=
        .of_homotopy _ (mapSpace.ι₀_precompHomotopy h₀ W) (mapSpace.ι₁_precompHomotopy h₁ W)
      have := (hηr W hW hW').congr_isHomotopic hh.symm
      rw [mapSpace.precomp_comp] at this
      exact (IsWeakEquivalence.comp_iff_left (hθq W hW hW')).1 this
    exact mapSpace.isLevelwiseWeakEquivalence_of_precomp g hQ hR (hloc Q hQc hQ) (hloc R hRc hR)
  let U := (Functor.whiskeringRight (MultiSimplex n)ᵒᵖ _ _).obj SSet.uliftFunctor.{u, 0}
  have huθ : IsWeakEquivalence (mapSpace.precomp (U.map θ) Z) :=
    .of_rlp (mapSpace.rlp_precomp_of_llp_rlp
      (fun _ _ _ hi ↦ rlp_precomp_completionCells hZ hZ' hi)
      (llp_rlp_completionCells_ulift (hν X).1))
  have huq : IsWeakEquivalence (mapSpace.precomp (U.map q) Z) :=
    mapSpace.isWeakEquivalence_precomp_of_levelwise (hq.ulift hL.isKan hQ.kanComplex_obj) hZ'
  have hur : IsWeakEquivalence (mapSpace.precomp (U.map r) Z) :=
    mapSpace.isWeakEquivalence_precomp_of_levelwise
      (hr.ulift hη.isComplete.isKan hR.kanComplex_obj) hZ'
  have hug : IsWeakEquivalence (mapSpace.precomp (U.map g) Z) :=
    mapSpace.isWeakEquivalence_precomp_of_levelwise
      (hg.ulift hQ.kanComplex_obj hR.kanComplex_obj) hZ'
  have hl : IsWeakEquivalence (mapSpace.precomp (U.map ((θ ≫ q) ≫ g)) Z) := by
    rw [U.map_comp, U.map_comp, mapSpace.precomp_comp, mapSpace.precomp_comp]
    exact hug.comp (huq.comp huθ)
  have hh := mapSpace.isHomotopic_precomp_ulift.{u} hR hc Z
  have := hl.congr_isHomotopic hh
  change IsWeakEquivalence (mapSpace.precomp (U.map (η ≫ r)) Z) at this
  rw [U.map_comp, mapSpace.precomp_comp] at this
  exact (IsWeakEquivalence.comp_iff_right hur).1 this

end MultiSimplicialSpace

namespace GammaSpace

variable {n : ℕ} {A B : GammaSpace.{0} n} {η : A ⟶ B}

/-- A completion is levelwise local in every larger universe. -/
theorem IsCompletion.isLevelwiseLocal_ulift (hη : IsCompletion η) :
    IsLevelwiseLocal (Functor.whiskerRight η SSet.uliftFunctor.{u, 0}) := fun m _ hZ hZ' ↦
  (hη.level m).isWeakEquivalence_precomp_ulift hZ hZ'

/-- Maps from a lifted diagram into an injectively fibrant one with complete levels extend along
a lifted completion, up to homotopy. -/
theorem IsCompletion.exists_extension_ulift (hη : IsCompletion η) {T : GammaSpace.{u} n}
    (hT : ∀ m, (T.level m).IsCompleteNFoldSegalSpace) (hT' : IsInjectivelyFibrant T)
    (φ : A ⋙ SSet.uliftFunctor.{u, 0} ⟶ T) :
    ∃ F : B ⋙ SSet.uliftFunctor.{u, 0} ⟶ T,
      SSet.π₀.mk (mapSpace.ofHom (Functor.whiskerRight η _ ≫ F)) =
        SSet.π₀.mk (mapSpace.ofHom φ) := by
  obtain ⟨c, hc⟩ := (bijective_mapπ₀_precomp hη.isLevelwiseLocal_ulift hT hT').2
    (SSet.π₀.mk (mapSpace.ofHom φ))
  obtain ⟨ψ, rfl⟩ := c.mk_surjective
  obtain ⟨F, rfl⟩ := mapSpace.ofHom_surjective ψ
  rw [SSet.mapπ₀_mk, mapSpace.precomp_ofHom] at hc
  exact ⟨F, hc⟩

end GammaSpace

end Canon
