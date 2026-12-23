import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.DiagonalCrystals
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.GradedPullbacks
import Canon.Lemmas.MainEquivalence.CasselmanShalika.UniversalProducts
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.Parameters

/-!
# Maps of degree one

The crystal of the unit lives on the diagonal of the affine Grassmannian.  So maps between crystals
whose degree is the unit are maps, and composition with the identity is injective.

## Main results

* `SatakeTheory.MainEquivalence.subsingleton_gradedMap_unit`: maps of degree one.
* `SatakeTheory.MainEquivalence.exists_gradedMap_unit`: composition with the identity.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Functor.Monoidal DerivedGeometry LanglandsSpectral HopfAlgebra
  LanglandsStatement SatakeTheory.OneLabel InfinityCat.Operators
open DerivedGeometry.ClassicalPrestack (deRhamMap)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] {n : ℕ}
  {ρ : MatrixRealisation k H} {N₀ : Crystals (loopPrestack k H (Fin 2))}
  (h₀ : IsUnitCrystal ρ 0 1 N₀) {A K : sheafColours (framedChains k H 1).deRham}

include h₀

/-- The crystal of the unit at two equal points. -/
theorem nonempty_colourPullback_pairLoop_iso (i : Fin n) :
    Nonempty ((colourPullback (pairLoop k H i i)).obj ((toSheafColours _).obj N₀) ≅ 𝟙_ _) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨e⟩ := h₀.nonempty_iso ((framedRestrict k H ![i, i]).comp (lastPair k H)) fun z => by
    refine hasLevel_zero_iff.2 ?_
    change (FramedChain.loop z i)⁻¹ * FramedChain.loop z i ∈ _
    rw [inv_mul_cancel]
    exact one_mem _
  obtain ⟨u⟩ := nonempty_objColour_iso_unit (C := sheafTensor (framedChains k H n).deRham)
    ((Prestack.isUnitVertex_structureSheaf _).isUnitObject
      (Prestack.isSymmetricMonoidal_qcohProj hm _))
  rw [pairLoop, ← deRhamMap_comp']
  exact ⟨((underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback _)).app N₀).symm ≪≫
    (toSheafColours _).mapIso e ≪≫ u⟩

omit h₀ in
/-- A crystal at one of two equal points. -/
theorem nonempty_colourPullback_diagonal_iso (i : Fin 2)
    (A : sheafColours (framedChains k H 1).deRham) :
    Nonempty ((colourPullback (deRhamMap (framedRestrict k H ![(0 : Fin 1), 0]))).obj
      ((colourPullback (deRhamMap (framedRestrict k H ![i]))).obj A) ≅ A) := by
  have w : deRhamMap (framedRestrict k H ![(0 : Fin 1), 0]) ≫ deRhamMap (framedRestrict k H ![i]) =
      𝟙 _ := by
    rw [deRhamMap_framedRestrict_comp_point, Subsingleton.elim ![![(0 : Fin 1), 0] i] id]
    exact deRhamMap_id _
  exact ⟨(PullbackComp.sheaves k).iso w A ≪≫ eqToIso (colourPullback_id_obj A)⟩

/-- The product with the crystal of the unit at two equal points. -/
theorem nonempty_diagonal_tensor_iso (A : sheafColours (framedChains k H 1).deRham) :
    Nonempty ((colourPullback (deRhamMap (framedRestrict k H ![(0 : Fin 1), 0]))).obj
      ((colourPullback (deRhamMap (lastPair k H))).obj ((toSheafColours _).obj N₀) ⊗
        (colourPullback (deRhamMap (framedRestrict k H ![(1 : Fin 2)]))).obj A) ≅ A) := by
  obtain ⟨e⟩ := nonempty_colourPullback_pairLoop_iso h₀ (0 : Fin 1)
  obtain ⟨e'⟩ := nonempty_colourPullback_diagonal_iso (H := H) 1 A
  exact ⟨(μIso (colourPullback _) _ _).symm ≪≫
    (((PullbackComp.sheaves k).iso rfl _ ≪≫ e) ⊗ᵢ e') ≪≫ λ_ A⟩

/-- **Maps of degree one** are maps. -/
theorem subsingleton_gradedMap_unit (h : Subsingleton (A ⟶ K)) :
    Subsingleton (GradedMap ((toSheafColours _).obj N₀) A K) := by
  obtain ⟨i⟩ := nonempty_diagonal_tensor_iso h₀ A
  obtain ⟨j⟩ := nonempty_colourPullback_diagonal_iso (H := H) 0 K
  exact ⟨fun x x' => (bijective_map_diagonal h₀ _ _).1
    (((i.homCongr j).subsingleton_congr.2 h).elim _ _)⟩

/-- The identity, of degree one. -/
theorem exists_isIso_pull (K : sheafColours (framedChains k H 1).deRham) :
    ∃ i : GradedMap ((toSheafColours _).obj N₀) K K, IsIso (i.pull (0 : Fin 2) 0) := by
  let κ := PullbackComp.sheaves k
  obtain ⟨j⟩ := nonempty_diagonal_tensor_iso h₀ K
  obtain ⟨j'⟩ := nonempty_colourPullback_diagonal_iso (H := H) 0 K
  obtain ⟨i, hi⟩ := (bijective_map_diagonal h₀ _ _).2 (j ≪≫ j'.symm).hom
  have hi : IsIso (GradedMap.pull i (0 : Fin 1) 0) := κ.isIso_pullMul _ _ _ (hi ▸ inferInstance)
  exact ⟨i, GradedMap.pullMul_pull i (fun _ : Fin 1 => (0 : Fin 2)) 0 0 ▸
    κ.isIso_pullMul _ _ _ inferInstance⟩

omit h₀ in
/-- A map with a degree is known at two points. -/
theorem GradedMap.injective_pull {N : sheafColours (loopPrestack k H (Fin 2)).deRham} :
    Function.Injective fun x : GradedMap N A K => x.pull (0 : Fin 2) 1 := by
  have h₁ : (![0, 1] : Fin 2 → Fin 2) = id := funext fun i => by fin_cases i <;> rfl
  have h₂ : deRhamMap (framedRestrict k H ![(0 : Fin 2), 1]) = 𝟙 _ := by
    rw [h₁]
    exact deRhamMap_id _
  refine (PullbackComp.sheaves k).injective_pullMul _ _ _ ?_
  rw [h₂]
  obtain ⟨e, -, -⟩ := exists_colourPullback_id (Category.comp_id (𝟙 (framedChains k H 2).deRham))
  have : (colourPullback (𝟙 (framedChains k H 2).deRham)).Faithful := Functor.Faithful.of_comp_iso e
  exact Functor.map_injective _

/-- **Composition with the identity**, of degree one, is injective. -/
theorem exists_gradedMap_unit (K : sheafColours (framedChains k H 1).deRham) :
    ∃ i : GradedMap ((toSheafColours _).obj N₀) K K,
      ∀ {N₂ N} {m : DegreeProduct _ N₂ N} {A} {x x' : GradedMap N₂ A K} {z},
        IsComposite m x i z → IsComposite m x' i z → x = x' := by
  obtain ⟨i, hi⟩ := exists_isIso_pull h₀ K
  obtain ⟨e⟩ := nonempty_colourPullback_pairLoop_iso h₀ (0 : Fin 2)
  refine ⟨i, fun {N₂ N m A x x' z} hx hx' => GradedMap.injective_pull ?_⟩
  have h : (α_ _ _ _).hom ≫ _ ◁ x.pull (0 : Fin 2) 1 ≫ i.pull 0 0 =
      (α_ _ _ _).hom ≫ _ ◁ x'.pull (0 : Fin 2) 1 ≫ i.pull 0 0 :=
    (hx.pull ![(0 : Fin 2), 0, 1]).symm.trans (hx'.pull ![(0 : Fin 2), 0, 1])
  rw [cancel_epi, cancel_mono] at h
  change x.pull (0 : Fin 2) 1 = x'.pull 0 1
  rw [← whiskerLeft_iff, ← cancel_mono (e.inv ▷ _), whisker_exchange, whisker_exchange, h]

end SatakeTheory.MainEquivalence

end
