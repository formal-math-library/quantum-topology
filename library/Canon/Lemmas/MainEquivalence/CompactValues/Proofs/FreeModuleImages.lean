import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.StructureSheafImages

/-!
# Direct images of free modules

For an affine prestack `T` over `Y` the direct image to `Y` of the free module from the universal
point of `T` is the direct image of the structure sheaf, with its endomorphisms.

## Main results

* `SatakeTheory.MainEquivalence.exists_image_freeModule_iso`
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor SatakeTheory.Tori

attribute [local instance] DivisionRing.toRatAlgebra

namespace SatakeTheory.MainEquivalence

/-- Conjugates under a functor. -/
private theorem map_comp_conj {𝒜 ℬ 𝒞 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞]
    {F : 𝒜 ⥤ 𝒞} {G : 𝒜 ⥤ ℬ} {R : ℬ ⥤ 𝒞} (ψ : F ≅ G ⋙ R) {a : 𝒜} {b : ℬ} (ε : G.obj a ≅ b)
    (f : a ⟶ a) : F.map f ≫ (ψ.app a ≪≫ R.mapIso ε).hom =
      (ψ.app a ≪≫ R.mapIso ε).hom ≫ R.map (ε.inv ≫ G.map f ≫ ε.hom) := by
  simp

/-- **The direct image of the free module** from the universal point of an affine prestack is that
of the structure sheaf, with its endomorphisms. -/
theorem exists_image_freeModule_iso {k : Type u} [Field k] [CharZero k] {T Y : Prestack k}
    {σ : T ⟶ Y} {y : (dgPoints T : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y) {A}
    (hσ : (dgPoints.algebra Y).app _ ((dgPointsMap σ).app _ y) = algebraVertex A) {R r'}
    (a : inverseImage σ ⊣ R) (b : pointValueFunctor hσ ⊣ r') :
    ∃ θ : r'.obj (freeModule A) ≅ R.obj (hoObj (structureSheaf T)),
      ∀ f, ∃ f', r'.map f ≫ θ.hom = θ.hom ≫ R.map f' := by
  have hyA : (dgPoints.algebra T).app _ y = algebraVertex A := by
    rw [← hσ, ← dgPointsMap_algebra σ]
    rfl
  have : (pointValueFunctor hyA).IsEquivalence := StableHomotopy.isEquivalence_map
    (isEquivalence_pointValue (isCoCartesianFamily_moduleFamilyProj k).1 hyA hy)
  have h : inverseImage σ ⋙ pointValueFunctor hyA = pointValueFunctor hσ :=
    (StableHomotopy.map_comp _ _).symm.trans
      (congrArg _ (underlyingPullback_comp_pointValue _ hyA rfl hσ))
  have h' : (pointValueFunctor hyA).obj (hoObj (structureSheaf T)) = freeModule A :=
    congrArg hoObj (pointValue_structureSheaf hyA)
  let ψ := b.rightAdjointUniq
    ((a.comp (pointValueFunctor hyA).asEquivalence.toAdjunction).ofNatIsoLeft (eqToIso h))
  let ε := (pointValueFunctor hyA).inv.mapIso (eqToIso h'.symm) ≪≫
    ((pointValueFunctor hyA).asEquivalence.unitIso.app (hoObj (structureSheaf T))).symm
  exact ⟨_, fun f => ⟨_, map_comp_conj ψ ε f⟩⟩

end SatakeTheory.MainEquivalence

end
