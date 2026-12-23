import Canon.Lemmas.MainEquivalence.Crystals.Proofs.FiniteOrder

/-!
# Bounds of tensor products with crystals of finite order

A crystal on a smooth affine scheme is a complex of modules over the differential operators.
Tensoring with an invertible crystal of finite order keeps the bounds of these complexes.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.isLE_inv_hoTensor`: bounds above.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TensorProduct
open DerivedGeometry DerivedGeometry.Prestack SatakeTheory.MainEquivalence
open DerivedGeometry.SmoothCrystals (functionsModule inverseImage inverseImageFunctions)

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance] functionsModule

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {A : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A]

/-- **Tensoring with an invertible crystal of finite order** keeps bounds above. -/
theorem isLE_inv_hoTensor {c : SheafClasses ((deRhamSpec k).obj (op (CommAlgCat.of k A)))} {m : ℕ}
    (hm : m ≠ 0) (hc : c ^ m = 1)
    {K : StableHomotopy (isStableCategory_qcoh ((deRhamSpec k).obj (op (.of k A))))} {a : ℤ}
    (hK : ((moduleCrystal k A).inv.obj K).IsLE a) :
    ((moduleCrystal k A).inv.obj ((hoTensor c).obj K)).IsLE a := by
  refine (DerivedCategory.isLE_iff _ a).2 fun j hj => ?_
  obtain ⟨d⟩ := nonempty_affineModule_shift_iso ((hoTensor c).obj K) j
  obtain ⟨d'⟩ := nonempty_affineModule_shift_iso K j
  obtain ⟨l⟩ := nonempty_hoTensor_shift_iso c K j
  let K' : StableHomotopy (isStableCategory_qcoh ((deRhamSpec k).obj (op (.of k A)))) := K⟦j⟧
  have h₀ : IsZero ((affineModule k A).obj K') :=
    (DerivedCategory.isZero_of_isLE _ a j hj).of_iso d'
  have key (p : PrimeSpectrum A) : ∃ b ∉ p.asIdeal, Subsingleton (Localization.Away b ⊗[A]
      (affineModule k A).obj (((hoTensor c).obj K)⟦j⟧)) := by
    obtain ⟨b, hb, _, σ, -, ⟨e⟩, -⟩ := exists_restrictScalars_iso_of_pow_eq_one p.asIdeal hm hc
    have : Module.Flat A (Localization.Away b) := IsLocalization.flat _ (.powers b)
    obtain ⟨ε⟩ := nonempty_inverseImage_iso_moduleAlong k A (Localization.Away b)
    let R : ModuleCat.{u} (differentialOperators k (Localization.Away b)) ⥤
      ModuleCat.{u} (differentialOperators k (Localization.Away b)) := ModuleCat.restrictScalars σ
    have h₁ : IsZero ((affineModule k A ⋙ inverseImage k A (Localization.Away b)).obj K') :=
      (inverseImage k A _).map_isZero h₀
    have h₂ := (R.map_isZero (h₁.of_iso (ε.app K').symm)).of_iso
      (ε.app _ ≪≫ (moduleAlong _).mapIso l.symm ≪≫ e.app K')
    exact ⟨b, hb, @Equiv.subsingleton _ _ (inverseImageFunctions _).symm.toEquiv
      (ModuleCat.subsingleton_of_isZero h₂)⟩
  choose b hb h using key
  have hf (q) : Module.Flat A (Localization.Away (b q)) := IsLocalization.flat _ (.powers (b q))
  have := _root_.MainEquivalence.subsingleton_of_forall_tensorProduct
    (fun q => Localization.Away (b q)) (fun p => ⟨p,
      (PrimeSpectrum.localization_away_comap_range _ (b p)).symm.subset (hb p)⟩) h
  exact (ModuleCat.isZero_of_subsingleton _).of_iso d.symm

end SatakeTheory.CoarseFunctor.Joint

end
