import Canon.Lemmas.DeligneProduct.Solvable.Fusion
import Canon.Lemmas.TensorCat.Centralizer
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.LocalModule.FreeMonodromy
import Canon.Lemmas.TensorCat.LocalModule.FreeSelfBraiding
import Canon.ModularExtension.Product
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Self-braidings in a product over super vector spaces

Let the braided category `Z` with `j : B ⥤ Z` be obtained from `ι : B ⥤ M` and `ι' : sVec ⥤ K`
by Deligne product and condensation of the diagonal object
(`TensorCat.IsDiagonalCondensation ι ι' j ψ`), with `M` and `K` fusion categories.  For objects
`U₁` of `M` and `U₂` of `K` whose double braidings with `ι ψ` and with `ι' f` are inverse
scalars, the free local module on `U₁ ⊠ U₂` is the image of an object `U₃` of `Z`, and

* the double braiding of `U₃` with `j ψ` is the scalar of `U₁`;
* the traces of the braiding of `U₃` with itself on the spaces `j c ⟶ U₃ ⊗ U₃`, and the
  dimensions of these spaces, are given by those of `U₁` and `U₂`:

  `tr_{j c}(U₃) = tr_{ι c}(U₁) tr_𝟙(U₂) + tr_{ι c ⊗ ι ψ}(U₁) tr_{ι' f}(U₂)`.

This is `TensorCat.IsDiagonalCondensation.exists_selfBraidingTrace`.  Summed over `c = 𝟙, ψ`
(for `B = sVec`) it says that the sum `τ` of the two traces and the sum `n` of the two
dimensions are multiplicative, which is the multiplicativity of the invariant `τ / √n` of the
minimal extensions of `sVec`.
-/

universe u u₁ u₂ u₃

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

variable {B : Type u} [Category.{0} B] [MonoidalCategory B]
  {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {K : Type u₂} [Category.{0} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
  [BraidedCategory K]
  {Z : Type u₃} [Category.{0} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z]

/-- **Self-braidings in a product over `sVec`.**  Let `Z` with `j : B ⥤ Z` be the Deligne
product of `M` and `K` condensed along the diagonal object `ι ψ ⊠ ι' f`, with `M` and `K` fusion
categories, and let `U₁ : M` and `U₂ : K` have double braidings with `ι ψ` and with `ι' f` equal
to scalars `c₁` and `c₂` with `c₁ c₂ = 1`.  Then there is an object `U₃` of `Z` whose double
braiding with `j ψ` is the scalar `c₁` and such that, for every object `c` of `B`, the trace of
the braiding of `U₃` with itself on `j c ⟶ U₃ ⊗ U₃` is

`tr_{ι c}(U₁) tr_𝟙(U₂) + tr_{ι c ⊗ ι ψ}(U₁) tr_{ι' f}(U₂)`,

and the dimension of `j c ⟶ U₃ ⊗ U₃` is given by the same formula in the dimensions of the
corresponding spaces of morphisms of `M` and `K`. -/
theorem IsDiagonalCondensation.exists_selfBraidingTrace [IsFusion ℂ M] [IsFusion ℂ K]
    {ι : B ⥤ M} [ι.Monoidal] {ι' : SVec.1 ⥤ K} {j : B ⥤ Z} [j.Monoidal] {ψ : B}
    (h : IsDiagonalCondensation ι ι' j ψ) (U₁ : M) (U₂ : K) {c₁ c₂ : ℂ} (hc : c₁ * c₂ = 1)
    (h₁ : (β_ U₁ (ι.obj ψ)).hom ≫ (β_ (ι.obj ψ) U₁).hom = c₁ • 𝟙 (U₁ ⊗ ι.obj ψ))
    (h₂ : (β_ U₂ (ι'.obj SVec.fermion)).hom ≫ (β_ (ι'.obj SVec.fermion) U₂).hom =
      c₂ • 𝟙 (U₂ ⊗ ι'.obj SVec.fermion)) :
    ∃ U₃ : Z,
      (β_ U₃ (j.obj ψ)).hom ≫ (β_ (j.obj ψ) U₃).hom = c₁ • 𝟙 (U₃ ⊗ j.obj ψ) ∧
      ∀ c : B,
        selfBraidingTrace ℂ (j.obj c) U₃ =
            selfBraidingTrace ℂ (ι.obj c) U₁ * selfBraidingTrace ℂ (𝟙_ K) U₂ +
              selfBraidingTrace ℂ (ι.obj c ⊗ ι.obj ψ) U₁ *
                selfBraidingTrace ℂ (ι'.obj SVec.fermion) U₂ ∧
          Module.finrank ℂ (j.obj c ⟶ U₃ ⊗ U₃) =
            Module.finrank ℂ (ι.obj c ⟶ U₁ ⊗ U₁) * Module.finrank ℂ (𝟙_ K ⟶ U₂ ⊗ U₂) +
              Module.finrank ℂ (ι.obj c ⊗ ι.obj ψ ⟶ U₁ ⊗ U₁) *
                Module.finrank ℂ (ι'.obj SVec.fermion ⟶ U₂ ⊗ U₂) := by
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hT', A, _, _, -, ⟨b, e, ⟨hb⟩, -, φ, -⟩, H, _,
    hHe, hHa, hHl, u, -, hiso⟩ := h
  have hP : IsFusion ℂ P := hT.isFusion
  have hfin : ∀ Y W : P, Module.Finite ℂ (Y ⟶ W) := fun Y W => IsLocallyFinite.finite_hom Y W
  have hfinM : ∀ Y W : M, Module.Finite ℂ (Y ⟶ W) := fun Y W => IsLocallyFinite.finite_hom Y W
  have hfinK : ∀ Y W : K, Module.Finite ℂ (Y ⟶ W) := fun Y W => IsLocallyFinite.finite_hom Y W
  -- the object `V = U₁ ⊠ U₂` centralizes the algebra
  have hVX : Centralize (T.obj (U₁, U₂)) (T.obj (ι.obj ψ, ι'.obj SVec.fermion)) := by
    have h3 := hT.doubleBraiding_eq_smul hT' h₁ h₂
    rw [hc, one_smul] at h3
    exact h3
  have hVb : Centralize (T.obj (U₁, U₂)) b.pt := by
    have hb' : b.toBicone.IsBilimit := b.toBiconeIsBilimit.symm hb
    refine (Centralize.of_isBilimit hb' (Y := T.obj (U₁, U₂)) fun i => ?_).symm
    rcases i with _ | _
    · exact centralize_unit_left _
    · exact hVX.symm
  have hVA : Centralize (T.obj (U₁, U₂)) A := hVb.of_iso_right e.symm
  have : H.Full := hHe.full
  have : H.Faithful := hHe.faithful
  have : H.EssSurj := hHe.essSurj
  let t : H.obj (H.objPreimage (LocalMod.free A (T.obj (U₁, U₂)) hVA)) ≅
      LocalMod.free A (T.obj (U₁, U₂)) hVA := H.objObjPreimageIso _
  refine ⟨H.objPreimage (LocalMod.free A (T.obj (U₁, U₂)) hVA), ?_, fun c => ⟨?_, ?_⟩⟩
  · -- the double braiding with `j ψ`
    have hY : (β_ U₂ (𝟙_ K)).hom ≫ (β_ (𝟙_ K) U₂).hom = (1 : ℂ) • 𝟙 (U₂ ⊗ 𝟙_ K) := by
      rw [one_smul]
      exact centralize_unit_right U₂
    have hVY := hT.doubleBraiding_eq_smul hT' h₁ hY
    rw [mul_one] at hVY
    have hN := LocalMod.doubleBraiding_gen_eq_smul hVA hVY (H.obj (j.obj ψ)) (u.app ψ) (hiso ψ)
    have hF := LocalMod.doubleBraiding_free_eq_smul hVA (H.obj (j.obj ψ)) hN
    have hH : (β_ (H.obj (H.objPreimage (LocalMod.free A (T.obj (U₁, U₂)) hVA)))
        (H.obj (j.obj ψ))).hom ≫ (β_ (H.obj (j.obj ψ))
          (H.obj (H.objPreimage (LocalMod.free A (T.obj (U₁, U₂)) hVA)))).hom = c₁ • 𝟙 _ := by
      have h4 := Pivotal.monodromy_naturality_left t.hom (H.obj (j.obj ψ))
      have h5 : Pivotal.monodromy (LocalMod.free A (T.obj (U₁, U₂)) hVA) (H.obj (j.obj ψ)) =
          c₁ • 𝟙 _ := hF
      rw [h5, Linear.comp_smul, Category.comp_id] at h4
      change Pivotal.monodromy _ _ = _
      rw [← cancel_mono (t.hom ▷ H.obj (j.obj ψ)), ← h4, Linear.smul_comp, Category.id_comp]
    apply H.map_injective
    rw [map_doubleBraiding H, hH, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Functor.Monoidal.δ_μ, H.map_smul, H.map_id]
  · -- the trace of the braiding
    have e1 := selfBraidingTrace_map ℂ H (j.obj c)
      (H.objPreimage (LocalMod.free A (T.obj (U₁, U₂)) hVA))
    have e2 := selfBraidingTrace_congr ℂ (Iso.refl (H.obj (j.obj c))) t
    have e3 := LocalMod.selfBraidingTrace_free hfin b hb e φ (H.obj (j.obj c)) (u.app c) (hiso c)
      hVA
    have e4 := hT.selfBraidingTrace hT' (ι.obj c) U₁ (𝟙_ K) U₂
    have e5 := selfBraidingTrace_congr ℂ
      (Functor.Monoidal.μIso T (ι.obj c, 𝟙_ K) (ι.obj ψ, ι'.obj SVec.fermion) ≪≫
        T.mapIso (Iso.prod (Iso.refl (ι.obj c ⊗ ι.obj ψ)) (λ_ (ι'.obj SVec.fermion))))
      (Iso.refl (T.obj (U₁, U₂)))
    have e6 := hT.selfBraidingTrace hT' (ι.obj c ⊗ ι.obj ψ) U₁ (ι'.obj SVec.fermion) U₂
    rw [← e1, e2, e3, ← e4, ← e6, ← e5]
    rfl
  · -- the dimension
    have e1 := finrank_hom_tensor_map ℂ H (j.obj c)
      (H.objPreimage (LocalMod.free A (T.obj (U₁, U₂)) hVA))
      (H.objPreimage (LocalMod.free A (T.obj (U₁, U₂)) hVA))
    have e2 := (Linear.homCongr ℂ (Iso.refl (H.obj (j.obj c))) (t ⊗ᵢ t)).finrank_eq
    have e3 := LocalMod.finrank_hom_free_tensor hfin b hb e φ (H.obj (j.obj c)) (u.app c) (hiso c)
      hVA
    have e4 := hT.finrank_hom_tensor (ι.obj c) U₁ U₁ (𝟙_ K) U₂ U₂
    have e5 := (Linear.homCongr ℂ
      (Functor.Monoidal.μIso T (ι.obj c, 𝟙_ K) (ι.obj ψ, ι'.obj SVec.fermion) ≪≫
        T.mapIso (Iso.prod (Iso.refl (ι.obj c ⊗ ι.obj ψ)) (λ_ (ι'.obj SVec.fermion))))
      (Iso.refl (T.obj (U₁, U₂) ⊗ T.obj (U₁, U₂)))).finrank_eq
    have e6 := hT.finrank_hom_tensor (ι.obj c ⊗ ι.obj ψ) U₁ U₁ (ι'.obj SVec.fermion) U₂ U₂
    rw [← e1, e2, e3, ← e4, ← e6, ← e5]
    rfl

end TensorCat
