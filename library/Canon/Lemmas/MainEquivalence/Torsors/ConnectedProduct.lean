import Canon.Lemmas.Comodule.ExternalTensor
import Canon.Lemmas.MainEquivalence.Torsors.ConnectedFibreProduct
import Canon.Lemmas.MainEquivalence.Torsors.FibreProduct

/-!
# Products of torsors with connection

Two torsors with connection over one family of curves give a torsor with connection of the product
of their groups: it is their fibre product over the torsor of the trivial group.

## Main results

* `SatakeTheory.MainEquivalence.exists_isCompatible_product`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsSpectral
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstFst firstSnd)
open AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst (onDiagonal)
open scoped TensorProduct MonObj

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver
  HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k]

section Base

variable {H H₀ : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H₀] [HopfAlgebra k H₀]

/-- Torsors map to a torsor that is its base. -/
theorem nonempty_torsorMapAlong_of_isIso {Y : Over (Spec (CommRingCat.of k))}
    (T₀ : SchemeTorsor ((Spec (.of H₀)).asOver (Spec (.of k))) Y) [IsIso T₀.proj]
    (T : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y) (π : H₀ →ₐc[k] H) :
    Nonempty (TorsorMapAlong π T T₀) :=
  have h : (T.proj ≫ inv T₀.proj) ≫ T₀.proj = T.proj := by simp
  ⟨⟨_, h, (cancel_mono T₀.proj).1 (by
    rw [Category.assoc, h, Category.assoc, T₀.act_proj, lift_fst_assoc, Category.assoc, h,
      T.act_proj])⟩⟩

variable {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  (T₀ : SchemeTorsor ((Spec (.of H₀)).asOver (Spec (.of k))) (X ⊗ S)) [IsIso T₀.proj]

/-- A torsor that is its base has a connection. -/
theorem nonempty_connectionAlongFst_of_isIso : Nonempty T₀.ConnectionAlongFst := by
  have h₁ : ((T₀.pullback (firstFst X ▷ S)).proj ≫ firstSnd X ▷ S ≫ inv T₀.proj) ≫ T₀.proj =
      (T₀.pullback (firstFst X ▷ S)).proj ≫ firstSnd X ▷ S := by simp
  have h₂ : (T₀.pullback (firstFst X ▷ S)).act ≫
      ((T₀.pullback (firstFst X ▷ S)).proj ≫ firstSnd X ▷ S ≫ inv T₀.proj) =
      lift (fst _ _ ≫ (T₀.pullback (firstFst X ▷ S)).proj ≫ firstSnd X ▷ S ≫ inv T₀.proj)
        (snd _ _) ≫ T₀.act := by
    rw [← cancel_mono T₀.proj, Category.assoc, h₁, Category.assoc, T₀.act_proj, lift_fst_assoc,
      Category.assoc, h₁, reassoc_of% (T₀.pullback (firstFst X ▷ S)).act_proj]
  obtain ⟨c₀, -⟩ := exists_transport_hom_eq
    (⟨_, isPullback_of_equivariant _ h₁ h₂, h₂⟩ : MapOver (firstSnd X ▷ S) _ T₀) (by
      rw [← cancel_mono T₀.proj, Category.assoc, h₁, reassoc_of% (onDiagonal T₀).isPullback.w,
        firstDiag_whisker_snd, Category.comp_id, Category.id_comp])
  exact ⟨c₀⟩

variable {T₀} in
/-- Maps to a torsor that is its base respect connections. -/
theorem isCompatible_of_isIso {T : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ S)}
    {π : H₀ →ₐc[k] H} (w : TorsorMapAlong π T T₀) (c : T.ConnectionAlongFst)
    (c₀ : T₀.ConnectionAlongFst) : w.IsCompatible c c₀ := by
  refine (cancel_mono T₀.proj).1 ?_
  rw [Category.assoc, w.hom_proj, c.transport.isPullback.w, Category.assoc,
    c₀.transport.isPullback.w, reassoc_of% (w.pullback (firstFst X ▷ S)).hom_proj]

end Base

theorem hom_asOver_self_ext {Z : Over (Spec (CommRingCat.of k))}
    (f g : Z ⟶ (Spec (.of k)).asOver (Spec (CommRingCat.of k))) : f = g := by
  have : IsIso ((Spec (.of k)).asOver (Spec (CommRingCat.of k))).hom :=
    inferInstanceAs (IsIso (Spec.map (𝟙 (CommRingCat.of k))))
  exact Over.OverMorphism.ext ((cancel_mono ((Spec (.of k)).asOver (Spec (CommRingCat.of k))).hom).1
    ((Over.w f).trans (Over.w g).symm))

theorem isIso_fst_asOver_self (Y : Over (Spec (CommRingCat.of k))) :
    IsIso (fst Y ((Spec (.of k)).asOver (Spec (CommRingCat.of k)))) :=
  ⟨lift (𝟙 _) (toUnit _ ≫ η), CartesianMonoidalCategory.hom_ext _ _
    (by rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp])
    (hom_asOver_self_ext _ _), lift_fst _ _⟩

variable {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂]

/-- The product of two groups is their fibre product over the trivial group. -/
theorem isPullback_includeBialgHom :
    IsPullback (algHomEquivSpec (FDComod.includeLeftBialgHom k H₁ H₂ : H₁ →ₐ[k] H₁ ⊗[k] H₂))
      (algHomEquivSpec (FDComod.includeRightBialgHom k H₁ H₂ : H₂ →ₐ[k] H₁ ⊗[k] H₂))
      (algHomEquivSpec (Bialgebra.unitBialgHom k H₁ : k →ₐ[k] H₁))
      (algHomEquivSpec (Bialgebra.unitBialgHom k H₂ : k →ₐ[k] H₂)) :=
  .of_map (Over.forget _) (hom_asOver_self_ext _ _)
    (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct k H₁ H₂))

theorem surjective_unitBialgHom :
    Surjective (algHomEquivSpec (Bialgebra.unitBialgHom k H₂ : k →ₐ[k] H₂)).left := by
  have h : algHomEquivSpec (Bialgebra.counitAlgHom k H₂) ≫
      algHomEquivSpec (Bialgebra.unitBialgHom k H₂ : k →ₐ[k] H₂) = 𝟙 _ := hom_asOver_self_ext _ _
  have : Surjective ((algHomEquivSpec (Bialgebra.counitAlgHom k H₂)).left ≫
      (algHomEquivSpec (Bialgebra.unitBialgHom k H₂ : k →ₐ[k] H₂)).left) := by
    rw [← Over.comp_left, h]
    exact inferInstanceAs (Surjective (𝟙 _))
  exact .of_comp (algHomEquivSpec (Bialgebra.counitAlgHom k H₂)).left _

variable {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {T₁ : SchemeTorsor ((Spec (.of H₁)).asOver (Spec (.of k))) (X ⊗ S)}
  {T₂ : SchemeTorsor ((Spec (.of H₂)).asOver (Spec (.of k))) (X ⊗ S)}

/-- **Products of torsors with connection** have a connection. -/
theorem exists_isCompatible_product [Algebra.FiniteType k H₂] (c₁ : T₁.ConnectionAlongFst)
    (c₂ : T₂.ConnectionAlongFst) :
    ∃ (T : SchemeTorsor ((Spec (.of (H₁ ⊗[k] H₂))).asOver (Spec (.of k))) (X ⊗ S))
      (c : T.ConnectionAlongFst)
      (w₁ : TorsorMapAlong (FDComod.includeLeftBialgHom k H₁ H₂) T T₁)
      (w₂ : TorsorMapAlong (FDComod.includeRightBialgHom k H₁ H₂) T T₂),
      w₁.IsCompatible c c₁ ∧ w₂.IsCompatible c c₂ := by
  let T₀ := SchemeTorsor.trivial ((Spec (.of k)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)
  have : IsIso T₀.proj := isIso_fst_asOver_self _
  obtain ⟨w₁⟩ := nonempty_torsorMapAlong_of_isIso T₀ T₁ (Bialgebra.unitBialgHom k H₁)
  obtain ⟨w₂⟩ := nonempty_torsorMapAlong_of_isIso T₀ T₂ (Bialgebra.unitBialgHom k H₂)
  obtain ⟨c₀⟩ := nonempty_connectionAlongFst_of_isIso T₀
  have : Flat (algHomEquivSpec (Bialgebra.unitBialgHom k H₂ : k →ₐ[k] H₂)).left :=
    inferInstanceAs (Flat ((Spec (.of H₂)).asOver (Spec (.of k))).hom)
  have : LocallyOfFinitePresentation
      (algHomEquivSpec (Bialgebra.unitBialgHom k H₂ : k →ₐ[k] H₂)).left :=
    inferInstanceAs (LocallyOfFinitePresentation ((Spec (.of H₂)).asOver (Spec (.of k))).hom)
  have := surjective_unitBialgHom (k := k) (H₂ := H₂)
  obtain ⟨T, p, q, h, hp, hp', hq'⟩ := exists_fibreProduct isPullback_includeBialgHom w₁.act_hom
    w₂.act_hom w₁.hom_proj w₂.hom_proj
  obtain ⟨c, h₁, h₂⟩ := exists_isCompatible_of_isPullback (isCompatible_of_isIso w₁ c₁ c₀)
    (isCompatible_of_isIso w₂ c₂ c₀) ⟨p, hp, hp'⟩
    ⟨q, by rw [← hp, ← w₁.hom_proj, ← w₂.hom_proj, h.w_assoc], hq'⟩ h
  exact ⟨T, c, _, _, h₁, h₂⟩

end SatakeTheory.MainEquivalence

end
