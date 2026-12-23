import Canon.Lemmas.MainEquivalence.Deformations.MapsWithCoefficients
import Canon.Lemmas.MainEquivalence.Deformations.NaturalHoms

/-!
# Natural derivations with coefficients

A natural derivation of a braided monoidal functor `W` with coefficients in `L` consists of natural
maps `W V ⟶ W V ⊗ L` that obey the Leibniz rule.  If `A` is semisimple with duals and the natural
derivations of the identity functor of `A` come from one such derivation `w` with coefficients in
`Q`, then the same holds for all functors `W`: each natural derivation with coefficients in `L` is
given by `w` and a map `W Q ⟶ L`.

## Main definitions and results

* `SatakeTheory.MainEquivalence.NaturalDerivation`: natural derivations.
* `SatakeTheory.MainEquivalence.NaturalDerivation.exists_transfer`: natural maps to the spaces
  `Y ⟶ S` give a natural derivation of the identity functor.
* `SatakeTheory.MainEquivalence.NaturalDerivation.exists_eq_withCoefficients`: all natural derivations
  come from one.
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {A C : Type*} [Category* A] [Category* C] [MonoidalCategory A] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C]

/-- A **natural derivation** of a monoidal functor with coefficients in an object. -/
structure NaturalDerivation (W : A ⥤ C) [W.Monoidal] (L : C) where
  /-- The maps with coefficients. -/
  app (V : A) : W.obj V ⟶ W.obj V ⊗ L
  naturality {V M : A} (f : V ⟶ M) : W.map f ≫ app M = app V ≫ W.map f ▷ L
  /-- The Leibniz rule. -/
  tensor (V M : A) :
    μ W V M ≫ app (V ⊗ M) = leibniz (𝟙 _) (app V) (𝟙 _) (app M) ≫ μ W V M ▷ L

namespace NaturalDerivation

/-- The Leibniz rule for the identity functor. -/
theorem app_tensor {L : C} (θ : NaturalDerivation (𝟭 C) L) (V M : C) :
    θ.app (V ⊗ M) = leibniz (𝟙 V) (θ.app V) (𝟙 M) (θ.app M) := by
  have h := θ.tensor V M
  change 𝟙 (V ⊗ M) ≫ _ = _ ≫ 𝟙 (V ⊗ M) ▷ L at h
  rwa [id_comp, id_whiskerRight, comp_id] at h

/-- Natural maps from the spaces `W Y ⟶ L` to the spaces `Y ⟶ S` carry natural derivations to
such. -/
theorem exists_transfer [BraidedCategory A] [Preadditive A] {W : A ⥤ C} [W.Braided] {L : C}
    (D : NaturalDerivation W L) (hA : ∀ M : A, ∃ M', Nonempty (ExactPairing M M')) {S : A}
    {Ψ : ∀ V M, (W.obj V ⟶ W.obj M ⊗ L) →+ (V ⟶ M ⊗ S)} {Λ : ∀ Y : A, (W.obj Y ⟶ L) → (Y ⟶ S)}
    (hΨ : ∀ (V M : A) {E : A} (h : V ⟶ M ⊗ E) (a : W.obj E ⟶ L),
      Ψ V M (withCoefficients W h a) = h ≫ M ◁ Λ E a) :
    ∃ θ : NaturalDerivation (𝟭 A) S, ∀ V, θ.app V = Ψ V V (D.app V) := by
  have hD (V : A) : ∃ (E : A) (h : V ⟶ V ⊗ E) (a : W.obj E ⟶ L),
      D.app V = withCoefficients W h a := by
    obtain ⟨V', ⟨_⟩⟩ := hA V
    obtain ⟨a, ha⟩ := MainEquivalence.exists_eq_withCoefficients W (M' := V') (D.app V)
    exact ⟨_, _, a, ha⟩
  refine ⟨⟨fun V => Ψ V V (D.app V), fun {V M} f => ?_, fun V M => ?_⟩, fun V => rfl⟩
  · obtain ⟨E, h, a, ha⟩ := hD V
    obtain ⟨E', h', a', ha'⟩ := hD M
    have hn := congrArg (Ψ V M) (D.naturality f)
    rw [ha, ha', map_comp_withCoefficients, withCoefficients_comp_whiskerRight, hΨ, hΨ] at hn
    change f ≫ Ψ M M (D.app M) = Ψ V V (D.app V) ≫ f ▷ S
    rw [ha, ha', hΨ, hΨ, ← assoc, hn, assoc, assoc, whisker_exchange]
  · obtain ⟨E, h, a, ha⟩ := hD V
    obtain ⟨E', h', a', ha'⟩ := hD M
    have ht : D.app (V ⊗ M) = withCoefficients W (leibnizLeft h (𝟙 M)) a +
        withCoefficients W (leibnizRight (𝟙 V) h') a' := by
      rw [← cancel_epi (μ W V M), D.tensor, withCoefficients_leibnizLeft,
        withCoefficients_leibnizRight, W.map_id, W.map_id, ← ha, ← ha', ← Preadditive.comp_add,
        Functor.Monoidal.μ_δ_assoc, leibniz, Preadditive.add_comp]
    change 𝟙 (V ⊗ M) ≫ Ψ _ _ (D.app (V ⊗ M)) = (leibnizLeft (Ψ V V (D.app V)) (𝟙 M) +
      leibnizRight (𝟙 V) (Ψ M M (D.app M))) ≫ 𝟙 (V ⊗ M) ▷ S
    rw [id_comp, id_whiskerRight, comp_id, ht, ha, ha', map_add, hΨ, hΨ, hΨ, hΨ,
      leibnizLeft_comp_whiskerLeft, leibnizRight_comp_whiskerLeft]

end NaturalDerivation

variable {k : Type*} [Field k] [IsAlgClosed k] {A : Type*} [Category* A] [Abelian A]
  [Linear k A] [TensorCat.IsSemisimple A] [∀ X Y : A, Module.Finite k (X ⟶ Y)]
  [MonoidalCategory A] [BraidedCategory A] [MonoidalPreadditive A] [MonoidalPreadditive C]
  {W : A ⥤ C} [W.Braided] [W.Additive]

include k in
/-- **All natural derivations come from one.**  Let the natural derivations `θ` of the identity
functor be the compositions of maps `w V : V ⟶ V ⊗ Q` with a map that is known from `θ` at one
object `V₀`.  Then every natural derivation of `W` comes from the maps `w V` and one map from
`W Q`. -/
theorem NaturalDerivation.exists_eq_withCoefficients {L : C} (D : NaturalDerivation W L)
    (hA : ∀ M : A, ∃ M', Nonempty (ExactPairing M M')) {Q V₀ V₀' : A} [ExactPairing V₀ V₀']
    {w : ∀ V, V ⟶ V ⊗ Q} {j : Q ⟶ V₀' ⊗ V₀}
    (h : ∀ (S : A) (θ : NaturalDerivation (𝟭 A) S) (V : A),
      θ.app V = w V ≫ V ◁ (j ≫ (tensorLeftHomEquiv V₀ V₀ V₀' S).symm (θ.app V₀))) :
    ∃ a : W.obj Q ⟶ L, ∀ V, D.app V = withCoefficients W (w V) a := by
  obtain ⟨a₀, ha₀⟩ := MainEquivalence.exists_eq_withCoefficients W (M' := V₀') (D.app V₀)
  refine ⟨W.map j ≫ a₀, fun V => ?_⟩
  obtain ⟨V', ⟨_⟩⟩ := hA V
  obtain ⟨b, hb⟩ := MainEquivalence.exists_eq_withCoefficients W (M' := V')
    (D.app V - withCoefficients W (w V) (W.map j ≫ a₀))
  obtain rfl : b = 0 := by
    by_contra hb₀
    obtain ⟨S, Λ, hΛ, hΛb⟩ := exists_natural_hom_ne_zero k W hb₀
    choose M' hM' using hA
    choose Ψ hΨ using fun V M : A =>
      have := (hM' M).some
      MainEquivalence.exists_transfer W Λ hΛ V (M := M) (M' := M' M)
    obtain ⟨θ, hθ⟩ := D.exists_transfer (fun M => ⟨M' M, hM' M⟩) hΨ
    have h₀ : (tensorLeftHomEquiv V₀ V₀ V₀' S).symm (θ.app V₀) = Λ _ a₀ := by
      rw [Equiv.symm_apply_eq, hθ, ha₀, hΨ, ← tensorLeftHomEquiv_naturality, id_comp]
    have h₁ := congrArg (Ψ V V) hb
    rw [map_sub, hΨ, hΨ, ← hθ, h, h₀, hΛ, sub_self, ← tensorLeftHomEquiv_naturality,
      id_comp] at h₁
    refine hΛb ((tensorLeftHomEquiv V V V' S).injective (h₁.symm.trans ?_))
    simp [tensorLeftHomEquiv]
  rw [← sub_eq_zero, hb]
  simp [withCoefficients]

end SatakeTheory.MainEquivalence
