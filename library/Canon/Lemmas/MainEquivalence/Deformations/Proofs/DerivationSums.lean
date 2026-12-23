import Canon.Lemmas.MainEquivalence.Deformations.Proofs.OperatorSums
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.PointGysinExistence

/-!
# Sums of derivations with operators at a point of a curve

A natural derivation of representations and the Gysin maps at a point of a curve give operators on
the integrals of products over local systems.  If operators on a sheaf continue those of two
derivations, then their sum continues those of the sum.  So finitely many derivations with operators
that are continued on all sheaves come from one such derivation.

## Main results

* `SatakeTheory.MainEquivalence.NaturalDerivation.exists_add`: sums of natural derivations.
* `SatakeTheory.MainEquivalence.ContinuesDerivation.exists_add`: their operators at a point.
* `SatakeTheory.MainEquivalence.IsPointClass.exists_continuesDerivation`: finitely many derivations.
-/

universe u

open CategoryTheory Category MonoidalCategory DerivedGeometry DerivedGeometry.Prestack
  AlgebraicGeometry LanglandsSpectral LanglandsStatement SatakeTheory.Tori Limits

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- **Sums of natural derivations**, with changes of coefficients. -/
theorem NaturalDerivation.exists_add {A C : Type*} [Category* A] [Category* C] [MonoidalCategory A]
    [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] {W : A ⥤ C}
    [W.Monoidal] {L L₁ L₂ : C} (w₁ : NaturalDerivation W L₁) (w₂ : NaturalDerivation W L₂)
    (a₁ : L₁ ⟶ L) (a₂ : L₂ ⟶ L) : ∃ w : NaturalDerivation W L,
      ∀ V, w.app V = w₁.app V ≫ W.obj V ◁ a₁ + w₂.app V ≫ W.obj V ◁ a₂ := by
  refine ⟨⟨fun V => w₁.app V ≫ W.obj V ◁ a₁ + w₂.app V ≫ W.obj V ◁ a₂, fun {V M} f => ?_,
    fun V M => ?_⟩, fun _ => rfl⟩
  · rw [Preadditive.comp_add, Preadditive.add_comp, ← assoc, ← assoc, w₁.naturality, w₂.naturality]
    simp only [assoc, whisker_exchange]
  · rw [leibniz_add, Preadditive.comp_add, Preadditive.add_comp, ← assoc, ← assoc, w₁.tensor,
      w₂.tensor]
    simp only [assoc, whisker_exchange]

attribute [local instance] additiveColours monoidalPreadditive_colours additive_colourPullback

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {z : point k ⟶ tuplesDeRham X PUnit.{u + 1}} {G : sheafColours (tuplesDeRham X PUnit.{u + 1})}
  {ℓ : sheafColours (point k)} {τ : 𝟙_ _ ⟶ G} {χ : G ⟶ (constantColour _).obj ℓ}
  (hz : IsPointClass z τ χ) {A : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A]
  [Preadditive A] {W : Prestack k} {V : A ⥤ sheafColours W} [V.Monoidal] [V.Additive]

include hz

/-- **Operators of sums of derivations** at a point of the curve. -/
theorem ContinuesDerivation.exists_add {Q Q₁ Q₂ : A} {w : NaturalDerivation (𝟭 A) Q}
    {w₁ : NaturalDerivation (𝟭 A) Q₁} {w₂ : NaturalDerivation (𝟭 A) Q₂} {r₁ : Q₁ ⟶ Q} {r₂ : Q₂ ⟶ Q}
    (hw : ∀ U, w.app U = w₁.app U ≫ U ◁ r₁ + w₂.app U ≫ U ◁ r₂)
    {γ : (ColourProduct.pointValues X V).obj Q ⟶ (colourPullback (forgetTuple X W PUnit)).obj
      (pointCoefficients z ℓ _)} (hγ : IsPointGysin z τ χ γ)
    {γ₁ : (ColourProduct.pointValues X V).obj Q₁ ⟶ (colourPullback (forgetTuple X W PUnit)).obj
      (pointCoefficients z ℓ _)} (hγ₁ : IsPointGysin z τ χ γ₁)
    {γ₂ : (ColourProduct.pointValues X V).obj Q₂ ⟶ (colourPullback (forgetTuple X W PUnit)).obj
      (pointCoefficients z ℓ _)} (hγ₂ : IsPointGysin z τ χ γ₂) {M : sheafColours (localSystems X W)}
    {b₁ : M ⟶ M ⊗ _} (hb₁ : ContinuesDerivation V w₁ γ₁ b₁) {b₂ : M ⟶ M ⊗ _}
    (hb₂ : ContinuesDerivation V w₂ γ₂ b₂) : ∃ b : M ⟶ M ⊗ _, ContinuesDerivation V w γ b := by
  refine ⟨_, hb₁.add hb₂ (a₁ := pointCoefficientsMap ℓ z ((ColourProduct.pointValues X V).map r₁))
    (a₂ := pointCoefficientsMap ℓ z ((ColourProduct.pointValues X V).map r₂)) fun hg =>
      IsOperatorOn.exists_add (fun U => ?_) hg⟩
  rw [hw]
  exact withCoefficients_add _ _ _ (hγ₁.comp_eq hz hγ _) (hγ₂.comp_eq hz hγ _)

/-- **Finitely many derivations** with operators on all sheaves come from one. -/
theorem IsPointClass.exists_continuesDerivation [MonoidalPreadditive A] [HasBinaryBiproducts A]
    {r : ℕ} {Q : Fin r → A} (w : ∀ i, NaturalDerivation (𝟭 A) (Q i))
    (h : ∀ i, ∃ γ : (ColourProduct.pointValues X V).obj (Q i) ⟶
      (colourPullback (forgetTuple X W PUnit)).obj (pointCoefficients z ℓ _),
        IsPointGysin z τ χ γ ∧ ∀ M : sheafColours (localSystems X W),
          ∃ b : M ⟶ M ⊗ _, ContinuesDerivation V (w i) γ b) :
    ∃ (S : A) (θ : NaturalDerivation (𝟭 A) S) (γ : (ColourProduct.pointValues X V).obj S ⟶
      (colourPullback (forgetTuple X W PUnit)).obj (pointCoefficients z ℓ _)),
        IsPointGysin z τ χ γ ∧ (∀ M : sheafColours (localSystems X W),
          ∃ b : M ⟶ M ⊗ _, ContinuesDerivation V θ γ b) ∧
            ∀ i, ∃ p : S ⟶ Q i, ∀ U, (w i).app U = θ.app U ≫ U ◁ p := by
  induction r with
  | zero =>
    obtain ⟨γ, hγ⟩ := hz.exists_isPointGysin ((ColourProduct.pointValues X V).obj (𝟙_ A))
    refine ⟨𝟙_ A, ⟨fun _ => 0, fun f => by simp, fun U U' => by
      simp [leibniz, leibnizLeft, leibnizRight]⟩, γ, hγ, fun M => ⟨0, fun {N g} hg _ _ x => ?_⟩,
      fun i => i.elim0⟩
    have h₀ (U : A) : withCoefficients (ColourProduct.pointValues X V) (0 : U ⟶ U ⊗ 𝟙_ A) γ =
        0 := by simp [withCoefficients]
    obtain ⟨g₁, g₂, -, -, h⟩ := IsOperatorOn.exists_add (T₁ := 𝟙_ _) (T₂ := 𝟙_ _) (θ₁ := 0)
      (θ₂ := 0) (a₁ := 0) (a₂ := 0) (fun U => (h₀ U).trans
        ((congrArg₂ (· + ·) zero_comp zero_comp).trans (add_zero _)).symm) hg
    simp [h, leibniz, leibnizLeft, leibnizRight]
  | succ r ih =>
    obtain ⟨S, θ, γ, hγ, hθ, hS⟩ := ih (fun i => w i.succ) fun i => h i.succ
    obtain ⟨γ₀, hγ₀, h₀⟩ := h 0
    obtain ⟨θ', hθ'⟩ := (w 0).exists_add θ biprod.inl biprod.inr
    obtain ⟨γ', hγ'⟩ := hz.exists_isPointGysin ((ColourProduct.pointValues X V).obj (Q 0 ⊞ S))
    refine ⟨_, θ', γ', hγ', fun M => ?_, Fin.cases ⟨biprod.fst, fun U => ?_⟩ fun i => ?_⟩
    · obtain ⟨b₀, hb₀⟩ := h₀ M
      obtain ⟨b, hb⟩ := hθ M
      exact hb₀.exists_add hz hθ' hγ' hγ₀ hγ hb
    · rw [hθ']
      simp [← MonoidalCategory.whiskerLeft_comp]
    · obtain ⟨p, hp⟩ := hS i
      refine ⟨biprod.snd ≫ p, fun U => ?_⟩
      rw [hθ', hp]
      simp [← MonoidalCategory.whiskerLeft_comp]

end SatakeTheory.MainEquivalence

end
