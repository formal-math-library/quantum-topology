import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.FreeModuleImages
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.Multiples
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.VacuumValues
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CurveIntegrals
import Canon.Lemmas.MainEquivalence.Reducible.LabelTelescopes
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Values at the functions on an affine prestack

Let `F → T → Y → Z` be maps of prestacks, where `F` is affine and the others are perfect Artin
stacks.  Suppose that the direct image to `T` of the functions on `F` is a telescope of products of
labels, and that a homological functor on the sheaves on `Z` and one on the sheaves on `Y` agree on
the direct images of these products.  Then they agree on the direct images of the functions on `F`,
as modules over these functions.

## Main results

* `SatakeTheory.MainEquivalence.LabelTelescope.exists_directImage_iso`
-/

noncomputable section

universe t u

open CategoryTheory Limits MonoidalCategory Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor

attribute [local instance] DivisionRing.toRatAlgebra

namespace SatakeTheory.MainEquivalence

/-- Functors that agree on an object agree on isomorphic objects, with the endomorphisms. -/
private theorem map_comp_conj_symm {𝒞 𝒰 : Type*} [Category* 𝒞] [Category* 𝒰] {F F' : 𝒞 ⥤ 𝒰}
    {a b : 𝒞} {θ : a ≅ b} {g : a ⟶ a} {g' : b ⟶ b} (h : g ≫ θ.hom = θ.hom ≫ g')
    {Θ : F.obj b ≅ F'.obj b} (hΘ : F.map g' ≫ Θ.hom = Θ.hom ≫ F'.map g') :
    F.map g ≫ (F.mapIso θ ≪≫ Θ ≪≫ (F'.mapIso θ).symm).hom =
      (F.mapIso θ ≪≫ Θ ≪≫ (F'.mapIso θ).symm).hom ≫ F'.map g := by
  have h' : g' ≫ θ.inv = θ.inv ≫ g := by
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.mapIso_inv, Category.assoc]
  rw [← F.map_comp_assoc, h, F.map_comp_assoc, reassoc_of% hΘ, ← F'.map_comp, h', F'.map_comp]

variable {k : Type u} [Field k] [CharZero k] {F T Y Z : Prestack k} (hT : IsPerfectArtinStack T)
  (hY : IsPerfectArtinStack Y) (hZ : IsPerfectArtinStack Z) {ρ : F ⟶ T} {p : T ⟶ Y} {q : Y ⟶ Z}
  {R₀ R₁ R₂ : _} (a₀ : inverseImage ρ ⊣ R₀) (a₁ : inverseImage p ⊣ R₁) (a₂ : inverseImage q ⊣ R₂)
  {𝒟 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] {Ψ : 𝒟 ⥤ sheafColours T} [Ψ.OplaxMonoidal]
  {J : 𝒟} {C : sheafColours T} {ι : Ψ.obj J ⟶ C}
  {E : StableHomotopy (isStableCategory_qcoh Z) ⥤ AddCommGrpCat.{t}}
  {E' : StableHomotopy (isStableCategory_qcoh Y) ⥤ AddCommGrpCat.{t}}
  (hE : E.IsHomological ∧ ∀ J : Type u, Limits.PreservesColimitsOfShape (Discrete J) E)
  (hE' : E'.IsHomological ∧ ∀ J : Type u, Limits.PreservesColimitsOfShape (Discrete J) E')

include hT hY hZ a₀ a₁ a₂ hE hE'

/-- **Functors that agree on products of labels** agree on the direct images of the functions on an
affine prestack, if the functions are a telescope of products. -/
theorem LabelTelescope.exists_directImage_iso
    (h : AgreeOnProducts ι (ofSheafColours T ⋙ R₁ ⋙ R₂ ⋙ E) (ofSheafColours T ⋙ R₁ ⋙ E'))
    [HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh T))]
    (𝒯 : LabelTelescope.{u} ι (ofSheafColours T) (R₀.obj (hoObj (structureSheaf F))))
    (h𝒯 : ∀ f, 𝒯.MovesLabels (R₀.map f)) {y : (dgPoints F : SSet.{u + 1}) _⦋0⦌}
    (hy : IsStronglyInitial y) {A}
    (hr : (dgPoints.algebra Y).app _ ((dgPointsMap (ρ ≫ p)).app _ y) = algebraVertex A) {r'}
    (b : pointValueFunctor hr ⊣ r') :
    ∃ Φ : E.obj (R₂.obj (r'.obj (freeModule A))) ≅ E'.obj (r'.obj (freeModule A)),
      ∀ f, E.map (R₂.map (r'.map f)) ≫ Φ.hom = Φ.hom ≫ E'.map (r'.map f) := by
  obtain ⟨_, h₁⟩ := isHomological_directImage_comp hT hY a₁
    (isHomological_directImage_comp hY hZ a₂ hE)
  obtain ⟨_, h₂⟩ := isHomological_directImage_comp hT hY a₁ hE'
  have hℕ : HasColimitsOfShape (Discrete ℕ) (StableHomotopy (isStableCategory_qcoh T)) :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{u})
  have h₃ (E : StableHomotopy (isStableCategory_qcoh T) ⥤ AddCommGrpCat.{t})
      (hE : ∀ J : Type u, Limits.PreservesColimitsOfShape (Discrete J) E) :
      Limits.PreservesColimitsOfShape (Discrete ℕ) E :=
    have := hE (ULift ℕ)
    preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift.{u}) E
  have := h₁ (ULift ℕ)
  have := h₂ (ULift ℕ)
  have := h₃ _ h₁
  have := h₃ _ h₂
  obtain ⟨Θ, hΘ⟩ := 𝒯.exists_iso _ _ (fun n hn M => @isIso_nsmul_id k _ _ _
    (inferInstanceAs (Preadditive (StableHomotopy (isStableCategory_qcoh T)))) n hn M) h
  obtain ⟨θ, hθ⟩ := exists_image_freeModule_iso hy hr
    ((a₁.comp a₀).ofNatIsoLeft (eqToIso (sheafPullback_comp ρ p).symm)) b
  exact ⟨_, fun f => have ⟨f', hf'⟩ := hθ f
    map_comp_conj_symm (F := R₂ ⋙ E) (F' := E') hf' (hΘ _ (h𝒯 f'))⟩

end SatakeTheory.MainEquivalence

end
