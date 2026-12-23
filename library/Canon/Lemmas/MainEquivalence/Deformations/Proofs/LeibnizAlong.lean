import Canon.Lemmas.MainEquivalence.Deformations.Proofs.IdentifiedPullbacks
import Canon.Lemmas.MainEquivalence.Deformations.ValueOperators

/-!
# The Leibniz rule along identified functors

Two monoidal functors, each a composite of others, are identified.  One of them gives the values of
two objects on an object `F`, the other one a map `d` with coefficients.  The operator of a map
between the values on `F` and the map `d` satisfy the Leibniz rule.

## Main definitions and results

* `SatakeTheory.MainEquivalence.valueAt`: values along a monoidal functor.
* `SatakeTheory.MainEquivalence.exists_leibniz_valueAt`: the Leibniz rule.
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {𝒜 𝒜₁ 𝒟 𝒟₁ : Type*} [Category* 𝒜] [Category* 𝒜₁] [Category* 𝒟] [Category* 𝒟₁]
  [MonoidalCategory 𝒜] [MonoidalCategory 𝒜₁] [MonoidalCategory 𝒟] [MonoidalCategory 𝒟₁]

/-- The value of an object on another one, along a monoidal functor. -/
def valueAt (P : 𝒟 ⥤ 𝒟₁) [P.Monoidal] {A F K : 𝒟} {B G : 𝒟₁} (a : B = P.obj A) (f : G = P.obj F)
    (α : A ⊗ F ≅ K) : B ⊗ G ≅ P.obj K :=
  (eqToIso a ⊗ᵢ eqToIso f) ≪≫ Functor.Monoidal.μIso P A F ≪≫ P.mapIso α

/-- **The Leibniz rule along identified functors.**  The operator of a map between two values on
`F`, seen along `P`, and a map `d` with coefficients add up to a map between the values of a
product. -/
theorem exists_leibniz_valueAt [BraidedCategory 𝒟] [BraidedCategory 𝒟₁] [Preadditive 𝒟₁]
    {I : 𝒜 ⥤ 𝒜} {R : 𝒜 ⥤ 𝒟} {L : 𝒜 ⥤ 𝒜₁} {R₁ : 𝒜₁ ⥤ 𝒟₁} {P : 𝒟 ⥤ 𝒟₁}
    [I.Monoidal] [R.Monoidal] [L.Monoidal] [R₁.Monoidal] [P.Braided]
    (h : AreIdentified (I ⋙ R ⋙ P) (L ⋙ R₁)) {A' : 𝒜} {F K K' : 𝒟}
    (α : R.obj (I.obj (𝟙_ 𝒜)) ⊗ F ≅ K) (α' : R.obj (I.obj A') ⊗ F ≅ K') (κ : K ⟶ K') {V : 𝒜₁}
    {d : V ⟶ V ⊗ L.obj A'} {G N N' : 𝒟₁} (a : R₁.obj (L.obj (𝟙_ 𝒜)) = P.obj (R.obj (I.obj (𝟙_ 𝒜))))
    (a' : R₁.obj (L.obj A') = P.obj (R.obj (I.obj A'))) (f : G = P.obj F)
    (γ : R₁.obj V ⊗ P.obj K ≅ N) (γ' : R₁.obj V ⊗ P.obj K' ≅ N') {g d₁ : N ⟶ N'}
    (hg : γ.hom ≫ g = _ ◁ P.map κ ≫ γ'.hom)
    (hd : ((α_ _ _ _).hom ≫ _ ◁ (valueAt P a f α).hom ≫ γ.hom) ≫ d₁ =
      (μ R₁ _ _ ≫ R₁.map (V ◁ η L ≫ (ρ_ V).hom ≫ d) ≫ δ R₁ _ _) ▷ _ ≫ (α_ _ _ _).hom ≫
        _ ◁ (valueAt P a' f α').hom ≫ γ'.hom) :
    ∃ (p : R₁.obj V ⊗ G ≅ N) (q : N' ≅ (R₁.obj V ⊗ G) ⊗ R₁.obj (L.obj A')),
      leibniz (𝟙 _) (R₁.map d ≫ δ R₁ _ _) (𝟙 _) (eqToHom f ≫ P.map (valueOperator
        (ε R ≫ R.map (ε I)) α.hom κ α') ≫ δ P _ _ ≫ (eqToHom f.symm ⊗ₘ eqToHom a'.symm)) =
          p.hom ≫ (g + d₁) ≫ q.hom := by
  obtain ⟨e, _, he⟩ := h
  let u : 𝟙_ 𝒟₁ ≅ R₁.obj (L.obj (𝟙_ 𝒜)) :=
    Functor.Monoidal.εIso R₁ ≪≫ R₁.mapIso (Functor.Monoidal.εIso L)
  have hu : (ε P ≫ P.map (ε R ≫ R.map (ε I))) ≫ (eqToIso a.symm).hom = u.hom := by
    obtain ⟨_, h⟩ := he (𝟙_ 𝒜)
    have h' := NatTrans.IsMonoidal.unit (τ := e.hom)
    rw [h] at h'
    simpa [u] using h'
  have hv : (ρ_ (R₁.obj V)).inv ≫ R₁.obj V ◁ u.hom ≫
      μ R₁ _ _ ≫ R₁.map (V ◁ η L ≫ (ρ_ V).hom ≫ d) ≫ δ R₁ _ _ = R₁.map d ≫ δ R₁ _ _ := by
    have h₁ : (ρ_ (R₁.obj V)).inv ≫ R₁.obj V ◁ ε R₁ ≫ μ R₁ V (𝟙_ 𝒜₁) = R₁.map (ρ_ V).inv :=
      Functor.LaxMonoidal.right_unitality_inv R₁ V
    have h₂ : R₁.obj V ◁ R₁.map (ε L) ≫ μ R₁ V (L.obj (𝟙_ 𝒜)) =
        μ R₁ V (𝟙_ 𝒜₁) ≫ R₁.map (V ◁ ε L) := Functor.LaxMonoidal.μ_natural_right _ _ _
    have h₃ : V ◁ ε L ≫ V ◁ η L = 𝟙 _ := by
      rw [← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.ε_η,
        MonoidalCategory.whiskerLeft_id]
    simp only [u, Iso.trans_hom, Functor.mapIso_hom, Functor.Monoidal.εIso_hom,
      MonoidalCategory.whiskerLeft_comp, assoc]
    rw [reassoc_of% h₂, reassoc_of% h₁, ← R₁.map_comp_assoc, ← R₁.map_comp_assoc, assoc,
      reassoc_of% h₃, Iso.inv_hom_id_assoc]
  obtain ⟨p, q, h⟩ := exists_leibniz_eq u (valueAt P a f α) (valueAt P a' f α') γ γ' hg hd
  refine ⟨p, q, Eq.trans ?_ h⟩
  rw [hv]
  congr 1
  have h' := valueOperator_of_iso (ε P ≫ P.map (ε R ≫ R.map (ε I)))
    (μ P _ F ≫ P.map α.hom) (P.map κ) (Functor.Monoidal.μIso P _ F ≪≫ P.mapIso α')
    (eqToIso a.symm) (eqToIso a'.symm) (eqToIso f.symm)
  rw [hu, ← map_valueOperator] at h'
  rwa [assoc] at h'

end SatakeTheory.MainEquivalence
