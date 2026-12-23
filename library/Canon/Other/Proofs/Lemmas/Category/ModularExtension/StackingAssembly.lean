import Canon.Other.Proofs.Lemmas.Category.BosonAlgebra
import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.Existence
import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.Inherit
import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.SimpleClass
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.CondensationExistence
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.StackingExistence
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.SuperVector

/-!
# Stacking minimal modular extensions

In a Deligne product of the carriers of two minimal modular extensions the pair of fermions is a
boson other than the unit, and condensing that boson stacks the extensions.
-/

open CategoryTheory MonoidalCategory Limits
open Functor.LaxMonoidal

namespace Canon

universe v v' u u'

variable {C₁ : Type u} [Category.{v} C₁] [Abelian C₁] [Linear ℂ C₁] [MonoidalCategory C₁]
  [MonoidalPreadditive C₁] [MonoidalLinear ℂ C₁] [RigidCategory C₁] [BraidedCategory C₁]
  [RibbonCategory C₁] [IsFusionCategory ℂ C₁]
  {C₂ : Type u'} [Category.{v'} C₂] [Abelian C₂] [Linear ℂ C₂] [MonoidalCategory C₂]
  [MonoidalPreadditive C₂] [MonoidalLinear ℂ C₂] [RigidCategory C₂] [BraidedCategory C₂]
  [RibbonCategory C₂] [IsFusionCategory ℂ C₂]
  {Q : Type u} [Category.{v} Q] [Abelian Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [RigidCategory Q] [IsFusionCategory ℂ Q]
  [BraidedCategory Q] [RibbonCategory Q] {G : C₁ × C₂ ⥤ Q} [G.Monoidal]

/-- In a Deligne product a pair of fermions is a boson other than the unit. -/
theorem IsRibbonDeligneProduct.exists_bosonData (hG : IsRibbonDeligneProduct ℂ G) {f : C₁} {g : C₂}
    (hf : IsFermion f) (hg : IsFermion g) :
    ∃ b : BosonData Q, b.obj = G.obj (f, g) ∧ ¬ Nonempty (b.obj ≅ 𝟙_ Q) := by
  obtain ⟨ef⟩ := hf.tensor_self
  obtain ⟨eg⟩ := hg.tensor_self
  have hD := hG.isDeligneProduct
  refine ⟨⟨G.obj (f, g), Functor.Monoidal.μIso G (f, g) (f, g) ≪≫ G.mapIso (Iso.prod ef eg) ≪≫
    (Functor.Monoidal.εIso G).symm, ?_⟩, rfl, ?_⟩
  · have h := hG.map_braiding (f, g) (f, g)
    dsimp only at h
    rw [hf.braiding_self, hg.braiding_self, ← neg_one_smul ℂ (𝟙 (f ⊗ f)),
      ← neg_one_smul ℂ (𝟙 (g ⊗ g)), ← cancel_mono (μ G (f, g) (f, g))] at *
    rw [← h]
    erw [map_pair_smul hD]
    simp only [mul_neg, mul_one, neg_neg, one_smul]
    exact (congrArg (μ G (f, g) (f, g) ≫ ·) (G.map_id ((f, g) ⊗ (f, g)))).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  · rintro ⟨e⟩
    have := hg.simple
    have := simple_unit ℂ (C := C₂)
    have := simple_unit ℂ (C := Q)
    let t : G.obj (f, g) ⟶ G.obj (𝟙_ C₁, 𝟙_ C₂) := e.hom ≫ (Functor.Monoidal.εIso G).hom
    have h0 : t = 0 := by
      obtain ⟨z, hz⟩ := (pairTensorHom_bijective hD (f, g) (𝟙_ C₁, 𝟙_ C₂)).2 t
      rw [← hz]
      clear hz
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul p q =>
        have : q = 0 := by
          by_contra hq
          have := isIso_of_hom_simple hq
          exact Test.not_isFermion_of_iso_unit (asIso q) hg
        simp [this]
      | add x y hx hy => simp [hx, hy]
    refine id_nonzero (𝟙_ Q) ?_
    calc 𝟙 (𝟙_ Q) = e.inv ≫ t ≫ (Functor.Monoidal.εIso G).inv := by simp [t]
      _ = 0 := by simp [h0]

end Canon

namespace Canon.MinimalModularExtension

universe v v' u u'

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [BraidedCategory B]
  [IsFusionCategory ℂ B]
  {E : Type u'} [Category.{v'} E] [Abelian E] [Linear ℂ E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RigidCategory E] [BraidedCategory E]
  [IsFusionCategory ℂ E]

/-- In any Deligne product of the carriers, condensing the pair of fermions stacks two minimal
modular extensions with positive dimensions; the result is unitary if the product is. -/
theorem exists_isStacking_of_deligneProduct
    (hB : HasSuperVectorMuegerCentre B) (hE : IsSuperVectorCategory E)
    (M : MinimalModularExtension B) (N : MinimalModularExtension E)
    (hM : letI := M.ribbon; HasPositiveDimensions M.carrier)
    (hN : letI := N.ribbon; HasPositiveDimensions N.carrier)
    {Q : Type u} [Category.{v} Q] [Abelian Q] [Linear ℂ Q] [MonoidalCategory Q]
    [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [RigidCategory Q] [IsFusionCategory ℂ Q]
    [BraidedCategory Q] [RibbonCategory Q] {G : M.carrier × N.carrier ⥤ Q} [G.Monoidal]
    (hG : letI := M.ribbon; letI := N.ribbon; IsRibbonDeligneProduct ℂ G) :
    ∃ P : MinimalModularExtension B, M.IsStacking N P ∧
      (letI := P.ribbon; HasPositiveDimensions P.carrier) ∧
      (IsUnitary Q → IsUnitary P.carrier) := by
  let := M.ribbon
  let := N.ribbon
  obtain ⟨f, hf, hfc, -⟩ := id hB
  obtain ⟨g, hg, -⟩ := hE.exists_fermion
  have hgc : muegerCentre E g := muegerCentre_iff.2 fun Y => hE.symmetric g Y
  have hfM := M.isFermion_incl_obj hf
    (have := hf.simple; finrank_endomorphism_simple_eq_one ℂ f)
  have hgN := N.isFermion_incl_obj hg
    (have := hg.simple; finrank_endomorphism_simple_eq_one ℂ g)
  obtain ⟨b, hb, hne⟩ := hG.exists_bosonData hfM hgN
  obtain ⟨P, _, _, _, _, _, _, _, _, _, r, F, _, _, _, hP, hpos, hF, hU⟩ :=
    b.exists_isCondensation (isModularCategory_deligneProduct hG M.isModular N.isModular)
      (hasPositiveDimensions_deligneProduct hG hM hN) hne
  revert F
  rw [hb]
  intro F _ _ _ hF
  obtain ⟨P', hs, hp, -, hu⟩ :=
    M.exists_isStacking_of_condensation N hB hE hf hfc hg hgc hG hF r hP
  exact ⟨P', hs, hp hpos, fun h => hu (hU h)⟩

/-- A minimal modular extension with positive dimensions can be stacked with one of super vector
spaces, by condensing the pair of fermions. -/
theorem exists_isStacking
    (hB : HasSuperVectorMuegerCentre B) (hE : IsSuperVectorCategory E)
    (M : MinimalModularExtension B) (N : MinimalModularExtension E)
    (hM : letI := M.ribbon; HasPositiveDimensions M.carrier)
    (hN : letI := N.ribbon; HasPositiveDimensions N.carrier) :
    ∃ P : MinimalModularExtension B, M.IsStacking N P ∧
      (letI := P.ribbon; HasPositiveDimensions P.carrier) := by
  let := M.ribbon
  let := N.ribbon
  obtain ⟨Q, _, _, _, _, _, _, _, _, _, _, G, _, hG⟩ :=
    exists_isRibbonDeligneProduct (k := ℂ) (C := M.carrier) (D := N.carrier)
  obtain ⟨P, hs, hp, -⟩ := exists_isStacking_of_deligneProduct hB hE M N hM hN hG
  exact ⟨P, hs, hp⟩

end Canon.MinimalModularExtension
