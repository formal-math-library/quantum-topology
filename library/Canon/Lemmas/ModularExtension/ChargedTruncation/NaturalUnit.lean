import Canon.Lemmas.ModularExtension.ChargedTruncation.TruncationBasic
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.SplitSimple
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Natural families into translates of the charged part

* `HigherFusion.exists_retraction_of_hom_ne_zero`,
  `HigherFusion.exists_section_of_hom_ne_zero`: non-zero morphisms out of, and into, simple
  objects of a fusion category split.
* `HigherFusion.Truncation.IsCharged.exists_whiskerRight_eq`: a family `a ⟶ c ⊗ a` on the
  objects `a` of `X`, natural and compatible with the action of `D`, is the translate of a
  morphism `𝟙 ⟶ c`.
-/

universe v u

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

variable {Z : Type u} [Category.{v} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [IsFusion ℂ Z]

/-- A non-zero morphism out of a simple object of a fusion category has a retraction. -/
theorem exists_retraction_of_hom_ne_zero {a b : Z} [Simple a] {g : a ⟶ b} (hg : g ≠ 0) :
    ∃ r : b ⟶ a, g ≫ r = 𝟙 a := by
  let _ := IsLocallyFinite.toAbelian ℂ Z
  obtain ⟨D⟩ := nonempty_decomposition_out ℂ b
  obtain ⟨j, hj⟩ : ∃ j, g ≫ D.π j ≠ 0 := by
    by_contra h
    push Not at h
    apply hg
    rw [← Category.comp_id g, ← D.total, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [← Category.assoc, h j, zero_comp]
  have := isIso_of_hom_simple hj
  exact ⟨D.π j ≫ inv (g ≫ D.π j), by rw [← Category.assoc, IsIso.hom_inv_id]⟩

/-- A non-zero morphism into a simple object of a fusion category has a section. -/
theorem exists_section_of_hom_ne_zero {a b : Z} [Simple b] {g : a ⟶ b} (hg : g ≠ 0) :
    ∃ s : b ⟶ a, s ≫ g = 𝟙 b := by
  let _ := IsLocallyFinite.toAbelian ℂ Z
  obtain ⟨D⟩ := nonempty_decomposition_out ℂ a
  obtain ⟨j, hj⟩ : ∃ j, D.ι j ≫ g ≠ 0 := by
    by_contra h
    push Not at h
    apply hg
    rw [← Category.id_comp g, ← D.total, Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun j _ => by rw [Category.assoc, h j, comp_zero]
  have := isIso_of_hom_simple hj
  exact ⟨inv (D.ι j ≫ g) ≫ D.ι j, by rw [Category.assoc, IsIso.inv_hom_id]⟩

namespace Truncation

variable [MonoidalPreadditive Z] [MonoidalLinear ℂ Z] [BraidedCategory Z] [RightRigidCategory Z]
  {T : Truncation Z} {f : Z}

omit [MonoidalPreadditive Z] [MonoidalLinear ℂ Z] [BraidedCategory Z] [RightRigidCategory Z] in
/-- Two families on the objects of `X` that are natural and agree on its simple objects agree. -/
theorem natural_ext {F : Z ⥤ Z} [F.Additive] {φ ψ : ∀ a, a ⟶ F.obj a}
    (hφ : ∀ {a b : Z} (g : a ⟶ b), T.inX a → T.inX b → g ≫ φ b = φ a ≫ F.map g)
    (hψ : ∀ {a b : Z} (g : a ⟶ b), T.inX a → T.inX b → g ≫ ψ b = ψ a ≫ F.map g)
    (h : ∀ a, Simple a → T.inX a → φ a = ψ a) {a : Z} (ha : T.inX a) : φ a = ψ a := by
  obtain ⟨D⟩ := nonempty_decomposition_out ℂ a
  rw [← Category.id_comp (φ a), ← Category.id_comp (ψ a), ← D.total, Preadditive.sum_comp,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : T.inX (D.idx j).out := T.inX_of_retract _ _ (D.ι_π j) ha
  rw [Category.assoc, Category.assoc, hφ _ hj ha, hψ _ hj ha, h _ inferInstance hj]

variable (hT : T.IsCharged f)
include hT

/-- The case of a simple object of `D`. -/
theorem IsCharged.exists_whiskerRight_eq_of_simple {c : Z} [Simple c] (hc : T.inD c)
    (φ : ∀ a, a ⟶ c ⊗ a)
    (hnat : ∀ {a b : Z} (g : a ⟶ b), T.inX a → T.inX b → g ≫ φ b = φ a ≫ c ◁ g)
    (hslide : ∀ e a : Z, T.inD e → T.inX a → φ (e ⊗ a) =
      e ◁ φ a ≫ (α_ e c a).inv ≫ (β_ e c).hom ▷ a ≫ (α_ c e a).hom) :
    ∃ g : 𝟙_ Z ⟶ c, ∀ a, T.inX a → φ a = (λ_ a).inv ≫ g ▷ a := by
  by_cases h0 : ∀ a, Simple a → T.inX a → φ a = 0
  · refine ⟨0, fun a ha => ?_⟩
    rw [MonoidalPreadditive.zero_whiskerRight, comp_zero]
    exact natural_ext (F := tensorLeft c) (ψ := fun a => 0) hnat
      (fun g _ _ => by simp) h0 ha
  push Not at h0
  obtain ⟨a, hsa, ha, hne⟩ := h0
  -- the double braiding of `c` with `D` is trivial
  have hcent : ∀ e, T.inD e → Centralize c e := by
    intro e he
    have hM : ((β_ e a).hom ≫ (β_ a e).hom) ≫ φ (e ⊗ a) =
        φ (e ⊗ a) ≫ c ◁ ((β_ e a).hom ≫ (β_ a e).hom) :=
      hnat _ (T.inX_tensor_left he ha) (T.inX_tensor_left he ha)
    rw [hslide e a he ha] at hM
    have hnat' : ((β_ e a).hom ≫ (β_ a e).hom) ≫ e ◁ φ a =
        e ◁ φ a ≫ (β_ e (c ⊗ a)).hom ≫ (β_ (c ⊗ a) e).hom := by
      rw [Category.assoc, ← BraidedCategory.braiding_naturality_left,
        ← BraidedCategory.braiding_naturality_right_assoc]
    -- `e ◁ φ a` absorbs the double braiding of `e` and `c`
    have key : e ◁ φ a ≫ (α_ e c a).inv ≫ ((β_ e c).hom ≫ (β_ c e).hom) ▷ a ≫ (α_ e c a).hom =
        e ◁ φ a := by
      let B := (α_ e c a).inv ≫ (β_ e c).hom ▷ a ≫ (α_ c e a).hom
      let B' := (α_ c e a).inv ≫ (β_ c e).hom ▷ a ≫ (α_ e c a).hom
      let cM := c ◁ ((β_ e a).hom ≫ (β_ a e).hom)
      have hdec : (β_ e (c ⊗ a)).hom ≫ (β_ (c ⊗ a) e).hom = B ≫ cM ≫ B' := by
        simp [B, B', cM, BraidedCategory.braiding_tensor_left_hom,
          BraidedCategory.braiding_tensor_right_hom]
      have hBB : B ≫ B' = (α_ e c a).inv ≫ ((β_ e c).hom ≫ (β_ c e).hom) ▷ a ≫
          (α_ e c a).hom := by
        simp [B, B']
      have h1 : ((β_ e a).hom ≫ (β_ a e).hom) ≫ e ◁ φ a ≫ B = (e ◁ φ a ≫ B) ≫ cM := by
        simpa [B, cM] using hM
      have h2 : (e ◁ φ a ≫ B) ≫ cM ≫ B' ≫ B = (e ◁ φ a ≫ B) ≫ cM :=
        calc _ = (e ◁ φ a ≫ B ≫ cM ≫ B') ≫ B := by simp only [Category.assoc]
          _ = (((β_ e a).hom ≫ (β_ a e).hom) ≫ e ◁ φ a) ≫ B := by rw [← hdec, hnat']
          _ = _ := by rw [Category.assoc, h1]
      have h3 : ((β_ e a).hom ≫ (β_ a e).hom) ≫ e ◁ φ a ≫ B ≫ B' ≫ B =
          ((β_ e a).hom ≫ (β_ a e).hom) ≫ e ◁ φ a ≫ B :=
        calc _ = (((β_ e a).hom ≫ (β_ a e).hom) ≫ e ◁ φ a ≫ B) ≫ B' ≫ B := by
              simp only [Category.assoc]
          _ = ((e ◁ φ a ≫ B) ≫ cM) ≫ B' ≫ B := by rw [h1]
          _ = _ := by rw [Category.assoc, h2, h1]
      have h4 : e ◁ φ a ≫ B ≫ B' = e ◁ φ a :=
        (cancel_mono B).1 (by
          simpa using (cancel_epi ((β_ e a).hom ≫ (β_ a e).hom)).1 h3)
      rw [hBB] at h4
      exact h4
    -- so does the composite of `φ a` with an evaluation, which is onto `c`
    let _ : ExactPairing (aᘁ : Z) a := BraidedCategory.exactPairing_swap a (aᘁ : Z)
    let ψ : a ⊗ (aᘁ : Z) ⟶ c :=
      φ a ▷ (aᘁ : Z) ≫ (α_ c a _).hom ≫ c ◁ ε_ (aᘁ : Z) a ≫ (ρ_ c).hom
    have hψ : ψ ≠ 0 := by
      intro h
      apply hne
      have : φ a = (ρ_ a).inv ≫ a ◁ η_ (aᘁ : Z) a ≫ (α_ a _ a).inv ≫ ψ ▷ a := by
        have hz := ExactPairing.coevaluation_evaluation (aᘁ : Z) a
        simp only [ψ, comp_whiskerRight, whisker_assoc, Category.assoc]
        rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc]
        calc φ a = φ a ≫ c ◁ ((ρ_ a).inv ≫ (a ◁ η_ (aᘁ : Z) a ≫ (α_ a _ a).inv ≫
              ε_ (aᘁ : Z) a ▷ a) ≫ (λ_ a).hom) := by
              rw [hz]; simp
          _ = _ := by monoidal
      rw [this, h, MonoidalPreadditive.zero_whiskerRight, comp_zero, comp_zero, comp_zero]
    obtain ⟨s, hs⟩ := exists_section_of_hom_ne_zero hψ
    have hψM : e ◁ ψ ≫ (β_ e c).hom ≫ (β_ c e).hom = e ◁ ψ := by
      have := congrArg (fun m => (α_ e a (aᘁ : Z)).inv ≫ m ▷ (aᘁ : Z) ≫
        (α_ e (c ⊗ a) _).hom ≫ e ◁ ((α_ c a _).hom ≫ c ◁ ε_ (aᘁ : Z) a ≫ (ρ_ c).hom)) key
      simp only [comp_whiskerRight, Category.assoc] at this
      calc e ◁ ψ ≫ (β_ e c).hom ≫ (β_ c e).hom
          = (α_ e a (aᘁ : Z)).inv ≫ (e ◁ φ a) ▷ (aᘁ : Z) ≫ (α_ e c a).inv ▷ (aᘁ : Z) ≫
              (α_ (e ⊗ c) a _).hom ≫ (e ⊗ c) ◁ ε_ (aᘁ : Z) a ≫
              ((β_ e c).hom ≫ (β_ c e).hom) ▷ 𝟙_ Z ≫ (ρ_ (e ⊗ c)).hom := by
            simp only [ψ]; monoidal
        _ = _ := by
            rw [whisker_exchange_assoc]
            refine Eq.trans ?_ (this.trans ?_)
            · monoidal
            · simp only [ψ]; monoidal
    have h5 : (β_ e c).hom ≫ (β_ c e).hom = 𝟙 (e ⊗ c) := by
      calc (β_ e c).hom ≫ (β_ c e).hom = e ◁ (s ≫ ψ) ≫ (β_ e c).hom ≫ (β_ c e).hom := by
            rw [hs, whiskerLeft_id, Category.id_comp]
        _ = e ◁ s ≫ e ◁ ψ := by rw [whiskerLeft_comp, Category.assoc, hψM]
        _ = 𝟙 (e ⊗ c) := by rw [← whiskerLeft_comp, hs, whiskerLeft_id]
    unfold Centralize
    rw [← cancel_epi (β_ e c).hom, reassoc_of% h5, Category.comp_id]
  rcases hT.eq_unit_or_fermion c inferInstance hc hcent with ⟨⟨u⟩⟩ | ⟨⟨u⟩⟩
  · -- the unit object: a natural scalar, constant on the connected part
    let ψ : ∀ b, b ⟶ b := fun b => φ b ≫ u.hom ▷ b ≫ (λ_ b).hom
    have hψn : ∀ {b b' : Z} (g : b ⟶ b'), T.inX b → T.inX b' → g ≫ ψ b' = ψ b ≫ g := by
      intro b b' g hb hb'
      simp only [ψ, Category.assoc]
      rw [reassoc_of% hnat g hb hb', whisker_exchange_assoc]
      simp
    have hψs : ∀ e b, T.inD e → T.inX b → ψ (e ⊗ b) = e ◁ ψ b := by
      intro e b he hb
      have hβ : (β_ e c).hom ≫ u.hom ▷ e = e ◁ u.hom ≫ (ρ_ e).hom ≫ (λ_ e).inv := by
        rw [← BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
      simp only [ψ, hslide e b he hb, whiskerLeft_comp, Category.assoc]
      rw [← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, hβ]
      monoidal
    obtain ⟨t, ht⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple ℂ a hsa (ψ a)
    have hconst : ∀ b, Simple b → T.inX b → ψ b = t • 𝟙 b := by
      intro b hb hbX
      obtain ⟨t', ht'⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple ℂ b hb (ψ b)
      obtain ⟨e, he, g, hg⟩ := hT.connected a b hsa hb ha hbX
      have h := hψn g (T.inX_tensor_left he ha) hbX
      rw [hψs e a he ha, ht, ht', MonoidalLinear.whiskerLeft_smul, whiskerLeft_id,
        Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id] at h
      rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at h
      rw [ht', sub_eq_zero.1 (h.resolve_right hg)]
    refine ⟨t • u.inv, fun b hb => ?_⟩
    have hb' : ψ b = t • 𝟙 b := natural_ext (F := 𝟭 Z) (φ := ψ) (ψ := fun b => t • 𝟙 b) hψn
      (fun g _ _ => by simp) hconst hb
    rw [← cancel_mono (u.hom ▷ b ≫ (λ_ b).hom), MonoidalLinear.smul_whiskerRight]
    simp [ψ] at hb'
    simp [hb', ← comp_whiskerRight_assoc]
  · -- the fermion does not occur
    exfalso
    let φ' : ∀ b, b ⟶ f ⊗ b := fun b => φ b ≫ u.hom ▷ b
    have h1 : φ' (f ⊗ a) = -(f ◁ φ' a) := by
      have hβ : (β_ f c).hom ≫ u.hom ▷ f = -(f ◁ u.hom) := by
        rw [← BraidedCategory.braiding_naturality_right, hT.braiding_fermion,
          Preadditive.comp_neg, Category.comp_id]
      simp only [φ', hslide f a hT.fermion_inD ha, Category.assoc]
      rw [← associator_naturality_left, ← comp_whiskerRight_assoc, hβ,
        show (-(f ◁ u.hom)) ▷ a = -((f ◁ u.hom) ▷ a) from (tensorRight a).map_neg]
      simp
    have h2 : φ' a ≫ φ' (f ⊗ a) = φ' a ≫ f ◁ φ' a := by
      have h := hnat (φ' a) ha (T.inX_tensor_left hT.fermion_inD ha)
      simp only [φ', Category.assoc] at h ⊢
      rw [reassoc_of% h, whisker_exchange]
    rw [h1, Preadditive.comp_neg, neg_eq_iff_add_eq_zero, ← two_smul ℂ, smul_eq_zero] at h2
    have h3 : φ' a ≫ f ◁ φ' a = 0 := h2.resolve_left two_ne_zero
    have hne' : φ' a ≠ 0 := fun h => hne (by
      rw [← cancel_mono (u.hom ▷ a), zero_comp]; exact h)
    obtain ⟨r, hr⟩ := exists_retraction_of_hom_ne_zero hne'
    apply hne'
    rw [← Category.comp_id (φ' a), ← whiskerLeft_id, ← hr, whiskerLeft_comp, reassoc_of% h3,
      zero_comp]

end Truncation

end HigherFusion
