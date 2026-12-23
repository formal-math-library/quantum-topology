import Canon.Lemmas.ModularExtension.ChargedTruncation.NaturalUnit
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Sliding families are multiples of the first projector

* `HigherFusion.Truncation.IsCharged.exists_whiskerRight_eq`: a natural family `a ⟶ c ⊗ a` on
  the objects of `X`, compatible with the action of `D`, is the translate of a morphism
  `𝟙 ⟶ c`, for any object `c` of `D`.
* `HigherFusion.Truncation.IsCharged.exists_eq_smul_p₁₂`: a family of endomorphisms of products
  of three objects of `X` that slides and is absorbed on both sides by the projector `p₁₂` is a
  multiple of this projector.
-/

universe v u

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

namespace Truncation

variable {Z : Type u} [Category.{v} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [IsFusion ℂ Z] [MonoidalPreadditive Z] [MonoidalLinear ℂ Z] [BraidedCategory Z]
  [RightRigidCategory Z] {T : Truncation Z} {f : Z}

omit [Linear ℂ Z] [IsFusion ℂ Z] [MonoidalPreadditive Z] [MonoidalLinear ℂ Z] [BraidedCategory Z]
  [RightRigidCategory Z] in
/-- The first projector commutes with morphisms of the middle object. -/
theorem p₁₂_naturality_middle {a b b' c : Z} (h : b ⟶ b') (ha : T.inX a) (hb : T.inX b)
    (hb' : T.inX b') (hc : T.inX c) :
    (a ◁ h) ▷ c ≫ T.p₁₂ a b' c = T.p₁₂ a b c ≫ (a ◁ h) ▷ c := by
  rw [T.p₁₂_eq ha hb hc, T.p₁₂_eq ha hb' hc, ← comp_whiskerRight, app_comp, comp_whiskerRight]

variable (hT : T.IsCharged f)
include hT

/-- A family `a ⟶ c ⊗ a` on the objects of `X`, natural and compatible with the action of `D`,
is the translate of a morphism `𝟙 ⟶ c`. -/
theorem IsCharged.exists_whiskerRight_eq {c : Z} (hc : T.inD c)
    (φ : ∀ a, a ⟶ c ⊗ a)
    (hnat : ∀ {a b : Z} (g : a ⟶ b), T.inX a → T.inX b → g ≫ φ b = φ a ≫ c ◁ g)
    (hslide : ∀ e a : Z, T.inD e → T.inX a → φ (e ⊗ a) =
      e ◁ φ a ≫ (α_ e c a).inv ≫ (β_ e c).hom ▷ a ≫ (α_ c e a).hom) :
    ∃ g : 𝟙_ Z ⟶ c, ∀ a, T.inX a → φ a = (λ_ a).inv ≫ g ▷ a := by
  obtain ⟨E⟩ := nonempty_decomposition_out ℂ c
  have hπ (j) : ∃ g : 𝟙_ Z ⟶ (E.idx j).out,
      ∀ a, T.inX a → φ a ≫ E.π j ▷ a = (λ_ a).inv ≫ g ▷ a := by
    refine hT.exists_whiskerRight_eq_of_simple (T.inD_of_retract _ _ (E.ι_π j) hc)
      (fun a => φ a ≫ E.π j ▷ a) (fun g ha hb => ?_) (fun e a he ha => ?_)
    · rw [reassoc_of% hnat g ha hb, whisker_exchange, Category.assoc]
    · simp only [hslide e a he ha, whiskerLeft_comp, Category.assoc]
      rw [← associator_naturality_left, ← comp_whiskerRight_assoc,
        ← BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc,
        associator_inv_naturality_middle_assoc]
  choose g hg using hπ
  refine ⟨∑ j, g j ≫ E.ι j, fun a ha => ?_⟩
  calc φ a = φ a ≫ (∑ j, E.π j ≫ E.ι j) ▷ a := by rw [E.total]; simp
    _ = _ := by
      simp only [sum_whiskerRight, Preadditive.comp_sum, comp_whiskerRight]
      exact Finset.sum_congr rfl fun j _ => by rw [reassoc_of% hg j a ha]

/-- A family of endomorphisms of products of three objects of `X` that slides and is absorbed on
both sides by `p₁₂` is a multiple of `p₁₂`. -/
theorem IsCharged.exists_eq_smul_p₁₂ {K : ∀ a b c : Z, (a ⊗ b) ⊗ c ⟶ (a ⊗ b) ⊗ c}
    (hK : T.Slides K)
    (hl : ∀ a b c, T.inX a → T.inX b → T.inX c → T.p₁₂ a b c ≫ K a b c = K a b c)
    (hr : ∀ a b c, T.inX a → T.inX b → T.inX c → K a b c ≫ T.p₁₂ a b c = K a b c) :
    ∃ t : ℂ, ∀ a b c, T.inX a → T.inX b → T.inX c → K a b c = t • T.p₁₂ a b c := by
  let _ := IsLocallyFinite.toAbelian ℂ Z
  obtain ⟨b₀, _, hb₀⟩ := hT.exists_simple
  let _ : ExactPairing (b₀ᘁ : Z) b₀ := BraidedCategory.exactPairing_swap b₀ (b₀ᘁ : Z)
  have hb' : T.inX (b₀ᘁ : Z) := hT.inX_dual _ hb₀
  -- the part in `D` of a product of two objects
  have hsplit (a b : Z) : ∃ (y : Z) (i : y ⟶ a ⊗ b) (e : a ⊗ b ⟶ y),
      i ≫ e = 𝟙 y ∧ e ≫ i = T.d.app (a ⊗ b) :=
    IsIdempotentComplete.idempotents_split _ _ (T.d_comp_d (a ⊗ b))
  choose y i e hie hei using hsplit
  have hy (a b : Z) : T.inD (y a b) := by
    calc T.d.app (y a b) = (T.d.app (y a b) ≫ i a b) ≫ e a b := by simp [hie]
      _ = (i a b ≫ T.d.app (a ⊗ b)) ≫ e a b := by rw [app_comp]
      _ = 𝟙 _ := by rw [← hei]; simp [hie, reassoc_of% hie]
  -- on the unit object, `K` is a scalar
  let η' : 𝟙_ Z ⟶ (b₀ᘁ : Z) ⊗ b₀ := η_ (b₀ᘁ : Z) b₀
  obtain ⟨g, hg⟩ := hT.exists_whiskerRight_eq (hy (b₀ᘁ : Z) b₀)
    (fun c => (λ_ c).inv ≫ η' ▷ c ≫ K _ b₀ c ≫ e _ b₀ ▷ c)
    (fun {c c'} g hc hc' => by
      have h := hK.naturality (𝟙 (b₀ᘁ : Z)) (𝟙 b₀) g hb' hb' hb₀ hb₀ hc hc'
      simp only [id_tensorHom, whiskerLeft_id] at h
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, reassoc_of% h,
        whisker_exchange]
      simp)
    (fun d c hd hc => by
      have h := hK.slide_right d _ b₀ c hd hb' hb₀ hc
      simp only [Category.assoc] at h
      have hη : (λ_ (d ⊗ c)).inv ≫ η' ▷ (d ⊗ c) =
          d ◁ ((λ_ c).inv ≫ η' ▷ c) ≫ (α_ d _ c).inv ≫ (β_ d _).hom ▷ c ≫
            (α_ _ d c).hom := by
        rw [whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
          ← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_right,
          braiding_tensorUnit_right]
        monoidal
      calc _ = ((λ_ (d ⊗ c)).inv ≫ η' ▷ (d ⊗ c)) ≫ K _ b₀ (d ⊗ c) ≫ e _ b₀ ▷ (d ⊗ c) := by
            simp only [Category.assoc]
        _ = _ := by
          rw [hη]
          simp only [Category.assoc]
          rw [reassoc_of% h, ← associator_naturality_left, ← comp_whiskerRight_assoc,
            ← BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc,
            ← associator_inv_naturality_middle_assoc]
          simp)
  obtain ⟨t, ht⟩ : ∃ t : ℂ, g ≫ i _ b₀ = t • η' := by
    obtain ⟨t, ht⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple ℂ b₀ inferInstance
      ((ρ_ b₀).inv ≫ (tensorLeftHomEquiv (𝟙_ Z) (b₀ᘁ : Z) b₀ b₀).symm (g ≫ i _ b₀))
    refine ⟨t, ?_⟩
    rw [Iso.inv_comp_eq, Linear.comp_smul, Category.comp_id, Equiv.symm_apply_eq] at ht
    rw [ht]
    simp [η', tensorLeftHomEquiv, ← unitors_equal]
  have hη₀ (c : Z) (hc : T.inX c) : η' ▷ c ≫ K _ b₀ c = t • η' ▷ c := by
    have h := congrArg (fun m => (λ_ c).hom ≫ m ≫ i _ b₀ ▷ c) (hg c hc)
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight, hei, ht] at h
    rw [← T.p₁₂_eq hb' hb₀ hc, hr _ _ _ hb' hb₀ hc] at h
    rw [h, MonoidalLinear.smul_whiskerRight]
  -- the case of `b₀` in the middle
  have hmid (a c : Z) (ha : T.inX a) (hc : T.inX c) : K a b₀ c = t • T.p₁₂ a b₀ c := by
    set y' := y a b₀
    let F : y' ⊗ (b₀ᘁ : Z) ⟶ a := (tensorRightHomEquiv y' (b₀ᘁ : Z) b₀ a).symm (i a b₀)
    have hi : i a b₀ = ((ρ_ y').inv ≫ y' ◁ η' ≫ (α_ y' _ b₀).inv) ≫ F ▷ b₀ := by
      rw [← (tensorRightHomEquiv y' (b₀ᘁ : Z) b₀ a).apply_symm_apply (i a b₀)]
      simp [F, η', tensorRightHomEquiv]
    have hX : T.inX (y' ⊗ (b₀ᘁ : Z)) := T.inX_tensor_left (hy a b₀) hb'
    have hn := hK.naturality F (𝟙 b₀) (𝟙 c) hX ha hb₀ hb₀ hc hc
    simp only [tensorHom_id] at hn
    have hs := hK.slide_left y' _ b₀ c (hy a b₀) hb' hb₀ hc
    have hiK : i a b₀ ▷ c ≫ K a b₀ c = t • i a b₀ ▷ c := by
      rw [hi, comp_whiskerRight, Category.assoc, hn]
      have : ((ρ_ y').inv ≫ y' ◁ η' ≫ (α_ y' _ b₀).inv) ▷ c ≫ K _ b₀ c =
          t • ((ρ_ y').inv ≫ y' ◁ η' ≫ (α_ y' _ b₀).inv) ▷ c := by
        rw [← cancel_mono ((α_ y' (b₀ᘁ : Z) b₀).hom ▷ c ≫ (α_ y' _ c).hom), Category.assoc, ← hs]
        calc _ = (ρ_ y').inv ▷ c ≫ (α_ y' _ c).hom ≫ y' ◁ (η' ▷ c ≫ K _ b₀ c) := by simp
          _ = _ := by
            rw [hη₀ c hc, MonoidalLinear.whiskerLeft_smul]
            simp
      rw [reassoc_of% this, Linear.smul_comp, ← comp_whiskerRight]
    calc K a b₀ c = (e a b₀ ≫ i a b₀) ▷ c ≫ K a b₀ c := by
          rw [hei, ← T.p₁₂_eq ha hb₀ hc, hl _ _ _ ha hb₀ hc]
      _ = t • (e a b₀ ≫ i a b₀) ▷ c := by
          rw [comp_whiskerRight, Category.assoc, hiK, Linear.comp_smul]
      _ = _ := by rw [hei, ← T.p₁₂_eq ha hb₀ hc]
  -- every simple object of `X` is a retract of `d ⊗ b₀`
  have hsimple (a b c : Z) [Simple b] (ha : T.inX a) (hb : T.inX b) (hc : T.inX c) :
      K a b c = t • T.p₁₂ a b c := by
    obtain ⟨d, hd, g, hg⟩ := hT.connected b₀ b inferInstance inferInstance hb₀ hb
    obtain ⟨s, hs⟩ := exists_section_of_hom_ne_zero hg
    have hdb : T.inX (d ⊗ b₀) := T.inX_tensor_left hd hb₀
    have hdK : K a (d ⊗ b₀) c = t • T.p₁₂ a (d ⊗ b₀) c := by
      rw [← cancel_epi ((α_ a d b₀).hom ▷ c), hK.slide_middle d a b₀ c hd ha hb₀ hc,
        hmid _ c (T.inX_tensor_right hd ha) hc, Linear.comp_smul, Linear.smul_comp,
        T.p₁₂_eq (T.inX_tensor_right hd ha) hb₀ hc, T.p₁₂_eq ha hdb hc, ← comp_whiskerRight,
        ← comp_whiskerRight, app_comp]
    have hn := hK.naturality (𝟙 a) g (𝟙 c) ha ha hdb hb hc hc
    simp only [id_tensorHom, tensorHom_id] at hn
    calc K a b c = (a ◁ (s ≫ g)) ▷ c ≫ K a b c := by simp [hs]
      _ = t • ((a ◁ (s ≫ g)) ▷ c ≫ T.p₁₂ a b c) := by
          simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
          rw [hn, hdK, p₁₂_naturality_middle g ha hdb hb hc, Linear.smul_comp, Linear.comp_smul]
      _ = _ := by simp [hs]
  refine ⟨t, fun a b c ha hb hc => ?_⟩
  obtain ⟨E⟩ := nonempty_decomposition_out ℂ b
  have hone : ∑ j, (a ◁ E.π j) ▷ c ≫ (a ◁ E.ι j) ▷ c = 𝟙 ((a ⊗ b) ⊗ c) := by
    simp only [← comp_whiskerRight, ← whiskerLeft_comp]
    rw [← sum_whiskerRight, ← whiskerLeft_sum, E.total]
    simp
  rw [← Category.id_comp (K a b c), ← Category.id_comp (T.p₁₂ a b c), ← hone,
    Preadditive.sum_comp, Preadditive.sum_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : T.inX (E.idx j).out := T.inX_of_retract _ _ (E.ι_π j) hb
  have hn := hK.naturality (𝟙 a) (E.ι j) (𝟙 c) ha ha hj hb hc hc
  simp only [id_tensorHom, tensorHom_id] at hn
  rw [Category.assoc, Category.assoc, hn, hsimple a _ c ha hj hc,
    p₁₂_naturality_middle (E.ι j) ha hj hb hc, Linear.smul_comp, Linear.comp_smul]

end Truncation

end HigherFusion
