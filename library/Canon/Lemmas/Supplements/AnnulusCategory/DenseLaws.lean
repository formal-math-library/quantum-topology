/-
The laws of a loop, from a dense family of discs.
-/
import Canon.Lemmas.BraidedDualizability.MopDual.ActionExtension
import Canon.Lemmas.Supplements.AnnulusCategory.Basic

/-!
# The laws of a loop on a dense family

The laws (3.4) and (3.5) for an automorphism of a tensor functor pass along tensor functors
(`Supplements.AnnulusTensor.IsAnnulusAutomorphism.comp`) and along isomorphisms of tensor functors
(`Supplements.AnnulusTensor.IsAnnulusAutomorphism.of_iso`), and it is enough to check them on a
dense family of discs (`Supplements.AnnulusTensor.isAnnulusAutomorphism_of_dense`).
-/

universe u

open CategoryTheory MonoidalCategory PrTensor
open BraidedDualizability.TensDual (IsCocontDense)
open Functor.LaxMonoidal (μ)
open Functor.OplaxMonoidal (δ)

namespace Supplements.AnnulusTensor

section

variable {A B D : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A]
  [Category* B] [MonoidalCategory B] [Category* D] [MonoidalCategory D]

/-- The laws pass along a tensor functor. -/
theorem IsAnnulusAutomorphism.comp {F : A ⥤ B} [F.Monoidal] {ν : F ≅ F}
    (h : IsAnnulusAutomorphism F ν) (T : B ⥤ D) [T.Monoidal] :
    IsAnnulusAutomorphism (F ⋙ T) (Functor.isoWhiskerRight ν T) := by
  have h₁ {a b b' : B} (f : b ⟶ b') : T.obj a ◁ T.map f = μ T a b ≫ T.map (a ◁ f) ≫ δ T a b' := by
    rw [← Functor.LaxMonoidal.μ_natural_right_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  have h₂ {a a' b : B} (f : a ⟶ a') : T.map f ▷ T.obj b = μ T a b ≫ T.map (f ▷ b) ≫ δ T a' b := by
    rw [← Functor.LaxMonoidal.μ_natural_left_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · change T.obj (F.obj a) ◁ T.map (ν.hom.app b) = (μ T _ _ ≫ T.map (μ F a b)) ≫ T.map (F.map _) ≫
      (T.map (δ F b a) ≫ δ T _ _) ≫ T.map (ν.hom.app b) ▷ T.obj (F.obj a) ≫
        (μ T _ _ ≫ T.map (μ F b a)) ≫ T.map (F.map _) ≫ T.map (δ F a b) ≫ δ T _ _
    rw [h₁, h₂, h.id_tensor]
    simp
  · change T.map (ν.hom.app (a ⊗ b)) = T.map (F.map _) ≫ T.map (F.map _) ≫
      (T.map (δ F a b) ≫ δ T _ _) ≫ (T.map (ν.hom.app a) ⊗ₘ T.map (ν.hom.app b)) ≫
        μ T _ _ ≫ T.map (μ F a b)
    rw [h.tensor]
    simp

/-- The laws pass along an isomorphism of tensor functors. -/
theorem IsAnnulusAutomorphism.of_iso {F G : A ⥤ B} [F.Monoidal] [G.Monoidal] {ν : F ≅ F}
    {ν' : G ≅ G} (h : IsAnnulusAutomorphism G ν') (e : F ≅ G) [NatTrans.IsMonoidal e.hom]
    (he : ν.hom ≫ e.hom = e.hom ≫ ν'.hom) : IsAnnulusAutomorphism F ν := by
  have he' (a : A) : ν.hom.app a = e.hom.app a ≫ ν'.hom.app a ≫ e.inv.app a := by
    have := congrArg (fun t => t.app a) he
    simp at this
    simp [← reassoc_of% this]
  have hμ (a b : A) : μ F a b = (e.hom.app a ⊗ₘ e.hom.app b) ≫ μ G a b ≫ e.inv.app (a ⊗ b) := by
    simp
  have hδ (a b : A) : δ F a b = e.hom.app (a ⊗ b) ≫ δ G a b ≫ (e.inv.app a ⊗ₘ e.inv.app b) := by
    rw [← cancel_epi (μ F a b), hμ]
    simp
  have hF {a b : A} (f : a ⟶ b) : F.map f = e.hom.app a ≫ G.map f ≫ e.inv.app b := by simp
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have h₁ : F.obj a ◁ ν.hom.app b = (e.hom.app a ⊗ₘ e.hom.app b) ≫ G.obj a ◁ ν'.hom.app b ≫
        (e.inv.app a ⊗ₘ e.inv.app b) := by
      rw [he' b]
      simp [← id_tensorHom]
    have h₂ : ν.hom.app b ▷ F.obj a = (e.hom.app b ⊗ₘ e.hom.app a) ≫ ν'.hom.app b ▷ G.obj a ≫
        (e.inv.app b ⊗ₘ e.inv.app a) := by
      rw [he' b]
      simp [← tensorHom_id]
    rw [h₁, h₂, h.id_tensor, hμ, hμ, hδ, hδ, hF, hF]
    simp
  · rw [he', h.tensor, hμ, hδ, hF, hF, he' a, he' b]
    simp

end

/-- The laws hold if they do on a dense family of discs. -/
theorem isAnnulusAutomorphism_of_dense {k : Type u} [Field k] {X : Type*} [Category* X]
    [MonoidalCategory X] [BraidedCategory X]
    {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
    [BraidedCategory A] (hA : IsPrTensor k A)
    {D : Type (u + 1)} [Category.{u} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (hD : IsPrTensor k D) {V : X ⥤ A} [V.Braided] (hV : IsCocontDense k V)
    {I : A ⥤ D} [I.Monoidal] (hI : IsCocontinuousLinear k I) (ν : I ≅ I)
    (h : IsAnnulusAutomorphism (V ⋙ I) (Functor.isoWhiskerLeft V ν)) :
    IsAnnulusAutomorphism I ν := by
  have := hD.locallyPresentable
  obtain ⟨hl, hr⟩ := hA.isCocontinuousBilinear_curriedTensor
  have key {l r : ∀ a b, I.obj (a ⊗ b) ⟶ I.obj (a ⊗ b)}
      (h₁ : ∀ {a a' b b' : A} (f : a ⟶ a') (g : b ⟶ b'),
        I.map (f ⊗ₘ g) ≫ l a' b' = l a b ≫ I.map (f ⊗ₘ g))
      (h₂ : ∀ {a a' b b' : A} (f : a ⟶ a') (g : b ⟶ b'),
        I.map (f ⊗ₘ g) ≫ r a' b' = r a b ≫ I.map (f ⊗ₘ g))
      (h₀ : ∀ x y, l (V.obj x) (V.obj y) = r (V.obj x) (V.obj y)) (a b : A) : l a b = r a b :=
    hV.app_eq (F := tensorRight b ⋙ I) (G := tensorRight b ⋙ I) ((hr b).comp k hI)
      ((hr b).comp k hI) (fun a => l a b) (fun a => r a b)
      (fun f => by simpa using h₁ f (𝟙 b)) (fun f => by simpa using h₂ f (𝟙 b))
      (fun x => hV.app_eq (F := tensorLeft (V.obj x) ⋙ I) (G := tensorLeft (V.obj x) ⋙ I)
        ((hl _).comp k hI) ((hl _).comp k hI) (fun b => l (V.obj x) b) (fun b => r (V.obj x) b)
        (fun g => by simpa using h₁ (𝟙 _) g) (fun g => by simpa using h₂ (𝟙 _) g) (h₀ x) b) a
  have hν {a b : A} (f : a ⟶ b) := ν.hom.naturality f
  have hδ {a a' b b' : A} (f : a ⟶ a') (g : b ⟶ b') :
      I.map (f ⊗ₘ g) ≫ δ I a' b' = δ I a b ≫ (I.map f ⊗ₘ I.map g) := by simp
  have hμ {a a' b b' : A} (f : a ⟶ a') (g : b ⟶ b') :
      μ I a b ≫ I.map (f ⊗ₘ g) = (I.map f ⊗ₘ I.map g) ≫ μ I a' b' := by simp
  have hb {a a' b b' : A} (f : a ⟶ a') (g : b ⟶ b') :
      I.map (f ⊗ₘ g) ≫ I.map (β_ b' a').inv = I.map (β_ b a).inv ≫ I.map (g ⊗ₘ f) := by
    rw [← I.map_comp, ← I.map_comp, BraidedCategory.braiding_inv_naturality]
  have hb' {a a' b b' : A} (f : a ⟶ a') (g : b ⟶ b') :
      I.map (f ⊗ₘ g) ≫ I.map (β_ a' b').hom = I.map (β_ a b).hom ≫ I.map (g ⊗ₘ f) := by
    rw [← I.map_comp, ← I.map_comp, BraidedCategory.braiding_naturality]
  have hβ (x y : X) : (β_ (V.obj x) (V.obj y)).hom = μ V x y ≫ V.map (β_ x y).hom ≫ δ V y x := by
    simp
  have hβ' (x y : X) :
      (β_ (V.obj y) (V.obj x)).inv = μ V x y ≫ V.map (β_ y x).inv ≫ δ V y x := by
    rw [← cancel_epi (β_ (V.obj y) (V.obj x)).hom, Iso.hom_inv_id, hβ]
    simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc, Iso.map_hom_inv_id_assoc,
      Functor.Monoidal.μ_δ]
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have e : δ I a b ≫ I.obj a ◁ ν.hom.app b ≫ μ I a b = I.map (β_ b a).inv ≫ δ I b a ≫
        ν.hom.app b ▷ I.obj a ≫ μ I b a ≫ I.map (β_ a b).inv :=
      key (l := fun a b => δ I a b ≫ I.obj a ◁ ν.hom.app b ≫ μ I a b)
        (r := fun a b => I.map (β_ b a).inv ≫ δ I b a ≫ ν.hom.app b ▷ I.obj a ≫ μ I b a ≫
          I.map (β_ a b).inv)
        (fun f g => by
          simp only [Category.assoc, hμ, reassoc_of% hδ, ← id_tensorHom,
            tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp, hν])
        (fun f g => by
          simp only [Category.assoc]
          rw [← hb g f, reassoc_of% hb f g, reassoc_of% hδ g f, reassoc_of% hμ g f]
          simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id,
            Category.id_comp, hν])
        (fun x y => by
          have hx : I.obj (V.obj x) ◁ ν.hom.app (V.obj y) = (μ I _ _ ≫ I.map (μ V x y)) ≫
              I.map (V.map (β_ y x).inv) ≫ (I.map (δ V y x) ≫ δ I _ _) ≫
                ν.hom.app (V.obj y) ▷ I.obj (V.obj x) ≫ (μ I _ _ ≫ I.map (μ V y x)) ≫
                  I.map (V.map (β_ x y).inv) ≫ I.map (δ V x y) ≫ δ I _ _ := h.id_tensor x y
          simp only [hx, hβ', I.map_comp, Category.assoc, Functor.Monoidal.δ_μ_assoc,
            Functor.Monoidal.δ_μ, Category.comp_id]) a b
    rw [← cancel_epi (δ I a b), ← cancel_mono (μ I a b)]
    simp [e]
  · refine key (l := fun a b => ν.hom.app (a ⊗ b)) (r := fun a b => I.map (β_ a b).hom ≫
      I.map (β_ b a).hom ≫ δ I a b ≫ (ν.hom.app a ⊗ₘ ν.hom.app b) ≫ μ I a b)
      (fun f g => hν _) (fun f g => ?_) (fun x y => ?_) a b
    · simp only [Category.assoc]
      rw [hμ f g, reassoc_of% hb' f g, reassoc_of% hb' g f, reassoc_of% hδ f g]
      simp only [tensorHom_comp_tensorHom_assoc, hν]
    · have hx : ν.hom.app (V.obj (x ⊗ y)) = I.map (V.map (β_ x y).hom) ≫
          I.map (V.map (β_ y x).hom) ≫ (I.map (δ V x y) ≫ δ I _ _) ≫
            (ν.hom.app (V.obj x) ⊗ₘ ν.hom.app (V.obj y)) ≫ μ I _ _ ≫ I.map (μ V x y) := h.tensor x y
      rw [← cancel_mono (I.map (μ V x y)), ← hν, hx]
      simp only [hβ, I.map_comp, Category.assoc]
      simp only [← I.map_comp_assoc, Functor.Monoidal.δ_μ_assoc]

end Supplements.AnnulusTensor
