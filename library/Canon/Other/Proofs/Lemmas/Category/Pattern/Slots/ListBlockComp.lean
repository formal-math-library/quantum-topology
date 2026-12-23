import Canon.Other.Proofs.Lemmas.Category.Pattern.Slots.ListBlock

/-!
# Blocks of blocks

The identification of the blocks of a concatenation is that of its parts, and identifying blocks
and then blocks of these is identifying the blocks of blocks.

## Main results

* `Canon.tensorListBlockIso_append`, `Canon.tensorListBlockIso_comp`
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe v u w w' w''

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] {α : Type w} {β : Type w'}
  (f : α → D) (B : β → List α) {g : β → D} (e : ∀ b, tensorList f (B b) ≅ g b)

/-- The identification of the blocks of a concatenation. -/
theorem tensorListBlockIso_append : ∀ L M : List β,
    (tensorListBlockIso f B e (L ++ M)).hom ≫ (tensorListAppendIso g L M).hom =
      eqToHom (congrArg (tensorList f) List.flatMap_append) ≫
        (tensorListAppendIso f (L.flatMap B) (M.flatMap B)).hom ≫
        ((tensorListBlockIso f B e L).hom ⊗ₘ (tensorListBlockIso f B e M).hom)
  | [], M => by
    have key {X Y : D} (u : X ⟶ Y) :
        u ≫ (λ_ Y).inv = 𝟙 X ≫ (λ_ X).inv ≫ (𝟙 (𝟙_ D) ≫ 𝟙 (𝟙_ D) ⊗ₘ u) := by
      rw [Category.comp_id, id_tensorHom, Category.id_comp, leftUnitor_inv_naturality]
    exact key _
  | b :: L, M => by
    have key {N Lf Mf : List α} (hN : N = Lf ++ Mf) (P : List α)
        (h : P ++ N = (P ++ Lf) ++ Mf) {x G H GH : D} (u : tensorList f P ⟶ x)
        (v : tensorList f N ⟶ GH) (l : tensorList f Lf ⟶ G) (m : tensorList f Mf ⟶ H)
        (a : GH ⟶ G ⊗ H)
        (w : v ≫ a = eqToHom (congrArg (tensorList f) hN) ≫
          (tensorListAppendIso f Lf Mf).hom ≫ (l ⊗ₘ m)) :
        ((tensorListAppendIso f P N).hom ≫ (u ⊗ₘ v)) ≫ x ◁ a ≫ (α_ x G H).inv =
          eqToHom (congrArg (tensorList f) h) ≫ (tensorListAppendIso f (P ++ Lf) Mf).hom ≫
            (((tensorListAppendIso f P Lf).hom ≫ (u ⊗ₘ l)) ⊗ₘ m) := by
      subst hN
      rw [eqToHom_refl, Category.id_comp] at w
      have hs : ((tensorListAppendIso f P Lf).hom ≫ (u ⊗ₘ l)) ⊗ₘ m =
          (tensorListAppendIso f P Lf).hom ▷ tensorList f Mf ≫ ((u ⊗ₘ l) ⊗ₘ m) := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
      rw [hs, reassoc_of% tensorListAppendIso_assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.assoc, tensorHom_comp_whiskerLeft_assoc, w,
        ← associator_inv_naturality, ← whiskerLeft_comp_tensorHom_assoc]
    simp only [List.cons_append, tensorListBlockIso_cons, tensorListAppendIso_cons, Iso.trans_hom,
      whiskerLeftIso_hom, Iso.symm_hom]
    exact key List.flatMap_append (B b) (by simp) _ _ _ _ _ (tensorListBlockIso_append L M)

variable {γ : Type w''} (C : γ → List β) {h : γ → D} (d : ∀ c, tensorList g (C c) ≅ h c)

/-- Blocks of blocks. -/
theorem tensorListBlockIso_comp : ∀ L : List γ,
    (tensorListBlockIso f B e (L.flatMap C)).hom ≫ (tensorListBlockIso g C d L).hom =
      eqToHom (congrArg (tensorList f) List.flatMap_assoc) ≫
        (tensorListBlockIso f (fun c => (C c).flatMap B)
          (fun c => tensorListBlockIso f B e (C c) ≪≫ d c) L).hom
  | [] => by
    exact (congrArg₂ (· ≫ ·) (Category.id_comp _) (Category.id_comp _)).trans
      ((Category.id_comp _).trans ((Category.id_comp _).trans (Category.id_comp _)).symm)
  | c :: L => by
    have key {N Lf Mf R : List α} (h₀ : N = Lf ++ Mf) (hR : Mf = R) (h₁ : N = Lf ++ R)
        {Z G H Y W : D} (v : tensorList f N ⟶ Z) (a : Z ⟶ G ⊗ H) (l : tensorList f Lf ⟶ G)
        (m : tensorList f Mf ⟶ H) (u : G ⟶ Y) (x : H ⟶ W) (r : tensorList f R ⟶ W)
        (w : v ≫ a = eqToHom (congrArg (tensorList f) h₀) ≫
          (tensorListAppendIso f Lf Mf).hom ≫ (l ⊗ₘ m))
        (w' : m ≫ x = eqToHom (congrArg (tensorList f) hR) ≫ r) :
        v ≫ a ≫ (u ⊗ₘ x) = eqToHom (congrArg (tensorList f) h₁) ≫
          (tensorListAppendIso f Lf R).hom ≫ ((l ≫ u) ⊗ₘ r) := by
      subst hR
      rw [eqToHom_refl, Category.id_comp] at w'
      rw [reassoc_of% w, tensorHom_comp_tensorHom, w']
    rw [tensorListBlockIso_cons g C d, tensorListBlockIso_cons, Iso.trans_hom]
    exact key List.flatMap_append List.flatMap_assoc (by simp [List.flatMap_assoc]) _ _ _ _ _ _ _
      (tensorListBlockIso_append f B e (C c) (L.flatMap C)) (tensorListBlockIso_comp L)

end Canon

end
