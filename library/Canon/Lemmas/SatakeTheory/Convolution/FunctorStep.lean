import Canon.Lemmas.LanglandsSatake.Window.Transition

/-!
# The step of the transition from an isomorphism of functors

Let the lifts of a category filtered by levels be isomorphic to other functors, and let the
products of these with an object of each window `(c, c + 1)` be naturally the functors one level
up.  Then the products of that object with the lifts are naturally the lifts one level up.

## Main definitions

* `LanglandsSatake.Window.Product.functorStep`

## Main results

* `LanglandsSatake.Window.Product.functorStep_naturality`
-/

noncomputable section

universe v u v' u'

open CategoryTheory

namespace LanglandsSatake.Window.Product

variable {S : ℕ → ℕ → Type u} [∀ a b, Category.{v} (S a b)] (W : Product S) {C : Type u'}
  [Category.{v'} C] {lev : C → ℕ} {L : ∀ a b, Below lev (b - a) ⥤ S a b}
  {L' : ∀ {a b : ℕ}, a ≤ b → (Below lev (b - a) ⥤ S a b)} (η : ∀ {a b : ℕ} (h : a ≤ b), L a b ≅ L' h)
  {Y : ∀ c, S c (c + 1)}
  (s : ∀ c, L' c.zero_le ⋙ (W.tensor 0 c (c + 1)).obj (Y c) ≅
    ObjectProperty.ιOfLE (fun _ h => Nat.le_trans h (Nat.sub_le_sub_right (Nat.le_succ c) 0)) ⋙
      L' (c + 1).zero_le)

/-- **The step of the transition** from an isomorphism of functors. -/
def functorStep (b : ℕ) (A : C) (hA : lev A ≤ b - 0) :
    W.prod (Y b) ((L 0 b).obj ⟨A, hA⟩) ≅
      (L 0 (b + 1)).obj ⟨A, Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_succ b) 0)⟩ :=
  W.wlIso (Y b) ((η b.zero_le).app ⟨A, hA⟩) ≪≫ (s b).app ⟨A, hA⟩ ≪≫
    ((η (b + 1).zero_le).app
      ⟨A, Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_succ b) 0)⟩).symm

/-- The step is natural. -/
theorem functorStep_naturality (b : ℕ) (A B : Below lev (b - 0)) (f : A ⟶ B) :
    W.wl (Y b) ((L 0 b).map f) ≫ (W.functorStep η s b B.1 B.2).hom =
      (W.functorStep η s b A.1 A.2).hom ≫ (L 0 (b + 1)).map (ObjectProperty.homMk f.hom) := by
  have h₁ := congrArg ((W.tensor 0 b (b + 1)).obj (Y b)).map ((η b.zero_le).hom.naturality f)
  have h₂ := (s b).hom.naturality f
  have h₃ := (η (b + 1).zero_le).inv.naturality ((ObjectProperty.ιOfLE
    (fun _ h => Nat.le_trans h (Nat.sub_le_sub_right (Nat.le_succ b) 0))).map f)
  rw [Functor.map_comp, Functor.map_comp] at h₁
  dsimp only [Functor.comp_map] at h₂
  simp only [functorStep, Iso.trans_hom, wlIso_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv,
    Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂]
  exact congrArg (fun x => _ ≫ _ ≫ x) h₃

end LanglandsSatake.Window.Product

end
