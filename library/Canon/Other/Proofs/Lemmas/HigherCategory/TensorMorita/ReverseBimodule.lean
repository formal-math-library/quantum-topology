import Canon.Other.Proofs.HigherCategory.BraidedMorita.TensorOpposite
import Canon.Other.Proofs.HigherCategory.TensorMorita.Bimodule
import Canon.Other.Proofs.Lemmas.Category.RightExactLinear
import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-!
# Bimodule categories with both tensor products reversed

A `C`-`D`-bimodule category is the same thing as a `Dᴹᵒᵖ`-`Cᴹᵒᵖ`-bimodule category with the two
actions exchanged, for arbitrary linear monoidal categories `C` and `D`. The direction from the
reversed one is also given for any linear structures on the opposites.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Definition 2.2.4.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v₁ v₂ v₃ u₁ u₂ u₃

section

attribute [local instance] monoidalOppositePreadditive monoidalOppositeLinear

variable {k : Type w} [CommRing k]

/-- Forgetting the monoidal opposite is right exact linear. -/
theorem isRightExactLinear_unmopFunctor (C : Type u₁) [Category.{v₁} C] [Preadditive C]
    [Linear k C] : IsRightExactLinear k (unmopFunctor C) :=
  have : (unmopFunctor C).IsEquivalence := (unmopEquiv C).isEquivalence_functor
  ⟨⟨rfl⟩, ⟨fun _ _ ↦ rfl⟩, inferInstance⟩

/-- Passing to the monoidal opposite is right exact linear. -/
theorem isRightExactLinear_mopFunctor (C : Type u₁) [Category.{v₁} C] [Preadditive C]
    [Linear k C] : IsRightExactLinear k (mopFunctor C) :=
  have : (mopFunctor C).IsEquivalence := (mopEquiv C).isEquivalence_functor
  ⟨⟨rfl⟩, ⟨fun _ _ ↦ rfl⟩, inferInstance⟩

/-- A pentagon of isomorphisms commutes backwards. -/
theorem flip_pentagon {E : Type*} [Category E] {a b a' b' b'' : E} {q : a ⟶ a'} {p : b ⟶ b''}
    {A : a ≅ b} {B : a' ≅ b'} {B' : b' ≅ b''} (h : A.hom ≫ p = q ≫ B.hom ≫ B'.hom) :
    A.inv ≫ q = p ≫ B'.inv ≫ B.inv := by
  rw [Iso.inv_comp_eq, reassoc_of% h]
  simp

/-- A commutative triangle of isomorphisms may be read backwards. -/
theorem flip_triangle {E : Type*} [Category E] {a b c : E} {q : a ⟶ c} {p : b ⟶ c}
    {A : a ≅ b} (h : A.hom ≫ p = q) : A.inv ≫ q = p := by
  rw [← h, Iso.inv_hom_id_assoc]

/-- A square with invertible verticals commutes backwards. -/
theorem flip_square {E : Type*} [Category E] {a b a' b' : E} {f : a ⟶ a'} {g : b ⟶ b'}
    {e : a ≅ b} {e' : a' ≅ b'} (h : f ≫ e'.hom = e.hom ≫ g) : g ≫ e'.inv = e.inv ≫ f := by
  rw [← cancel_mono e'.hom, Category.assoc, Category.assoc, h]
  simp

variable (k)
  (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  (M : Type u₃) [Category.{v₃} M] [Preadditive M] [Linear k M]

/-- A `C`-`D`-bimodule category as a `Dᴹᵒᵖ`-`Cᴹᵒᵖ`-bimodule category. -/
@[instance_reducible] def BimoduleCategory.mop [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [BimoduleCategory k C D M] :
    letI := MonoidalLeftAction.monoidalOppositeLeftAction D M
    letI := MonoidalRightAction.monoidalOppositeRightAction C M
    BimoduleCategory k Dᴹᵒᵖ Cᴹᵒᵖ M :=
  letI := MonoidalLeftAction.monoidalOppositeLeftAction D M
  letI := MonoidalRightAction.monoidalOppositeRightAction C M
  { left_actionLeft := fun d ↦ right_actionRight (k := k) (C := C) (M := M) d.unmop
    left_actionRight := fun m ↦
      ((isRightExactLinear_unmopFunctor D).comp (right_actionLeft (k := k) (C := C) m) :)
    right_actionRight := fun c ↦ left_actionLeft (k := k) (D := D) (M := M) c.unmop
    right_actionLeft := fun m ↦
      ((isRightExactLinear_unmopFunctor C).comp (left_actionRight (k := k) (D := D) m) :)
    middle := fun d m c ↦ (middle k c.unmop m d.unmop).symm
    middle_naturality_left := fun f m c ↦
      flip_square (middle_naturality_right (k := k) c.unmop m f.unmop)
    middle_naturality := fun d _ _ g c ↦
      flip_square (middle_naturality (k := k) c.unmop g d.unmop)
    middle_naturality_right := fun d m _ _ h ↦
      flip_square (middle_naturality_left (k := k) h.unmop m d.unmop)
    pentagon_left := fun d d' m c ↦
      flip_pentagon (B := (MonoidalRightAction.actionRight M d.unmop).mapIso
          (middle k c.unmop m d'.unmop))
        (B' := middle k c.unmop (m ⊙ᵣ d'.unmop) d.unmop)
        (pentagon_right (k := k) c.unmop m d'.unmop d.unmop)
    pentagon_right := fun d m c c' ↦
      flip_pentagon (B := middle k c'.unmop (c.unmop ⊙ₗ m) d.unmop)
        (B' := (MonoidalLeftAction.actionLeft M c'.unmop).mapIso (middle k c.unmop m d.unmop))
        (pentagon_left (k := k) c'.unmop c.unmop m d.unmop)
    triangle_left := fun m c ↦ (Iso.inv_comp_eq _).2 (triangle_right (k := k) c.unmop m).symm
    triangle_right := fun d m ↦ (Iso.inv_comp_eq _).2 (triangle_left (k := k) m d.unmop).symm }

/-- A `Dᴹᵒᵖ`-`Cᴹᵒᵖ`-bimodule category as a `C`-`D`-bimodule category. -/
@[instance_reducible] def BimoduleCategory.unmop [MonoidalLeftAction Dᴹᵒᵖ M]
    [MonoidalRightAction Cᴹᵒᵖ M] [BimoduleCategory k Dᴹᵒᵖ Cᴹᵒᵖ M] :
    letI := MonoidalLeftAction.leftActionOfMonoidalOppositeRightAction C M
    letI := MonoidalRightAction.rightActionOfMonoidalOppositeLeftAction D M
    BimoduleCategory k C D M :=
  letI := MonoidalLeftAction.leftActionOfMonoidalOppositeRightAction C M
  letI := MonoidalRightAction.rightActionOfMonoidalOppositeLeftAction D M
  { left_actionLeft := fun c ↦
      right_actionRight (k := k) (C := Dᴹᵒᵖ) (M := M) (MonoidalOpposite.mop c)
    left_actionRight := fun m ↦
      ((isRightExactLinear_mopFunctor C).comp (right_actionLeft (k := k) (C := Dᴹᵒᵖ) m) :)
    right_actionRight := fun d ↦
      left_actionLeft (k := k) (D := Cᴹᵒᵖ) (M := M) (MonoidalOpposite.mop d)
    right_actionLeft := fun m ↦
      ((isRightExactLinear_mopFunctor D).comp (left_actionRight (k := k) (D := Cᴹᵒᵖ) m) :)
    middle := fun c m d ↦ (middle k (MonoidalOpposite.mop d) m (MonoidalOpposite.mop c)).symm
    middle_naturality_left := fun f m d ↦
      flip_square (middle_naturality_right (k := k) (MonoidalOpposite.mop d) m f.mop)
    middle_naturality := fun c _ _ g d ↦
      flip_square (middle_naturality (k := k) (MonoidalOpposite.mop d) g (MonoidalOpposite.mop c))
    middle_naturality_right := fun c m _ _ h ↦
      flip_square (middle_naturality_left (k := k) h.mop m (MonoidalOpposite.mop c))
    pentagon_left := fun c c' m d ↦
      flip_pentagon (B := (MonoidalRightAction.actionRight M (MonoidalOpposite.mop c)).mapIso
          (middle k (MonoidalOpposite.mop d) m (MonoidalOpposite.mop c')))
        (B' := middle k (MonoidalOpposite.mop d) (m ⊙ᵣ MonoidalOpposite.mop c')
          (MonoidalOpposite.mop c))
        (pentagon_right (k := k) (MonoidalOpposite.mop d) m (MonoidalOpposite.mop c')
          (MonoidalOpposite.mop c))
    pentagon_right := fun c m d d' ↦
      flip_pentagon (B := middle k (MonoidalOpposite.mop d') (MonoidalOpposite.mop d ⊙ₗ m)
          (MonoidalOpposite.mop c))
        (B' := (MonoidalLeftAction.actionLeft M (MonoidalOpposite.mop d')).mapIso
          (middle k (MonoidalOpposite.mop d) m (MonoidalOpposite.mop c)))
        (pentagon_left (k := k) (MonoidalOpposite.mop d') (MonoidalOpposite.mop d) m
          (MonoidalOpposite.mop c))
    triangle_left := fun m d ↦
      (Iso.inv_comp_eq _).2 (triangle_right (k := k) (MonoidalOpposite.mop d) m).symm
    triangle_right := fun c m ↦
      (Iso.inv_comp_eq _).2 (triangle_left (k := k) m (MonoidalOpposite.mop c)).symm }

end

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction D N]
  [Preadditive Cᴹᵒᵖ] [Linear k Cᴹᵒᵖ] [Preadditive Dᴹᵒᵖ] [Linear k Dᴹᵒᵖ]

/-- A left action of `C` and a right action of `D` make a bimodule category when the reversed
actions do. -/
theorem nonempty_bimoduleCategory_of_reversed
    (B : letI := MonoidalLeftAction.monoidalOppositeLeftAction D N
      letI := MonoidalRightAction.monoidalOppositeRightAction C N
      BimoduleCategory k Dᴹᵒᵖ Cᴹᵒᵖ N)
    (h₁ : ∀ c : C, IsRightExactLinear k (MonoidalLeftAction.actionLeft N c))
    (h₂ : ∀ m : N, IsRightExactLinear k (MonoidalLeftAction.actionRight C m))
    (h₃ : ∀ d : D, IsRightExactLinear k (MonoidalRightAction.actionRight N d))
    (h₄ : ∀ m : N, IsRightExactLinear k (MonoidalRightAction.actionLeft D m)) :
    Nonempty (BimoduleCategory k C D N) := by
  let ψ (v : C) (m : N) (p : D) : v ⊙ₗ (m ⊙ᵣ p) ≅ (v ⊙ₗ m) ⊙ᵣ p :=
    B.middle (mop p) m (mop v)
  exact ⟨{
    left_actionLeft := h₁
    left_actionRight := h₂
    right_actionRight := h₃
    right_actionLeft := h₄
    middle := fun v m p ↦ (ψ v m p).symm
    middle_naturality_left := fun f m p ↦ by
      refine (cancel_mono (ψ _ m p).hom).1 ?_
      have h := B.middle_naturality_right (mop p) m f.mop
      change f ⊵ₗ (m ⊙ᵣ p) ≫ (ψ _ m p).hom = (ψ _ m p).hom ≫ (f ⊵ₗ m) ⊵ᵣ p at h
      simp [h]
    middle_naturality := fun v _ _ g p ↦ by
      refine (cancel_mono (ψ v _ p).hom).1 ?_
      have h := B.middle_naturality (mop p) g (mop v)
      change v ⊴ₗ (g ⊵ᵣ p) ≫ (ψ v _ p).hom = (ψ v _ p).hom ≫ (v ⊴ₗ g) ⊵ᵣ p at h
      simp [h]
    middle_naturality_right := fun v m _ _ g ↦ by
      refine (cancel_mono (ψ v m _).hom).1 ?_
      have h := B.middle_naturality_left g.mop m (mop v)
      change v ⊴ₗ (m ⊴ᵣ g) ≫ (ψ v m _).hom = (ψ v m _).hom ≫ (v ⊙ₗ m) ⊴ᵣ g at h
      simp [h]
    pentagon_left := fun v v' m p ↦ by
      have h := B.pentagon_right (mop p) m (mop v') (mop v)
      change (ψ (v ⊗ v') m p).hom ≫ (αₗ v v' m).hom ⊵ᵣ p =
        (αₗ v v' (m ⊙ᵣ p)).hom ≫ v ⊴ₗ (ψ v' m p).hom ≫ (ψ v (v' ⊙ₗ m) p).hom at h
      simp only [Iso.symm_hom, Iso.inv_comp_eq]
      rw [reassoc_of% h]
      simp
    pentagon_right := fun v m p p' ↦ by
      have h := B.pentagon_left (mop p') (mop p) m (mop v)
      change (ψ v m (p ⊗ p')).hom ≫ (αᵣ (v ⊙ₗ m) p p').hom =
        v ⊴ₗ (αᵣ m p p').hom ≫ (ψ v (m ⊙ᵣ p) p').hom ≫ (ψ v m p).hom ⊵ᵣ p' at h
      simp only [Iso.symm_hom, Iso.inv_comp_eq]
      rw [reassoc_of% h]
      simp
    triangle_left := fun m p ↦ by
      have h := B.triangle_right (mop p) m
      change (ψ (𝟙_ _) m p).hom ≫ (λₗ m).hom ⊵ᵣ p = (λₗ (m ⊙ᵣ p)).hom at h
      simp [← h]
    triangle_right := fun v m ↦ by
      have h := B.triangle_left m (mop v)
      change (ψ v m (𝟙_ _)).hom ≫ (ρᵣ (v ⊙ₗ m)).hom = v ⊴ₗ (ρᵣ m).hom at h
      simp [← h] }⟩

end Canon
