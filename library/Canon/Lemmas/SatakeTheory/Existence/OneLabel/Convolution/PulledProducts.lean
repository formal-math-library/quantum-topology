import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Products of pullbacks

Let monoidal categories over the objects of a category have monoidal pullbacks that compose up to
coherent isomorphisms.  A map from the product of two pullbacks to a third one can be pulled back
again.  This is functorial and keeps products of three factors.

## Main definitions and results

* `SatakeTheory.PullbackComp`: the isomorphisms.
* `SatakeTheory.PullbackComp.pullHom`, `SatakeTheory.PullbackComp.pullMul`: the pullbacks of a map and
  of a product.
* `SatakeTheory.PullbackComp.pullMul_assoc`, `SatakeTheory.PullbackComp.assoc_of_pullMul`:
  associativity.
-/

universe v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.Monoidal

noncomputable section

namespace SatakeTheory

variable {ℬ : Type u₁} [Category.{v₁} ℬ] {𝒞 : ℬ → Type u₂} [∀ X, Category.{v₂} (𝒞 X)]
  [∀ X, MonoidalCategory (𝒞 X)]

/-- Coherent monoidal isomorphisms between the pullbacks along composites. -/
structure PullbackComp (pull : ∀ {X Y : ℬ}, (X ⟶ Y) → 𝒞 Y ⥤ 𝒞 X)
    [∀ {X Y : ℬ} (f : X ⟶ Y), (pull f).Monoidal] where
  /-- The isomorphisms. -/
  iso {X Y Z : ℬ} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h) (A : 𝒞 Z) :
    (pull f).obj ((pull g).obj A) ≅ (pull h).obj A
  naturality {X Y Z : ℬ} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h) {A B : 𝒞 Z}
    (a : A ⟶ B) :
    (pull f).map ((pull g).map a) ≫ (iso w B).hom = (iso w A).hom ≫ (pull h).map a
  map_μ {X Y Z : ℬ} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h) (A B : 𝒞 Z) :
    μ (pull f) _ _ ≫ (pull f).map (μ (pull g) A B) ≫ (iso w (A ⊗ B)).hom =
      ((iso w A).hom ⊗ₘ (iso w B).hom) ≫ μ (pull h) A B
  iso_iso {W X Y Z : ℬ} {e : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} {e' : W ⟶ Y} {i : W ⟶ Z}
    (w : f ≫ g = h) (w' : e ≫ h = i) (w₁ : e ≫ f = e') (w₂ : e' ≫ g = i) (A : 𝒞 Z) :
    (pull e).map (iso w A).hom ≫ (iso w' A).hom = (iso w₁ ((pull g).obj A)).hom ≫ (iso w₂ A).hom

namespace PullbackComp

attribute [reassoc] naturality map_μ

variable {pull : ∀ {X Y : ℬ}, (X ⟶ Y) → 𝒞 Y ⥤ 𝒞 X}
    [∀ {X Y : ℬ} (f : X ⟶ Y), (pull f).Monoidal] (κ : PullbackComp pull)
    {X X' X'' Y Y₁ Y₂ Y₃ Z Z' : ℬ} {φ : X' ⟶ X} {ψ : X'' ⟶ X'} {χ : X'' ⟶ X}

/-- The isomorphisms of threefold composites, with an inverse. -/
@[reassoc]
theorem map_inv_iso {e : X'' ⟶ X'} {f : X' ⟶ X} {g : X ⟶ Y} {h : X' ⟶ Y} {e' : X'' ⟶ X}
    {i : X'' ⟶ Y} (w : f ≫ g = h) (w' : e ≫ h = i) (w₁ : e ≫ f = e') (w₂ : e' ≫ g = i) (A : 𝒞 Y) :
    (pull e).map (κ.iso w A).inv ≫ (κ.iso w₁ ((pull g).obj A)).hom =
      (κ.iso w' A).hom ≫ (κ.iso w₂ A).inv := by
  rw [Iso.eq_comp_inv, Category.assoc, ← κ.iso_iso w w' w₁ w₂, ← Functor.map_comp_assoc,
    Iso.inv_hom_id, Functor.map_id, Category.id_comp]

section Hom

variable {f : X ⟶ Y} {g : X ⟶ Z} {h : X ⟶ Z'} {f' : X' ⟶ Y} {g' : X' ⟶ Z}
  {h' : X' ⟶ Z'} {f'' : X'' ⟶ Y} {g'' : X'' ⟶ Z} {A : 𝒞 Y} {B : 𝒞 Z} {C : 𝒞 Z'}
  (w : φ ≫ f = f') (w' : φ ≫ g = g') (w'' : φ ≫ h = h')

/-- The pullback of a map between two pullbacks. -/
def pullHom (x : (pull f).obj A ⟶ (pull g).obj B) : (pull f').obj A ⟶ (pull g').obj B :=
  (κ.iso w A).inv ≫ (pull φ).map x ≫ (κ.iso w' B).hom

instance isIso_pullHom (x : (pull f).obj A ⟶ (pull g).obj B) [IsIso x] :
    IsIso (κ.pullHom w w' x) := by
  unfold pullHom
  infer_instance

/-- Pullback keeps identities. -/
@[simp]
theorem pullHom_id : κ.pullHom w w (𝟙 ((pull f).obj A)) = 𝟙 _ := by
  simp [pullHom]

/-- Pullback keeps composites. -/
@[reassoc]
theorem pullHom_comp (x : (pull f).obj A ⟶ (pull g).obj B) (y : (pull g).obj B ⟶ (pull h).obj C) :
    κ.pullHom w w' x ≫ κ.pullHom w' w'' y = κ.pullHom w w'' (x ≫ y) := by
  simp [pullHom]

/-- The pullback of a map that is pulled back. -/
theorem pullHom_map {A' : 𝒞 Y} (a : A ⟶ A') :
    κ.pullHom w w ((pull f).map a) = (pull f').map a := by
  simp [pullHom, κ.naturality]

/-- Pullback of maps is functorial. -/
theorem pullHom_pullHom (v : ψ ≫ f' = f'') (v' : ψ ≫ g' = g'') (u : ψ ≫ φ = χ) (s : χ ≫ f = f'')
    (s' : χ ≫ g = g'') (x : (pull f).obj A ⟶ (pull g).obj B) :
    κ.pullHom v v' (κ.pullHom w w' x) = κ.pullHom s s' x := by
  simp only [pullHom, Functor.map_comp, Category.assoc, κ.iso_iso w' v' u s' B,
    κ.naturality_assoc u x, Iso.inv_comp_eq, κ.map_inv_iso_assoc w v u s]

end Hom

section Product

variable {f : X ⟶ Y₁} {g : X ⟶ Y₂} {h : X ⟶ Y₃} {f' : X' ⟶ Y₁} {g' : X' ⟶ Y₂} {h' : X' ⟶ Y₃}
  {f'' : X'' ⟶ Y₁} {g'' : X'' ⟶ Y₂} {h'' : X'' ⟶ Y₃} {A : 𝒞 Y₁} {B : 𝒞 Y₂} {C : 𝒞 Y₃}
  (w₁ : φ ≫ f = f') (w₂ : φ ≫ g = g') (w₃ : φ ≫ h = h')

/-- The pullback of a map from the product of two pullbacks. -/
def pullMul (x : (pull f).obj A ⊗ (pull g).obj B ⟶ (pull h).obj C) :
    (pull f').obj A ⊗ (pull g').obj B ⟶ (pull h').obj C :=
  ((κ.iso w₁ A).inv ⊗ₘ (κ.iso w₂ B).inv) ≫ μ (pull φ) _ _ ≫ (pull φ).map x ≫ (κ.iso w₃ C).hom

/-- Pulled back products are functorial. -/
theorem pullMul_pullMul (v₁ : ψ ≫ f' = f'') (v₂ : ψ ≫ g' = g'') (v₃ : ψ ≫ h' = h'')
    (u : ψ ≫ φ = χ) (s₁ : χ ≫ f = f'') (s₂ : χ ≫ g = g'') (s₃ : χ ≫ h = h'')
    (x : (pull f).obj A ⊗ (pull g).obj B ⟶ (pull h).obj C) :
    κ.pullMul v₁ v₂ v₃ (κ.pullMul w₁ w₂ w₃ x) = κ.pullMul s₁ s₂ s₃ x := by
  simp only [pullMul, Functor.map_comp, Category.assoc, κ.iso_iso w₃ v₃ u s₃ C,
    κ.naturality_assoc u x]
  rw [← μ_natural_assoc, κ.map_μ_assoc u]
  simp only [tensorHom_comp_tensorHom_assoc, κ.map_inv_iso w₁ v₁ u s₁, κ.map_inv_iso w₂ v₂ u s₂,
    Iso.inv_hom_id_assoc]

/-- Products between maps. -/
theorem pullHom_comp_pullMul {Z₁ Z₂ Z₃ : ℬ} {l : X ⟶ Z₁} {m : X ⟶ Z₂} {n : X ⟶ Z₃} {l' : X' ⟶ Z₁}
    {m' : X' ⟶ Z₂} {n' : X' ⟶ Z₃} {A' : 𝒞 Z₁} {B' : 𝒞 Z₂} {C' : 𝒞 Z₃} (t₁ : φ ≫ l = l')
    (t₂ : φ ≫ m = m') (t₃ : φ ≫ n = n') (a : (pull l).obj A' ⟶ (pull f).obj A)
    (b : (pull m).obj B' ⟶ (pull g).obj B) (c : (pull h).obj C ⟶ (pull n).obj C')
    (x : (pull f).obj A ⊗ (pull g).obj B ⟶ (pull h).obj C) :
    κ.pullMul t₁ t₂ t₃ ((a ⊗ₘ b) ≫ x ≫ c) =
      (κ.pullHom t₁ w₁ a ⊗ₘ κ.pullHom t₂ w₂ b) ≫ κ.pullMul w₁ w₂ w₃ x ≫ κ.pullHom w₃ t₃ c := by
  simp only [pullMul, pullHom, Functor.map_comp, Category.assoc, ← μ_natural_assoc,
    tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The pullback of a product followed by a map. -/
theorem pullMul_comp {l : X ⟶ Z} {l' : X' ⟶ Z} {D : 𝒞 Z} (t : φ ≫ l = l')
    (x : (pull f).obj A ⊗ (pull g).obj B ⟶ (pull h).obj C) (c : (pull h).obj C ⟶ (pull l).obj D) :
    κ.pullMul w₁ w₂ t (x ≫ c) = κ.pullMul w₁ w₂ w₃ x ≫ κ.pullHom w₃ t c := by
  simpa using κ.pullHom_comp_pullMul w₁ w₂ w₃ w₁ w₂ t (𝟙 _) (𝟙 _) c x

/-- The pullback of a product of maps followed by a product. -/
theorem tensor_comp_pullMul {l : X ⟶ Z} {l' : X' ⟶ Z} {m : X ⟶ Z'} {m' : X' ⟶ Z'} {D : 𝒞 Z}
    {E : 𝒞 Z'} (t : φ ≫ l = l') (t' : φ ≫ m = m') (a : (pull l).obj D ⟶ (pull f).obj A)
    (b : (pull m).obj E ⟶ (pull g).obj B) (x : (pull f).obj A ⊗ (pull g).obj B ⟶ (pull h).obj C) :
    κ.pullMul t t' w₃ ((a ⊗ₘ b) ≫ x) =
      (κ.pullHom t w₁ a ⊗ₘ κ.pullHom t' w₂ b) ≫ κ.pullMul w₁ w₂ w₃ x := by
  simpa using κ.pullHom_comp_pullMul w₁ w₂ w₃ t t' w₃ a b (𝟙 _) x

/-- The pullbacks of a product along the two ways of a square. -/
theorem pullMul_square {T S : ℬ} {ψ : T ⟶ X'} {φ' : S ⟶ X} {ψ' : T ⟶ S} {f'' : T ⟶ Y₁}
    {g'' : T ⟶ Y₂} {h'' : T ⟶ Y₃} {l : S ⟶ Y₁} {m : S ⟶ Y₂} {n : S ⟶ Y₃}
    (v₁ : ψ ≫ f' = f'') (v₂ : ψ ≫ g' = g'') (v₃ : ψ ≫ h' = h'') (t₁ : φ' ≫ f = l)
    (t₂ : φ' ≫ g = m) (t₃ : φ' ≫ h = n) (s₁ : ψ' ≫ l = f'') (s₂ : ψ' ≫ m = g'')
    (s₃ : ψ' ≫ n = h'') (u : ψ ≫ φ = ψ' ≫ φ')
    (x : (pull f).obj A ⊗ (pull g).obj B ⟶ (pull h).obj C) :
    κ.pullMul v₁ v₂ v₃ (κ.pullMul w₁ w₂ w₃ x) = κ.pullMul s₁ s₂ s₃ (κ.pullMul t₁ t₂ t₃ x) := by
  subst w₁ w₂ w₃ v₁ v₂ v₃ t₁ t₂ t₃
  exact (κ.pullMul_pullMul _ _ _ _ _ _ rfl (Category.assoc _ _ _) (Category.assoc _ _ _)
    (Category.assoc _ _ _) x).trans (κ.pullMul_pullMul _ _ _ _ _ _ u.symm _ _ _ x).symm

/-- Pullback of products is injective where that of maps is. -/
theorem injective_pullMul (hφ : Function.Injective
      ((pull φ).map : ((pull f).obj A ⊗ (pull g).obj B ⟶ (pull h).obj C) → _)) :
    Function.Injective (κ.pullMul w₁ w₂ w₃ (A := A) (B := B) (C := C)) := fun x y h => hφ (by
  simp only [pullMul] at h
  rwa [cancel_epi, cancel_epi, cancel_mono] at h)

/-- Pullback of products is bijective where that of maps is. -/
theorem bijective_pullMul (hφ : Function.Bijective
      ((pull φ).map : ((pull f).obj A ⊗ (pull g).obj B ⟶ (pull h).obj C) → _)) :
    Function.Bijective (κ.pullMul w₁ w₂ w₃ (A := A) (B := B) (C := C)) := by
  refine ⟨κ.injective_pullMul w₁ w₂ w₃ hφ.1, fun y => ?_⟩
  obtain ⟨x, hx⟩ := hφ.2 (Functor.OplaxMonoidal.δ (pull φ) _ _ ≫
    ((κ.iso w₁ A).hom ⊗ₘ (κ.iso w₂ B).hom) ≫ y ≫ (κ.iso w₃ C).inv)
  refine ⟨x, ?_⟩
  simp only [pullMul, hx, Category.assoc, Iso.inv_hom_id, Category.comp_id, μ_δ_assoc,
    tensorHom_comp_tensorHom_assoc, id_tensorHom_id, Category.id_comp]

end Product

section Triple

variable {Y₁₂ Y₂₃ : ℬ} {f₁ : X ⟶ Y₁} {f₂ : X ⟶ Y₂} {f₃ : X ⟶ Y₃} {f₁₂ : X ⟶ Y₁₂} {f₂₃ : X ⟶ Y₂₃}
  {h : X ⟶ Z} {g₁ : X' ⟶ Y₁} {g₂ : X' ⟶ Y₂} {g₃ : X' ⟶ Y₃} {g₁₂ : X' ⟶ Y₁₂} {g₂₃ : X' ⟶ Y₂₃}
  {h' : X' ⟶ Z} {A : 𝒞 Y₁} {B : 𝒞 Y₂} {D : 𝒞 Y₃} {P : 𝒞 Y₁₂} {Q : 𝒞 Y₂₃} {R : 𝒞 Z}
  (w₁ : φ ≫ f₁ = g₁) (w₂ : φ ≫ f₂ = g₂) (w₃ : φ ≫ f₃ = g₃) (w₁₂ : φ ≫ f₁₂ = g₁₂)
  (w₂₃ : φ ≫ f₂₃ = g₂₃) (w : φ ≫ h = h')

/-- The pullback of a map from the product of three pullbacks. -/
def pullTriple (x : ((pull f₁).obj A ⊗ (pull f₂).obj B) ⊗ (pull f₃).obj D ⟶ (pull h).obj R) :
    ((pull g₁).obj A ⊗ (pull g₂).obj B) ⊗ (pull g₃).obj D ⟶ (pull h').obj R :=
  (((κ.iso w₁ A).inv ⊗ₘ (κ.iso w₂ B).inv) ⊗ₘ (κ.iso w₃ D).inv) ≫
    μ (pull φ) _ _ ▷ _ ≫ μ (pull φ) _ _ ≫ (pull φ).map x ≫ (κ.iso w R).hom

/-- The pullback of a product of three that is followed by a map. -/
theorem pullTriple_comp_map {R' : 𝒞 Z} (a : R ⟶ R')
    (x : ((pull f₁).obj A ⊗ (pull f₂).obj B) ⊗ (pull f₃).obj D ⟶ (pull h).obj R) :
    κ.pullTriple w₁ w₂ w₃ w (x ≫ (pull h).map a) = κ.pullTriple w₁ w₂ w₃ w x ≫ (pull h').map a := by
  simp [pullTriple, κ.naturality]

/-- The pullback of a product of three that begins with the first two. -/
theorem pullTriple_left (x : (pull f₁).obj A ⊗ (pull f₂).obj B ⟶ (pull f₁₂).obj P)
    (y : (pull f₁₂).obj P ⊗ (pull f₃).obj D ⟶ (pull h).obj R) :
    κ.pullTriple w₁ w₂ w₃ w (x ▷ _ ≫ y) =
      κ.pullMul w₁ w₂ w₁₂ x ▷ _ ≫ κ.pullMul w₁₂ w₃ w y := by
  simp only [pullTriple, pullMul, Functor.map_comp, Category.assoc, ← tensorHom_id,
    ← μ_natural_assoc, tensorHom_comp_tensorHom_assoc, Functor.map_id, Category.comp_id,
    Category.id_comp, Iso.hom_inv_id]

/-- The pullback of a product of three that begins with the last two. -/
theorem pullTriple_right (x : (pull f₂).obj B ⊗ (pull f₃).obj D ⟶ (pull f₂₃).obj Q)
    (y : (pull f₁).obj A ⊗ (pull f₂₃).obj Q ⟶ (pull h).obj R) :
    κ.pullTriple w₁ w₂ w₃ w ((α_ _ _ _).hom ≫ _ ◁ x ≫ y) =
      (α_ _ _ _).hom ≫ _ ◁ κ.pullMul w₂ w₃ w₂₃ x ≫ κ.pullMul w₁ w₂₃ w y := by
  simp only [pullTriple, pullMul, Functor.map_comp, Category.assoc]
  rw [associativity_assoc]
  simp only [← id_tensorHom, ← μ_natural_assoc, tensorHom_comp_tensorHom_assoc, Functor.map_id,
    Category.comp_id, Category.id_comp, Iso.hom_inv_id, associator_naturality_assoc, Category.assoc]

variable (hφ : Function.Injective ((pull φ).map :
  (((pull f₁).obj A ⊗ (pull f₂).obj B) ⊗ (pull f₃).obj D ⟶ (pull h).obj R) → _))

include hφ in
/-- Pullback of products of three is injective where that of maps is. -/
theorem injective_pullTriple : Function.Injective
    (κ.pullTriple w₁ w₂ w₃ w (A := A) (B := B) (D := D) (R := R)) := fun x y e => hφ (by
  simp only [pullTriple] at e
  rwa [cancel_epi, cancel_epi, cancel_epi, cancel_mono] at e)

variable {x : (pull f₁).obj A ⊗ (pull f₂).obj B ⟶ (pull f₁₂).obj P}
  {y : (pull f₁₂).obj P ⊗ (pull f₃).obj D ⟶ (pull h).obj R}
  {x' : (pull f₂).obj B ⊗ (pull f₃).obj D ⟶ (pull f₂₃).obj Q}
  {y' : (pull f₁).obj A ⊗ (pull f₂₃).obj Q ⟶ (pull h).obj R}

/-- **Pullback keeps associative products.** -/
theorem pullMul_assoc (e : x ▷ _ ≫ y = (α_ _ _ _).hom ≫ _ ◁ x' ≫ y') :
    κ.pullMul w₁ w₂ w₁₂ x ▷ _ ≫ κ.pullMul w₁₂ w₃ w y =
      (α_ _ _ _).hom ≫ _ ◁ κ.pullMul w₂ w₃ w₂₃ x' ≫ κ.pullMul w₁ w₂₃ w y' := by
  rw [← pullTriple_left, ← pullTriple_right, e]

include hφ in
/-- **Faithful pullback sees whether products are associative.** -/
theorem assoc_of_pullMul (e : κ.pullMul w₁ w₂ w₁₂ x ▷ _ ≫ κ.pullMul w₁₂ w₃ w y =
      (α_ _ _ _).hom ≫ _ ◁ κ.pullMul w₂ w₃ w₂₃ x' ≫ κ.pullMul w₁ w₂₃ w y') :
    x ▷ _ ≫ y = (α_ _ _ _).hom ≫ _ ◁ x' ≫ y' := by
  rw [← pullTriple_left, ← pullTriple_right] at e
  exact κ.injective_pullTriple w₁ w₂ w₃ w hφ e

end Triple

end PullbackComp

end SatakeTheory

end
