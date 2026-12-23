/-
The value of the word of a plane tree in its legs and in the morphisms at its leaves.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeWord
import Canon.Lemmas.StringNet.ListMap
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Properties of the value of a tree word

The value of the word of a plane tree is natural in the legs, depends on the morphisms at the
leaves only, and is linear in each of them.

## Main definitions

* `TreeShape.leaves`, `TreeShape.spikes`: the darts at the leaves and the first darts of the edges.
* `TreeShape.Paired`: every branch ends at the partner of the dart before it.

## Main results

* `TreeShape.listMap_value`: naturality in the legs.
* `TreeShape.value_congr`, `TreeShape.value_linear`: dependence on the leaves.
-/

universe w v u t

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous

namespace TreeShape

variable {ι : Type t} (s : ι → ι)

/-- The darts at the leaves of the word that starts at `i`, in their order. -/
def leaves : TreeShape → ι → List ι
  | nil, _ => []
  | leaf r, i => i :: r.leaves (s i)
  | spike a r, i => a.leaves (s i) ++ r.leaves (s (a.last s (s i)))

/-- The first darts of the edges of the tree, in their order. -/
def spikes : TreeShape → ι → List ι
  | nil, _ => []
  | leaf r, i => r.spikes (s i)
  | spike a r, i => i :: (a.spikes (s i) ++ r.spikes (s (a.last s (s i))))

/-- Every branch of the word that starts at `i` ends at the dart that `flip` pairs with the dart
before the branch. -/
def Paired (flip : ι → ι) : TreeShape → ι → Prop
  | nil, _ => True
  | leaf r, i => r.Paired flip (s i)
  | spike a r, i => a.Paired flip (s i) ∧ r.Paired flip (s (a.last s (s i))) ∧
      a.last s (s i) = flip i

/-- The leaves stand in the word in their order. -/
theorem leaves_append_sublist : ∀ (T : TreeShape) (n : ℕ) (i : ι),
    (T.leaves s i ++ List.iterate s (T.last s i) n).Sublist (List.iterate s i (T.len n))
  | nil, _, _ => List.Sublist.refl _
  | leaf r, n, i => (leaves_append_sublist r n (s i)).cons_cons i
  | spike a r, n, i => by
    refine List.Sublist.cons i (List.Sublist.trans ?_ (leaves_append_sublist a (r.len n + 1) (s i)))
    show ((a.leaves s (s i) ++ r.leaves s (s (a.last s (s i)))) ++ _).Sublist _
    rw [List.append_assoc]
    exact List.Sublist.append (List.Sublist.refl _) ((leaves_append_sublist r n _).cons _)

/-- The leaves of a word without repetitions are distinct. -/
theorem nodup_leaves (T : TreeShape) (i : ι) (h : (List.iterate s i (T.len 0)).Nodup) :
    (T.leaves s i).Nodup :=
  h.sublist ((List.sublist_append_left _ _).trans (T.leaves_append_sublist s 0 i))

/-- A leaf is a dart of the word. -/
theorem mem_word_of_mem_leaves (T : TreeShape) (i : ι) {x : ι} (h : x ∈ T.leaves s i) :
    x ∈ List.iterate s i (T.len 0) :=
  ((List.sublist_append_left _ _).trans (T.leaves_append_sublist s 0 i)).subset h

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (z : ι → Center C)

private theorem tensorHom_comp_whiskerLeft'' {X₁ Y₁ X₂ Y₂ Z₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (h : Y₂ ⟶ Z₂) : (f ⊗ₘ g) ≫ Y₁ ◁ h = f ⊗ₘ (g ≫ h) := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]

private theorem crossPair_whiskerLeft (b : Center C) {A A' W W' : C} (e : A ⊗ A' ⟶ 𝟙_ C)
    (h : W ⟶ W') : A ◁ b.1 ◁ A' ◁ h ≫ crossPair b e W' = crossPair b e W ≫ b.1 ◁ h := by
  dsimp only [crossPair]
  calc _ = 𝟙 _ ⊗≫ (((A ⊗ b.1) ◁ (A' ◁ h)) ≫ (b.2.β A).inv ▷ (A' ⊗ W')) ⊗≫
        b.1 ◁ e ▷ W' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (b.2.β A).inv ▷ (A' ⊗ W) ⊗≫ b.1 ◁ ((A ⊗ A') ◁ h ≫ e ▷ W') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      monoidal

/-- A morphism after the rest of the word enters the rest. -/
theorem value_comp_rest {A : ι → C} {v : ∀ i, A i ⟶ (z i).1} {e : ∀ i j, A i ⊗ A j ⟶ 𝟙_ C} :
    ∀ (T : TreeShape) (n : ℕ) (i : ι) {G G' : C}
      (g : listObj A (List.iterate s (T.last s i) n) ⟶ G) (h : G ⟶ G'),
    T.value s z v e n i (g ≫ h) = T.value s z v e n i g ≫ (T.block s z i).1 ◁ h
  | nil, n, i, G, G', g, h => by
    show (g ≫ h) ≫ (λ_ G').inv = (g ≫ (λ_ G).inv) ≫ 𝟙_ C ◁ h
    rw [id_whiskerLeft]
    simp
  | leaf r, n, i, G, G', g, h => by
    change listObj A (List.iterate s (r.last s (s i)) n) ⟶ G at g
    show (v i ⊗ₘ r.value s z v e n (s i) (g ≫ h)) ≫ _ =
      ((v i ⊗ₘ r.value s z v e n (s i) g) ≫ _) ≫ ((z i).1 ⊗ (r.block s z (s i)).1) ◁ h
    rw [value_comp_rest r n (s i) g h, ← tensorHom_comp_whiskerLeft'', Category.assoc,
      Category.assoc]
    congr 1
    monoidal
  | spike a r, n, i, G, G', g, h => by
    change listObj A (List.iterate s (r.last s (s (a.last s (s i)))) n) ⟶ G at g
    have h1 := value_comp_rest (v := v) (e := e) a (r.len n + 1) (s i)
      (A (a.last s (s i)) ◁ r.value s z v e n (s (a.last s (s i))) g)
      (A (a.last s (s i)) ◁ (r.block s z (s (a.last s (s i)))).1 ◁ h)
    have h2 := value_comp_rest (v := v) (e := e) r n (s (a.last s (s i))) g h
    show A i ◁ a.value s z v e (r.len n + 1) (s i)
        (A (a.last s (s i)) ◁ r.value s z v e n (s (a.last s (s i))) (g ≫ h)) ≫
        crossPair (a.block s z (s i)) (e i (a.last s (s i))) _ ≫ _ =
      (A i ◁ _ ≫ crossPair (a.block s z (s i)) (e i (a.last s (s i))) _ ≫ _) ≫
        ((a.block s z (s i)).1 ⊗ (r.block s z (s (a.last s (s i)))).1) ◁ h
    rw [h2, MonoidalCategory.whiskerLeft_comp]
    refine (congrArg (fun m => A i ◁ m ≫ _) h1).trans ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, reassoc_of%
      (crossPair_whiskerLeft (a.block s z (s i)) (e i (a.last s (s i)))
        ((r.block s z (s (a.last s (s i)))).1 ◁ h))]
    refine congrArg (_ ≫ ·) (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (_ ≫ ·) (associator_inv_naturality_right _ _ h)

section Natural

variable {B B' : ι → C} (u : ∀ i, B i ⟶ B' i) (v : ∀ i, B' i ⟶ (z i).1)
  (e : ∀ i j, B' i ⊗ B' j ⟶ 𝟙_ C)

private theorem crossPair_natural (b : Center C) {A A' A₂ A₂' W : C} (f : A ⟶ A₂)
    (f' : A' ⟶ A₂') (e : A₂ ⊗ A₂' ⟶ 𝟙_ C) :
    (f ⊗ₘ b.1 ◁ f' ▷ W) ≫ crossPair b e W = crossPair b ((f ⊗ₘ f') ≫ e) W := by
  have h : f ▷ b.1 ≫ (b.2.β A₂).inv = (b.2.β A).inv ≫ b.1 ◁ f := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, b.2.naturality]
  dsimp only [crossPair]
  calc _ = 𝟙 _ ⊗≫ ((f ▷ b.1) ▷ (A' ⊗ W) ≫ (A₂ ⊗ b.1) ◁ (f' ▷ W) ≫
        (b.2.β A₂).inv ▷ (A₂' ⊗ W)) ⊗≫ b.1 ◁ e ▷ W ⊗≫ 𝟙 _ := by
        rw [tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ (f ▷ b.1 ≫ (b.2.β A₂).inv) ▷ (A' ⊗ W) ⊗≫ b.1 ◁ A₂ ◁ f' ▷ W ⊗≫
        b.1 ◁ e ▷ W ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [h, tensorHom_def]
      monoidal

/-- The value is natural in the legs. -/
theorem listMap_value : ∀ (T : TreeShape) (n : ℕ) (i : ι) {G : C}
    (g : listObj B' (List.iterate s (T.last s i) n) ⟶ G),
    listMap u (List.iterate s i (T.len n)) ≫ T.value s z v e n i g =
      T.value s z (fun j => u j ≫ v j) (fun j l => (u j ⊗ₘ u l) ≫ e j l) n i
        (listMap u (List.iterate s (T.last s i) n) ≫ g)
  | nil, n, i, _, g => (Category.assoc _ _ _).symm
  | leaf r, n, i, G, g => by
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_))
    exact (tensorHom_comp_tensorHom _ _ _ _).trans
      (congrArg (_ ⊗ₘ ·) (listMap_value r n (s i) g))
  | spike a r, n, i, G, g => by
    change listObj B' (List.iterate s (r.last s (s (a.last s (s i)))) n) ⟶ G at g
    show (u i ⊗ₘ listMap u (List.iterate s (s i) (a.len (r.len n + 1)))) ≫
      (B' i ◁ a.value s z v e (r.len n + 1) (s i)
          (B' (a.last s (s i)) ◁ r.value s z v e n (s (a.last s (s i))) g) ≫
        crossPair (a.block s z (s i)) (e i (a.last s (s i))) _ ≫ _) =
      B i ◁ a.value s z _ _ (r.len n + 1) (s i)
          (B (a.last s (s i)) ◁ r.value s z _ _ n (s (a.last s (s i))) _) ≫
        crossPair (a.block s z (s i)) ((u i ⊗ₘ u (a.last s (s i))) ≫ e i (a.last s (s i))) _ ≫ _
    have hr := listMap_value r n (s (a.last s (s i))) g
    have hh : (u (a.last s (s i)) ⊗ₘ listMap u (List.iterate s (s (a.last s (s i))) (r.len n))) ≫
        B' (a.last s (s i)) ◁ r.value s z v e n (s (a.last s (s i))) g =
      B (a.last s (s i)) ◁ r.value s z (fun j => u j ≫ v j) (fun j l => (u j ⊗ₘ u l) ≫ e j l) n
          (s (a.last s (s i))) (listMap u (List.iterate s (r.last s (s (a.last s (s i)))) n) ≫ g) ≫
        u (a.last s (s i)) ▷ _ := by
      rw [tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hr, ← whisker_exchange]
    have ha := (listMap_value a (r.len n + 1) (s i)
        (B' (a.last s (s i)) ◁ r.value s z v e n (s (a.last s (s i))) g)).trans
      ((congrArg _ hh).trans (value_comp_rest s z (v := fun j => u j ≫ v j)
        (e := fun j l => (u j ⊗ₘ u l) ≫ e j l) a (r.len n + 1) (s i) _ _))
    rw [← Category.assoc, tensorHom_def, Category.assoc (u i ▷ _),
      ← MonoidalCategory.whiskerLeft_comp]
    refine (congrArg (fun m => (u i ▷ _ ≫ B' i ◁ m) ≫ _) ha).trans ?_
    rw [← whisker_exchange, MonoidalCategory.whiskerLeft_comp, ← crossPair_natural,
      tensorHom_def']
    simp only [Category.assoc]
    exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

end Natural

section Leaves

variable {B : ι → C} (e : ∀ i j, B i ⊗ B j ⟶ 𝟙_ C)

/-- The value depends on the morphisms at the leaves only. -/
theorem value_congr {v v' : ∀ i, B i ⟶ (z i).1} : ∀ (T : TreeShape) (n : ℕ) (i : ι)
    (_ : ∀ x ∈ T.leaves s i, v x = v' x) {G : C}
    (g : listObj B (List.iterate s (T.last s i) n) ⟶ G),
    T.value s z v e n i g = T.value s z v' e n i g
  | nil, _, _, _, _, _ => rfl
  | leaf r, n, i, h, G, g => by
    change listObj B (List.iterate s (r.last s (s i)) n) ⟶ G at g
    show (v i ⊗ₘ r.value s z v e n (s i) g) ≫ _ = (v' i ⊗ₘ r.value s z v' e n (s i) g) ≫ _
    rw [h i List.mem_cons_self,
      value_congr r n (s i) (fun x hx => h x (List.mem_cons_of_mem _ hx)) g]
  | spike a r, n, i, h, G, g => by
    change listObj B (List.iterate s (r.last s (s (a.last s (s i)))) n) ⟶ G at g
    show B i ◁ a.value s z v e (r.len n + 1) (s i) (B (a.last s (s i)) ◁ r.value s z v e n _ g) ≫ _ =
      B i ◁ a.value s z v' e (r.len n + 1) (s i) (B (a.last s (s i)) ◁ r.value s z v' e n _ g) ≫ _
    rw [value_congr r n _ (fun x hx => h x (List.mem_append_right _ hx)) g]
    exact congrArg (fun m => B i ◁ m ≫ _)
      (value_congr a (r.len n + 1) (s i) (fun x hx => h x (List.mem_append_left _ hx)) _)

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

private theorem value_rest_linear {v : ∀ i, B i ⟶ (z i).1} (a b : k) : ∀ (T : TreeShape) (n : ℕ)
    (i : ι) {G : C} (g g' : listObj B (List.iterate s (T.last s i) n) ⟶ G),
    T.value s z v e n i (a • g + b • g') =
      a • T.value s z v e n i g + b • T.value s z v e n i g'
  | nil, _, _, G, g, g' => by
    show (a • g + b • g') ≫ (λ_ G).inv = a • (g ≫ _) + b • (g' ≫ _)
    simp only [Preadditive.add_comp, Linear.smul_comp]
    rfl
  | leaf r, n, i, G, g, g' => by
    change listObj B (List.iterate s (r.last s (s i)) n) ⟶ G at g g'
    show (v i ⊗ₘ r.value s z v e n (s i) (a • g + b • g')) ≫ _ =
      a • ((v i ⊗ₘ r.value s z v e n (s i) g) ≫ _) + b • ((v i ⊗ₘ r.value s z v e n (s i) g') ≫ _)
    rw [value_rest_linear a b r n (s i) g g', tensorHom_def, tensorHom_def, tensorHom_def]
    simp only [MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul,
      Preadditive.comp_add, Linear.comp_smul]
    exact (Preadditive.add_comp _ _ _ _ _ _).trans
      (congrArg₂ (· + ·) (Linear.smul_comp _ _ _ _ _ _) (Linear.smul_comp _ _ _ _ _ _))
  | spike p r, n, i, G, g, g' => by
    change listObj B (List.iterate s (r.last s (s (p.last s (s i)))) n) ⟶ G at g g'
    show B i ◁ p.value s z v e (r.len n + 1) (s i) (B (p.last s (s i)) ◁ r.value s z v e n _ (a • g + b • g')) ≫ _ =
      a • (B i ◁ p.value s z v e (r.len n + 1) (s i) (B (p.last s (s i)) ◁ r.value s z v e n _ g) ≫ _) +
        b • (B i ◁ p.value s z v e (r.len n + 1) (s i) (B (p.last s (s i)) ◁ r.value s z v e n _ g') ≫ _)
    rw [value_rest_linear a b r n _ g g', MonoidalPreadditive.whiskerLeft_add,
      MonoidalLinear.whiskerLeft_smul, MonoidalLinear.whiskerLeft_smul]
    refine (congrArg (fun m => B i ◁ m ≫ _)
      (value_rest_linear a b p (r.len n + 1) (s i) _ _)).trans ?_
    simp only [MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul]
    exact (Preadditive.add_comp _ _ _ _ _ _).trans
      (congrArg₂ (· + ·) (Linear.smul_comp _ _ _ _ _ _) (Linear.smul_comp _ _ _ _ _ _))

/-- The value is linear in the morphism at each leaf. -/
theorem value_linear {v v₁ v₂ : ∀ i, B i ⟶ (z i).1} (a b : k) (x : ι)
    (h₁ : ∀ y, y ≠ x → v₁ y = v y) (h₂ : ∀ y, y ≠ x → v₂ y = v y)
    (hx : v x = a • v₁ x + b • v₂ x) : ∀ (T : TreeShape) (n : ℕ) (i : ι)
    (_ : (T.leaves s i).Nodup) (_ : x ∈ T.leaves s i) {G : C}
    (g : listObj B (List.iterate s (T.last s i) n) ⟶ G),
    T.value s z v e n i g = a • T.value s z v₁ e n i g + b • T.value s z v₂ e n i g
  | nil, _, _, _, hm, _, _ => absurd hm List.not_mem_nil
  | leaf r, n, i, hn, hm, G, g => by
    change listObj B (List.iterate s (r.last s (s i)) n) ⟶ G at g
    show (v i ⊗ₘ r.value s z v e n (s i) g) ≫ _ =
      a • ((v₁ i ⊗ₘ r.value s z v₁ e n (s i) g) ≫ _) +
        b • ((v₂ i ⊗ₘ r.value s z v₂ e n (s i) g) ≫ _)
    obtain ⟨hi, hr⟩ := List.nodup_cons.1 hn
    rcases List.mem_cons.1 hm with rfl | hm
    · rw [value_congr s z e r n (s x) (v := v₁) (v' := v)
          (fun y hy => h₁ y fun h => hi (h ▸ hy)) g,
        value_congr s z e r n (s x) (v := v₂) (v' := v)
          (fun y hy => h₂ y fun h => hi (h ▸ hy)) g, hx]
      simp only [tensorHom_def, MonoidalPreadditive.add_whiskerRight,
        MonoidalLinear.smul_whiskerRight, Preadditive.add_comp, Linear.smul_comp]
      exact (Preadditive.add_comp _ _ _ _ _ _).trans
        (congrArg₂ (· + ·) (Linear.smul_comp _ _ _ _ _ _) (Linear.smul_comp _ _ _ _ _ _))
    · have hne : i ≠ x := fun h => hi (h ▸ hm)
      rw [value_linear a b x h₁ h₂ hx r n (s i) hr hm g, h₁ i hne, h₂ i hne]
      simp only [tensorHom_def, MonoidalPreadditive.whiskerLeft_add,
        MonoidalLinear.whiskerLeft_smul, Preadditive.comp_add, Linear.comp_smul]
      exact (Preadditive.add_comp _ _ _ _ _ _).trans
        (congrArg₂ (· + ·) (Linear.smul_comp _ _ _ _ _ _) (Linear.smul_comp _ _ _ _ _ _))
  | spike p r, n, i, hn, hm, G, g => by
    change listObj B (List.iterate s (r.last s (s (p.last s (s i)))) n) ⟶ G at g
    show B i ◁ p.value s z v e (r.len n + 1) (s i)
        (B (p.last s (s i)) ◁ r.value s z v e n _ g) ≫ _ =
      a • (B i ◁ p.value s z v₁ e (r.len n + 1) (s i)
          (B (p.last s (s i)) ◁ r.value s z v₁ e n _ g) ≫ _) +
        b • (B i ◁ p.value s z v₂ e (r.len n + 1) (s i)
          (B (p.last s (s i)) ◁ r.value s z v₂ e n _ g) ≫ _)
    obtain ⟨hp, hr, hd⟩ := List.nodup_append'.1 hn
    rcases List.mem_append.1 hm with hm | hm
    · rw [value_congr s z e r n _ (v := v₁) (v' := v)
          (fun y hy => h₁ y fun h => hd hm (h ▸ hy)) g,
        value_congr s z e r n _ (v := v₂) (v' := v)
          (fun y hy => h₂ y fun h => hd hm (h ▸ hy)) g]
      refine (congrArg (fun m => B i ◁ m ≫ _)
        (value_linear a b x h₁ h₂ hx p (r.len n + 1) (s i) hp hm _)).trans ?_
      simp only [MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul]
      exact (Preadditive.add_comp _ _ _ _ _ _).trans
        (congrArg₂ (· + ·) (Linear.smul_comp _ _ _ _ _ _) (Linear.smul_comp _ _ _ _ _ _))
    · rw [value_linear a b x h₁ h₂ hx r n _ hr hm g, MonoidalPreadditive.whiskerLeft_add,
        MonoidalLinear.whiskerLeft_smul, MonoidalLinear.whiskerLeft_smul]
      refine (congrArg (fun m => B i ◁ m ≫ _)
        ((value_rest_linear s z e a b p (r.len n + 1) (s i) _ _).trans
          (congrArg₂ (fun m₁ m₂ => a • m₁ + b • m₂)
            (value_congr s z e p (r.len n + 1) (s i) (v := v) (v' := v₁)
              (fun y hy => (h₁ y fun h => hd hy (h ▸ hm)).symm) _)
            (value_congr s z e p (r.len n + 1) (s i) (v := v) (v' := v₂)
              (fun y hy => (h₂ y fun h => hd hy (h ▸ hm)).symm) _)))).trans ?_
      simp only [MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul]
      exact (Preadditive.add_comp _ _ _ _ _ _).trans
        (congrArg₂ (· + ·) (Linear.smul_comp _ _ _ _ _ _) (Linear.smul_comp _ _ _ _ _ _))

end Leaves

end TreeShape

end ShortProofs.TuraevViroExtended
