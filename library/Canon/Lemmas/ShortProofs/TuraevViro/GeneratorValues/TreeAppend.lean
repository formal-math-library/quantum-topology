/-
Plane trees joined at their roots.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorTransport
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeValue

/-!
# Plane trees joined at their roots

The word of two plane trees joined at their roots is the word of the first followed by the word
of the second, and its value is that of the first beside that of the second.

## Main definitions

* `TreeShape.append`: the joined shape.
* `TreeShape.appendIso`: the products of the colours of the leaves.

## Main results

* `TreeShape.appendIso_map`: the isomorphism along a map of darts.
* `TreeShape.value_append_shape`: the value of the joined shape.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous

namespace TreeShape

/-- The shape with the branches of `T` before those of `T'`. -/
protected def append : TreeShape → TreeShape → TreeShape
  | nil, T' => T'
  | leaf r, T' => leaf (r.append T')
  | spike a r, T' => spike a (r.append T')

theorem len_append : ∀ (T T' : TreeShape) (n : ℕ), (T.append T').len n = T.len (T'.len n)
  | nil, _, _ => rfl
  | leaf r, T', n => congrArg (· + 1) (len_append r T' n)
  | spike a r, T', n => congrArg (fun m => a.len (m + 1) + 1) (len_append r T' n)

variable {ι : Type t} (s : ι → ι)

theorem last_append : ∀ (T T' : TreeShape) (i : ι),
    (T.append T').last s i = T'.last s (T.last s i)
  | nil, _, _ => rfl
  | leaf r, T', i => last_append r T' (s i)
  | spike a r, T', i => last_append r T' (s (a.last s (s i)))

/-- The leaves of the joined shape. -/
theorem leaves_append : ∀ (T T' : TreeShape) (i : ι),
    (T.append T').leaves s i = T.leaves s i ++ T'.leaves s (T.last s i)
  | nil, _, _ => rfl
  | leaf r, T', i => congrArg (List.cons i) (leaves_append r T' (s i))
  | spike a r, T', i => (congrArg (a.leaves s (s i) ++ ·)
      (leaves_append r T' (s (a.last s (s i))))).trans (List.append_assoc _ _ _).symm

/-- The first darts of the edges of the joined shape. -/
theorem spikes_append : ∀ (T T' : TreeShape) (i : ι),
    (T.append T').spikes s i = T.spikes s i ++ T'.spikes s (T.last s i)
  | nil, _, _ => rfl
  | leaf r, T', i => spikes_append r T' (s i)
  | spike a r, T', i => congrArg (List.cons i) ((congrArg (a.spikes s (s i) ++ ·)
      (spikes_append r T' (s (a.last s (s i))))).trans (List.append_assoc _ _ _).symm)

/-- The joined shape closes up when both shapes do. -/
theorem paired_append (flip : ι → ι) : ∀ (T T' : TreeShape) (i : ι),
    (T.append T').Paired s flip i ↔ T.Paired s flip i ∧ T'.Paired s flip (T.last s i)
  | nil, _, _ => ⟨fun h => ⟨trivial, h⟩, And.right⟩
  | leaf r, T', i => paired_append flip r T' (s i)
  | spike _ r, T', _ =>
    ⟨fun ⟨ha, hr, hl⟩ => ⟨⟨ha, ((paired_append flip r T' _).1 hr).1, hl⟩,
        ((paired_append flip r T' _).1 hr).2⟩,
      fun ⟨⟨ha, hr, hl⟩, hT⟩ => ⟨ha, (paired_append flip r T' _).2 ⟨hr, hT⟩, hl⟩⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (z : ι → Center C)

/-- The product of the colours of the joined shape is that of the two shapes. -/
def appendIso : ∀ (T T' : TreeShape) (i : ι),
    (T.append T').block s z i ≅ T.block s z i ⊗ T'.block s z (T.last s i)
  | nil, _, _ => (λ_ _).symm
  | leaf r, T', i => whiskerLeftIso (z i) (appendIso r T' (s i)) ≪≫ (α_ _ _ _).symm
  | spike a r, T', i =>
    whiskerLeftIso (a.block s z (s i)) (appendIso r T' (s (a.last s (s i)))) ≪≫ (α_ _ _ _).symm

/-- The isomorphism is carried along a map of darts. -/
theorem appendIso_map {ι' : Type t} (s' : ι' → ι') (j : ι → ι') (z' : ι' → Center C) :
    ∀ (T T' : TreeShape) (n : ℕ) {i : ι} {i' : ι'}
      (_ : ∀ m < (T.append T').len n, j (s^[m] i) = s'^[m] i')
      (e₁ : (T.append T').block s (z' ∘ j) i = (T.append T').block s' z' i')
      (e₂ : T.block s (z' ∘ j) i ⊗ T'.block s (z' ∘ j) (T.last s i) =
        T.block s' z' i' ⊗ T'.block s' z' (T.last s' i')),
      (appendIso s (z' ∘ j) T T' i).hom ≫ eqToHom e₂ =
        eqToHom e₁ ≫ (appendIso s' z' T T' i').hom
  | nil, T', n, i, i', _, e₁, e₂ => by
    have key : ∀ {X X' : Center C} (h₁ : X = X') (h₂ : 𝟙_ (Center C) ⊗ X = 𝟙_ _ ⊗ X'),
        (λ_ X).inv ≫ eqToHom h₂ = eqToHom h₁ ≫ (λ_ X').inv := by
      rintro X _ rfl h₂
      simp
    exact key e₁ e₂
  | leaf r, T', n, i, i', hj, e₁, e₂ => by
    obtain rfl : j i = i' := hj 0 (Nat.succ_pos _)
    have hj' : ∀ m < (r.append T').len n, j (s^[m] (s i)) = s'^[m] (s' (j i)) := fun m hm => by
      have h := hj (m + 1) (Nat.succ_lt_succ hm)
      rwa [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    have hr := block_map s s' j z' r (T'.len n) (len_append r T' n ▸ hj')
    have hT := block_map s s' j z' T' n (i := r.last s (s i)) (i' := r.last s' (s' (j i)))
      fun m hm => by
        have h := hj' (r.len m) (by rw [len_append, len_eq_add r m, len_eq_add r (T'.len n)]; omega)
        rwa [r.iterate_len s, r.iterate_len s'] at h
    have ih := appendIso_map s' j z' r T' n hj' (block_map s s' j z' _ n hj')
      (congrArg₂ (· ⊗ ·) hr hT)
    have key : ∀ {w X X' Y Y' Z Z' : Center C} (κ : Z ≅ X ⊗ Y) (κ' : Z' ≅ X' ⊗ Y')
        (hX : X = X') (hY : Y = Y') (hZ : Z = Z') (h₁ : w ⊗ Z = w ⊗ Z')
        (h₂ : (w ⊗ X) ⊗ Y = (w ⊗ X') ⊗ Y'),
        κ.hom ≫ eqToHom (congrArg₂ (· ⊗ ·) hX hY) = eqToHom hZ ≫ κ'.hom →
        (w ◁ κ.hom ≫ (α_ w X Y).inv) ≫ eqToHom h₂ =
          eqToHom h₁ ≫ (w ◁ κ'.hom ≫ (α_ w X' Y').inv) := by
      intro w X X' Y Y' Z Z' κ κ' hX hY hZ h₁ h₂ h
      subst hX hY hZ
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
      rw [h]
    exact key _ _ hr hT (block_map s s' j z' _ n hj') e₁ e₂ ih
  | spike a r, T', n, i, i', hj, e₁, e₂ => by
    have ha : a.block s (z' ∘ j) (s i) = a.block s' z' (s' i') :=
      block_map s s' j z' a _ (map_branch s s' j hj)
    have hj' := map_rest s s' j hj
    have hr := block_map s s' j z' r (T'.len n) (len_append r T' n ▸ hj')
    have hT := block_map s s' j z' T' n (i := r.last s (s (a.last s (s i))))
      (i' := r.last s' (s' (a.last s' (s' i')))) fun m hm => by
        have h := hj' (r.len m) (by rw [len_append, len_eq_add r m, len_eq_add r (T'.len n)]; omega)
        rwa [r.iterate_len s, r.iterate_len s'] at h
    have ih := appendIso_map s' j z' r T' n hj' (block_map s s' j z' _ n hj')
      (congrArg₂ (· ⊗ ·) hr hT)
    have key : ∀ {w w' X X' Y Y' Z Z' : Center C} (κ : Z ≅ X ⊗ Y) (κ' : Z' ≅ X' ⊗ Y') (hw : w = w')
        (hX : X = X') (hY : Y = Y') (hZ : Z = Z') (h₁ : w ⊗ Z = w' ⊗ Z')
        (h₂ : (w ⊗ X) ⊗ Y = (w' ⊗ X') ⊗ Y'),
        κ.hom ≫ eqToHom (congrArg₂ (· ⊗ ·) hX hY) = eqToHom hZ ≫ κ'.hom →
        (w ◁ κ.hom ≫ (α_ w X Y).inv) ≫ eqToHom h₂ =
          eqToHom h₁ ≫ (w' ◁ κ'.hom ≫ (α_ w' X' Y').inv) := by
      intro w w' X X' Y Y' Z Z' κ κ' hw hX hY hZ h₁ h₂ h
      subst hw hX hY hZ
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
      rw [h]
    exact key _ _ ha hr hT (block_map s s' j z' _ n hj') e₁ e₂ ih

variable {B : ι → C} (v : ∀ i, B i ⟶ (z i).1) (e : ∀ i j, B i ⊗ B j ⟶ 𝟙_ C)

/-- **The value of the joined shape** is that of the first with that of the second after it. -/
theorem value_append_shape : ∀ (T T' : TreeShape) (n : ℕ) (i : ι) {G : C}
    (g : listObj B (List.iterate s ((T.append T').last s i) n) ⟶ G)
    (hw : listObj B (List.iterate s i ((T.append T').len n)) =
      listObj B (List.iterate s i (T.len (T'.len n))))
    (hg : listObj B (List.iterate s (T'.last s (T.last s i)) n) =
      listObj B (List.iterate s ((T.append T').last s i) n)),
    (T.append T').value s z v e n i g =
      eqToHom hw ≫ T.value s z v e (T'.len n) i
          (T'.value s z v e n (T.last s i) (eqToHom hg ≫ g)) ≫
        (α_ (T.block s z i).1 (T'.block s z (T.last s i)).1 G).inv ≫
          (appendIso s z T T' i).inv.f ▷ G
  | nil, T', n, i, G, g, hw, hg => by
    change T'.value s z v e n i g =
      𝟙 _ ≫ (T'.value s z v e n i (𝟙 _ ≫ g) ≫ (λ_ _).inv) ≫
        (α_ (𝟙_ C) (T'.block s z i).1 G).inv ≫ (λ_ (T'.block s z i).1).hom ▷ G
    simp
    exact congrArg (T'.value s z v e n i) (Category.id_comp g).symm
  | leaf r, T', n, i, G, g, hw, hg => by
    have hw' : listObj B (List.iterate s (s i) ((r.append T').len n)) =
        listObj B (List.iterate s (s i) (r.len (T'.len n))) := by rw [len_append]
    change (v i ⊗ₘ (r.append T').value s z v e n (s i) g) ≫
        (α_ (z i).1 ((r.append T').block s z (s i)).1 G).inv =
      eqToHom hw ≫ ((v i ⊗ₘ r.value s z v e (T'.len n) (s i)
          (T'.value s z v e n (r.last s (s i)) (eqToHom hg ≫ g))) ≫ (α_ _ _ _).inv) ≫
        (α_ ((z i).1 ⊗ (r.block s z (s i)).1) _ G).inv ≫
          ((α_ (z i).1 _ _).hom ≫ (z i).1 ◁ (appendIso s z r T' (s i)).inv.f) ▷ G
    rw [value_append_shape r T' n (s i) g hw' hg]
    have key : ∀ {X X' : C} {R Q J : C} (hX : X' = X) (h : B i ⊗ X' = B i ⊗ X)
        (f : X ⟶ R ⊗ (Q ⊗ G)) (m : R ⊗ Q ⟶ J),
        (v i ⊗ₘ (eqToHom hX ≫ f ≫ (α_ R Q G).inv ≫ m ▷ G)) ≫ (α_ (z i).1 J G).inv =
          eqToHom h ≫ ((v i ⊗ₘ f) ≫ (α_ (z i).1 R (Q ⊗ G)).inv) ≫
            (α_ ((z i).1 ⊗ R) Q G).inv ≫ ((α_ (z i).1 R Q).hom ≫ (z i).1 ◁ m) ▷ G := by
      intro X X' R Q J hX h f m
      subst hX
      simp only [eqToHom_refl, Category.id_comp, tensorHom_def]
      monoidal
    exact key hw' hw _ _
  | spike a r, T', n, i, G, g, hw, hg => by
    have hl := len_append r T' n
    have hw' : listObj B (List.iterate s (s (a.last s (s i))) ((r.append T').len n)) =
        listObj B (List.iterate s (s (a.last s (s i))) (r.len (T'.len n))) := by rw [hl]
    set q := a.last s (s i)
    change B i ◁ a.value s z v e ((r.append T').len n + 1) (s i)
        (B q ◁ (r.append T').value s z v e n (s q) g) ≫
          crossPair (a.block s z (s i)) (e i q) _ ≫ (α_ _ _ G).inv =
      eqToHom hw ≫ (B i ◁ a.value s z v e (r.len (T'.len n) + 1) (s i)
          (B q ◁ r.value s z v e (T'.len n) (s q)
            (T'.value s z v e n (r.last s (s q)) (eqToHom hg ≫ g))) ≫
          crossPair (a.block s z (s i)) (e i q) _ ≫ (α_ _ _ _).inv) ≫
        (α_ ((a.block s z (s i)).1 ⊗ (r.block s z (s q)).1) _ G).inv ≫
          ((α_ (a.block s z (s i)).1 _ _).hom ≫
            (a.block s z (s i)).1 ◁ (appendIso s z r T' (s q)).inv.f) ▷ G
    rw [value_append_shape r T' n (s q) g hw' hg]
    have key : ∀ {m m' : ℕ} (hm : m' = m)
        (hX : listObj B (List.iterate s (s q) m') = listObj B (List.iterate s (s q) m))
        (h : B i ⊗ listObj B (List.iterate s (s i) (a.len (m' + 1))) =
          B i ⊗ listObj B (List.iterate s (s i) (a.len (m + 1))))
        {R Q J : C} (f : listObj B (List.iterate s (s q) m) ⟶ R ⊗ (Q ⊗ G)) (j : R ⊗ Q ⟶ J),
        B i ◁ a.value s z v e (m' + 1) (s i)
            (B q ◁ (eqToHom hX ≫ f ≫ (α_ R Q G).inv ≫ j ▷ G)) ≫
              crossPair (a.block s z (s i)) (e i q) _ ≫ (α_ _ _ G).inv =
          eqToHom h ≫ (B i ◁ a.value s z v e (m + 1) (s i) (B q ◁ f) ≫
              crossPair (a.block s z (s i)) (e i q) _ ≫ (α_ _ _ _).inv) ≫
            (α_ ((a.block s z (s i)).1 ⊗ R) Q G).inv ≫
              ((α_ (a.block s z (s i)).1 R Q).hom ≫ (a.block s z (s i)).1 ◁ j) ▷ G := by
      intro m m' hm hX h R Q J f j
      subst hm
      simp only [eqToHom_refl, Category.id_comp]
      refine (congrArg (fun x => B i ◁ a.value s z v e (m' + 1) (s i) x ≫ _)
        (MonoidalCategory.whiskerLeft_comp (B q) f _)).trans ?_
      refine (congrArg (fun x => B i ◁ x ≫ _)
        (value_comp_rest s z a (m' + 1) (s i) (B q ◁ f) _)).trans ?_
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      set b := a.block s z (s i)
      set ev := e i q
      have nat : B i ◁ b.1 ◁ B q ◁ ((α_ R Q G).inv ≫ j ▷ G) ≫ crossPair b ev (J ⊗ G) =
          crossPair b ev (R ⊗ (Q ⊗ G)) ≫ b.1 ◁ ((α_ R Q G).inv ≫ j ▷ G) := by
        dsimp only [crossPair]
        calc _ = 𝟙 _ ⊗≫ (((B i ⊗ b.1) ◁ (B q ◁ ((α_ R Q G).inv ≫ j ▷ G))) ≫
              (b.2.β (B i)).inv ▷ (B q ⊗ (J ⊗ G))) ⊗≫ b.1 ◁ ev ▷ (J ⊗ G) ⊗≫ 𝟙 _ := by monoidal
          _ = 𝟙 _ ⊗≫ (b.2.β (B i)).inv ▷ (B q ⊗ (R ⊗ (Q ⊗ G))) ⊗≫ b.1 ◁
              ((B i ⊗ B q) ◁ ((α_ R Q G).inv ≫ j ▷ G) ≫ ev ▷ (J ⊗ G)) ⊗≫ 𝟙 _ := by
            rw [whisker_exchange]
            monoidal
          _ = _ := by
            rw [whisker_exchange]
            monoidal
      rw [reassoc_of% nat]
      monoidal
    exact key hl hw' hw _ _

/-- The value of the joined shape, of the whole word. -/
theorem value_append_shape_closed (T T' : TreeShape) (i : ι)
    (hl : List.iterate s i ((T.append T').len 0) =
      List.iterate s i (T.len 0) ++ List.iterate s (T.last s i) (T'.len 0)) :
    (T.append T').value s z v e 0 i (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom =
      (castIso B hl).hom ≫ (appIso B _ _).hom ≫
        ((T.value s z v e 0 i (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ⊗ₘ
          (T'.value s z v e 0 (T.last s i) (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom)) ≫
            (appendIso s z T T' i).inv.f := by
  have hl' : List.iterate s i (T.len (T'.len 0)) =
      List.iterate s i (T.len 0) ++ List.iterate s (T.last s i) (T'.len 0) := by
    rw [← len_append, hl]
  rw [value_append_shape s z v e T T' 0 i (G := 𝟙_ C) (𝟙 _) (by rw [len_append]) rfl,
    value_append s z v e T (T'.len 0) i _ hl']
  have key : ∀ {K K' L₁ L₂ : List ι} (h : K = K') (h₁ : K = L₁ ++ L₂) (h₂ : K' = L₁ ++ L₂)
      {P Q J : C} (f : listObj B L₁ ⟶ P) (g : listObj B L₂ ⟶ Q ⊗ 𝟙_ C) (j : P ⊗ Q ⟶ J)
      (hK : listObj B K = listObj B K'),
      (eqToHom hK ≫ ((castIso B h₂).hom ≫ (appIso B L₁ L₂).hom ≫ (f ⊗ₘ g)) ≫
        (α_ P Q (𝟙_ C)).inv ≫ j ▷ 𝟙_ C) ≫ (ρ_ J).hom =
      (castIso B h₁).hom ≫ (appIso B L₁ L₂).hom ≫ (f ⊗ₘ (g ≫ (ρ_ Q).hom)) ≫ j := by
    intro K K' L₁ L₂ h h₁ h₂ P Q J f g j hK
    subst h h₁
    simp only [eqToHom_refl, castIso_refl, Iso.refl_hom, Category.id_comp, Category.assoc,
      tensorHom_def]
    monoidal
  refine Eq.trans ?_ (congrArg (fun g => (castIso B hl).hom ≫ (appIso B _ _).hom ≫
    (_ ⊗ₘ (T'.value s z v e 0 (T.last s i) (G := 𝟙_ C) g ≫ (ρ_ _).hom)) ≫ _)
      (Category.id_comp (𝟙 (𝟙_ C))))
  exact key (congrArg (List.iterate s i) (len_append T T' 0)) hl hl' _ _ _ _

end TreeShape

end ShortProofs.TuraevViroExtended
