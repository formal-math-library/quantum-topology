/-
The value of a word of a plane tree carried along a map of darts.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeWord
import Canon.Lemmas.StringNet.Relabel

/-!
# Values of words under a map of darts

A map of darts that commutes with the steps along a word of a plane tree carries the value of the
word, for legs, colours and pairings pulled back along it, to the value of the word.  So words of
different decompositions can be compared on the darts of one of them.

## Main results

* `TreeShape.map_last`, `TreeShape.block_map`: the last dart and the product of the colours.
* `TreeShape.value_map`: the value.
* `TreeShape.value_append`: the value of the word is taken beside what follows it.
-/

universe v u t

open CategoryTheory MonoidalCategory Autonomous StringNet

namespace ShortProofs.TuraevViroExtended

namespace TreeShape

/-- The length of a word followed by further darts is the sum of the two lengths. -/
theorem len_eq_add : ∀ (T : TreeShape) (n : ℕ), T.len n = T.len 0 + n
  | nil, n => (Nat.zero_add n).symm
  | leaf r, n => by simp only [len]; rw [len_eq_add r n]; omega
  | spike a r, n => by
    simp only [len]
    rw [len_eq_add a, len_eq_add r, len_eq_add a (r.len 0 + 1)]
    omega

variable {ι : Type t} {ι' : Type t} (s : ι → ι) (s' : ι' → ι') (j : ι → ι')

/-- The dart after a word is carried to the dart after it. -/
theorem map_last (T : TreeShape) (n : ℕ) {i : ι} {i' : ι'}
    (hj : ∀ m < T.len (n + 1), j (s^[m] i) = s'^[m] i') : j (T.last s i) = T.last s' i' := by
  have h := hj (T.len 0) (by rw [T.len_eq_add (n + 1)]; omega)
  rwa [T.iterate_len s 0 i, T.iterate_len s' 0 i'] at h

/-- The first branch of a spike is carried along. -/
theorem map_branch {a r : TreeShape} {n : ℕ} {i : ι} {i' : ι'}
    (hj : ∀ m < (spike a r).len n, j (s^[m] i) = s'^[m] i') (m : ℕ) (hm : m < a.len (r.len n + 1)) :
    j (s^[m] (s i)) = s'^[m] (s' i') :=
  hj (m + 1) (by simp only [len]; omega)

/-- The rest of a spike is carried along. -/
theorem map_rest {a r : TreeShape} {n : ℕ} {i : ι} {i' : ι'}
    (hj : ∀ m < (spike a r).len n, j (s^[m] i) = s'^[m] i') (m : ℕ) (hm : m < r.len n) :
    j (s^[m] (s (a.last s (s i)))) = s'^[m] (s' (a.last s' (s' i'))) := by
  have h := hj (a.len (m + 1) + 1) (by
    simp only [len]
    rw [a.len_eq_add, a.len_eq_add (r.len n + 1)]
    omega)
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, a.iterate_len s,
    a.iterate_len s', Function.iterate_succ_apply, Function.iterate_succ_apply] at h
  exact h

/-- A list of iterates is carried to the list of iterates. -/
theorem map_iterate {n : ℕ} {i : ι} {i' : ι'} (hj : ∀ m < n, j (s^[m] i) = s'^[m] i') :
    (List.iterate s i n).map j = List.iterate s' i' n :=
  List.ext_getElem (by simp) fun m hm _ => by
    simp only [List.getElem_map, List.getElem_iterate]
    exact hj m (by simpa using hm)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (z : ι' → Center C) {B : ι' → C}

/-- The product of the colours is that of the colours pulled back. -/
theorem block_map : ∀ (T : TreeShape) (n : ℕ) {i : ι} {i' : ι'},
    (∀ m < T.len n, j (s^[m] i) = s'^[m] i') → T.block s (z ∘ j) i = T.block s' z i'
  | nil, _, _, _, _ => rfl
  | leaf r, n, i, i', hj => by
    obtain rfl : j i = i' := hj 0 (Nat.succ_pos _)
    exact congrArg (z (j i) ⊗ ·)
      (block_map r n fun m hm => hj (m + 1) (by simp only [len]; omega))
  | spike a r, n, i, i', hj =>
    congrArg₂ (· ⊗ ·) (block_map a (r.len n + 1) (map_branch s s' j hj))
      (block_map r n (map_rest s s' j hj))

variable (v : ∀ i, B i ⟶ (z i).1) (e : ∀ i k, B i ⊗ B k ⟶ 𝟙_ C)

/-- **The value along a map of darts.** -/
theorem value_map : ∀ (T : TreeShape) (n : ℕ) {i : ι} {i' : ι'}
    (_ : ∀ m < T.len n, j (s^[m] i) = s'^[m] i') {G : C}
    (g : listObj B (List.iterate s' (T.last s' i') n) ⟶ G)
    (hw : listObj B (List.iterate s' i' (T.len n)) = listObj (B ∘ j) (List.iterate s i (T.len n)))
    (hg : listObj (B ∘ j) (List.iterate s (T.last s i) n) =
      listObj B (List.iterate s' (T.last s' i') n))
    (hb : (T.block s (z ∘ j) i).1 ⊗ G = (T.block s' z i').1 ⊗ G),
    T.value s' z v e n i' g =
      eqToHom hw ≫ T.value s (z ∘ j) (fun a => v (j a)) (fun a b => e (j a) (j b)) n i
        (eqToHom hg ≫ g) ≫ eqToHom hb
  | nil, n, i, i', hj, G, g, hw, hg, hb => by
    change listObj B (List.iterate s' i' n) ⟶ G at g
    change g ≫ (λ_ G).inv =
      eqToHom hw ≫ ((eqToHom hg ≫ g) ≫ (λ_ G).inv) ≫ 𝟙 ((𝟙_ C) ⊗ G)
    have key : ∀ {X Y W W' : C} (p : X = Y) (q : Y = X) (g : X ⟶ W) (l : W ⟶ W'),
        g ≫ l = eqToHom p ≫ ((eqToHom q ≫ g) ≫ l) ≫ 𝟙 W' := by
      intro X Y W W' p q g l
      subst p
      simp
    exact key hw hg g _
  | leaf r, n, i, i', hj, G, g, hw, hg, hb => by
    obtain rfl : j i = i' := hj 0 (Nat.succ_pos _)
    have hj' : ∀ m < r.len n, j (s^[m] (s i)) = s'^[m] (s' (j i)) :=
      fun m hm => hj (m + 1) (by simp only [len]; omega)
    have hW : listObj B (List.iterate s' (s' (j i)) (r.len n)) =
        listObj (B ∘ j) (List.iterate s (s i) (r.len n)) :=
      (listObj_eq_of_map (P' := B ∘ j) (P := B) (ι := j) (fun _ => rfl)
        (map_iterate s s' j fun m hm => hj' m hm)).symm
    have hB := block_map s s' j z r n hj'
    have ih := value_map r n hj' g hW hg (by rw [hB])
    change (v (j i) ⊗ₘ r.value s' z v e n (s' (j i)) g) ≫
        (α_ (z (j i)).1 (r.block s' z (s' (j i))).1 G).inv =
      eqToHom hw ≫ ((v (j i) ⊗ₘ r.value s (z ∘ j) (fun a => v (j a))
          (fun a b => e (j a) (j b)) n (s i) (eqToHom hg ≫ g)) ≫
        (α_ (z (j i)).1 (r.block s (z ∘ j) (s i)).1 G).inv) ≫ eqToHom hb
    rw [ih]
    have key : ∀ {A' X X' : C} {b b' : Center C} (hX : X' = X) (hbb : b = b') (v₀ : A' ⟶ (z (j i)).1)
        (f : X ⟶ b.1 ⊗ G) (h₁ : A' ⊗ X' = A' ⊗ X)
        (h₂ : b.1 ⊗ G = b'.1 ⊗ G)
        (h₃ : ((z (j i)).1 ⊗ b.1) ⊗ G = ((z (j i)).1 ⊗ b'.1) ⊗ G),
        (v₀ ⊗ₘ (eqToHom hX ≫ f ≫ eqToHom h₂)) ≫ (α_ (z (j i)).1 b'.1 G).inv =
          eqToHom h₁ ≫ ((v₀ ⊗ₘ f) ≫ (α_ (z (j i)).1 b.1 G).inv) ≫ eqToHom h₃ := by
      intro A' X X' b b' hX hbb v₀ f h₁ h₂ h₃
      subst hX hbb
      simp
    exact key hW hB (v (j i)) _ hw _ hb
  | spike a r, n, i, i', hj, G, g, hw, hg, hb => by
    obtain rfl : j i = i' := hj 0 (Nat.succ_pos _)
    have ha := map_branch s s' j hj
    have hr := map_rest s s' j hj
    have hl := map_last s s' j a (r.len n) ha
    have hWr : listObj B (List.iterate s' (s' (a.last s' (s' (j i)))) (r.len n)) =
        listObj (B ∘ j) (List.iterate s (s (a.last s (s i))) (r.len n)) :=
      (listObj_eq_of_map (P' := B ∘ j) (P := B) (ι := j) (fun _ => rfl) (map_iterate s s' j fun m hm => hr m hm)).symm
    have hBr := block_map s s' j z r n hr
    have hBa := block_map s s' j z a (r.len n + 1) ha
    have hWa : listObj B (List.iterate s' (s' (j i)) (a.len (r.len n + 1))) =
        listObj (B ∘ j) (List.iterate s (s i) (a.len (r.len n + 1))) :=
      (listObj_eq_of_map (P' := B ∘ j) (P := B) (ι := j) (fun _ => rfl) (map_iterate s s' j fun m hm => ha m hm)).symm
    have hga : listObj (B ∘ j) (List.iterate s (a.last s (s i)) (r.len n + 1)) =
        listObj B (List.iterate s' (a.last s' (s' (j i))) (r.len n + 1)) :=
      congrArg₂ (fun x y : C => x ⊗ y) (congrArg B hl) hWr.symm
    have ihr := value_map r n hr g hWr hg (by rw [hBr])
    have iha := value_map a (r.len n + 1) ha
      (B (a.last s' (s' (j i))) ◁ r.value s' z v e n (s' (a.last s' (s' (j i)))) g) hWa hga
      (by rw [hBa])
    change B (j i) ◁ a.value s' z v e (r.len n + 1) (s' (j i))
          (B (a.last s' (s' (j i))) ◁ r.value s' z v e n (s' (a.last s' (s' (j i)))) g) ≫
        crossPair (a.block s' z (s' (j i))) (e (j i) (a.last s' (s' (j i)))) _ ≫
        (α_ _ _ G).inv =
      eqToHom hw ≫ (B (j i) ◁ a.value s (z ∘ j) (fun a => v (j a)) (fun a b => e (j a) (j b))
          (r.len n + 1) (s i) (B (j (a.last s (s i))) ◁ r.value s (z ∘ j) (fun a => v (j a))
            (fun a b => e (j a) (j b)) n (s (a.last s (s i))) (eqToHom hg ≫ g)) ≫
        crossPair (a.block s (z ∘ j) (s i)) (e (j i) (j (a.last s (s i)))) _ ≫
        (α_ _ _ G).inv) ≫ eqToHom hb
    rw [iha, ihr]
    have key : ∀ {Wa Wa' Xr' Xr Xa : C} (p q : ι') (hpq : p = q) {ba ba' br br' : Center C}
        (hba : ba = ba') (hbr : br = br') (hWa : Wa' = Wa) (hXr : Xr' = Xr)
        (hX : B p ⊗ Xr = B q ⊗ Xr') (fr : Xr ⟶ br.1 ⊗ G)
        (va : ∀ {Q : C}, (B p ⊗ Xr ⟶ Q) → (Wa ⟶ ba.1 ⊗ Q))
        (hva : ∀ {Q Q' : C} (h : Q = Q') (f : B p ⊗ Xr ⟶ Q),
          va (f ≫ eqToHom h) = va f ≫ eqToHom (congrArg (ba.1 ⊗ ·) h))
        (hr₁ : br.1 ⊗ G = br'.1 ⊗ G) (ha₁ : ba.1 ⊗ (B q ⊗ (br'.1 ⊗ G)) =
          ba'.1 ⊗ (B q ⊗ (br'.1 ⊗ G)))
        (h₁ : Xa ⊗ Wa' = Xa ⊗ Wa) (h₂ : (ba.1 ⊗ br.1) ⊗ G = (ba'.1 ⊗ br'.1) ⊗ G)
        (ev : ∀ x, Xa ⊗ B x ⟶ 𝟙_ C),
        Xa ◁ (eqToHom hWa ≫ va (eqToHom hX ≫ B q ◁ (eqToHom hXr ≫ fr ≫ eqToHom hr₁)) ≫
            eqToHom ha₁) ≫ crossPair ba' (ev q) (br'.1 ⊗ G) ≫ (α_ ba'.1 br'.1 G).inv =
          eqToHom h₁ ≫ (Xa ◁ va (B p ◁ fr) ≫ crossPair ba (ev p) (br.1 ⊗ G) ≫
            (α_ ba.1 br.1 G).inv) ≫ eqToHom h₂ := by
      intro Wa Wa' Xr' Xr Xa p q hpq ba ba' br br' hba hbr hWa hXr hX fr va hva hr₁ ha₁ h₁ h₂ ev
      subst hpq hba hbr hWa hXr
      simp
    exact key (j (a.last s (s i))) _ hl hBa hBr hWa hWr hga _
      (fun {Q} f => a.value s (z ∘ j) (fun a => v (j a)) (fun a b => e (j a) (j b))
        (r.len n + 1) (s i) f)
      (fun h f => by subst h; simp) _ _ hw hb (e (j i))

variable (u : ι → Center C) {A : ι → C} (w : ∀ i, A i ⟶ (u i).1)
  (p : ∀ i k, A i ⊗ A k ⟶ 𝟙_ C)

private theorem append_step_leaf {X Y R G : C} {b c : Center C} (f : X ⟶ b.1) (q : Y ⟶ c.1)
    (g : R ⟶ G) :
    (f ⊗ₘ (q ⊗ₘ g)) ≫ (α_ b.1 c.1 G).inv =
      (α_ X Y R).inv ≫ ((f ⊗ₘ q) ⊗ₘ g) := by
  rw [associator_inv_naturality]

private theorem append_step_spike (b c : Center C) {P Q L M R G : C} (e : P ⊗ Q ⟶ 𝟙_ C)
    (f : L ⟶ b.1) (q : M ⟶ c.1) (g : R ⟶ G) :
    P ◁ (f ⊗ₘ (Q ◁ (q ⊗ₘ g))) ≫ crossPair b e (c.1 ⊗ G) ≫ (α_ b.1 c.1 G).inv =
      (𝟙 _ ⊗≫ (P ◁ (f ⊗ₘ (Q ◁ (q ≫ (ρ_ c.1).inv))) ≫ crossPair b e (c.1 ⊗ 𝟙_ C) ≫
        (α_ b.1 c.1 (𝟙_ C)).inv ≫ (ρ_ _).hom) ▷ R ≫ (b.1 ⊗ c.1) ◁ g :
          P ⊗ (L ⊗ (Q ⊗ (M ⊗ R))) ⟶ (b.1 ⊗ c.1) ⊗ G) := by
  dsimp only [crossPair]
  simp only [tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ P ◁ (f ▷ (Q ⊗ M)) ▷ R ⊗≫ P ◁ b.1 ◁ Q ◁ (q ▷ R) ⊗≫
          (((P ⊗ b.1) ◁ (Q ◁ c.1 ◁ g)) ≫ (b.2.β P).inv ▷ (Q ⊗ (c.1 ⊗ G))) ⊗≫
          b.1 ◁ e ▷ (c.1 ⊗ G) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (f ▷ (Q ⊗ M)) ▷ R ⊗≫ P ◁ b.1 ◁ Q ◁ (q ▷ R) ⊗≫
          (b.2.β P).inv ▷ (Q ⊗ (c.1 ⊗ R)) ⊗≫
          b.1 ◁ (((P ⊗ Q) ◁ (c.1 ◁ g)) ≫ e ▷ (c.1 ⊗ G)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      monoidal

/-- **The value of a word beside what follows it.** -/
theorem value_append : ∀ (T : TreeShape) (n : ℕ) (i : ι) {G : C}
    (g : listObj A (List.iterate s (T.last s i) n) ⟶ G)
    (hl : List.iterate s i (T.len n) =
      List.iterate s i (T.len 0) ++ List.iterate s (T.last s i) n),
    T.value s u w p n i g = (castIso A hl).hom ≫
      (appIso A (List.iterate s i (T.len 0)) (List.iterate s (T.last s i) n)).hom ≫
        ((T.value s u w p 0 i (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ⊗ₘ g)
  | nil, n, i, G, g, hl => by
    change g ≫ (λ_ G).inv = 𝟙 _ ≫ (λ_ _).inv ≫ ((𝟙 (𝟙_ C) ≫ (λ_ _).inv) ≫ (ρ_ _).hom ⊗ₘ g)
    rw [leftUnitor_inv_naturality, ← id_tensorHom]
    simp [unitors_inv_equal]
  | leaf r, n, i, G, g, hl => by
    have hl' := (List.cons.inj hl).2
    change (w i ⊗ₘ r.value s u w p n (s i) g) ≫ (α_ (u i).1 (r.block s u (s i)).1 G).inv =
      (castIso A hl).hom ≫ (A i ◁ (appIso A _ _).hom ≫ (α_ _ _ _).inv) ≫
        (((w i ⊗ₘ r.value s u w p 0 (s i) (G := 𝟙_ C) (𝟙 _)) ≫ (α_ _ _ _).inv) ≫ (ρ_ _).hom ⊗ₘ g)
    rw [value_append r n (s i) g hl', show (castIso A hl).hom = A i ◁ (castIso A hl').hom from
      castIso_cons A i hl']
    set f := r.value s u w p 0 (s i) (G := 𝟙_ C) (𝟙 _)
    have key : ∀ {b c : Center C} {X X' Y R : C} (v : A i ⟶ b.1) (c₁ : X ⟶ X') (a : X' ⟶ Y ⊗ R)
        (f : Y ⟶ c.1 ⊗ 𝟙_ C) (g : R ⟶ G),
        (v ⊗ₘ (c₁ ≫ a ≫ (f ≫ (ρ_ c.1).hom ⊗ₘ g))) ≫ (α_ b.1 c.1 G).inv =
          A i ◁ c₁ ≫ (A i ◁ a ≫ (α_ (A i) Y R).inv) ≫
            ((((v ⊗ₘ f) ≫ (α_ b.1 c.1 (𝟙_ C)).inv) ≫ (ρ_ (b.1 ⊗ c.1)).hom) ⊗ₘ g) := by
      intro b c X X' Y R v c₁ a f g
      rw [show ((v ⊗ₘ f) ≫ (α_ b.1 c.1 (𝟙_ C)).inv) ≫ (ρ_ (b.1 ⊗ c.1)).hom =
          v ⊗ₘ (f ≫ (ρ_ c.1).hom) by simp only [tensorHom_def]; monoidal,
        Category.assoc, ← append_step_leaf]
      simp only [tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [← whisker_exchange_assoc, ← whisker_exchange_assoc]
    exact key (w i) _ _ f g
  | spike a r, n, i, G, g, hl => by
    have ha : List.iterate s (s i) (a.len (r.len n + 1)) =
        List.iterate s (s i) (a.len 0) ++ List.iterate s (a.last s (s i)) (r.len n + 1) := by
      rw [a.len_eq_add (r.len n + 1), List.iterate_add, a.iterate_len s 0 (s i)]
      rfl
    have ha₀ : List.iterate s (s i) (a.len (r.len 0 + 1)) =
        List.iterate s (s i) (a.len 0) ++ List.iterate s (a.last s (s i)) (r.len 0 + 1) := by
      rw [a.len_eq_add (r.len 0 + 1), List.iterate_add, a.iterate_len s 0 (s i)]
      rfl
    have hr : List.iterate s (s (a.last s (s i))) (r.len n) =
        List.iterate s (s (a.last s (s i))) (r.len 0) ++
          List.iterate s (r.last s (s (a.last s (s i)))) n := by
      rw [r.len_eq_add n, List.iterate_add, r.iterate_len s 0]
      rfl
    change A i ◁ a.value s u w p (r.len n + 1) (s i)
        (A (a.last s (s i)) ◁ r.value s u w p n (s (a.last s (s i))) g) ≫ crossPair _ _ _ ≫ _ =
      (castIso A hl).hom ≫ (appIso A (i :: List.iterate s (s i) (a.len (r.len 0 + 1))) _).hom ≫
        ((A i ◁ a.value s u w p (r.len 0 + 1) (s i)
          (A (a.last s (s i)) ◁ r.value s u w p 0 (s (a.last s (s i))) (G := 𝟙_ C) (𝟙 _)) ≫
            crossPair _ _ _ ≫ _) ≫ (ρ_ _).hom ⊗ₘ g)
    have hA := (value_append a (r.len n + 1) (s i)
      (A (a.last s (s i)) ◁ r.value s u w p n (s (a.last s (s i))) g) ha).trans
      (congrArg (fun m => _ ≫ _ ≫ (_ ⊗ₘ (A (a.last s (s i)) ◁ m))) (value_append r n _ g hr))
    have hA₀ := value_append a (r.len 0 + 1) (s i)
      (A (a.last s (s i)) ◁ r.value s u w p 0 (s (a.last s (s i))) (G := 𝟙_ C) (𝟙 _)) ha₀
    refine (congrArg (fun m => A i ◁ m ≫ _) hA).trans (Eq.trans ?_
      (congrArg (fun m => _ ≫ _ ≫ ((A i ◁ m ≫ _) ≫ _ ⊗ₘ g)) hA₀).symm)
    have key : ∀ (q₀ : ι) (La Lr R M Mr M₀ : List ι) {b c : Center C} (e : A i ⊗ A q₀ ⟶ 𝟙_ C)
        (fa : listObj A La ⟶ b.1) (q : listObj A Lr ⟶ c.1 ⊗ 𝟙_ C) {G : C} (g : listObj A R ⟶ G)
        (hr : Mr = Lr ++ R) (ha : M = La ++ q₀ :: Mr) (ha₀ : M₀ = La ++ q₀ :: Lr)
        (hl : i :: M = i :: M₀ ++ R),
        A i ◁ ((castIso A ha).hom ≫ (appIso A La (q₀ :: Mr)).hom ≫ (fa ⊗ₘ (A q₀ ◁ ((castIso A hr).hom ≫
            (appIso A Lr R).hom ≫ ((q ≫ (ρ_ c.1).hom) ⊗ₘ g))))) ≫ crossPair b e (c.1 ⊗ G) ≫
            (α_ b.1 c.1 G).inv =
          (castIso A hl).hom ≫ (appIso A (i :: M₀) R).hom ≫
            ((A i ◁ ((castIso A ha₀).hom ≫ (appIso A La (q₀ :: Lr)).hom ≫ (fa ⊗ₘ (A q₀ ◁ q))) ≫
              crossPair b e (c.1 ⊗ 𝟙_ C) ≫ (α_ b.1 c.1 (𝟙_ C)).inv) ≫ (ρ_ (b.1 ⊗ c.1)).hom ⊗ₘ g) := by
      intro q₀ La Lr R M Mr M₀ b c e fa q G g hr ha ha₀ hl
      subst hr ha ha₀
      have hc : (castIso A hl).hom =
          A i ◁ (castIso A (List.append_assoc La (q₀ :: Lr) R).symm).hom :=
        castIso_cons A i _
      have h := appIso_assoc A La (q₀ :: Lr) R
      have h' : (appIso A La (q₀ :: (Lr ++ R))).hom =
          (castIso A (List.append_assoc La (q₀ :: Lr) R).symm).hom ≫
            (appIso A (La ++ q₀ :: Lr) R).hom ≫ (appIso A La (q₀ :: Lr)).hom ▷ listObj A R ≫
              (α_ _ _ _).hom ≫ listObj A La ◁ (appIso A (q₀ :: Lr) R).inv := by
        rw [reassoc_of% h, castIso_hom_trans_assoc, castIso_refl, Iso.refl_hom, Category.id_comp,
          ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
          Category.comp_id]
        rfl
      rw [hc, castIso_refl A (La ++ q₀ :: (Lr ++ R))]
      simp only [castIso_refl, Iso.refl_hom, Category.id_comp]
      rw [h']
      set τ := (castIso A (List.append_assoc La (q₀ :: Lr) R).symm).hom
      calc
        _ = A i ◁ τ ≫ A i ◁ ((appIso A (La ++ q₀ :: Lr) R).hom ≫
              (appIso A La (q₀ :: Lr)).hom ▷ listObj A R ≫ (α_ _ _ _).hom ≫
              listObj A La ◁ ((α_ (A q₀) (listObj A Lr) (listObj A R)).hom ≫
                A q₀ ◁ ((appIso A Lr R).inv ≫ (appIso A Lr R).hom))) ≫
              (A i ◁ (fa ⊗ₘ (A q₀ ◁ ((q ≫ (ρ_ c.1).hom) ⊗ₘ g))) ≫ crossPair b e (c.1 ⊗ G) ≫
                (α_ b.1 c.1 G).inv) := by
          simp only [appIso_cons_inv, tensorHom_def, MonoidalCategory.whiskerLeft_comp,
            Category.assoc]
          rw [← MonoidalCategory.whiskerLeft_comp_assoc (A i) (fa ▷ listObj A (q₀ :: (Lr ++ R))),
            ← whisker_exchange, MonoidalCategory.whiskerLeft_comp_assoc]
        _ = _ := by
          rw [append_step_spike, Iso.inv_hom_id, appIso_cons_hom, tensorHom_def (_ ≫ _) g]
          simp only [tensorHom_def]
          monoidal
    exact key (a.last s (s i)) _ _ _ _ _ _ (p i _) _ _ g hr ha ha₀ hl

end TreeShape

end ShortProofs.TuraevViroExtended
