/-
The value of a word of a plane tree read on the darts of another decomposition.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorTransport
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandTreePaths
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeGraft

/-!
# Grafted trees on other darts

A map of darts that follows a word carries the grafted shape and, for legs, colours and pairings
that agree with the pulled back ones, the value.

## Main results

* `TreeShape.graft_map`: the grafted shape.
* `TreeShape.value_congr_colours`: the value depends on the colours of the leaves only.
* `TreeShape.value_transport`: the value.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet

namespace TreeShape

variable {ι ι' : Type t} (s : ι → ι) (s' : ι' → ι') (j : ι → ι')

/-- A map of darts that follows the word carries the grafted shape. -/
theorem graft_map [DecidableEq ι] [DecidableEq ι'] (hj' : Function.Injective j) {a : ι} {a' : ι'}
    (ha : j a = a') (P : TreeShape) : ∀ (T : TreeShape) (n : ℕ) {i : ι} {i' : ι'},
    (∀ m < T.len n, j (s^[m] i) = s'^[m] i') → T.graft s' a' P i' = T.graft s a P i
  | nil, _, _, _, _ => rfl
  | leaf r, n, i, i', hj => by
    have hi : j i = i' := hj 0 (by simp only [len]; omega)
    have hr := graft_map hj' ha P r n (i := s i) (i' := s' i')
      fun m hm => hj (m + 1) (by simp only [len]; omega)
    have hiff : i' = a' ↔ i = a := by rw [← hi, ← ha, hj'.eq_iff]
    simp only [graft, hiff, hr]
  | spike b r, n, i, i', hj => by
    simp only [graft]
    rw [graft_map hj' ha P b _ (map_branch s s' j hj), graft_map hj' ha P r n (map_rest s s' j hj)]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : ι → C} {B : ι' → C}
  {z' : ι → Center C} {z : ι' → Center C}

/-- **The value depends on the colours of the leaves only.** -/
theorem value_congr_colours {w w' : ι → Center C} {v : ∀ x, A x ⟶ (w x).1}
    {v' : ∀ x, A x ⟶ (w' x).1} (e : ∀ x l, A x ⊗ A l ⟶ 𝟙_ C) : ∀ (T : TreeShape) (n : ℕ) (i : ι)
    (_ : ∀ x ∈ T.leaves s i, ∃ h : w x = w' x, v' x = v x ≫ eqToHom (congrArg (·.1) h))
    (hb : T.block s w i = T.block s w' i) {G : C}
    (g : listObj A (List.iterate s (T.last s i) n) ⟶ G),
    T.value s w' v' e n i g =
      T.value s w v e n i g ≫ eqToHom (congrArg (fun b : Center C => b.1 ⊗ G) hb)
  | nil, n, i, hv, hb, G, g => (Category.comp_id _).symm
  | leaf r, n, i, hv, hb, G, g => by
    change listObj A (List.iterate s (r.last s (s i)) n) ⟶ G at g
    obtain ⟨hz₀, hv₀⟩ := hv i List.mem_cons_self
    have hr : r.block s w (s i) = r.block s w' (s i) := block_congr s r _ fun x hx =>
      (hv x (List.mem_cons_of_mem _ hx)).1
    have key : ∀ {X Y : C} {b b' c c' : Center C} (hbb : b = b') (hcc : c = c') (f : X ⟶ b.1)
        (q : Y ⟶ c.1 ⊗ G) (h : (b.1 ⊗ c.1) ⊗ G = (b'.1 ⊗ c'.1) ⊗ G),
        ((f ≫ eqToHom (congrArg (·.1) hbb)) ⊗ₘ
            (q ≫ eqToHom (congrArg (fun b : Center C => b.1 ⊗ G) hcc))) ≫ (α_ b'.1 c'.1 G).inv =
          ((f ⊗ₘ q) ≫ (α_ b.1 c.1 G).inv) ≫ eqToHom h := by
      intro X Y b b' c c' hbb hcc f q h
      subst hbb hcc
      simp
    show (v' i ⊗ₘ r.value s w' v' e n (s i) g) ≫ _ = ((v i ⊗ₘ r.value s w v e n (s i) g) ≫ _) ≫ _
    rw [hv₀, value_congr_colours e r n (s i) (fun x hx => hv x (List.mem_cons_of_mem _ hx)) hr g]
    exact key hz₀ hr _ _ _
  | spike a r, n, i, hv, hb, G, g => by
    change listObj A (List.iterate s (r.last s (s (a.last s (s i)))) n) ⟶ G at g
    have ha : a.block s w (s i) = a.block s w' (s i) := block_congr s a _ fun x hx =>
      (hv x (List.mem_append_left _ hx)).1
    have hr : r.block s w (s (a.last s (s i))) = r.block s w' (s (a.last s (s i))) :=
      block_congr s r _ fun x hx => (hv x (List.mem_append_right _ hx)).1
    have key : ∀ {Q X Y : C} {b b' c c' : Center C} (hbb : b = b') (hcc : c = c')
        (ε : Q ⊗ X ⟶ 𝟙_ C) (q : Y ⟶ c.1 ⊗ G)
        (h : (b.1 ⊗ c.1) ⊗ G = (b'.1 ⊗ c'.1) ⊗ G) {T : C}
        (u : ∀ {Z : C}, (X ⊗ Y ⟶ Z) → (T ⟶ b.1 ⊗ Z))
        (hu : ∀ {Z Z' : C} (m : X ⊗ Y ⟶ Z) (p : Z = Z'),
          u (m ≫ eqToHom p) = u m ≫ eqToHom (congrArg (b.1 ⊗ ·) p)),
        Q ◁ (u (X ◁ (q ≫ eqToHom (congrArg (fun b : Center C => b.1 ⊗ G) hcc))) ≫
              eqToHom (congrArg (fun b : Center C => b.1 ⊗ (X ⊗ (c'.1 ⊗ G))) hbb)) ≫
            crossPair b' ε (c'.1 ⊗ G) ≫ (α_ b'.1 c'.1 G).inv =
          (Q ◁ u (X ◁ q) ≫ crossPair b ε (c.1 ⊗ G) ≫ (α_ b.1 c.1 G).inv) ≫ eqToHom h := by
      intro Q X Y b b' c c' hbb hcc ε q h T u hu
      subst hbb hcc
      simp
    show A i ◁ a.value s w' v' e (r.len n + 1) (s i)
        (A (a.last s (s i)) ◁ r.value s w' v' e n (s (a.last s (s i))) g) ≫ _ =
      (A i ◁ a.value s w v e (r.len n + 1) (s i)
        (A (a.last s (s i)) ◁ r.value s w v e n (s (a.last s (s i))) g) ≫ _) ≫ _
    rw [value_congr_colours e r n _ (fun x hx => hv x (List.mem_append_right _ hx)) hr g]
    refine (congrArg (fun m => A i ◁ m ≫ _) (value_congr_colours e a (r.len n + 1) (s i)
      (fun x hx => hv x (List.mem_append_left _ hx)) ha _)).trans ?_
    exact key ha hr _ _ _ (fun {Z} m => a.value s w v e (r.len n + 1) (s i) m)
      (fun m p => by subst p; simp)

/-- **The value read along a map of darts.** -/
theorem value_transport (T : TreeShape) {i : ι} {i' : ι'}
    (hj : ∀ m < T.len 0, j (s^[m] i) = s'^[m] i') (hA : ∀ x, A x = B (j x))
    (hz : ∀ x, z (j x) = z' x) {v' : ∀ x, A x ⟶ (z' x).1} {v : ∀ y, B y ⟶ (z y).1}
    {e' : ∀ x l, A x ⊗ A l ⟶ 𝟙_ C} {e : ∀ y l, B y ⊗ B l ⟶ 𝟙_ C}
    (hv : ∀ x ∈ T.leaves s i,
      v' x = eqToHom (hA x) ≫ v (j x) ≫ eqToHom (congrArg (·.1) (hz x)))
    (he : ∀ x l, e' x l = eqToHom (by rw [hA, hA]) ≫ e (j x) (j l))
    (hl : listObj B (List.iterate s' i' (T.len 0)) = listObj A (List.iterate s i (T.len 0)))
    (hb : T.block s z' i = T.block s' z i') :
    T.value s' z v e 0 i' (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom =
      eqToHom hl ≫ (T.value s z' v' e' 0 i (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ≫
        eqToHom (congrArg (·.1) hb) := by
  obtain rfl : A = fun x => B (j x) := funext hA
  obtain rfl : z' = fun x => z (j x) := funext fun x => (hz x).symm
  obtain rfl : e' = fun x l => e (j x) (j l) :=
    funext fun x => funext fun l => (he x l).trans (Category.id_comp _)
  have hb' := block_map s s' j z T 0 hj
  refine Eq.trans ?_ (congrArg (fun m => eqToHom hl ≫ (m ≫ (ρ_ _).hom) ≫ eqToHom _)
    (value_congr s (fun x => z (j x)) (fun x l => e (j x) (j l)) T 0 i
      (v := v') (v' := fun x => v (j x))
      (fun x hx => ((hv x hx).trans (Category.id_comp _)).trans (Category.comp_id _)) _).symm)
  rw [value_map s s' j z v e T 0 hj (G := 𝟙_ C) (𝟙 _) hl rfl
      (congrArg (fun b : Center C => b.1 ⊗ 𝟙_ C) hb')]
  have k : ∀ {X X' : C} {b b' : Center C} (p : X = X') (hbb : b = b')
      (r : b.1 ⊗ 𝟙_ C = b'.1 ⊗ 𝟙_ C) (g g' : X' ⟶ b.1 ⊗ 𝟙_ C) (_ : g' = g),
      (eqToHom p ≫ g' ≫ eqToHom r) ≫ (ρ_ b'.1).hom =
        eqToHom p ≫ (g ≫ (ρ_ b.1).hom) ≫ eqToHom (congrArg (·.1) hbb) := by
    intro X X' b b' p hbb r g g' hg
    subst p hbb hg
    simp
  exact k hl hb _ _ _
    (congrArg (T.value s (fun x => z (j x)) _ _ 0 i) (Category.comp_id _))

end TreeShape

end ShortProofs.TuraevViroExtended
