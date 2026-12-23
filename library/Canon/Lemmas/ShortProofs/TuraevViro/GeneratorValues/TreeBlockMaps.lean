/-
Morphisms at the leaves of a plane tree read along a map of darts.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeTreeTransport
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeNatural

/-!
# Products of morphisms at the leaves on other darts

A map of darts that follows a word carries the product of morphisms at the leaves, and two
numberings of one word give one grafted shape.

## Main results

* `TreeShape.blockMap_map`: the product of the morphisms.
* `TreeShape.graft_eq_of_maps`: the grafted shape from two numberings.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet

namespace TreeShape

variable {ι ι' ι'' : Type t}

/-- Two injective numberings of one word give one grafted shape. -/
theorem graft_eq_of_maps [DecidableEq ι] [DecidableEq ι'] (s : ι → ι) (s' : ι' → ι')
    {f : ι → ι''} {g : ι' → ι''} (hf : Function.Injective f) (hg : Function.Injective g)
    {a : ι} {a' : ι'} (ha : f a = g a') (P T : TreeShape) {i : ι} {i' : ι'}
    (h : ∀ m < T.len 0, f (s^[m] i) = g (s'^[m] i')) :
    T.graft s a P i = T.graft s' a' P i' := by
  classical
  let e : ι'' → ι'' := Function.extend f (f ∘ s) id
  have he : ∀ x, e (f x) = f (s x) := fun x => hf.extend_apply _ _ x
  have hit : ∀ m, e^[m] (f i) = f (s^[m] i) := fun m =>
    (Function.Semiconj.iterate_right (fun x => (he x).symm) m i).symm
  rw [← graft_map s e f hf rfl P T 0 fun m _ => (hit m).symm,
    ← graft_map s' e g hg rfl P T 0 fun m hm => ((h m hm).symm.trans (hit m).symm), ha]

variable (s : ι → ι) (s' : ι' → ι') (j : ι → ι') {C : Type u} [Category.{v} C]
  [MonoidalCategory C] {z z' : ι' → Center C} {w w' : ι → Center C}

/-- **The product of morphisms at the leaves along a map of darts.** -/
theorem blockMap_map (η : ∀ y, z y ⟶ z' y) (η' : ∀ x, w x ⟶ w' x) :
    ∀ (T : TreeShape) (n : ℕ) {i : ι} {i' : ι'}, (∀ m < T.len n, j (s^[m] i) = s'^[m] i') →
      (∀ x ∈ T.leaves s i, ∃ (p : w x = z (j x)) (q : z' (j x) = w' x),
        η' x = eqToHom p ≫ η (j x) ≫ eqToHom q) →
      ∃ (p : T.block s w i = T.block s' z i') (q : T.block s' z' i' = T.block s w' i),
        T.blockMap s η' i = eqToHom p ≫ T.blockMap s' η i' ≫ eqToHom q := by
  have key : ∀ {a b a' b' c d c' d' : Center C} (p₁ : a = c) (q₁ : c' = a') (p₂ : b = d)
      (q₂ : d' = b') (f : c ⟶ c') (g : d ⟶ d'),
      ∃ (p : a ⊗ b = c ⊗ d) (q : c' ⊗ d' = a' ⊗ b'),
        (eqToHom p₁ ≫ f ≫ eqToHom q₁) ⊗ₘ (eqToHom p₂ ≫ g ≫ eqToHom q₂) =
          eqToHom p ≫ (f ⊗ₘ g) ≫ eqToHom q := by
    intro a b a' b' c d c' d' p₁ q₁ p₂ q₂ f g
    subst p₁ q₁ p₂ q₂
    exact ⟨rfl, rfl, by simp⟩
  intro T
  induction T with
  | nil => exact fun n i i' _ _ => ⟨rfl, rfl, (Category.id_comp _).symm.trans (congrArg (_ ≫ ·) (Category.id_comp _).symm)⟩
  | leaf r ih =>
    intro n i i' hj hl
    obtain rfl : j i = i' := hj 0 (by simp only [len]; omega)
    obtain ⟨p₁, q₁, h₁⟩ := hl i List.mem_cons_self
    obtain ⟨p₂, q₂, h₂⟩ := ih n (i := s i) (i' := s' (j i))
      (fun m hm => hj (m + 1) (by simp only [len]; omega))
      fun x hx => hl x (List.mem_cons_of_mem _ hx)
    obtain ⟨p, q, h⟩ := key p₁ q₁ p₂ q₂ (η (j i)) (r.blockMap s' η (s' (j i)))
    refine ⟨p, q, ?_⟩
    simp only [blockMap]
    rw [h₁, h₂]
    exact h
  | spike a r iha ihr =>
    intro n i i' hj hl
    obtain ⟨p₁, q₁, h₁⟩ := iha _ (map_branch s s' j hj) fun x hx =>
      hl x (List.mem_append_left _ hx)
    obtain ⟨p₂, q₂, h₂⟩ := ihr n (map_rest s s' j hj) fun x hx =>
      hl x (List.mem_append_right _ hx)
    obtain ⟨p, q, h⟩ := key p₁ q₁ p₂ q₂ (a.blockMap s' η (s' i'))
      (r.blockMap s' η (s' (a.last s' (s' i'))))
    refine ⟨p, q, ?_⟩
    simp only [blockMap]
    rw [h₁, h₂]
    exact h

end TreeShape

end ShortProofs.TuraevViroExtended

end
