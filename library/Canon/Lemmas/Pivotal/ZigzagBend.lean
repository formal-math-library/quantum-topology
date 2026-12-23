/-
One more bend of a zigzag, in any of its places.
-/
import Canon.Lemmas.Pivotal.BendTensor
import Canon.Lemmas.Pivotal.ZigzagSplice

/-!
# Adding a bend to a zigzag

The lower arcs of the zigzag with `k + 1` bends are those of the zigzag with `k` bends followed by
one more bend, which can be made on any of its strands going up; likewise for the upper arcs.

## Main definitions and results

* `Pivotal.cupAt X Y k i`, `Pivotal.capAt X Y k i`: the lower and the upper arc in the place `i`.
* `Pivotal.zigzagCups_comp_cupAt`, `Pivotal.capAt_comp_zigzagCaps`: the arcs of the zigzag with one
  more bend.
* `Pivotal.zigzagIns_succ`: one more bend on the first strand of a zigzag.
-/

open CategoryTheory MonoidalCategory

namespace Pivotal

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (X Y : C) [ExactPairing X Y]

/-- One more lower arc, on the last strand of a zigzag with `k` bends. -/
def zigzagBend : (k : ℕ) → (zigzagObj X Y k ⟶ zigzagObj X Y (k + 1))
  | 0 => bendL X Y
  | k + 1 => zigzagObj X Y k ◁ (Y ◁ bendL X Y ≫ (α_ Y X (Y ⊗ X)).inv) ≫
      (α_ (zigzagObj X Y k) (Y ⊗ X) (Y ⊗ X)).inv

/-- The last upper arc of a zigzag with `k + 1` bends. -/
def zigzagUnbend (k : ℕ) : zigzagObj X Y (k + 1) ⟶ zigzagObj X Y k :=
  zigzagObj X Y k ◁ ε_ X Y ≫ (ρ_ _).hom

/-- One more lower arc in the place `i` of a zigzag with `k` bends, or in the last place when there
is no place `i`. -/
def cupAt : (k _i : ℕ) → (zigzagObj X Y k ⟶ zigzagObj X Y (k + 1))
  | 0, _ => zigzagBend X Y 0
  | k + 1, i => if i ≤ k then cupAt k i ▷ (Y ⊗ X) else zigzagBend X Y (k + 1)

/-- The upper arc in the place `i` of a zigzag with `k + 1` bends, or the last one when there is no
place `i`. -/
def capAt : (k _i : ℕ) → (zigzagObj X Y (k + 1) ⟶ zigzagObj X Y k)
  | 0, _ => zigzagUnbend X Y 0
  | k + 1, i => if i ≤ k then capAt k i ▷ (Y ⊗ X) else zigzagUnbend X Y (k + 1)

/-- The lower arc of the zigzag with one bend. -/
theorem zigzagCups_one : zigzagCups X Y 1 = bendL X Y := by
  show (λ_ X).inv ≫ (η_ X Y ≫ 𝟙 X ▷ Y) ▷ X ≫ (α_ X Y X).hom = _
  rw [id_whiskerRight, Category.comp_id]
  rfl

/-- The first bend of a zigzag, followed by the others on its first strand. -/
theorem zigzagCups_succ (k : ℕ) :
    zigzagCups X Y (k + 1) = bendL X Y ≫ zigzagCups X Y k ▷ (Y ⊗ X) := by
  rw [zigzagCups_add X Y k 1, zigzagCups_one]
  rfl

/-- Two bends of a strand, the second on the first strand or on the last one. -/
theorem bendL_comp_bendL_whiskerRight :
    bendL X Y ≫ bendL X Y ▷ (Y ⊗ X) =
      bendL X Y ≫ X ◁ (Y ◁ bendL X Y ≫ (α_ Y X (Y ⊗ X)).inv) ≫ (α_ X (Y ⊗ X) (Y ⊗ X)).inv := by
  calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ X Y ≫ η_ X Y ▷ (X ⊗ Y)) ▷ X ⊗≫ 𝟙 _ := by
        rw [bendL]
        monoidal
    _ = _ := by
        rw [whisker_exchange, bendL]
        monoidal

/-- The lower arcs of a zigzag with one more bend on its last strand. -/
theorem zigzagCups_succ_eq_bend : ∀ k : ℕ,
    zigzagCups X Y (k + 1) = zigzagCups X Y k ≫ zigzagBend X Y k
  | 0 => by
    rw [zigzagCups_one]
    exact (Category.id_comp _).symm
  | k + 1 => by
    have key : ∀ {W : C} (f : X ⟶ W), bendL X Y ≫ (bendL X Y ≫ f ▷ (Y ⊗ X)) ▷ (Y ⊗ X) =
        (bendL X Y ≫ f ▷ (Y ⊗ X)) ≫
          W ◁ (Y ◁ bendL X Y ≫ (α_ Y X (Y ⊗ X)).inv) ≫ (α_ W (Y ⊗ X) (Y ⊗ X)).inv := fun f => by
      rw [comp_whiskerRight, reassoc_of% bendL_comp_bendL_whiskerRight, Category.assoc,
        ← whisker_exchange_assoc, associator_inv_naturality_left]
    rw [zigzagCups_succ X Y (k + 1), zigzagCups_succ X Y k]
    exact key (zigzagCups X Y k)

/-- The upper arcs of a zigzag with one more bend, its last upper arc first. -/
theorem zigzagCaps_succ_eq_unbend (k : ℕ) :
    zigzagCaps X Y (k + 1) = zigzagUnbend X Y k ≫ zigzagCaps X Y k := by
  have h : (zigzagCaps X Y k ⊗ₘ ε_ X Y) ≫ (ρ_ X).hom =
      (zigzagObj X Y k ◁ ε_ X Y ≫ (ρ_ _).hom) ≫ zigzagCaps X Y k := by
    rw [tensorHom_def', Category.assoc, Category.assoc, rightUnitor_naturality]
  exact h

/-- The lower arcs of a zigzag with one more bend, made last and in any place. -/
theorem zigzagCups_comp_cupAt (i : ℕ) : ∀ k : ℕ,
    zigzagCups X Y (k + 1) = zigzagCups X Y k ≫ cupAt X Y k i
  | 0 => zigzagCups_succ_eq_bend X Y 0
  | k + 1 => by
    by_cases h : i ≤ k
    · have e : cupAt X Y (k + 1) i = cupAt X Y k i ▷ (Y ⊗ X) := if_pos h
      refine Eq.trans ?_ (congrArg (fun f => zigzagCups X Y (k + 1) ≫ f) e.symm)
      refine (zigzagCups_succ X Y (k + 1)).trans ?_
      have h₁ : zigzagCups X Y (k + 1) ▷ (Y ⊗ X) =
          zigzagCups X Y k ▷ (Y ⊗ X) ≫ cupAt X Y k i ▷ (Y ⊗ X) := by
        rw [zigzagCups_comp_cupAt i k, comp_whiskerRight]
      refine (congrArg (fun f => bendL X Y ≫ f) h₁).trans ((Category.assoc _ _ _).symm.trans ?_)
      exact congrArg (fun f => f ≫ cupAt X Y k i ▷ (Y ⊗ X)) (zigzagCups_succ X Y k).symm
    · have e : cupAt X Y (k + 1) i = zigzagBend X Y (k + 1) := if_neg h
      exact (zigzagCups_succ_eq_bend X Y (k + 1)).trans
        (congrArg (fun f => zigzagCups X Y (k + 1) ≫ f) e.symm)

/-- The upper arcs of a zigzag with one more bend, the arc in any one place first. -/
theorem capAt_comp_zigzagCaps (i : ℕ) : ∀ k : ℕ,
    zigzagCaps X Y (k + 1) = capAt X Y k i ≫ zigzagCaps X Y k
  | 0 => zigzagCaps_succ_eq_unbend X Y 0
  | k + 1 => by
    by_cases h : i ≤ k
    · have e : capAt X Y (k + 1) i = capAt X Y k i ▷ (Y ⊗ X) := if_pos h
      refine Eq.trans ?_ (congrArg (fun f => f ≫ zigzagCaps X Y (k + 1)) e.symm)
      show (zigzagCaps X Y (k + 1) ⊗ₘ ε_ X Y) ≫ (ρ_ X).hom =
        capAt X Y k i ▷ (Y ⊗ X) ≫ (zigzagCaps X Y k ⊗ₘ ε_ X Y) ≫ (ρ_ X).hom
      rw [capAt_comp_zigzagCaps i k]
      simp only [tensorHom_def, comp_whiskerRight, Category.assoc]
    · have e : capAt X Y (k + 1) i = zigzagUnbend X Y (k + 1) := if_neg h
      exact (zigzagCaps_succ_eq_unbend X Y (k + 1)).trans
        (congrArg (fun f => f ≫ zigzagCaps X Y (k + 1)) e.symm)

/-- The upper arc in the place `k` is the last one. -/
theorem capAt_self : ∀ k : ℕ, capAt X Y k k = zigzagUnbend X Y k
  | 0 => rfl
  | k + 1 => if_neg (Nat.not_succ_le_self k)

/-- A morphism beside the last two strands can be moved past the last upper arc. -/
theorem whiskerRight_comp_zigzagUnbend (k : ℕ) (f : zigzagObj X Y k ⟶ zigzagObj X Y k) :
    f ▷ (Y ⊗ X) ≫ zigzagUnbend X Y k = zigzagUnbend X Y k ≫ f := by
  have h : f ▷ (Y ⊗ X) ≫ zigzagObj X Y k ◁ ε_ X Y ≫ (ρ_ _).hom =
      (zigzagObj X Y k ◁ ε_ X Y ≫ (ρ_ _).hom) ≫ f := by
    rw [← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc]
  exact h

/-- The last upper arc joins the last two of the last three strands. -/
theorem unbend_eq_unbendL (W : C) :
    (W ⊗ Y ⊗ X) ◁ ε_ X Y ≫ (ρ_ _).hom =
      (α_ W (Y ⊗ X) (Y ⊗ X)).hom ≫ W ◁ ((α_ Y X (Y ⊗ X)).hom ≫ Y ◁ unbendL X Y) := by
  rw [unbendL]
  monoidal

/-- Four strands, bracketed as three strands and one or as two pairs. -/
def bendShift : (Y ⊗ X ⊗ Y) ⊗ X ≅ (Y ⊗ X) ⊗ Y ⊗ X :=
  (α_ Y (X ⊗ Y) X) ≪≫ whiskerLeftIso Y (α_ X Y X) ≪≫ (α_ Y X (Y ⊗ X)).symm

/-- A lower arc between the strands `Y` and `X` is on the left of one and on the right of the
other. -/
theorem bendL_eq_bendR :
    Y ◁ bendL X Y ≫ (α_ Y X (Y ⊗ X)).inv = bendR X Y ▷ X ≫ (bendShift X Y).hom := by
  simp only [bendL, bendR, bendShift, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  monoidal

/-- The upper arc before the last two strands joins the first two of three strands. -/
theorem unbend_whiskerRight_eq_unbendR (W : C) :
    (W ◁ ε_ X Y ≫ (ρ_ W).hom) ▷ (Y ⊗ X) =
      (α_ W (Y ⊗ X) (Y ⊗ X)).hom ≫ W ◁ ((bendShift X Y).inv ≫ unbendR X Y ▷ X) := by
  simp only [unbendR, bendShift, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv]
  monoidal

/-- A zigzag without bends on the first strand changes nothing. -/
theorem zigzagIns_zero : ∀ (j : ℕ) (e : zigzagObj X Y j = zigzagObj X Y (0 + j)),
    zigzagIns X Y 0 j = eqToHom e
  | 0, _ => rfl
  | j + 1, e => by
    have e' : zigzagObj X Y j = zigzagObj X Y (0 + j) := by rw [Nat.zero_add]
    have h : zigzagIns X Y 0 j ▷ (Y ⊗ X) = eqToHom (congrArg (fun W => W ⊗ (Y ⊗ X)) e') := by
      rw [zigzagIns_zero j e', eqToHom_whiskerRight]
    exact h

/-- A zigzag with one more bend on the first strand: the last bend is made in the first place. -/
theorem zigzagIns_succ (k : ℕ) :
    ∀ (j : ℕ) (e : zigzagObj X Y (k + j + 1) = zigzagObj X Y (k + 1 + j)),
      zigzagIns X Y (k + 1) j = zigzagIns X Y k j ≫ cupAt X Y (k + j) 0 ≫ eqToHom e
  | 0, e => by
    have h := zigzagCups_comp_cupAt X Y 0 k
    refine h.trans ?_
    exact congrArg (fun f => zigzagCups X Y k ≫ f) (Category.comp_id _).symm
  | j + 1, e => by
    have e' : zigzagObj X Y (k + j + 1) = zigzagObj X Y (k + 1 + j) := by
      rw [Nat.add_right_comm]
    have h : zigzagIns X Y (k + 1) j ▷ (Y ⊗ X) = zigzagIns X Y k j ▷ (Y ⊗ X) ≫
        cupAt X Y (k + j) 0 ▷ (Y ⊗ X) ≫ eqToHom (congrArg (fun W => W ⊗ (Y ⊗ X)) e') := by
      rw [zigzagIns_succ k j e', comp_whiskerRight, comp_whiskerRight, eqToHom_whiskerRight]
    have h' : cupAt X Y (k + j + 1) 0 = cupAt X Y (k + j) 0 ▷ (Y ⊗ X) := if_pos (Nat.zero_le _)
    refine h.trans ?_
    exact congrArg (fun f => zigzagIns X Y k (j + 1) ≫ f ≫ eqToHom e) h'.symm

variable {X Y}

/-- A morphism that disappears under the upper arcs of a zigzag also does so when the zigzag is
drawn on the first strand of another one. -/
theorem zigzagStab_comp_zigzagOut {k : ℕ} {t : zigzagObj X Y k ⟶ zigzagObj X Y k}
    (h : t ≫ zigzagCaps X Y k = zigzagCaps X Y k) : ∀ j : ℕ,
    zigzagStab X Y t j ≫ zigzagOut X Y k j = zigzagOut X Y k j
  | 0 => h
  | j + 1 => (comp_whiskerRight _ _ _).symm.trans
      (congrArg (fun f => f ▷ (Y ⊗ X)) (zigzagStab_comp_zigzagOut h j))

/-- A morphism that disappears over the lower arcs of a zigzag also does so when the zigzag is
drawn on the first strand of another one. -/
theorem zigzagIns_comp_zigzagStab {k : ℕ} {b : zigzagObj X Y k ⟶ zigzagObj X Y k}
    (h : zigzagCups X Y k ≫ b = zigzagCups X Y k) : ∀ j : ℕ,
    zigzagIns X Y k j ≫ zigzagStab X Y b j = zigzagIns X Y k j
  | 0 => h
  | j + 1 => (comp_whiskerRight _ _ _).symm.trans
      (congrArg (fun f => f ▷ (Y ⊗ X)) (zigzagIns_comp_zigzagStab h j))

end Pivotal
