/-
The strands of the presented symmetric category.
-/
import Canon.Lemmas.Tangle.Symmetric.Strands
import Canon.Lemmas.Tangle.Symmetric.Presented

/-!
# The strands of the presented symmetric category

The one-letter words of the presented symmetric category, with their cups, caps and full turns, are
strands in the sense of `SymmetricStrands.Strands`.

## Main definitions

* `TangleB.SymCat.strands`: the strands.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace TangleB.SymCat

/-- The one-letter word. -/
abbrev pt (s : Bool) : SymCat := proj.obj (RibbonCat.pt s)

/-- The full turn of a strand. -/
noncomputable def turn (s : Bool) : pt s ⟶ pt s := proj.map (RibbonCat.twistPt s).hom

/-- The cup of two strands of different signs. -/
noncomputable def cup : (s t : Bool) → s ≠ t → (𝟙_ SymCat ⟶ pt s ⊗ pt t)
  | true, false, _ => proj.map (RibbonCat.cup true)
  | false, true, _ => proj.map (RibbonCat.cup false)
  | true, true, h => absurd rfl h
  | false, false, h => absurd rfl h

/-- The cap of two strands of different signs. -/
noncomputable def cap : (s t : Bool) → s ≠ t → (pt s ⊗ pt t ⟶ 𝟙_ SymCat)
  | true, false, _ => proj.map (RibbonCat.cap false)
  | false, true, _ => proj.map (RibbonCat.cap true)
  | true, true, h => absurd rfl h
  | false, false, h => absurd rfl h

theorem map_curlR (s : Bool) : proj.map (RibbonCat.curlR true s) =
    proj.map (RibbonCat.curlR false s) := by
  have h : ∀ p, RibbonCat.curlR p s = (ρ_ (RibbonCat.pt s)).inv ≫
      RibbonCat.pt s ◁ RibbonCat.cup s ≫
      (α_ (RibbonCat.pt s) (RibbonCat.pt s) (RibbonCat.pt (!s))).inv ≫
      (bif p then (RibbonCat.X s s).hom else (RibbonCat.X s s).inv) ▷ RibbonCat.pt (!s) ≫
      (α_ (RibbonCat.pt s) (RibbonCat.pt s) (RibbonCat.pt (!s))).hom ≫
      RibbonCat.pt s ◁ RibbonCat.cap' s ≫ (ρ_ (RibbonCat.pt s)).hom := by
    intro p
    cases p <;> rfl
  rw [h, h]
  exact Quot.sound (.comp_left _ (.comp_left _ (.comp_left _ (.comp_right _
    (.whiskerRight _ (.of (Flip.mk s s)))))))

theorem turn_turn (s : Bool) : turn s ≫ turn s = 𝟙 _ :=
  (congrArg (fun f => f ≫ turn s) (map_curlR s)).trans
    (congrArg (Quot.mk _) (RibbonCat.twistPt s).inv_hom_id)

/-- The cup of the strands of signs `s` and `!s`. -/
noncomputable abbrev cupR (s : Bool) : 𝟙_ SymCat ⟶ pt s ⊗ pt (!s) := proj.map (RibbonCat.cup s)

/-- The cup of the strands of signs `!s` and `s`. -/
noncomputable abbrev cupL (s : Bool) : 𝟙_ SymCat ⟶ pt (!s) ⊗ pt s := proj.map (RibbonCat.cup' s)

/-- The cap of the strands of signs `!s` and `s`. -/
noncomputable abbrev capR (s : Bool) : pt (!s) ⊗ pt s ⟶ 𝟙_ SymCat := proj.map (RibbonCat.cap s)

/-- The cap of the strands of signs `s` and `!s`. -/
noncomputable abbrev capL (s : Bool) : pt s ⊗ pt (!s) ⟶ 𝟙_ SymCat := proj.map (RibbonCat.cap' s)

theorem cupR_turn (s : Bool) : cupR s ≫ pt s ◁ turn (!s) = cupR s ≫ turn s ▷ pt (!s) := by
  have h : cupR s ≫ ((β_ (pt s) (pt (!s))).hom ≫ (β_ (pt (!s)) (pt s)).hom) ≫
      (turn s ⊗ₘ turn (!s)) = cupR s := congrArg proj.map (RibbonCat.cup_comp_twist s)
  rw [SymmetricCategory.symmetry, Category.id_comp] at h
  conv_lhs => rw [← h]
  rw [Category.assoc, tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, turn_turn,
    whiskerLeft_id, Category.comp_id]

theorem turn_capR (s : Bool) : pt (!s) ◁ turn s ≫ capR s = turn (!s) ▷ pt s ≫ capR s :=
  (congrArg proj.map (RibbonCat.twist_whiskerRight_comp_cap s)).symm

theorem braiding_capR (s : Bool) :
    (β_ (pt s) (pt (!s))).hom ≫ capR s = turn s ▷ pt (!s) ≫ capL s := by
  have h : capL s = turn s ▷ pt (!s) ≫ (β_ (pt s) (pt (!s))).hom ≫ capR s :=
    congrArg proj.map (RibbonCat.cap'_eq s)
  rw [h, ← comp_whiskerRight_assoc, turn_turn, id_whiskerRight, Category.id_comp]

theorem cupR_braiding (s : Bool) :
    cupR s ≫ (β_ (pt s) (pt (!s))).hom = cupL s ≫ pt (!s) ◁ turn s := by
  have h : cupL s = cupR s ≫ turn s ▷ pt (!s) ≫ (β_ (pt s) (pt (!s))).hom :=
    congrArg proj.map (RibbonCat.cup'_eq s)
  rw [h, BraidedCategory.braiding_naturality_left, Category.assoc, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, turn_turn, whiskerLeft_id, Category.comp_id]

theorem zig (s : Bool) : (λ_ (pt s)).inv ≫ cupR s ▷ pt s ≫ (α_ _ _ _).hom ≫ pt s ◁ capR s ≫
    (ρ_ _).hom = 𝟙 (pt s) := by
  have h : cupR s ▷ pt s ≫ (α_ _ _ _).hom ≫ pt s ◁ capR s = (λ_ (pt s)).hom ≫ (ρ_ (pt s)).inv :=
    congrArg proj.map (RibbonCat.pairing s).evaluation_coevaluation'
  rw [reassoc_of% h, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

theorem zag (s : Bool) : (ρ_ (pt (!s))).inv ≫ pt (!s) ◁ cupR s ≫ (α_ _ _ _).inv ≫
    capR s ▷ pt (!s) ≫ (λ_ _).hom = 𝟙 (pt (!s)) := by
  have h : pt (!s) ◁ cupR s ≫ (α_ _ _ _).inv ≫ capR s ▷ pt (!s) =
      (ρ_ (pt (!s))).hom ≫ (λ_ (pt (!s))).inv :=
    congrArg proj.map (RibbonCat.pairing s).coevaluation_evaluation'
  rw [reassoc_of% h, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

/-- The strands of the symmetric category. -/
noncomputable def strands : SymmetricStrands.Strands SymCat where
  X := pt
  cup {s t} h := cup s t h
  cap {s t} h := cap s t h
  turn := turn
  zig {s t} h := by
    cases s <;> cases t
    · exact absurd rfl h
    · exact zig false
    · exact zig true
    · exact absurd rfl h
  zag {s t} h := by
    cases s <;> cases t
    · exact absurd rfl h
    · exact zag false
    · exact zag true
    · exact absurd rfl h
  turn_turn := turn_turn
  cup_braiding {s t} h := by
    have key : ∀ s, cupR s ≫ (β_ (pt s) (pt (!s))).hom = cupL s ≫ turn (!s) ▷ pt s := by
      intro s
      rw [cupR_braiding]
      have h1 := cupR_turn (!s)
      cases s
      · exact h1
      · exact h1
    cases s <;> cases t
    · exact absurd rfl h
    · exact key false
    · exact key true
    · exact absurd rfl h
  braiding_cap {s t} h := by
    cases s <;> cases t
    · exact absurd rfl h
    · exact braiding_capR false
    · exact braiding_capR true
    · exact absurd rfl h
  cup_turn {s t} h := by
    cases s <;> cases t
    · exact absurd rfl h
    · exact cupR_turn false
    · exact cupR_turn true
    · exact absurd rfl h
  turn_cap {s t} h := by
    cases s <;> cases t
    · exact absurd rfl h
    · exact turn_capR true
    · exact turn_capR false
    · exact absurd rfl h

end TangleB.SymCat
