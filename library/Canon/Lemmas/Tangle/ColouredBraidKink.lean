/-
Kinks of a bent strand in the category of framed tangles: the full twist of the first two of
three strands directed downwards, upwards and downwards, closed by an arc below the first two and
an arc above the last two, is the straight ribbon with two full left-handed turns.
-/
import Canon.Lemmas.Tangle.ColouredBraid
import Canon.Lemmas.Pivotal.Zigzag
import Canon.Lemmas.Tangle.Ribbon.TwistPowers

open CategoryTheory MonoidalCategory

namespace TangleB

namespace FT

/-- A pure braid drawn on a word, followed by its inverse drawn on the word, is the identity. -/
theorem colouredBraid_inv_comp (v : List Bool) {n : ℕ} (h : v.length = n)
    (β : ↥(Braid.PureBraidGroup n)) : colouredBraid v h β⁻¹ ≫ colouredBraid v h β = 𝟙 (of v) := by
  rw [← colouredBraid_mul, mul_inv_cancel, colouredBraid_one]

/-- The inverse of the square of the first generator, drawn on a word of at least two letters,
is the inverse of the double braiding of the strands on its first two letters beside the strands
on the others. -/
theorem colouredBraid_σ_zero_sq_inv (a b : Bool) (w : List Bool) {n : ℕ}
    (h : (a :: b :: w).length = n) (i : Fin (n - 1)) (hi : i.val = 0)
    (hmem : Braid.BraidGroup.σ i ^ 2 ∈ Braid.PureBraidGroup n) :
    colouredBraid (a :: b :: w) h (⟨Braid.BraidGroup.σ i ^ 2, hmem⟩ : ↥(Braid.PureBraidGroup n))⁻¹ =
      (((β_ (of [b]) (of [a])).inv ≫ (β_ (of [a]) (of [b])).inv) ▷ of w :
        of (a :: b :: w) ⟶ of (a :: b :: w)) := by
  have h1 := colouredBraid_inv_comp (a :: b :: w) h ⟨Braid.BraidGroup.σ i ^ 2, hmem⟩
  rw [colouredBraid_σ_zero_sq a b w h i hi hmem] at h1
  have h2 : (((β_ (of [a]) (of [b])).hom ≫ (β_ (of [b]) (of [a])).hom) ▷ of w :
      of (a :: b :: w) ⟶ of (a :: b :: w)) ≫
      (((β_ (of [b]) (of [a])).inv ≫ (β_ (of [a]) (of [b])).inv) ▷ of w :
        of (a :: b :: w) ⟶ of (a :: b :: w)) = 𝟙 (of (a :: b :: w)) := by
    refine (comp_whiskerRight _ _ _).symm.trans ?_
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
    exact id_whiskerRight _ _
  have h3 := congrArg (fun f => f ≫ (((β_ (of [b]) (of [a])).inv ≫ (β_ (of [a]) (of [b])).inv) ▷
    of w : of (a :: b :: w) ⟶ of (a :: b :: w))) h1
  simp only [Category.assoc] at h3
  rw [h2] at h3
  exact (Category.comp_id _).symm.trans (h3.trans (Category.id_comp _))

section First

variable {n : ℕ} (h : [true, false, true].length = n) (i : Fin (n - 1)) (hi : i.val = 0)
  (hmem : Braid.BraidGroup.σ i ^ 2 ∈ Braid.PureBraidGroup n)

include hi in
/-- The full twist of the first two of the three strands of a zigzag with one bend closes to the
inverse of the twist of the one-letter word `[true]`, taken twice. -/
theorem zigzag_colouredBraid_σ_zero_sq :
    Pivotal.zigzagCups (of [true]) (of [true])ᘁ 1 ≫
      (colouredBraid [true, false, true] h ⟨Braid.BraidGroup.σ i ^ 2, hmem⟩ :
        Pivotal.zigzagObj (of [true]) (of [true])ᘁ 1 ⟶
          Pivotal.zigzagObj (of [true]) (of [true])ᘁ 1) ≫
      Pivotal.zigzagCaps (of [true]) (of [true])ᘁ 1 =
      FT.twist.inv.app (of [true]) ≫ FT.twist.inv.app (of [true]) := by
  refine Eq.trans ?_ (Pivotal.zigzagCups_one_comp_whiskerRight_comp_zigzagCaps_one (of [true])
    (of [true])ᘁ _ _ (Pivotal.coevaluation_comp_braiding_comp_braiding isRibbon_twist (of [true])))
  refine congrArg (fun f => Pivotal.zigzagCups (of [true]) (of [true])ᘁ 1 ≫ f ≫
    Pivotal.zigzagCaps (of [true]) (of [true])ᘁ 1) ?_
  refine (colouredBraid_σ_zero_sq true false [true] h i hi hmem).trans ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

include hi in
/-- The inverse of the full twist of the first two of the three strands of a zigzag with one
bend closes to the twist of the one-letter word `[true]`, taken twice. -/
theorem zigzag_colouredBraid_σ_zero_sq_inv :
    Pivotal.zigzagCups (of [true]) (of [true])ᘁ 1 ≫
      (colouredBraid [true, false, true] h
        (⟨Braid.BraidGroup.σ i ^ 2, hmem⟩ : ↥(Braid.PureBraidGroup n))⁻¹ :
        Pivotal.zigzagObj (of [true]) (of [true])ᘁ 1 ⟶
          Pivotal.zigzagObj (of [true]) (of [true])ᘁ 1) ≫
      Pivotal.zigzagCaps (of [true]) (of [true])ᘁ 1 =
      FT.twist.hom.app (of [true]) ≫ FT.twist.hom.app (of [true]) := by
  refine Eq.trans ?_ (Pivotal.zigzagCups_one_comp_whiskerRight_comp_zigzagCaps_one (of [true])
    (of [true])ᘁ _ _ (Pivotal.coevaluation_comp_braiding_inv_comp_braiding_inv isRibbon_twist
      (of [true])))
  refine congrArg (fun f => Pivotal.zigzagCups (of [true]) (of [true])ᘁ 1 ≫ f ≫
    Pivotal.zigzagCaps (of [true]) (of [true])ᘁ 1) ?_
  refine (colouredBraid_σ_zero_sq_inv true false [true] h i hi hmem).trans ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end First

section Second

variable {n : ℕ} (h : [true, false, true].length = n) (i : Fin (n - 1)) (hi : i.val = 1)
  (hmem : Braid.BraidGroup.σ i ^ 2 ∈ Braid.PureBraidGroup n)

include hi in
/-- The full twist of the last two of the three strands of a zigzag with one bend closes to the
inverse of the twist of the one-letter word `[true]`, taken twice. -/
theorem zigzag_colouredBraid_σ_one_sq :
    Pivotal.zigzagCups (of [true]) (of [true])ᘁ 1 ≫
      (colouredBraid [true, false, true] h ⟨Braid.BraidGroup.σ i ^ 2, hmem⟩ :
        Pivotal.zigzagObj (of [true]) (of [true])ᘁ 1 ⟶
          Pivotal.zigzagObj (of [true]) (of [true])ᘁ 1) ≫
      Pivotal.zigzagCaps (of [true]) (of [true])ᘁ 1 =
      FT.twist.inv.app (of [true]) ≫ FT.twist.inv.app (of [true]) := by
  refine Eq.trans ?_ (Pivotal.zigzagCups_one_comp_whiskerLeft_comp_zigzagCaps_one (of [true])
    (of [true])ᘁ ((β_ (of [true])ᘁ (of [true])).hom ≫ (β_ (of [true]) (of [true])ᘁ).hom) _
    ((Category.assoc _ _ _).trans
      (Pivotal.braiding_comp_braiding_comp_evaluation isRibbon_twist (of [true]))))
  refine congrArg (fun f => Pivotal.zigzagCups (of [true]) (of [true])ᘁ 1 ≫ f ≫
    Pivotal.zigzagCaps (of [true]) (of [true])ᘁ 1) ?_
  refine (colouredBraid_σ_one_sq true false true [] h i hi hmem).trans ?_
  refine congrArg (fun f => (of [true] ◁ f : Pivotal.zigzagObj (of [true]) (of [true])ᘁ 1 ⟶
    Pivotal.zigzagObj (of [true]) (of [true])ᘁ 1)) ?_
  exact (whiskerRight_id _).trans ((Category.id_comp _).trans (Category.comp_id _))

end Second

section Both

variable {n : ℕ} (h : [true, false, true].length = n) (i j : Fin (n - 1)) (hi : i.val = 0)
  (hj : j.val = 1)
  (hmem : Braid.BraidGroup.σ j ^ 2 * Braid.BraidGroup.σ i ^ 2 ∈ Braid.PureBraidGroup n)

include hi hj in
/-- The full twist of the first two of the three strands of a zigzag with one bend, next to the
lower arc, with the full twist of the last two strands on top of it, next to the upper arc,
closes to the inverse of the twist of the one-letter word `[true]`, taken four times. -/
theorem zigzag_colouredBraid_σ_one_sq_mul_σ_zero_sq :
    Pivotal.zigzagCups (of [true]) (of [true])ᘁ 1 ≫
      (colouredBraid [true, false, true] h
        ⟨Braid.BraidGroup.σ j ^ 2 * Braid.BraidGroup.σ i ^ 2, hmem⟩ :
        Pivotal.zigzagObj (of [true]) (of [true])ᘁ 1 ⟶
          Pivotal.zigzagObj (of [true]) (of [true])ᘁ 1) ≫
      Pivotal.zigzagCaps (of [true]) (of [true])ᘁ 1 =
      (FT.twist.inv.app (of [true]) ≫ FT.twist.inv.app (of [true])) ≫
        FT.twist.inv.app (of [true]) ≫ FT.twist.inv.app (of [true]) := by
  refine Eq.trans ?_ (Pivotal.zigzagCups_one_comp_whiskerRight_comp_whiskerLeft_comp_zigzagCaps_one
    (of [true]) (of [true])ᘁ _ _
    (Pivotal.coevaluation_comp_braiding_comp_braiding isRibbon_twist (of [true]))
    ((β_ (of [true])ᘁ (of [true])).hom ≫ (β_ (of [true]) (of [true])ᘁ).hom) _
    ((Category.assoc _ _ _).trans
      (Pivotal.braiding_comp_braiding_comp_evaluation isRibbon_twist (of [true]))))
  refine Eq.trans (congrArg (fun f => Pivotal.zigzagCups (of [true]) (of [true])ᘁ 1 ≫ f ≫
    Pivotal.zigzagCaps (of [true]) (of [true])ᘁ 1) ?_) (congrArg (fun f =>
      Pivotal.zigzagCups (of [true]) (of [true])ᘁ 1 ≫ f) (Category.assoc _ _ _))
  have hi2 : Braid.BraidGroup.σ i ^ 2 ∈ Braid.PureBraidGroup n := Braid.PureBraidGroup.σ_sq_mem i
  have hj2 : Braid.BraidGroup.σ j ^ 2 ∈ Braid.PureBraidGroup n := Braid.PureBraidGroup.σ_sq_mem j
  refine (colouredBraid_mul [true, false, true] h ⟨Braid.BraidGroup.σ j ^ 2, hj2⟩
    ⟨Braid.BraidGroup.σ i ^ 2, hi2⟩).trans (congrArg₂ (· ≫ ·) ?_ ?_)
  · refine (colouredBraid_σ_zero_sq true false [true] h i hi hi2).trans ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · refine (colouredBraid_σ_one_sq true false true [] h j hj hj2).trans ?_
    refine congrArg (fun f => (of [true] ◁ f : Pivotal.zigzagObj (of [true]) (of [true])ᘁ 1 ⟶
      Pivotal.zigzagObj (of [true]) (of [true])ᘁ 1)) ?_
    exact (whiskerRight_id _).trans ((Category.id_comp _).trans (Category.comp_id _))

end Both

end FT

end TangleB
