/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.InverseRelation
import Canon.Lemmas.StatementNotions.OblomkovRozansky.ClassesDistinct
import Canon.Lemmas.StatementNotions.OblomkovRozansky.WordClass

/-!
# The direction of the twist of a crossing

The negative crossing is the positive one, twisted by a character.  The inverse of this character
does not give an inverse of the positive crossing.

## Main results

* `RefinedNotions.isEmpty_iso_convolutionObj_of_inverse_twist`.
-/

noncomputable section

open CategoryTheory MatrixFactorization OblomkovRozansky OblomkovRozansky.ClassesDistinct

namespace RefinedNotions

/-- The diagonal entries of a torus element that tells the two directions of the twist apart. -/
def twistEntries : Fin 2 → ℂˣ :=
  ![Units.mk0 3 three_ne_zero, 1]

/-- An element of the group that fixes the origin of `𝒳_2`. -/
def twistElement : StrongGroup (GL (Fin 2) ℂ) 2 2 :=
  ((borelDiag twistEntries : borelSubgroup 2), fun _ => twistEntries, Units.mk0 2 two_ne_zero, 1)

theorem twistElement_smul :
    strongIncl (GL (Fin 2) ℂ) 2 2 twistElement • twoStrandOrigin = twoStrandOrigin := by
  show strongIncl (GL (Fin 2) ℂ) 2 2 twistElement •
      (⟨0, fun _ => 1, fun _ => 0, fun _ _ _ _ => rfl⟩ : ConfigPoint 2 2) = _
  refine ConfigPoint.ext ?_ (funext fun k => ?_) (funext fun k => ?_)
  · rw [smul_X]; simp [twoStrandOrigin]
  · rw [smul_g]; simp [twistElement, twoStrandOrigin, strongIncl]
  · rw [smul_Y]; simp [twoStrandOrigin]

/-- **The direction of the twist.**  On two strands, the positive crossing twisted by the inverse of
the character of the negative crossing is not an inverse of the positive crossing. -/
theorem isEmpty_iso_convolutionObj_of_inverse_twist {i : Fin (2 - 1)}
    {P Y U : MixedFactorization (configurationSpace 2 2) (potential 2)}
    (hP : IsPositiveCrossing i P) (hU : IsUnitFactorization U)
    (hY : IsKoszulStabilisation (crossingRow i) (crossingRowWeight i) (fun s => positiveBottom i s *
        (s.2.1 0 (leftStrand i) * (s.2.1 1 (rightStrand i))⁻¹)) (lowerCount 2 + 1) Y) :
    IsEmpty ((homotopyClass 2).obj (convolutionObj P Y) ≅ (homotopyClass 2).obj U) := by
  obtain rfl : i = ⟨0, by decide⟩ := Subsingleton.elim (α := Fin 1) _ _
  refine ⟨fun e => ?_⟩
  let N := negativeCrossingFactorization (n := 2) ⟨0, by decide⟩
  have hN : IsNegativeCrossing (n := 2) ⟨0, by decide⟩ N :=
    isNegativeCrossing_negativeCrossingFactorization _
  obtain ⟨c⟩ := nonempty_iso_convolutionObj_negative_positive hU hP hN
  obtain ⟨l⟩ := hU.nonempty_leftUnitor
  obtain ⟨r⟩ := hU.nonempty_rightUnitor
  -- the twisted crossing is then the negative one
  have f : (homotopyClass 2).obj N ≅ (homotopyClass 2).obj Y :=
    (r.app ((homotopyClass 2).obj N)).symm ≪≫
      (convolution 2).mapIso ((Iso.refl ((homotopyClass 2).obj N)).prod e.symm) ≪≫
      (convolutionAssociator ((homotopyClass 2).obj N) ((homotopyClass 2).obj P)
        ((homotopyClass 2).obj Y)).symm ≪≫
      (convolution 2).mapIso (c.prod (Iso.refl ((homotopyClass 2).obj Y))) ≪≫
      l.app ((homotopyClass 2).obj Y)
  let s := twistElement
  have hroot (g : Fin 2 → Fin 2 → ℂˣ) : ∏ a : Root 2 1, g a.row a.col = g 0 1 := by
    have : (Finset.univ : Finset (Root 2 1)) = {⟨0, 0, 1, by decide⟩} := by decide
    rw [this, Finset.prod_singleton]
  have hc : (crossingBottom (n := 2) ⟨0, by decide⟩ s : ℂ) = 1 / 24 := by
    rw [crossingBottom, unitBottom, hroot fun i j => s.2.1 0 j * (s.2.1 0 i)⁻¹]
    simp [s, twistElement, twistEntries, leftStrand, lowerCount]
    norm_num
  -- the bottom of the negative crossing has the eigenvalue `1 / 24`, which nothing else has
  obtain ⟨b, hb, hp, -⟩ := hN
  obtain ⟨y, hy, -⟩ := hY
  have hb0 : ((positiveBottom (n := 2) ⟨0, by decide⟩ s : ℂˣ) : ℂ) = 1 / 8 := by
    rw [positiveBottom, Units.val_mul, hc]
    simp [s, twistElement, twistEntries, leftStrand, rightStrand]
    norm_num
  refine (isEmpty_iso_of_eigenvalue b y (A₀ := ∅) rfl twistElement_smul (fun A => hb s A)
    (fun A => hy s A) (by simp) (hp ∅) (fun A hA => ?_) fun A => ?_).false f
  · rw [Finset.prod_empty, mul_one, hc, Units.val_mul, hc]
    rcases rootSets_two A with rfl | rfl | rfl | rfl
    · exact absurd rfl hA
    all_goals
      simp [crossingRowWeight, unitRowWeight, crossingRoot, leftStrand, rightStrand, s,
        twistElement, twistEntries, Root.ext_iff]
      try norm_num
  · rw [Finset.prod_empty, mul_one, hc, Units.val_mul, Units.val_mul, hb0]
    rcases rootSets_two A with rfl | rfl | rfl | rfl <;>
      simp [crossingRowWeight, unitRowWeight, crossingRoot, leftStrand, rightStrand, s,
        twistElement, twistEntries, Root.ext_iff] <;> norm_num

end RefinedNotions

end
