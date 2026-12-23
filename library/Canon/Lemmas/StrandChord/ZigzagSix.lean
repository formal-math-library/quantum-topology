/-
Folds of products of placed copies of an associator on six strands onto two strands.
-/
import Canon.Lemmas.StrandChord.Zigzag
import Canon.Lemmas.StrandChord.AssociatorPull
import Canon.Lemmas.StrandChord.GlueSlide
import Canon.Lemmas.StrandChord.GluePull
import Canon.Lemmas.StrandChord.GlueCap
import Canon.Lemmas.StrandChord.GlueCabling
import Canon.Lemmas.StrandChord.GlueSupport
import Canon.Lemmas.StrandChord.MarkovValue

/-!
# Folding six strands onto two

The six strands `1, …, 6` (the indices `0, …, 5`) are glued to two strands: the strand `5` at
the bottom, the strand `4`, turned, above it and the strand `1` on top form the first, and the
strands `6`, `3` turned, `2` form the second.  This is the zigzag on each of the strands of the
cable `(12), (34), (56)`.  The gluing joins the tops of the strands `4, 5` and of the strands
`3, 6` by caps and the bottoms of the strands `1, 4` and of the strands `2, 3` by cups.  Below,
`Φ^{i,j,k}` is `Φ` placed on the strands `i, j, k`, each of which may be a cable, and the inverse
of a placed associator is written as `Φ` with its places reversed.

* `StrandChord.glue_six_left`: the fold of
  `Φ^{6,5,4} * Φ^{3,4,(56)} * Φ^{(12),(34),(56)} * (Φ^{(34),2,1} * Φ^{2,3,4})` is
  `φ * λ^{(12)} * χ`, for `λ^{(12)}` the zigzag cabled along both strands.  The first two factors
  and the last two factors slide out of the gluing past the cabled middle factor, and the gluing
  of the middle factor is the cabled zigzag.
* `StrandChord.glue_six_right`: for an associator, the fold of
  `Φ^{6,5,4} * (Φ^{(3456),2,1} * Φ^{2,3,(456)} * Φ^{(23),4,(56)} * Φ^{1,(234),(56)})` is
  `λ^{1} * λ^{2}`, the product of the zigzags on the two strands.  Factors cabled along a cap on
  top, or along a cup at the bottom, lose the two strands, and a placed associator one of whose
  places is empty is `1`; with the pentagon on the strands `1, 4, 5, 6` this leaves
  `Φ^{2,3,6} * Φ^{1,4,5}`.
* `StrandChord.IsAssociator.pull_pentagon_six`: the two products under the gluings agree after
  their common first factor `Φ^{6,5,4}`, by two pentagons.
* `StrandChord.foldPhi_mul_foldChi`: `φ * χ * λ^{(12)} = λ^{1} * λ^{2}` for an associator.
-/

namespace StrandChord

open CompletedChordAlgebra

variable {R : Type*} [CommRing R]

/-- The six strands are glued at distinct places of the two strands. -/
private theorem injective_six : Function.Injective
    (![((0 : Fin 2), 2), (1, 2), (1, 1), (0, 1), (0, 0), (1, 0)] : Fin 6 → Fin 2 × ℕ) := by
  decide

/-- The gluing joins the tops of the strands `5` and `4` by a cap. -/
private theorem isCap_six_four_three : Diagram.IsCap
    (![((0 : Fin 2), 2), (1, 2), (1, 1), (0, 1), (0, 0), (1, 0)] : Fin 6 → Fin 2 × ℕ)
    ![false, false, true, true, false, false] 4 3 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- The gluing joins the tops of the strands `6` and `3` by a cap. -/
private theorem isCap_six_five_two : Diagram.IsCap
    (![((0 : Fin 2), 2), (1, 2), (1, 1), (0, 1), (0, 0), (1, 0)] : Fin 6 → Fin 2 × ℕ)
    ![false, false, true, true, false, false] 5 2 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- The gluing joins the bottoms of the strands `1` and `4` by a cup. -/
private theorem isCup_six_zero_three : Diagram.IsCup
    (![((0 : Fin 2), 2), (1, 2), (1, 1), (0, 1), (0, 0), (1, 0)] : Fin 6 → Fin 2 × ℕ)
    ![false, false, true, true, false, false] 0 3 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- The gluing joins the bottoms of the strands `2` and `3` by a cup. -/
private theorem isCup_six_one_two : Diagram.IsCup
    (![((0 : Fin 2), 2), (1, 2), (1, 1), (0, 1), (0, 0), (1, 0)] : Fin 6 → Fin 2 × ℕ)
    ![false, false, true, true, false, false] 1 2 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- The fold of `Φ^{6,5,4} * Φ^{3,4,(56)} * Φ^{(12),(34),(56)} * (Φ^{(34),2,1} * Φ^{2,3,4})` on
six strands onto two is `φ * λ^{(12)} * χ`. -/
theorem glue_six_left (Φ : CompletedChordAlgebra R (Fin 3)) :
    glue R ![((0 : Fin 2), 2), (1, 2), (1, 1), (0, 1), (0, 0), (1, 0)]
        ![false, false, true, true, false, false]
        (pull R ![none, none, none, some 2, some 1, some 0] Φ *
            pull R ![none, none, some 0, some 1, some 2, some 2] Φ *
          pull R ![some 0, some 0, some 1, some 1, some 2, some 2] Φ *
          (pull R ![some 2, some 1, some 0, some 0, none, none] Φ *
            pull R ![none, some 0, some 1, some 2, none, none] Φ)) =
      foldPhi Φ * pull R ![some 0, some 0] (zigzag R Φ) * foldChi Φ := by
  have hp := injective_six
  -- the three factors
  have hT : glue R ![((0 : Fin 2), 2), (1, 2), (1, 1), (0, 1), (0, 0), (1, 0)]
      ![false, false, true, true, false, false]
      (pull R ![none, none, none, some 2, some 1, some 0] Φ *
        pull R ![none, none, some 0, some 1, some 2, some 2] Φ) = foldChi Φ := by
    have e : pull R ![none, none, none, some 2, some 1, some 0] Φ *
        pull R ![none, none, some 0, some 1, some 2, some 2] Φ =
        pull R ![none, none, some 0, some 1, some 2, some 3]
          (pull R ![none, some 2, some 1, some 0] Φ *
            pull R ![some 0, some 1, some 2, some 2] Φ) := by
      have g1 : (fun c : Fin 6 => ((![none, none, some 0, some 1, some 2, some 3] :
          Fin 6 → Option (Fin 4)) c).bind ![none, some 2, some 1, some 0]) =
          (![none, none, none, some 2, some 1, some 0] : Fin 6 → Option (Fin 3)) := by
        funext c
        fin_cases c <;> rfl
      have g2 : (fun c : Fin 6 => ((![none, none, some 0, some 1, some 2, some 3] :
          Fin 6 → Option (Fin 4)) c).bind ![some 0, some 1, some 2, some 2]) =
          (![none, none, some 0, some 1, some 2, some 2] : Fin 6 → Option (Fin 3)) := by
        funext c
        fin_cases c <;> rfl
      rw [map_mul, pull_pull, pull_pull, g1, g2]
    have e1 : (fun s : Fin 4 => (![((0 : Fin 2), 2), (1, 2), (1, 1), (0, 1), (0, 0), (1, 0)] :
        Fin 6 → Fin 2 × ℕ) ((![2, 3, 4, 5] : Fin 4 → Fin 6) s)) =
        ![((1 : Fin 2), 1), (0, 1), (0, 0), (1, 0)] := by
      funext s
      fin_cases s <;> rfl
    have e2 : (fun s : Fin 4 => (![false, false, true, true, false, false] : Fin 6 → Bool)
        ((![2, 3, 4, 5] : Fin 4 → Fin 6) s)) = ![true, true, false, false] := by
      funext s
      fin_cases s <;> rfl
    rw [e, glue_pull_of_injective (e := (![2, 3, 4, 5] : Fin 4 → Fin 6)) (by decide) hp, e1, e2]
    rfl
  have hU : glue R ![((0 : Fin 2), 2), (1, 2), (1, 1), (0, 1), (0, 0), (1, 0)]
      ![false, false, true, true, false, false]
      (pull R ![some 2, some 1, some 0, some 0, none, none] Φ *
        pull R ![none, some 0, some 1, some 2, none, none] Φ) = foldPhi Φ := by
    have e : pull R ![some 2, some 1, some 0, some 0, none, none] Φ *
        pull R ![none, some 0, some 1, some 2, none, none] Φ =
        pull R ![some 0, some 1, some 2, some 3, none, none]
          (pull R ![some 2, some 1, some 0, some 0] Φ *
            pull R ![none, some 0, some 1, some 2] Φ) := by
      have g1 : (fun c : Fin 6 => ((![some 0, some 1, some 2, some 3, none, none] :
          Fin 6 → Option (Fin 4)) c).bind ![some 2, some 1, some 0, some 0]) =
          (![some 2, some 1, some 0, some 0, none, none] : Fin 6 → Option (Fin 3)) := by
        funext c
        fin_cases c <;> rfl
      have g2 : (fun c : Fin 6 => ((![some 0, some 1, some 2, some 3, none, none] :
          Fin 6 → Option (Fin 4)) c).bind ![none, some 0, some 1, some 2]) =
          (![none, some 0, some 1, some 2, none, none] : Fin 6 → Option (Fin 3)) := by
        funext c
        fin_cases c <;> rfl
      rw [map_mul, pull_pull, pull_pull, g1, g2]
    have e1 : (fun s : Fin 4 => (![((0 : Fin 2), 2), (1, 2), (1, 1), (0, 1), (0, 0), (1, 0)] :
        Fin 6 → Fin 2 × ℕ) ((![0, 1, 2, 3] : Fin 4 → Fin 6) s)) =
        ![((0 : Fin 2), 2), (1, 2), (1, 1), (0, 1)] := by
      funext s
      fin_cases s <;> rfl
    have e2 : (fun s : Fin 4 => (![false, false, true, true, false, false] : Fin 6 → Bool)
        ((![0, 1, 2, 3] : Fin 4 → Fin 6) s)) = ![false, false, true, true] := by
      funext s
      fin_cases s <;> rfl
    rw [e, glue_pull_of_injective (e := (![0, 1, 2, 3] : Fin 4 → Fin 6)) (by decide) hp, e1, e2]
    exact glue_congr_of_supportedOn (by decide) (by decide) (S := Set.univ) (by decide)
      (by decide) (by decide) fun d => ChordAlgebra.mem_supportedOn_univ _
  have hY : glue R ![((0 : Fin 2), 2), (1, 2), (1, 1), (0, 1), (0, 0), (1, 0)]
      ![false, false, true, true, false, false]
      (pull R ![some 0, some 0, some 1, some 1, some 2, some 2] Φ) =
      pull R ![some 0, some 0] (zigzag R Φ) :=
    (pull_glue R (p := ![((0 : Fin 1), 2), (0, 1), (0, 0)]) (r := ![false, true, false])
      (by decide) hp (by decide) (by decide) Φ).symm
  have sT : SupportedOn R ({2, 3, 4, 5} : Set (Fin 6))
      (pull R ![none, none, none, some 2, some 1, some 0] Φ *
        pull R ![none, none, some 0, some 1, some 2, some 2] Φ) := by
    refine SupportedOn.mul ((supportedOn_pull _ Φ).mono ?_) ((supportedOn_pull _ Φ).mono ?_) <;>
    · intro a ha
      fin_cases a <;> simp_all
  have sU : SupportedOn R ({0, 1, 2, 3} : Set (Fin 6))
      (pull R ![some 2, some 1, some 0, some 0, none, none] Φ *
        pull R ![none, some 0, some 1, some 2, none, none] Φ) := by
    refine SupportedOn.mul ((supportedOn_pull _ Φ).mono ?_) ((supportedOn_pull _ Φ).mono ?_) <;>
    · intro a ha
      fin_cases a <;> simp_all
  have cY2 : CommutesOn R ({4, 5} : Set (Fin 6))
      (pull R ![some 0, some 0, some 1, some 1, some 2, some 2] Φ) := by
    have h := commutesOn_pull (R := R)
      (![some 0, some 0, some 1, some 1, some 2, some 2] : Fin 6 → Option (Fin 3)) 2 Φ
    convert h using 1
    ext a
    fin_cases a <;> simp
  have cY0 : CommutesOn R ({0, 1} : Set (Fin 6))
      (pull R ![some 0, some 0, some 1, some 1, some 2, some 2] Φ) := by
    have h := commutesOn_pull (R := R)
      (![some 0, some 0, some 1, some 1, some 2, some 2] : Fin 6 → Option (Fin 3)) 0 Φ
    convert h using 1
    ext a
    fin_cases a <;> simp
  have cU : CommutesOn R ({4, 5} : Set (Fin 6))
      (pull R ![some 2, some 1, some 0, some 0, none, none] Φ *
        pull R ![none, some 0, some 1, some 2, none, none] Φ) := fun d B hB =>
    ChordAlgebra.commute_of_supportedOn_of_disjoint (S := ({0, 1, 2, 3} : Set (Fin 6)))
      (Set.disjoint_left.mpr (by decide)) (sU d) hB
  have s1 := glue_mul_of_cable_first hp (r := ![false, false, true, true, false, false])
    (C := ({4, 5} : Set (Fin 6))) (S := {2, 3, 4, 5})
    (U := {0, 1, 2, 3}) (by decide) (by decide) (by decide) (by decide) sT
    (fun d => ChordAlgebra.supportedOn_mono (fun a _ => by fin_cases a <;> simp)
      (ChordAlgebra.mem_supportedOn_univ _)) (cY2.mul cU)
  have s2 := glue_mul_of_cable_last hp (r := ![false, false, true, true, false, false])
    (C := ({0, 1} : Set (Fin 6))) (S := {0, 1, 2, 3})
    (U := {2, 3, 4, 5}) (by decide) (by decide) (by decide) (by decide) sU
    (fun d => ChordAlgebra.supportedOn_mono (fun a _ => by fin_cases a <;> simp)
      (ChordAlgebra.mem_supportedOn_univ _)) cY0
  rw [mul_assoc, s1, s2, hT, hU, hY]

section Associator

variable [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- On top, `Φ^{(3456),2,1}` disappears at the caps of the strands `4, 5` and `3, 6`. -/
private theorem glue_six_pull_cable_mul (h : IsAssociator R Φ)
    (X : CompletedChordAlgebra R (Fin 6)) :
    glue R ![((0 : Fin 2), 2), (1, 2), (1, 1), (0, 1), (0, 0), (1, 0)]
        ![false, false, true, true, false, false]
        (pull R ![some 2, some 1, some 0, some 0, some 0, some 0] Φ * X) =
      glue R ![((0 : Fin 2), 2), (1, 2), (1, 1), (0, 1), (0, 0), (1, 0)]
          ![false, false, true, true, false, false] X := by
  have o : pull R (fun a : Fin 6 => if a = 5 ∨ a = 2 then none else
      (fun a : Fin 6 => if a = 4 ∨ a = 3 then none else
        (![some 2, some 1, some 0, some 0, some 0, some 0] : Fin 6 → Option (Fin 3)) a) a) Φ =
      1 := h.pull_eq_one _ 0 (by decide)
  rw [glue_pull_mul_of_isCap R injective_six isCap_six_four_three
      (f := ![some 2, some 1, some 0, some 0, some 0, some 0]) rfl,
    glue_pull_mul_of_isCap R injective_six isCap_six_five_two (by decide), o, one_mul]

omit [Algebra ℚ R] in
/-- On top, `Φ^{2,3,(456)}` becomes `Φ^{2,3,6}` at the cap of the strands `4, 5`. -/
private theorem glue_six_pull_mul (Φ : CompletedChordAlgebra R (Fin 3))
    (X : CompletedChordAlgebra R (Fin 6)) :
    glue R ![((0 : Fin 2), 2), (1, 2), (1, 1), (0, 1), (0, 0), (1, 0)]
        ![false, false, true, true, false, false]
        (pull R ![none, some 0, some 1, some 2, some 2, some 2] Φ * X) =
      glue R ![((0 : Fin 2), 2), (1, 2), (1, 1), (0, 1), (0, 0), (1, 0)]
          ![false, false, true, true, false, false]
          (pull R ![none, some 0, some 1, none, none, some 2] Φ * X) := by
  have o : (fun a : Fin 6 => if a = 4 ∨ a = 3 then none else
      (![none, some 0, some 1, some 2, some 2, some 2] : Fin 6 → Option (Fin 3)) a) =
      ![none, some 0, some 1, none, none, some 2] := by
    funext a
    fin_cases a <;> rfl
  rw [glue_pull_mul_of_isCap R injective_six isCap_six_four_three
      (f := ![none, some 0, some 1, some 2, some 2, some 2]) rfl, o]

/-- At the bottom, `Φ^{(23),4,(56)} * Φ^{1,(234),(56)}` becomes `Φ^{1,4,(56)}` at the cup of the
strands `2, 3`. -/
private theorem glue_six_mul_pull_mul_pull (h : IsAssociator R Φ)
    (X : CompletedChordAlgebra R (Fin 6)) :
    glue R ![((0 : Fin 2), 2), (1, 2), (1, 1), (0, 1), (0, 0), (1, 0)]
        ![false, false, true, true, false, false]
        (X * (pull R ![none, some 0, some 0, some 1, some 2, some 2] Φ *
          pull R ![some 0, some 1, some 1, some 1, some 2, some 2] Φ)) =
      glue R ![((0 : Fin 2), 2), (1, 2), (1, 1), (0, 1), (0, 0), (1, 0)]
          ![false, false, true, true, false, false]
          (X * pull R ![some 0, none, none, some 1, some 2, some 2] Φ) := by
  have g1 : (fun c : Fin 6 => ((![some 0, some 1, some 1, some 2, some 3, some 4] :
      Fin 6 → Option (Fin 5)) c).bind ![none, some 0, some 1, some 2, some 2]) =
      (![none, some 0, some 0, some 1, some 2, some 2] : Fin 6 → Option (Fin 3)) := by
    funext c
    fin_cases c <;> rfl
  have g2 : (fun c : Fin 6 => ((![some 0, some 1, some 1, some 2, some 3, some 4] :
      Fin 6 → Option (Fin 5)) c).bind ![some 0, some 1, some 1, some 2, some 2]) =
      (![some 0, some 1, some 1, some 1, some 2, some 2] : Fin 6 → Option (Fin 3)) := by
    funext c
    fin_cases c <;> rfl
  have g3 : (fun c : Fin 6 => ((fun a : Fin 6 => if a = 1 ∨ a = 2 then none else
      (![some 0, some 1, some 1, some 2, some 3, some 4] : Fin 6 → Option (Fin 5)) a) c).bind
      ![none, some 0, some 1, some 2, some 2]) =
      (![none, none, none, some 1, some 2, some 2] : Fin 6 → Option (Fin 3)) := by
    funext c
    fin_cases c <;> rfl
  have g4 : (fun c : Fin 6 => ((fun a : Fin 6 => if a = 1 ∨ a = 2 then none else
      (![some 0, some 1, some 1, some 2, some 3, some 4] : Fin 6 → Option (Fin 5)) a) c).bind
      ![some 0, some 1, some 1, some 2, some 2]) =
      (![some 0, none, none, some 1, some 2, some 2] : Fin 6 → Option (Fin 3)) := by
    funext c
    fin_cases c <;> rfl
  have o : pull R ![none, none, none, some 1, some 2, some 2] Φ = 1 :=
    h.pull_eq_one _ 0 (by decide)
  have e : pull R ![none, some 0, some 0, some 1, some 2, some 2] Φ *
      pull R ![some 0, some 1, some 1, some 1, some 2, some 2] Φ =
      pull R ![some 0, some 1, some 1, some 2, some 3, some 4]
        (pull R ![none, some 0, some 1, some 2, some 2] Φ *
          pull R ![some 0, some 1, some 1, some 2, some 2] Φ) := by
    rw [map_mul, pull_pull, pull_pull, g1, g2]
  have e' : pull R (fun a : Fin 6 => if a = 1 ∨ a = 2 then none else
      (![some 0, some 1, some 1, some 2, some 3, some 4] : Fin 6 → Option (Fin 5)) a)
      (pull R ![none, some 0, some 1, some 2, some 2] Φ *
        pull R ![some 0, some 1, some 1, some 2, some 2] Φ) =
      pull R ![some 0, none, none, some 1, some 2, some 2] Φ := by
    rw [map_mul, pull_pull, pull_pull, g3, g4, o, one_mul]
  rw [e, glue_mul_pull_of_isCup R injective_six isCup_six_one_two
      (f := ![some 0, some 1, some 1, some 2, some 3, some 4]) rfl, e']

/-- The pentagon on the strands `1, 4, 5, 6`:
`Φ^{6,5,4} * Φ^{1,4,(56)} = Φ^{1,(45),6} * Φ^{1,4,5} * Φ^{6,5,(14)}`. -/
private theorem pull_six_pentagon (h : IsAssociator R Φ) :
    pull R ![none, none, none, some 2, some 1, some 0] Φ *
        pull R ![some 0, none, none, some 1, some 2, some 2] Φ =
      pull R ![some 0, none, none, some 1, some 1, some 2] Φ *
        pull R ![some 0, none, none, some 1, some 2, none] Φ *
        pull R ![some 2, none, none, some 2, some 1, some 0] Φ := by
  have hpent := h.pull_pentagon (κ := Fin 6) ![some 0, none, none, some 1, some 2, some 3]
    (f₁ := ![none, none, none, some 0, some 1, some 2])
    (f₂ := ![some 0, none, none, some 1, some 1, some 2])
    (f₃ := ![some 0, none, none, some 1, some 2, none])
    (f₄ := ![some 0, none, none, some 1, some 2, some 2])
    (f₅ := ![some 0, none, none, some 0, some 1, some 2])
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hK1 : pull R ![none, none, none, some 2, some 1, some 0] Φ *
      pull R ![none, none, none, some 0, some 1, some 2] Φ = 1 := h.pull_swap_mul (by decide)
  have h55 : pull R ![some 0, none, none, some 0, some 1, some 2] Φ *
      pull R ![some 2, none, none, some 2, some 1, some 0] Φ = 1 := h.mul_pull_swap (by decide)
  calc pull R ![none, none, none, some 2, some 1, some 0] Φ *
        pull R ![some 0, none, none, some 1, some 2, some 2] Φ
      = pull R ![none, none, none, some 2, some 1, some 0] Φ *
          (pull R ![some 0, none, none, some 1, some 2, some 2] Φ *
            pull R ![some 0, none, none, some 0, some 1, some 2] Φ) *
          pull R ![some 2, none, none, some 2, some 1, some 0] Φ := by
        rw [mul_assoc, mul_assoc (pull R ![some 0, none, none, some 1, some 2, some 2] Φ), h55,
          mul_one]
    _ = pull R ![some 0, none, none, some 1, some 1, some 2] Φ *
          pull R ![some 0, none, none, some 1, some 2, none] Φ *
          pull R ![some 2, none, none, some 2, some 1, some 0] Φ := by
        rw [← hpent, mul_assoc (pull R ![none, none, none, some 0, some 1, some 2] Φ),
          ← mul_assoc (pull R ![none, none, none, some 2, some 1, some 0] Φ), hK1, one_mul]

/-- At the bottom, `Φ^{6,5,(14)}` disappears at the cup of the strands `1, 4`. -/
private theorem glue_six_mul_pull (h : IsAssociator R Φ) (X : CompletedChordAlgebra R (Fin 6)) :
    glue R ![((0 : Fin 2), 2), (1, 2), (1, 1), (0, 1), (0, 0), (1, 0)]
        ![false, false, true, true, false, false]
        (X * pull R ![some 2, none, none, some 2, some 1, some 0] Φ) =
      glue R ![((0 : Fin 2), 2), (1, 2), (1, 1), (0, 1), (0, 0), (1, 0)]
          ![false, false, true, true, false, false] X := by
  have o : pull R (fun a : Fin 6 => if a = 0 ∨ a = 3 then none else
      (![some 2, none, none, some 2, some 1, some 0] : Fin 6 → Option (Fin 3)) a) Φ = 1 :=
    h.pull_eq_one _ 2 (by decide)
  rw [glue_mul_pull_of_isCup R injective_six isCup_six_zero_three
      (f := ![some 2, none, none, some 2, some 1, some 0]) rfl, o, mul_one]

/-- On top and below `Φ^{2,3,6}`, the factor `Φ^{1,(45),6}` disappears at the cap of the strands
`4, 5`. -/
private theorem glue_six_pull_mul_pull_mul (h : IsAssociator R Φ)
    (X : CompletedChordAlgebra R (Fin 6)) :
    glue R ![((0 : Fin 2), 2), (1, 2), (1, 1), (0, 1), (0, 0), (1, 0)]
        ![false, false, true, true, false, false]
        (pull R ![none, some 0, some 1, none, none, some 2] Φ *
          pull R ![some 0, none, none, some 1, some 1, some 2] Φ * X) =
      glue R ![((0 : Fin 2), 2), (1, 2), (1, 1), (0, 1), (0, 0), (1, 0)]
          ![false, false, true, true, false, false]
          (pull R ![none, some 0, some 1, none, none, some 2] Φ * X) := by
  have g1 : (fun c : Fin 6 => ((![some 0, some 1, some 2, some 3, some 3, some 4] :
      Fin 6 → Option (Fin 5)) c).bind ![none, some 0, some 1, none, some 2]) =
      (![none, some 0, some 1, none, none, some 2] : Fin 6 → Option (Fin 3)) := by
    funext c
    fin_cases c <;> rfl
  have g2 : (fun c : Fin 6 => ((![some 0, some 1, some 2, some 3, some 3, some 4] :
      Fin 6 → Option (Fin 5)) c).bind ![some 0, none, none, some 1, some 2]) =
      (![some 0, none, none, some 1, some 1, some 2] : Fin 6 → Option (Fin 3)) := by
    funext c
    fin_cases c <;> rfl
  have g3 : (fun c : Fin 6 => ((fun a : Fin 6 => if a = 4 ∨ a = 3 then none else
      (![some 0, some 1, some 2, some 3, some 3, some 4] : Fin 6 → Option (Fin 5)) a) c).bind
      ![none, some 0, some 1, none, some 2]) =
      (![none, some 0, some 1, none, none, some 2] : Fin 6 → Option (Fin 3)) := by
    funext c
    fin_cases c <;> rfl
  have g4 : (fun c : Fin 6 => ((fun a : Fin 6 => if a = 4 ∨ a = 3 then none else
      (![some 0, some 1, some 2, some 3, some 3, some 4] : Fin 6 → Option (Fin 5)) a) c).bind
      ![some 0, none, none, some 1, some 2]) =
      (![some 0, none, none, none, none, some 2] : Fin 6 → Option (Fin 3)) := by
    funext c
    fin_cases c <;> rfl
  have o : pull R ![some 0, none, none, none, none, some 2] Φ = 1 :=
    h.pull_eq_one _ 1 (by decide)
  have e : pull R ![none, some 0, some 1, none, none, some 2] Φ *
      pull R ![some 0, none, none, some 1, some 1, some 2] Φ =
      pull R ![some 0, some 1, some 2, some 3, some 3, some 4]
        (pull R ![none, some 0, some 1, none, some 2] Φ *
          pull R ![some 0, none, none, some 1, some 2] Φ) := by
    rw [map_mul, pull_pull, pull_pull, g1, g2]
  have e' : pull R (fun a : Fin 6 => if a = 4 ∨ a = 3 then none else
      (![some 0, some 1, some 2, some 3, some 3, some 4] : Fin 6 → Option (Fin 5)) a)
      (pull R ![none, some 0, some 1, none, some 2] Φ *
        pull R ![some 0, none, none, some 1, some 2] Φ) =
      pull R ![none, some 0, some 1, none, none, some 2] Φ := by
    rw [map_mul, pull_pull, pull_pull, g3, g4, o, mul_one]
  rw [e, glue_pull_mul_of_isCap R injective_six isCap_six_four_three
      (f := ![some 0, some 1, some 2, some 3, some 3, some 4]) rfl, e']

omit [Algebra ℚ R] in
/-- The fold of `Φ^{2,3,6} * Φ^{1,4,5}` is the product of the zigzags on the two strands. -/
private theorem glue_six_pull_mul_pull (Φ : CompletedChordAlgebra R (Fin 3)) :
    glue R ![((0 : Fin 2), 2), (1, 2), (1, 1), (0, 1), (0, 0), (1, 0)]
        ![false, false, true, true, false, false]
        (pull R ![none, some 0, some 1, none, none, some 2] Φ *
          pull R ![some 0, none, none, some 1, some 2, none] Φ) =
      pull R ![some 0, none] (zigzag R Φ) * pull R ![none, some 0] (zigzag R Φ) := by
  have c : Commute (pull R ![none, some 0, some 1, none, none, some 2] Φ)
      (pull R ![some 0, none, none, some 1, some 2, none] Φ) :=
    commute_pull_pull_of_disjoint R _ _ (by decide) Φ Φ
  have z0 : glue R ![((0 : Fin 2), 2), (1, 2), (1, 1), (0, 1), (0, 0), (1, 0)]
      ![false, false, true, true, false, false]
      (pull R ![some 0, none, none, some 1, some 2, none] Φ) =
      pull R ![some 0, none] (zigzag R Φ) :=
    (pull_glue R (p := ![((0 : Fin 1), 2), (0, 1), (0, 0)]) (r := ![false, true, false])
      (by decide) injective_six (by decide) (by decide) Φ).symm
  have z1 : glue R ![((0 : Fin 2), 2), (1, 2), (1, 1), (0, 1), (0, 0), (1, 0)]
      ![false, false, true, true, false, false]
      (pull R ![none, some 0, some 1, none, none, some 2] Φ) =
      pull R ![none, some 0] (zigzag R Φ) :=
    (pull_glue R (p := ![((0 : Fin 1), 2), (0, 1), (0, 0)]) (r := ![false, true, false])
      (by decide) injective_six (by decide) (by decide) Φ).symm
  rw [c.eq, ← z0, ← z1]
  refine glue_mul_of_supportedOn injective_six (S := {0, 3, 4}) (S' := {1, 2, 5}) (by decide)
    ((supportedOn_pull _ Φ).mono ?_) ((supportedOn_pull _ Φ).mono ?_) <;>
  · intro a ha
    fin_cases a <;> simp_all

/-- The fold of `Φ^{6,5,4} * (Φ^{(3456),2,1} * Φ^{2,3,(456)} * Φ^{(23),4,(56)} * Φ^{1,(234),(56)})`
on six strands onto two, for an associator `Φ`, is the product of the zigzags on the two
strands. -/
theorem glue_six_right (h : IsAssociator R Φ) :
    glue R ![((0 : Fin 2), 2), (1, 2), (1, 1), (0, 1), (0, 0), (1, 0)]
        ![false, false, true, true, false, false]
        (pull R ![none, none, none, some 2, some 1, some 0] Φ *
          (pull R ![some 2, some 1, some 0, some 0, some 0, some 0] Φ *
            pull R ![none, some 0, some 1, some 2, some 2, some 2] Φ *
            pull R ![none, some 0, some 0, some 1, some 2, some 2] Φ *
            pull R ![some 0, some 1, some 1, some 1, some 2, some 2] Φ)) =
      pull R ![some 0, none] (zigzag R Φ) * pull R ![none, some 0] (zigzag R Φ) := by
  -- `Φ^{6,5,4}` commutes with the factors cabled along the strands `4, 5, 6`
  have cAK : Commute (pull R ![some 2, some 1, some 0, some 0, some 0, some 0] Φ)
      (pull R ![none, none, none, some 2, some 1, some 0] Φ) :=
    commute_pull_pull_of_fibre R _ _ 0 (by decide) Φ Φ
  have cBK : Commute (pull R ![none, some 0, some 1, some 2, some 2, some 2] Φ)
      (pull R ![none, none, none, some 2, some 1, some 0] Φ) :=
    commute_pull_pull_of_fibre R _ _ 2 (by decide) Φ Φ
  rw [mul_assoc (pull R ![some 2, some 1, some 0, some 0, some 0, some 0] Φ *
      pull R ![none, some 0, some 1, some 2, some 2, some 2] Φ),
    mul_assoc (pull R ![some 2, some 1, some 0, some 0, some 0, some 0] Φ),
    ← mul_assoc (pull R ![none, none, none, some 2, some 1, some 0] Φ), ← cAK.eq,
    mul_assoc (pull R ![some 2, some 1, some 0, some 0, some 0, some 0] Φ),
    glue_six_pull_cable_mul h,
    ← mul_assoc (pull R ![none, none, none, some 2, some 1, some 0] Φ), ← cBK.eq,
    mul_assoc (pull R ![none, some 0, some 1, some 2, some 2, some 2] Φ), glue_six_pull_mul,
    ← mul_assoc (pull R ![none, some 0, some 1, none, none, some 2] Φ),
    glue_six_mul_pull_mul_pull h,
    mul_assoc (pull R ![none, some 0, some 1, none, none, some 2] Φ), pull_six_pentagon h,
    ← mul_assoc (pull R ![none, some 0, some 1, none, none, some 2] Φ), glue_six_mul_pull h,
    ← mul_assoc (pull R ![none, some 0, some 1, none, none, some 2] Φ),
    glue_six_pull_mul_pull_mul h, glue_six_pull_mul_pull]

/-- Two pentagons on the six strands `1, …, 6`:
`Φ^{3,4,(56)} * Φ^{(12),(34),(56)} * (Φ^{(34),2,1} * Φ^{2,3,4}) =
Φ^{(3456),2,1} * Φ^{2,3,(456)} * Φ^{(23),4,(56)} * Φ^{1,(234),(56)}`. -/
theorem IsAssociator.pull_pentagon_six (h : IsAssociator R Φ) :
    pull R ![none, none, some 0, some 1, some 2, some 2] Φ *
        pull R ![some 0, some 0, some 1, some 1, some 2, some 2] Φ *
        (pull R ![some 2, some 1, some 0, some 0, none, none] Φ *
          pull R ![none, some 0, some 1, some 2, none, none] Φ) =
      pull R ![some 2, some 1, some 0, some 0, some 0, some 0] Φ *
        pull R ![none, some 0, some 1, some 2, some 2, some 2] Φ *
        pull R ![none, some 0, some 0, some 1, some 2, some 2] Φ *
        pull R ![some 0, some 1, some 1, some 1, some 2, some 2] Φ := by
  -- the pentagon on the strands `2, 3, 4, (56)`
  have P1 := h.pull_pentagon (κ := Fin 6) ![none, some 0, some 1, some 2, some 3, some 3]
    (f₁ := ![none, none, some 0, some 1, some 2, some 2])
    (f₂ := ![none, some 0, some 1, some 1, some 2, some 2])
    (f₃ := ![none, some 0, some 1, some 2, none, none])
    (f₄ := ![none, some 0, some 1, some 2, some 2, some 2])
    (f₅ := ![none, some 0, some 0, some 1, some 2, some 2])
    (by decide) (by decide) (by decide) (by decide) (by decide)
  -- the pentagon on the strands `1, 2, (34), (56)`
  have P2 := h.pull_pentagon (κ := Fin 6) ![some 0, some 1, some 2, some 2, some 3, some 3]
    (f₁ := ![none, some 0, some 1, some 1, some 2, some 2])
    (f₂ := ![some 0, some 1, some 1, some 1, some 2, some 2])
    (f₃ := ![some 0, some 1, some 2, some 2, none, none])
    (f₄ := ![some 0, some 1, some 2, some 2, some 2, some 2])
    (f₅ := ![some 0, some 0, some 1, some 1, some 2, some 2])
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hA : pull R ![some 2, some 1, some 0, some 0, some 0, some 0] Φ *
      pull R ![some 0, some 1, some 2, some 2, some 2, some 2] Φ = 1 :=
    h.pull_swap_mul (by decide)
  have hU : pull R ![some 0, some 1, some 2, some 2, none, none] Φ *
      pull R ![some 2, some 1, some 0, some 0, none, none] Φ = 1 := h.mul_pull_swap (by decide)
  -- `Φ^{3,4,(56)}` commutes with `Φ^{(3456),2,1}`, and `Φ^{2,3,4}` with `Φ^{1,(234),(56)}`
  have C1 : Commute (pull R ![some 2, some 1, some 0, some 0, some 0, some 0] Φ)
      (pull R ![none, none, some 0, some 1, some 2, some 2] Φ) :=
    commute_pull_pull_of_fibre R _ _ 0 (by decide) Φ Φ
  have C2 : Commute (pull R ![some 0, some 1, some 1, some 1, some 2, some 2] Φ)
      (pull R ![none, some 0, some 1, some 2, none, none] Φ) :=
    commute_pull_pull_of_fibre R _ _ 1 (by decide) Φ Φ
  generalize pull R ![none, none, some 0, some 1, some 2, some 2] Φ = T at *
  generalize pull R ![some 0, some 0, some 1, some 1, some 2, some 2] Φ = M at *
  generalize pull R ![some 2, some 1, some 0, some 0, none, none] Φ = U' at *
  generalize pull R ![none, some 0, some 1, some 2, none, none] Φ = V at *
  generalize pull R ![some 2, some 1, some 0, some 0, some 0, some 0] Φ = A at *
  generalize pull R ![none, some 0, some 1, some 2, some 2, some 2] Φ = B at *
  generalize pull R ![none, some 0, some 0, some 1, some 2, some 2] Φ = C at *
  generalize pull R ![some 0, some 1, some 1, some 1, some 2, some 2] Φ = D at *
  generalize pull R ![none, some 0, some 1, some 1, some 2, some 2] Φ = N at *
  generalize pull R ![some 0, some 1, some 2, some 2, none, none] Φ = U at *
  generalize pull R ![some 0, some 1, some 2, some 2, some 2, some 2] Φ = A' at *
  calc T * M * (U' * V) = T * (A * (A' * M)) * (U' * V) := by
        rw [← mul_assoc A, hA, one_mul]
    _ = T * (A * (N * D * U)) * (U' * V) := by rw [P2]
    _ = T * A * N * D * (U * U') * V := by simp only [mul_assoc]
    _ = A * (T * N * V) * D := by
        rw [hU, mul_one, ← C1.eq, mul_assoc (A * T * N), C2.eq]
        simp only [mul_assoc]
    _ = A * B * C * D := by rw [P1, ← mul_assoc A]

/-- For an associator `Φ`, the folds `φ` and `χ` and the zigzag `λ`:
`φ * χ * λ^{(12)} = λ^{1} * λ^{2}`, where `λ^{(12)}` is the zigzag cabled along both strands. -/
theorem foldPhi_mul_foldChi (h : IsAssociator R Φ) :
    foldPhi Φ * foldChi Φ * pull R ![some 0, some 0] (zigzag R Φ) =
      pull R ![some 0, none] (zigzag R Φ) * pull R ![none, some 0] (zigzag R Φ) := by
  have hc : (![some 0, some 0] : Fin 2 → Option (Fin 1)) = fun _ => some 0 := by
    funext a
    fin_cases a <;> rfl
  have c : Commute (pull R ![some 0, some 0] (zigzag R Φ)) (foldChi Φ) := by
    rw [hc]
    exact commute_pull_const R 0 _ _
  rw [mul_assoc, ← c.eq, ← mul_assoc, ← glue_six_left, ← glue_six_right h,
    ← h.pull_pentagon_six]
  simp only [mul_assoc]

end Associator

end StrandChord
