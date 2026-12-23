/-
Values of the cells that account for the jumps of a level.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.DualHeight
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.CutDescent

/-!
# Potentials on part of the cells

A level has zero class when values of the cells change by its jumps across all glued regions.
Such values on some cells extend to further cells of which each has at most one region that is
glued into the larger set: they are then forced by the value beyond that region or free.

## Main definitions

* `PatternedComplex.IsPartialPotential`: values of some cells that account for the jumps there.

## Main results

* `PatternedComplex.IsPartialPotential.exists_extend`.
* `PatternedComplex.IsPartialPotential.hasZeroClass`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open scoped Classical

variable {C : PatternedComplex}

/-- Values of the cells that change by the jumps of `h` across the glued regions between cells
in `S`. -/
structure IsPartialPotential (h : Fin C.size → ℤ) (S : Fin C.size → Prop)
    (φ : Fin C.size → ℤ) : Prop where
  /-- One value for a cell of the set. -/
  cell_eq : ∀ d e, C.cellSetoid d e → S d → φ e = φ d
  /-- Across a glued region the value changes by the jump. -/
  glue : ∀ d, C.kind d = .glued → S d → S (C.glue d) → φ (C.glue d) = φ d + C.levelJump h d

namespace IsPartialPotential

variable {h φ : Fin C.size → ℤ} {S : Fin C.size → Prop}

/-- **Values on all cells give zero class.** -/
theorem hasZeroClass (hφ : IsPartialPotential h S φ) (hS : ∀ d, S d) : C.HasZeroClass h := by
  have hcf : C.IsCellFunction φ := fun d =>
    ⟨hφ.cell_eq d _ (StateCircles.circleSetoid_left C.rot C.flip d) (hS d),
      hφ.cell_eq d _ (StateCircles.circleSetoid_right C.rot C.flip d) (hS d)⟩
  refine ⟨φ, hcf, funext fun d => ?_⟩
  by_cases hd : C.kind d = .glued
  · rw [levelJump_of_glued (h := φ) hd, hcf.apply_next, hφ.glue d hd (hS d) (hS _)]
    ring
  · rw [levelJump_of_ne hd, levelJump_of_ne hd]

/-- **Values extend** to cells with at most one region glued into the larger set. -/
theorem exists_extend (hh : C.IsLevel h) (hφ : IsPartialPotential h S φ)
    (hS : ∀ d e, C.cellSetoid d e → S d → S e) {T : Fin C.size → Prop}
    (hT : ∀ d e, C.cellSetoid d e → T d → T e)
    (hone : ∀ d e, C.cellSetoid d e → ¬ S d → T d → C.kind d = .glued → C.kind e = .glued →
      T (C.glue d) → T (C.glue e) → C.SameRegion d e) :
    ∃ ψ, IsPartialPotential h T ψ := by
  -- of two new cells beside each other one is chosen to have none
  let key : Fin C.size → Fin C.size := fun d => (Quotient.mk C.cellSetoid d).out
  have hkey : ∀ {d e}, C.cellSetoid d e → key d = key e := fun he =>
    congrArg Quotient.out (Quotient.sound he)
  let val : Fin C.size → ℤ := fun y =>
    if S (C.glue y) then φ (C.glue y) - C.levelJump h y
    else if key (C.glue y) < key y then -C.levelJump h y else 0
  let ψ : Fin C.size → ℤ := fun d =>
    if S d then φ d
    else if hy : ∃ y, C.cellSetoid d y ∧ C.kind y = .glued ∧ T (C.glue y) then val hy.choose
    else 0
  have hval : ∀ {d y}, C.cellSetoid d y → ¬ S d → T d → C.kind y = .glued → T (C.glue y) →
      ψ d = val y := by
    intro d y hdy hd hTd hk hTy
    have hex : ∃ y, C.cellSetoid d y ∧ C.kind y = .glued ∧ T (C.glue y) := ⟨y, hdy, hk, hTy⟩
    obtain ⟨h₁, h₂, h₃⟩ := hex.choose_spec
    have hr : C.SameRegion y hex.choose :=
      hone y _ (Setoid.trans' _ (Setoid.symm' _ hdy) h₁)
        (fun hy => hd (hS y d (Setoid.symm' _ hdy) hy)) (hT d y hdy hTd) hk h₂ hTy h₃
    have hg := cellSetoid_glue_of_sameRegion hk hr
    simp only [ψ, if_neg hd, dif_pos hex]
    by_cases hs : S (C.glue y)
    · simp only [val, if_pos hs, if_pos (hS _ _ hg hs),
        levelJump_eq_of_sameRegion hh hk hr, hφ.cell_eq _ _ hg hs]
    · have hs' : ¬ S (C.glue hex.choose) := fun hs' => hs (hS _ _ (Setoid.symm' _ hg) hs')
      simp only [val, if_neg hs, if_neg hs', levelJump_eq_of_sameRegion hh hk hr, ← hkey hg,
        ← hkey (cellSetoid_of_sameRegion hr)]
  refine ⟨ψ, ⟨fun d e hde hTd => ?_, fun d hk hTd hTg => ?_⟩⟩
  · by_cases hd : S d
    · simp only [ψ, if_pos hd, if_pos (hS d e hde hd), hφ.cell_eq d e hde hd]
    · have he : ¬ S e := fun he => hd (hS e d (Setoid.symm' _ hde) he)
      by_cases hex : ∃ y, C.cellSetoid d y ∧ C.kind y = .glued ∧ T (C.glue y)
      · obtain ⟨y, h₁, h₂, h₃⟩ := hex
        rw [hval h₁ hd hTd h₂ h₃,
          hval (Setoid.trans' _ (Setoid.symm' _ hde) h₁) he (hT d e hde hTd) h₂ h₃]
      · have hex' : ¬ ∃ y, C.cellSetoid e y ∧ C.kind y = .glued ∧ T (C.glue y) :=
          fun ⟨y, h₁, h₂⟩ => hex ⟨y, Setoid.trans' _ hde h₁, h₂⟩
        simp only [ψ, if_neg hd, if_neg he, dif_neg hex, dif_neg hex']
  · have hk' : C.kind (C.glue d) = .glued := (C.kind_glue d).trans hk
    have hback : T (C.glue (C.glue d)) := by rwa [C.glue_glue]
    have hJ := hh.levelJump_glue d
    by_cases hd : S d <;> by_cases hg : S (C.glue d)
    · simp only [ψ, if_pos hd, if_pos hg, hφ.glue d hk hd hg]
    · rw [hval (Setoid.refl' _ _) hg hTg hk' hback]
      simp only [ψ, val, C.glue_glue, if_pos hd, hJ]
      ring
    · rw [hval (Setoid.refl' _ _) hd hTd hk hTg]
      simp only [ψ, val, if_pos hg]
      ring
    · rw [hval (Setoid.refl' _ _) hd hTd hk hTg, hval (Setoid.refl' _ _) hg hTg hk' hback]
      simp only [val, C.glue_glue, if_neg hd, if_neg hg, hJ]
      rcases lt_trichotomy (key (C.glue d)) (key d) with hlt | heq | hgt
      · simp [hlt, hlt.not_gt]
      · -- a region glued into its own cell is glued to itself
        have hcell : C.cellSetoid d (C.glue d) := by
          have := congrArg (Quotient.mk C.cellSetoid) heq
          simp only [key, Quotient.out_eq] at this
          exact Setoid.symm' _ (Quotient.exact this)
        have := levelJump_eq_of_sameRegion hh hk (hone d _ hcell hd hTd hk hk' hTg hback)
        rw [hJ] at this
        simp only [heq, lt_irrefl, if_false]
        omega
      · simp [hgt, hgt.not_gt]

end IsPartialPotential

end NormalSurfaces.Knottedness.PatternedComplex
