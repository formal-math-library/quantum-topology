/-
The paths of boxes of a vacua modular functor.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BoxInputs
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.BoxReadout
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.UnitLabel

/-!
# The paths of boxes of a vacua modular functor

By the fusion rule with the box the pants of a vacua modular functor follow every graph whose
steps are the additions of a weight of the vector representation, and a disc carries the unit.

## Main results

* `FarTopology.ConformalBlocks.IsVacuaModularFunctor.hasBoxPaths`: the dimensions.
-/

noncomputable section

open BordismB BordismB.MarkedSurface CFT Module
open ModularFunctor (LabelSet)

namespace FarTopology.ConformalBlocks

variable {N K : ℕ} {hN : 2 ≤ N} {I : ℕ → Type} {edge : ∀ m, I m → I (m + 1) → Prop}

/-- **The paths of boxes**: for labels `lab` of a graded graph which are injective on each level,
the unit at the root, and whose edges are the additions of a weight of the vector representation,
the pants follow the graph. -/
theorem IsVacuaModularFunctor.hasBoxPaths {W : BordismB.ModularFunctor (LevelLabel hN K)}
    (hW : IsVacuaModularFunctor W) (β : LevelLabel hN K)
    (hβ : β.weight.1 = boxShift N ⟨0, by omega⟩)
    (lab : ∀ m, I m → LevelLabel hN K) (hinj : ∀ m, Function.Injective (lab m))
    (hpred : ∀ m ν, ∃ μ, edge m μ ν) [Nonempty (I 0)] (hroot : ∀ μ : I 0, lab 0 μ = LabelSet.one)
    (hedge : ∀ m μ ν, edge m μ ν ↔
      ∃ k : Fin N, (lab (m + 1) ν).weight.1 = (lab m μ).weight.1 + boxShift N k)
    (hex : ∀ m μ (c : LevelLabel hN K) (k : Fin N),
      c.weight.1 = (lab m μ).weight.1 + boxShift N k → ∃ ν, edge m μ ν ∧ lab (m + 1) ν = c) :
    HasBoxPaths β edge (fun m μ => LabelSet.dual (lab m μ)) W := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have hdd : ∀ a : LevelLabel hN K, dualWeight (LabelSet.dual a).weight.1 = a.weight.1 := fun a =>
    congrArg (fun b => b.weight.1) (LabelSet.dual_dual a)
  have hpants : ∀ m μ (z : LevelLabel hN K),
      Module.finrank ℂ (W.obj (boxPants β (LabelSet.dual (LabelSet.dual (lab m μ))) z)) =
        if ∃ ν, edge m μ ν ∧ z = LabelSet.dual (lab (m + 1) ν) then 1 else 0 := fun m μ z => by
    rw [LabelSet.dual_dual]
    refine (IsVacuaModularFunctor.finrank_pants_box hW (lab m μ) β z hβ).trans
      (if_congr ⟨fun ⟨k, hk⟩ => ?_, fun ⟨ν, hν, hz⟩ => ?_⟩ rfl rfl)
    · obtain ⟨ν, hν, hc⟩ := hex m μ (LabelSet.dual z) k hk
      exact ⟨ν, hν, by rw [hc, LabelSet.dual_dual]⟩
    · obtain ⟨k, hk⟩ := (hedge m μ ν).1 hν
      exact ⟨k, by rw [hz, hdd, hk]⟩
  have hdisc : ∀ x : LevelLabel hN K,
      (x = LabelSet.one → Module.finrank ℂ (W.obj (boxComb β 0 x)) = 1) ∧
        (x ≠ LabelSet.one → Module.finrank ℂ (W.obj (boxComb β 0 x)) = 0) := fun x => by
    have hx : (standardLabeled (combLabel β 0 x)).label (standardNumbering 1 0) = x :=
      (standardLabeled_label (combLabel β 0 x) 0).trans (combLabel_last β 0 x)
    obtain ⟨h1, h0⟩ := finrank_disc (V := W) (standardLabeled (combLabel β 0 x)).label
    exact ⟨fun h => h1 (hx.trans h), fun h => h0 (hx ▸ h)⟩
  refine ⟨fun m μ μ' h => hinj m
      (((LabelSet.dual_dual _).symm.trans (congrArg LabelSet.dual h)).trans (LabelSet.dual_dual _)), hpred,
    fun x hx => ?_, fun ρ => (hdisc _).1 (by rw [hroot]; exact LabelSet.dual_one), ?_, ?_⟩
  · obtain ⟨ρ⟩ := ‹Nonempty (I 0)›
    exact Module.finrank_zero_iff.1
      ((hdisc x).2 fun h => hx ρ (by rw [h, hroot]; exact LabelSet.dual_one.symm))
  · intro m μ z hz
    exact Module.finrank_zero_iff.1 ((hpants m μ z).trans (if_neg fun ⟨ν, hν, h⟩ => hz ν hν h))
  · intro m μ ν hν
    exact (hpants m μ _).trans (if_pos ⟨ν, hν, rfl⟩)

end FarTopology.ConformalBlocks

end
