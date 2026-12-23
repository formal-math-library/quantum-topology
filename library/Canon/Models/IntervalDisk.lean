import Canon.AlgebraicTopology.TQFT.FactorizationHomology.Skein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan


noncomputable section

open TopologicalSpace

namespace IntervalDisk

def shiftedInterval : Opens ℝ :=
  ⟨Set.Ioo (-(Real.pi / 2) - 2) (Real.pi / 2 - 2), isOpen_Ioo⟩

def euclideanLine : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)).symm

theorem isOpenDisk_top : (⊤ : Opens ℝ).IsOpenDisk :=
  ⟨1, ⟨(Homeomorph.Set.univ ℝ).trans euclideanLine⟩⟩

theorem isOpenDisk_shiftedInterval : shiftedInterval.IsOpenDisk := by
  have e : shiftedInterval ≃ₜ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    (Homeomorph.addRight (2 : ℝ)).subtype fun x => by
      show x ∈ Set.Ioo _ _ ↔ x + 2 ∈ Set.Ioo _ _
      simp only [Set.mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  exact ⟨1, ⟨e.trans (Real.tanOrderIso.toHomeomorph.trans euclideanLine)⟩⟩

end IntervalDisk
