/-
The band diagram of the transposition of two strands is connected.
-/
import Canon.MarkedSurface.LoopBand

/-!
# Connected band diagrams

For two strands, the band diagram of the transposition joins the end of each strand to the
other strand, so that the two strands and the two joining arcs form one closed curve: the
diagram is connected.

## Main results

* `MarkedSurface.isConnected_setOf_le_abs_arg`: the arc of the circle of the angles of absolute
  value at least `θ` is connected.
* `MarkedSurface.IsBandDiagram.isConnected_of_swap`: the band diagram of the transposition of
  two strands is connected.
-/

open Set
open scoped Real

namespace MarkedSurface

/-- The arc of the circle of the angles of absolute value at least `θ`, where `0 < θ < π`, is
the image of the interval `[θ, 2π - θ]` under the exponential. -/
theorem setOf_le_abs_arg_eq_image {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    {a : Circle | θ ≤ |(a : ℂ).arg|} = Circle.exp '' Icc θ (2 * π - θ) := by
  ext a
  constructor
  · intro ha
    have ha' : θ ≤ |(a : ℂ).arg| := ha
    have h1 := Complex.neg_pi_lt_arg (a : ℂ)
    have h2 := Complex.arg_le_pi (a : ℂ)
    rcases le_or_gt 0 (a : ℂ).arg with h | h
    · rw [abs_of_nonneg h] at ha'
      exact ⟨(a : ℂ).arg, ⟨ha', by linarith⟩, Circle.exp_arg a⟩
    · rw [abs_of_neg h] at ha'
      refine ⟨(a : ℂ).arg + 2 * π, ⟨by linarith, by linarith⟩, ?_⟩
      rw [Circle.periodic_exp, Circle.exp_arg]
  · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
    change θ ≤ |((Circle.exp s : Circle) : ℂ).arg|
    rcases le_or_gt s π with h | h
    · rw [Circle.arg_exp (by linarith) h, abs_of_nonneg (by linarith)]
      exact hs1
    · have h3 : Circle.exp s = Circle.exp (s - 2 * π) := (Circle.periodic_exp.sub_eq s).symm
      rw [h3, Circle.arg_exp (by linarith) (by linarith), abs_of_neg (by linarith)]
      linarith

/-- The arc of the circle of the angles of absolute value at least `θ`, where `0 < θ < π`, is
connected. -/
theorem isConnected_setOf_le_abs_arg {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    IsConnected {a : Circle | θ ≤ |(a : ℂ).arg|} := by
  rw [setOf_le_abs_arg_eq_image h0 hπ]
  exact (isConnected_Icc (by linarith)).image _ Circle.exp.continuous.continuousOn

variable {S : Type*} [TopologicalSpace S]

/-- A strand of an annular neighbourhood, the part of a level circle over the arc of the angles
of absolute value at least `θ`, is connected. -/
theorem IsAnnularNeighbourhood.isConnected_strand {M L : Set S} {φ : Circle × ℝ → S}
    (hφ : IsAnnularNeighbourhood M L φ) {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) {u : ℝ}
    (hu : u ∈ Icc (-1 : ℝ) 1) :
    IsConnected (φ '' ({a : Circle | θ ≤ |(a : ℂ).arg|} ×ˢ {u})) := by
  have hc : ContinuousOn φ (univ ×ˢ Icc (-1 : ℝ) 1) :=
    continuousOn_iff_continuous_domRestrict.2 hφ.1.continuous
  refine ((isConnected_setOf_le_abs_arg h0 hπ).prod isConnected_singleton).image _
    (hc.mono ?_)
  rintro ⟨a, v⟩ ⟨-, hv⟩
  rw [mem_singleton_iff] at hv
  change v = u at hv
  exact ⟨mem_univ _, hv ▸ hu⟩

/-- The band diagram of the transposition of two strands is connected: the joining arcs lead
from each strand to the other one. -/
theorem IsBandDiagram.isConnected_of_swap {M L : Set S} {φ : Circle × ℝ → S} {θ : ℝ}
    {t : Fin 2 → ℝ} {D : Set S} (h : IsBandDiagram M L φ θ t (Equiv.swap 0 1) D) :
    IsConnected D := by
  obtain ⟨hφ, h0, hπ, -, htI, -, γ, hγ, -, rfl⟩ := h
  have hT : ∀ j, IsConnected (φ '' ({a : Circle | θ ≤ |(a : ℂ).arg|} ×ˢ {t j})) := fun j =>
    hφ.isConnected_strand h0 hπ ⟨(htI j).1.le, (htI j).2.le⟩
  have hG : ∀ j, IsConnected (range (γ j)) := fun j => isConnected_range (hγ j).1
  have hneg : Circle.exp (-θ) ∈ {a : Circle | θ ≤ |(a : ℂ).arg|} := by
    change θ ≤ |((Circle.exp (-θ) : Circle) : ℂ).arg|
    rw [Circle.arg_exp (by linarith) (by linarith), abs_neg, abs_of_pos h0]
  have hpos : Circle.exp θ ∈ {a : Circle | θ ≤ |(a : ℂ).arg|} := by
    change θ ≤ |((Circle.exp θ : Circle) : ℂ).arg|
    rw [Circle.arg_exp (by linarith) hπ.le, abs_of_pos h0]
  have hstr : φ '' {q | θ ≤ |(q.1 : ℂ).arg| ∧ q.2 ∈ range t} =
      φ '' ({a : Circle | θ ≤ |(a : ℂ).arg|} ×ˢ {t 0}) ∪
        φ '' ({a : Circle | θ ≤ |(a : ℂ).arg|} ×ˢ {t 1}) := by
    rw [← image_union]
    congr 1
    ext q
    simp only [mem_ofPred_eq, mem_range, Fin.exists_fin_two, mem_union, mem_prod,
      mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact Or.inl ⟨h1, h2.symm⟩
      · exact Or.inr ⟨h1, h2.symm⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, Or.inl h2.symm⟩
      · exact ⟨h1, Or.inr h2.symm⟩
  have hun : (⋃ j, range (γ j)) = range (γ 0) ∪ range (γ 1) := by
    ext p
    simp only [mem_iUnion, Fin.exists_fin_two, mem_union]
  have h01 : (Equiv.swap (0 : Fin 2) 1) 0 = 1 := Equiv.swap_apply_left 0 1
  -- the chain: strand `0`, arc `0`, strand `1`, arc `1`
  have c1 : IsConnected (φ '' ({a : Circle | θ ≤ |(a : ℂ).arg|} ×ˢ {t 0}) ∪ range (γ 0)) :=
    IsConnected.union ⟨φ (Circle.exp (-θ), t 0), mem_image_of_mem φ ⟨hneg, rfl⟩,
      ⟨0, (hγ 0).2.2.1⟩⟩ (hT 0) (hG 0)
  have c2 : IsConnected (φ '' ({a : Circle | θ ≤ |(a : ℂ).arg|} ×ˢ {t 0}) ∪ range (γ 0) ∪
      φ '' ({a : Circle | θ ≤ |(a : ℂ).arg|} ×ˢ {t 1})) :=
    IsConnected.union ⟨φ (Circle.exp θ, t 1), Or.inr ⟨1, by rw [(hγ 0).2.2.2.1, h01]⟩,
      mem_image_of_mem φ ⟨hpos, rfl⟩⟩ c1 (hT 1)
  have c3 : IsConnected (φ '' ({a : Circle | θ ≤ |(a : ℂ).arg|} ×ˢ {t 0}) ∪ range (γ 0) ∪
      φ '' ({a : Circle | θ ≤ |(a : ℂ).arg|} ×ˢ {t 1}) ∪ range (γ 1)) :=
    IsConnected.union ⟨φ (Circle.exp (-θ), t 1), Or.inr (mem_image_of_mem φ ⟨hneg, rfl⟩),
      ⟨0, (hγ 1).2.2.1⟩⟩ c2 (hG 1)
  rw [hstr, hun]
  convert c3 using 1
  ext p
  simp only [mem_union]
  tauto

end MarkedSurface
