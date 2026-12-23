/-
Straight strands across the thickened strip, at any places and heights and with bands of any width.
-/
import Canon.Lemmas.Skein.BigonArcs
import Canon.Lemmas.Skein.VerticalArcParam

/-!
# Straight strands across the thickened strip

A straight strand of the thickened strip `[0, 1] × ℝ` runs across the strip at a constant place and
at a constant height.  Its band is vertical.  Straight strands whose heights are far enough from
each other form a tangle.

## Main definitions and results

* `Skein.Bigon.straightBand y h r`: the band of the strand at the place `y` and the height `h`, of
  half-width `r`.
* `Skein.Bigon.isTangleParam_straightBand`: such bands parametrise a boundary tangle as soon as
  their heights differ by more than the width of the bands.
* `Skein.Bigon.bandSystemSet_straightBand`: the points of the bands.
-/

open Set
open scoped Manifold

noncomputable section

namespace Skein

namespace Bigon

/-- The vertical band of half-width `r` over the path at the place `y`, at the constant height
`h`. -/
def straightBand (y h r : ℝ) : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ :=
  verticalBand (path y) (fun _ => h) r

/-- Straight strands at distinct heights form a tangle, wherever their places are. -/
theorem isTangleParam_straightBand {n : ℕ} {y h : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    (hgap : ∀ i j, i ≠ j → 2 * r < |h i - h j|) :
    IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
      (fun i : Fin 0 => i.elim0) (fun j => straightBand (y j) (h j) r) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine isTangleParam_verticalArcs (γ := fun j : Fin n => path (y j))
    (η := fun j _ => h j) (r := fun _ => r)
    (isBandFamily_fin_zero _ _) ?_ (fun j => contMDiffOn_path _)
    (fun j t ht => mfderivWithin_path_ne_zero _ ht) (fun j => by fun_prop) (fun _ => hr)
    ?_ (fun j t ht => path_mem_boundary_iff _ ht) ?_ ?_
  · rw [bandSet_fin_zero]
    exact disjoint_bot_left
  · intro i j t ht t' ht' h'
    by_cases hij : i = j
    · exact Or.inl ⟨hij, (path_eq ht ht' h').2⟩
    · exact Or.inr (by linarith [hgap i j hij])
  · intro j
    exact ⟨(path_mem_boundary_iff _ h0).2 (Or.inl rfl),
      (path_mem_boundary_iff _ h1).2 (Or.inr rfl)⟩
  · intro i j t ht t' ht' h'
    by_cases hij : i = j
    · left
      refine ⟨hij, ?_⟩
      rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
      · rfl
      · exact absurd h' (connectedComponentIn_boundary_ne (path_fst_coe _ h0) (path_fst_coe _ h1))
      · exact absurd h'.symm
          (connectedComponentIn_boundary_ne (path_fst_coe _ h0) (path_fst_coe _ h1))
      · rfl
    · exact Or.inr (by linarith [hgap i j hij])

/-- A point lies on straight strands exactly when it lies over the place of one of them, at most the
half-width of the bands above or below its height. -/
theorem bandSystemSet_straightBand {n : ℕ} (y h : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    bandSystemSet (fun i : Fin 0 => i.elim0) (fun j => straightBand (y j) (h j) r) =
      {q | ∃ j, q.1.2 = y j ∧ |q.2 - h j| ≤ r} := by
  rw [bandSystemSet, bandSet_fin_zero, empty_union, arcBandSet]
  ext q
  constructor
  · intro hq
    obtain ⟨j, ⟨t, s⟩, ⟨ht, hs⟩, rfl⟩ := mem_iUnion.1 hq
    refine ⟨j, rfl, ?_⟩
    have hs' : |s| ≤ 1 := abs_le.2 hs
    simp only [straightBand, verticalBand, add_sub_cancel_left, abs_mul, abs_of_pos hr]
    nlinarith
  · rintro ⟨j, h1, h2⟩
    refine mem_iUnion.2 ⟨j, (q.1.1, (q.2 - h j) / r), ⟨q.1.1.2, abs_le.1 ?_⟩, Prod.ext ?_ ?_⟩
    · rw [abs_div, abs_of_pos hr]
      exact (div_le_one hr).2 h2
    · exact Prod.ext (by simp [straightBand, verticalBand, path]) h1.symm
    · simp only [straightBand, verticalBand]
      field_simp
      ring

end Bigon

end Skein
