/-
The immersion of a flow category by Jacobi matrices, and flat numbers for it.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.CubeFraming
import Canon.Lemmas.StatementNotions.KhovanovFlow.Graph.Extension

/-!
# The immersion of a flow category by Jacobi matrices, and flat numbers for it
-/

universe u

open CategoryTheory Finset Burnside
open scoped InnerProductSpace

namespace StatementNotions.KhovanovFlow

variable {n N b : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}
  {x y z : FlowCategory F}

/-- The Jacobi matrix of a point over a sheet. -/
noncomputable def sheetPoint (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n))
    FiniteSet.{u}) (N b : ℕ) ⦃x y : FlowCategory F⦄ (_ : x.Sheet y) (p : Fin n → ℝ) :
    FlowSpace fun _ : Fin N => 1 :=
  cubePoint N (b + y.vertex.weight) (dropped x.vertex y.vertex) p

/-- The normal frame of the Jacobi matrices. -/
noncomputable def sheetFrame (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n))
    FiniteSet.{u}) (N b : ℕ) ⦃x y : FlowCategory F⦄ (_ : x.Sheet y) (p : Fin n → ℝ)
    (k : Σ _ : Fin N, Fin 1) : FlowSpace fun _ : Fin N => 1 :=
  levelFrame N (b + y.vertex.weight) (ones y.vertex) (dropped x.vertex y.vertex) p k.1

/-- The flow category is immersed by the Jacobi matrices. -/
theorem isImmersed_sheetPoint (hN : b + n ≤ N) : IsImmersed b (sheetPoint F N b) where
  eventually_contDiffAt x y f := (mem_permutohedron_iff.mp f.2.2).2.eventually_contDiffAt
    (strictMonoOn_eigenvalue _) contDiffOn_cubePoint
  comp x y z f h := (jacobiFraming F hN).immersion_comp f h
  isBetween x y f := (jacobiFraming F hN).isBetween_immersion f
  eq_zero x y f τ hτ h := by
    funext c
    by_cases hc : c ∈ dropped x.vertex y.vertex
    · refine eq_zero_of_fderiv_cubePoint ?_ (mem_permutohedron_iff.mp f.2.2).2 hτ.2 h hc
      have h₁ := level_add_card b f
      have h₂ := x.vertex.weight_le
      omega
    · exact hτ.1 c hc
  exists_eq_single x y z f h i hi hzy hxz := by
    obtain ⟨τ, h₁, h₂, h₃⟩ := exists_fderiv_cubePoint_eq_single (i := i) (N := N)
      (a := b + y.vertex.weight) (mem_permutohedron_iff.mp (f ≫ h).2.2).2 (by omega)
      (by have := level_add_card b (f ≫ h); omega)
      (((jacobiFraming F hN).immersion_eq_zero_iff (f ≫ h) i (by omega) (by omega)).2
        ⟨z, f, h, hi.symm, rfl⟩)
    exact ⟨τ, ⟨h₁, h₂⟩, h₃⟩
  nonneg x y f i := (jacobiFraming F hN).immersion_nonneg f i
  exists_comp_eq x y f i h₁ h₂ := ((jacobiFraming F hN).immersion_eq_zero_iff f i h₁ h₂).1

/-- The normal frame of the Jacobi matrices is a frame. -/
theorem isFrame_sheetFrame (hN : b + n ≤ N) :
    IsFrame b (sheetPoint F N b) (sheetFrame F N b) where
  eventually_contDiffAt x y f k := by
    simp only [sheetFrame, levelFrame]
    split_ifs
    · exact (mem_permutohedron_iff.mp f.2.2).2.eventually_contDiffAt (strictMonoOn_eigenvalue _)
        (contDiffOn_cubeFrame _)
    · exact .of_forall fun _ => contDiffAt_const
  comp x y z f h k := (jacobiFraming F hN).frame_comp f h k
  isBetween x y f k := (jacobiFraming F hN).isBetween_frame f k
  eq_zero x y f k hk := (jacobiFraming F hN).frame_eq_zero f k hk
  eq_zero_of_sum x y f c τ hτ h k hk₁ hk₂ := by
    have h₁ := level_add_card b f
    have h₂ := x.vertex.weight_le
    -- the frame is normal
    have hn (k : Σ _ : Fin N, Fin 1) :
        ⟪sheetFrame F N b f.1 f.2 k, fderiv ℝ (sheetPoint F N b f.1) f.2 τ⟫_ℝ = 0 := by
      simp only [sheetFrame, levelFrame]
      split_ifs
      · exact inner_cubeFrame (by omega) (mem_permutohedron_iff.mp f.2.2).2 hτ.2 _
      · exact inner_zero_left _
    have h0 : fderiv ℝ (sheetPoint F N b f.1) f.2 τ = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ)]
      nth_rw 1 [← h]
      rw [sum_inner]
      exact sum_eq_zero fun k _ => by rw [real_inner_smul_left, hn, mul_zero]
    rw [h0] at h
    set a := b + y.vertex.weight
    set S := dropped x.vertex y.vertex
    let c' (i : ℕ) : ℝ := if h : a + i < N then c ⟨⟨a + i, h⟩, 0⟩ else 0
    let G (m : ℕ) : FlowSpace fun _ : Fin N => 1 :=
      if a ≤ m ∧ m < a + S.card then c' (m - a) • cubeFrame N a (ones y.vertex) S f.2 (m - a) else 0
    have hG (k : Σ _ : Fin N, Fin 1) : c k • sheetFrame F N b f.1 f.2 k = G k.1 := by
      obtain ⟨i, j⟩ := k
      obtain rfl : j = 0 := Subsingleton.elim _ _
      simp only [sheetFrame, levelFrame, G, c']
      split_ifs with h₃ h₄
      · congr 3
        exact Fin.ext (by simp only; omega)
      · omega
      · exact smul_zero _
    rw [Fintype.sum_congr _ _ hG, Fintype.sum_sigma] at h
    simp only [Fin.sum_univ_one] at h
    rw [Fin.sum_univ_eq_sum_range G N,
      ← sum_filter_add_sum_filter_not _ fun m => a ≤ m ∧ m < a + S.card,
      sum_eq_zero (s := {m ∈ range N | ¬ _}) fun m hm => if_neg (mem_filter.1 hm).2, add_zero,
      show ({m ∈ range N | a ≤ m ∧ m < a + S.card} : Finset ℕ) = Ico a (a + S.card) by
        ext m
        simp only [mem_filter, mem_range, mem_Ico]
        omega, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at h
    have hp : IsPermutohedral (f.2 : Fin n → ℝ) S := (mem_permutohedron_iff.mp f.2.2).2
    have h₃ := eq_zero_of_sum_cubeFrame (N := N) (a := a) (W := ones y.vertex) (y := c')
      (i := k.1 - a) (by omega) hp (Eq.trans (sum_congr rfl fun i hi => ?_) h) (by omega)
    · obtain ⟨i, j⟩ := k
      obtain rfl : j = 0 := Subsingleton.elim _ _
      have hi : a + (i - a) = i := by
        change a ≤ i at hk₁
        omega
      simp only [c', hi] at h₃
      rwa [dif_pos i.2] at h₃
    · rw [mem_range] at hi
      simp only [G, Nat.add_sub_cancel_left]
      rw [if_pos (by omega)]

end StatementNotions.KhovanovFlow
