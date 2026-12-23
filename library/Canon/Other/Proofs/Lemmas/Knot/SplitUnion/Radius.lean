import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.Basic

/-!
# Framed links separated by a cylinder

Two framed links, one outside a vertical cylinder about the axis and the other inside it, make a
split union: the inner one slides up along the axis, and then the two move apart sideways at
different heights.

## Main results

* `Canon.SpatialFramedLink.isSplitUnion_join_of_radius`
-/

noncomputable section

open scoped ContDiff
open Function Set

namespace Canon.SpatialFramedLink

private abbrev E := EuclideanSpace ℝ (Fin 3)

private lemma moved_zero (F : SpatialFramedLink) : F.moved one_ne_zero 0 = F := by
  obtain ⟨⟨k, c, _, _, _, _⟩, v, _⟩ := F
  simp [moved]

private lemma abs_coord_le {x : E} {R : ℝ} (h : ‖x‖ ≤ R) (k : Fin 3) : |x k| ≤ R :=
  le_trans (by simpa using PiLp.norm_apply_le (p := 2) x k) h

private lemma contDiff_smul_vec (v : E) : ContDiff ℝ ∞ fun u : ℝ => u • v :=
  contDiff_id.smul contDiff_const

/-- A framed link outside a cylinder about the vertical axis and one inside it have their union as
split union. -/
theorem isSplitUnion_join_of_radius {A B : SpatialFramedLink} (h : A.IsApart B) {r : ℝ}
    (hA : ∀ i t, r < A.curve i t 0 ^ 2 + A.curve i t 1 ^ 2)
    (hB : ∀ j t, B.curve j t 0 ^ 2 + B.curve j t 1 ^ 2 < r) :
    A.IsSplitUnion B (A.join B h) := by
  obtain ⟨R, hR⟩ := A.exists_norm_curve_le
  obtain ⟨S, hS⟩ := B.exists_norm_curve_le
  set D : ℝ := |R| + |S| + 1 with hD
  have hDR : R < D := by linarith [le_abs_self R, abs_nonneg S]
  set up : E := EuclideanSpace.single 2 (2 * D)
  set aside : E := EuclideanSpace.single 0 D
  -- the inner link slides up along the axis
  have h₁ : ∀ u : ℝ, A.IsApart (B.moved one_ne_zero (u • up)) := fun u i j s t e => by
    have e₀ : A.curve i s 0 = B.curve j t 0 := by
      simpa [moved, up] using congrArg (fun x : E => x 0) e
    have e₁ : A.curve i s 1 = B.curve j t 1 := by
      simpa [moved, up] using congrArg (fun x : E => x 1) e
    have := hA i s
    rw [e₀, e₁] at this
    linarith [hB j t]
  -- above the other, it moves to the one side
  have h₂ : ∀ u : ℝ, A.IsApart (B.moved one_ne_zero (up + u • aside)) := fun u i j s t e => by
    have e₂ : A.curve i s 2 = 2 * D + B.curve j t 2 := by
      simpa [moved, up, aside] using congrArg (fun x : E => x 2) e
    linarith [(abs_le.1 (abs_coord_le (hR i s) 2)).2, (abs_le.1 (abs_coord_le (hS j t) 2)).1,
      le_abs_self R, le_abs_self S, abs_nonneg R, abs_nonneg S]
  set B' := B.moved one_ne_zero (up + aside)
  -- and the other to the other side
  have h₃ : ∀ u : ℝ, B'.IsApart (A.moved one_ne_zero (u • -aside)) := fun u j i t s e => by
    have e₂ : 2 * D + B.curve j t 2 = A.curve i s 2 := by
      simpa [B', moved, up, aside] using congrArg (fun x : E => x 2) e
    linarith [(abs_le.1 (abs_coord_le (hR i s) 2)).2, (abs_le.1 (abs_coord_le (hS j t) 2)).1,
      le_abs_self R, le_abs_self S, abs_nonneg R, abs_nonneg S]
  have m₁ := join_moved_isIsotopic (A := A) (K := B) (a := fun _ => 1)
    (ha := fun _ => one_ne_zero) contDiff_const (contDiff_smul_vec up) h₁
  have m₂ := join_moved_isIsotopic (A := A) (K := B) (a := fun _ => 1)
    (ha := fun _ => one_ne_zero) contDiff_const
    ((contDiff_const (c := up)).add (contDiff_smul_vec aside)) h₂
  have m₃ := join_moved_isIsotopic (A := B') (K := A) (a := fun _ => 1)
    (ha := fun _ => one_ne_zero) contDiff_const (contDiff_smul_vec (-aside)) h₃
  simp only [zero_smul, one_smul, add_zero, moved_zero] at m₁ m₂ m₃
  have hap : (A.moved one_ne_zero (-aside)).IsApart B' := by
    have := (h₃ 1).symm
    rwa [one_smul] at this
  refine ⟨_, _, hap, A.isIsotopic_moved _, B.isIsotopic_moved _, fun i t => ?_, fun j t => ?_,
    m₁.trans (m₂.trans ((join_isIsotopic_comm _).trans (m₃.trans (join_isIsotopic_comm _))))⟩
  · have := (abs_le.1 (abs_coord_le (hR i t) 0)).2
    simp [moved, aside]
    linarith
  · have := (abs_le.1 (abs_coord_le (hS j t) 0)).1
    simp [B', moved, up, aside]
    linarith [le_abs_self S, abs_nonneg R]

end Canon.SpatialFramedLink

end
