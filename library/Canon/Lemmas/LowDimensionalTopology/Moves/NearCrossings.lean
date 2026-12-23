/-
Double points of curves near polygons without irregular pairs of edges.
-/
import Canon.Lemmas.LowDimensionalTopology.Moves.PolygonDoubles
import Mathlib.Algebra.Order.Round

/-!
# Double points away from the vertices

If all pairs of edges of projected polygons are regular and there is no fold, the double points of
near curves lie near the crossings, so they keep away from the vertices.  Triple points of the
polygons are allowed.

## Main results

* `LowDimensionalTopology.exists_near_crossings`.
-/

open Set Reidemeister

noncomputable section

namespace LowDimensionalTopology

variable {κ : Type*} {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Near polygons with regular pairs of edges and no fold** the curves are immersed and their
double points keep away from the vertices. -/
theorem exists_near_crossings [Finite κ] [NeZero m]
    (π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)) (v : κ × ZMod m → E)
    (hp : ∀ a b, PairRegular π (cyclicNext κ m) v a b)
    (hF : ∀ a, NoFold π (cyclicNext κ m) v a) :
    ∃ η > 0, ∀ c, IsNearPolygon η (fun a => π (v a)) c →
      (∀ i x, deriv (c i) x ≠ 0) ∧
      ∀ i j x y, c i x = c j y → ¬ SameParam (m : ℝ) i j x y →
        η ≤ |x - round x| ∧ η ≤ |y - round y| := by
  classical
  -- the crossings keep away from the ends of their edges
  let g : (κ × ZMod m) × (κ × ZMod m) → ℝ := fun q =>
    if Crosses π (cyclicNext κ m) v q.1 q.2 then
      min (xParam π (cyclicNext κ m) v q.1 q.2) (1 - xParam π (cyclicNext κ m) v q.1 q.2)
    else 1
  have hg : ∀ q, 0 < g q := fun q => by
    simp only [g]
    split_ifs with h
    · exact lt_min h.2.1.1 (by linarith [h.2.1.2])
    · exact one_pos
  obtain ⟨d, hd, hle⟩ := exists_pos_forall_le_of_finite g hg
  set ρ := min (d / 2) (1 / 16)
  have hρ : 0 < ρ := lt_min (half_pos hd) (by norm_num)
  have hρd : ρ ≤ d / 2 := min_le_left _ _
  have hρ16 : ρ ≤ 1 / 16 := min_le_right _ _
  obtain ⟨η₁, hη₁, hnear⟩ := exists_double_near (fun a => π (v a)) hρ
  obtain ⟨η₂, hη₂, hinj⟩ := exists_injOn_outside π v (fun _ => False) fun a _ => hF a
  refine ⟨min (min η₁ η₂) ρ, lt_min (lt_min hη₁ hη₂) hρ, fun c hc => ?_⟩
  have hc₁ := hc.mono ((min_le_left _ _).trans (min_le_left _ _))
  have hc₂ := hc.mono ((min_le_left _ _).trans (min_le_right _ _))
  refine ⟨fun i x => ?_, fun i j x y e hne => ?_⟩
  · have hr := abs_le.1 (abs_sub_round x)
    exact (hinj c hc₂ i (round x) not_false).2 x ⟨by linarith, by linarith⟩
  obtain ⟨x', y', hx, hy, e'⟩ := hnear c hc₁ i j x y e
  have hS : ¬ SameParam (m : ℝ) i j x' y' := by
    rintro ⟨rfl, n, hn⟩
    have hr := abs_le.1 (abs_sub_round x')
    have hx' := abs_lt.1 hx
    have hy' := abs_lt.1 hy
    have := (hinj c hc₂ i (round x') not_false).1 ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (e.trans ((hc.periodic i).int_mul n y).symm)
    exact hne ⟨rfl, n, by linarith⟩
  obtain ⟨hcross, hfx, hfy⟩ := crosses_of_double e' hS (hp _ _)
  have key : ∀ {z z' : ℝ} {a b : κ × ZMod m}, Crosses π (cyclicNext κ m) v a b →
      Int.fract z' = xParam π (cyclicNext κ m) v a b → |z - z'| < ρ →
      min (min η₁ η₂) ρ ≤ |z - round z| := by
    intro z z' a b hab hf hz
    have h := hle (a, b)
    simp only [g, if_pos hab] at h
    rw [← hf, ← abs_sub_round_eq_min] at h
    have h' := round_le z' (round z)
    have h'' := abs_sub_le z' z (round z)
    rw [abs_sub_comm z' z] at h''
    linarith [min_le_right (min η₁ η₂) ρ]
  exact ⟨key hcross hfx hx, key hcross.symm hfy hy⟩

end LowDimensionalTopology
