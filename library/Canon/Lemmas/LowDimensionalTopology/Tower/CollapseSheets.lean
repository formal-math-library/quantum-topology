/-
The two points over a point of a disc are apart.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.CollapsedCells

/-!
# The sheets over the discs

The collapse takes two points to each point of a disc, one from the region on either side.  Their
levels at that disc differ by a half at least, so the two points are apart by a fixed distance and
the collapse is one to one near every point of the cut complex.

## Main results

* `LowDimensionalTopology.Tower.exists_separation_collapseMap`.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate

noncomputable section

namespace LowDimensionalTopology.Tower

variable {τ : Type} {N : ℕ} {V : τ → Fin 4 → Fin N} {x : τ × Fin 10 → ℕ} [Finite τ]
  {A : Type*} [Fintype A] {f : A → Finset (Fin N → ℝ)}

/-- **Two points with one image are apart.** -/
theorem exists_separation_collapseMap (h : IsLabelledNumbers V x) (hf : Injective f)
    (hfull : ∀ c C, IsFaceOf positionSides positionPoint
      (fun p : Σ t : τ, Position x t => placeMap V p.1) c C → ∃ a, f a = C) :
    ∃ ε > 0, ∀ y ∈ cutWeights V x f, ∀ y' ∈ cutWeights V x f,
      collapseMap h f y = collapseMap h f y' → y ≠ y' →
        ε ≤ dist (chainPoint f y) (chainPoint f y') := by
  have := Fintype.ofFinite τ
  set M : ℝ := 1 + ∑ t : τ, ∑ k : Fin 7, ∑ b, |discWeight x t k b| with hM
  have hM0 : 0 < M := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun b _ =>
      abs_nonneg _)
  refine ⟨1 / (2 * M), by positivity, fun y hy y' hy' he hne => ?_⟩
  obtain ⟨u, w, hw, hwe⟩ := mem_iUnion.1 (collapseMap_mem h hy)
  obtain ⟨p, l, hl, a, b⟩ := exists_position_collapse h hf hfull hy hwe.symm
  obtain ⟨p', l', hl', a', b'⟩ :=
    exists_position_collapse h hf hfull hy' (he.symm.trans hwe.symm)
  have hp : p ≠ p' := by
    rintro rfl
    exact hne (eq_of_flagPoint_middle h hf hy hy' hl hl' a a' (b.symm.trans b'))
  have hv := (flagPoint_mem_cutBody h ⟨u, p⟩ hl).2
  have hv' := (flagPoint_mem_cutBody h ⟨u, p'⟩ hl').2
  generalize flagPoint (positionSides (⟨u, p⟩ : Σ t : τ, Position x t))
    (positionPoint ⟨u, p⟩) l = v at hv a
  generalize flagPoint (positionSides (⟨u, p'⟩ : Σ t : τ, Position x t))
    (positionPoint ⟨u, p'⟩) l' = v' at hv' a'
  -- a level differs by a half
  obtain ⟨k, hk⟩ : ∃ k, 1 / 2 ≤ |discLevel x u k v - discLevel x u k v'| := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hp
    have key : ∀ (p p' : Position x u) (v v' : Fin 4 → ℝ), v ∈ cutBody (positionCuts p) →
        v' ∈ cutBody (positionCuts p') → (p k : ℕ) < p' k →
        1 / 2 ≤ discLevel x u k v' - discLevel x u k v := by
      intro p p' v v' hv hv' hlt
      have hx : (p k : ℕ) < x (u, k.castLE (by norm_num)) := by have := (p' k).isLt; omega
      have h1 := hv.2 (.inr ⟨(k, false), hx⟩)
      have h2 := hv'.2 (.inr ⟨(k, true), show 0 < (p' k : ℕ) by omega⟩)
      rw [cutForm_positionCuts _ _ hv.1, if_neg Bool.false_ne_true] at h1
      rw [cutForm_positionCuts _ _ hv'.1, if_pos rfl] at h2
      have h3 : ((p k : ℕ) : ℝ) + 1 ≤ (p' k : ℕ) := by exact_mod_cast hlt
      simp only at h1 h2
      linarith
    refine ⟨k, ?_⟩
    rcases lt_or_gt_of_ne (fun e => hk (Fin.ext e) : (p k : ℕ) ≠ p' k) with hlt | hlt
    · rw [abs_sub_comm]
      exact (key p p' v v' hv hv' hlt).trans (le_abs_self _)
    · exact (key p' p v' v hv' hv hlt).trans (le_abs_self _)
  -- the weights bound the levels
  have hcoord : ∀ i, |v i - v' i| ≤ dist (chainPoint f y) (chainPoint f y') := fun i => by
    refine le_trans ?_ (dist_le_pi_dist _ _ (V u i))
    rw [a, a', Real.dist_eq, placeMap_apply_label h.label_injective,
      placeMap_apply_label h.label_injective]
  have hbound : |discLevel x u k v - discLevel x u k v'| ≤
      M * dist (chainPoint f y) (chainPoint f y') := by
    rw [discLevel_eq_sum, discLevel_eq_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |v i * discWeight x u k i - v' i * discWeight x u k i|
        ≤ ∑ i, |discWeight x u k i| * dist (chainPoint f y) (chainPoint f y') :=
          Finset.sum_le_sum fun i _ => by
            rw [← sub_mul, abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_left (hcoord i) (abs_nonneg _)
      _ ≤ _ := by
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le zero_le_one ?_) dist_nonneg
          refine le_trans ?_ (Finset.single_le_sum (fun t _ => Finset.sum_nonneg fun k _ =>
            Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ u))
          exact Finset.single_le_sum (f := fun k => ∑ b, |discWeight x u k b|)
            (fun k _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ k)
  rw [div_le_iff₀ (by positivity)]
  linarith [hk.trans hbound]

end LowDimensionalTopology.Tower
