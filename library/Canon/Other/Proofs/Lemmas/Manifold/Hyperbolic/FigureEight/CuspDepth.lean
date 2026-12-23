import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.EndSheets

/-!
# Depth in the cusp of the figure-eight group

The depth of a point is one less its largest weight in a tile containing it. It does not depend on
the tile, is invariant under the group and continuous, and high in the cusp it is the weight left
to the finite cusps, between `1 / (4 (h² + 1))` and `1 / h` at height `h`.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.depth`
* `Canon.UpperHalfSpace3.FigureEight.exists_heavyCorner`
-/

noncomputable section

open Matrix Set Topology Finset
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3.FigureEight

open EisensteinInt
open scoped QuadraticAlgebra

/-- One less the largest weight of a point in a tile containing it. -/
def depth (x : UpperHalfSpace3) : ℝ :=
  1 - Finset.univ.sup' univ_nonempty
    (weightsAt (exists_mem_tile x).choose.2 ((exists_mem_tile x).choose.1⁻¹ • x))

/-- Every tile containing a point gives its depth. -/
theorem depth_eq (γ : figureEightGroup) (i : Fin 2) {u : Fin 4 → ℝ} (hu : IsWeight u) :
    depth (γ • develop i u) = 1 - Finset.univ.sup' univ_nonempty u := by
  have key : ∀ (γ γ' : figureEightGroup) (i j : Fin 2) (u u' : Fin 4 → ℝ), IsWeight u →
      IsWeight u' → γ' • develop j u' = γ • develop i u →
      Finset.univ.sup' univ_nonempty u ≤ Finset.univ.sup' univ_nonempty u' := by
    intro γ γ' i j u u' hu hu' he
    obtain ⟨g, hg⟩ := toGroup_surjective (γ'⁻¹ * γ)
    have hmove : toSL g.1 • develop i u = develop j u' := by
      rw [← toGroup_smul, hg, mul_smul, ← he, inv_smul_smul]
    refine Finset.sup'_le _ _ fun k _ => ?_
    rcases eq_or_ne (u k) 0 with hk | hk
    · exact hk ▸ (hu'.nonneg k).trans (Finset.le_sup' u' (Finset.mem_univ k))
    · obtain ⟨l, hl, -⟩ := weights_of_smul_develop_eq hu hu' hmove k hk
      exact hl ▸ Finset.le_sup' u' (Finset.mem_univ l)
  obtain ⟨hw, hx⟩ := weightsAt_of_mem (exists_mem_tile (γ • develop i u)).choose_spec
  rw [depth, le_antisymm (key _ _ _ _ _ _ hw hu hx.symm) (key _ _ _ _ _ _ hu hw hx)]

/-- The depth is positive. -/
theorem depth_pos (x : UpperHalfSpace3) : 0 < depth x := by
  obtain ⟨⟨γ, i⟩, u, hu, rfl⟩ := exists_mem_tile x
  rw [depth_eq γ i hu, sub_pos, Finset.sup'_lt_iff]
  exact fun k _ => lt_of_le_of_ne
    (hu.sum_eq_one ▸ Finset.single_le_sum (fun l _ => hu.nonneg l) (Finset.mem_univ k))
      (hu.ne_one k)

/-- The depth is invariant under the group. -/
theorem depth_smul (γ : figureEightGroup) (x : UpperHalfSpace3) : depth (γ • x) = depth x := by
  obtain ⟨⟨δ, i⟩, u, hu, rfl⟩ := exists_mem_tile x
  rw [← mul_smul, depth_eq _ i hu, depth_eq _ i hu]

/-- A weight above a half gives the depth. -/
theorem depth_eq_of_half_lt (γ : figureEightGroup) (i : Fin 2) {u : Fin 4 → ℝ} (hu : IsWeight u)
    {a : Fin 4} (ha : 1 / 2 < u a) : depth (γ • develop i u) = 1 - u a := by
  rw [depth_eq γ i hu, le_antisymm (Finset.sup'_le _ _ fun k _ => ?_)
    (Finset.le_sup' u (Finset.mem_univ a))]
  rcases eq_or_ne k a with rfl | hk
  · rfl
  · have h := Finset.add_le_sum (f := u) (s := Finset.univ) (fun l _ => hu.nonneg l)
      (Finset.mem_univ k) (Finset.mem_univ a) hk
    rw [hu.sum_eq_one] at h
    linarith

/-- The depth is continuous. -/
theorem continuous_depth : Continuous depth := by
  refine locallyFinite_tile.continuous (Set.iUnion_eq_univ_iff.2 exists_mem_tile) isClosed_tile
    fun t => ?_
  refine ContinuousOn.congr ((continuousOn_const (c := (1 : ℝ))).sub
    (ContinuousOn.finset_sup'_apply univ_nonempty fun k _ =>
      continuousOn_pi.1 (continuousOn_weightsAt t) k)) fun x hx => ?_
  obtain ⟨hw, hx'⟩ := weightsAt_of_mem hx
  conv_lhs => rw [← hx']
  exact depth_eq _ _ hw

/-- A point above height two lies in a corner at infinity with more than half its weight there. -/
theorem exists_heavyCorner {p : UpperHalfSpace3} (hp : 2 < p.height) :
    ∃ (n j : ℤ) (i : Fin 2) (a : Fin 4) (u : Fin 4 → ℝ), IsWeight u ∧ 1 / 2 < u a ∧
      depth p = 1 - u a ∧ depth p ≤ 1 / p.height ∧
      p = (toGroup (cuspShift n j) * cornerWord groupPairing i a) • develop i u := by
  obtain ⟨n, j, i, a, u, hu, ha, hx⟩ := exists_corner (one_lt_two.trans hp)
  have hhalf : 1 / p.height < 1 / 2 := one_div_lt_one_div_of_lt two_pos hp
  have hu' : 1 / 2 < u a := by linarith
  have hd : depth p = 1 - u a := by rw [hx]; exact depth_eq_of_half_lt _ i hu hu'
  exact ⟨n, j, i, a, u, hu, hu', hd, hd ▸ ha, hx⟩

/-- Above height two the depth at height `h` is at least `1 / (4 (h² + 1))`. -/
theorem le_depth {p : UpperHalfSpace3} (hp : 2 < p.height) :
    1 / (4 * (p.height ^ 2 + 1)) ≤ depth p := by
  obtain ⟨n, j, i, a, u, hu, -, hd, -, hx⟩ := exists_heavyCorner hp
  by_contra hlt
  have h := lt_height_cornerWord_smul p.height_pos.le i a hu (by linarith)
  have he : p.height = (cornerWord groupPairing i a • develop i u).height := by
    conv_lhs => rw [hx, mul_smul, toGroup_cuspShift_smul, translationMatrix_smul_height]
  linarith

end Canon.UpperHalfSpace3.FigureEight

end
