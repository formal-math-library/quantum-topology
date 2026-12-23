/-
The local degree in dimensions zero and one.
-/
import Canon.Lemmas.SingularHomology.PairBoundary
import Canon.Lemmas.SingularHomology.PointClass
import Canon.Lemmas.Topology.NonvanishingHomotopy
import Canon.Topology.OrientationPreserving

/-!
# The local degree in dimensions zero and one

Let `E` be a real normed space of dimension one and `g : E → E` a map which is continuous on an
open set `W` and takes the value `g x` there only at the point `x`.  If `g` acts on the first
homology of the pair `(W, W ∖ x)` as the translation which carries `x` to `g x`, then `g` keeps the
two sides of `x`, so it has local degree one at `x` in the sense of `IsOrientationPreservingAt`.

The boundary map sends the class of a segment through `x` to the difference of the classes of its
end points, and this difference tells on which sides of `g x` their images lie.

In dimension zero every map has local degree one.

## Main results

* `ComparisonTheorems.LocalDegree.isOrientationPreservingAt_of_subsingleton`: dimension zero.
* `ComparisonTheorems.LocalDegree.sub_eq_sub_of_map_eq`: the ends of a path under two maps with the same
  action on the first relative homology.
* `ComparisonTheorems.LocalDegree.isOrientationPreservingAt_of_map_eq_of_finrank_eq_one`: dimension one.
-/

open AlgebraicTopology Metric Module Set

universe u

namespace ComparisonTheorems.LocalDegree

section Ends

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {B : Set X} {B' : Set Y}

/-- Let `f` and `f'` be maps of pairs `(X, B) → (Y, B')` with the same action on the first relative
homology.  Along a path of `X` with ends in `B`, an integer function on `B'` which is constant on
path components changes by the same amount after `f` and after `f'`. -/
theorem sub_eq_sub_of_map_eq {f f' : C(X, Y)} (hf : MapsTo f B B') (hf' : MapsTo f' B B')
    (h : relativeHomology.map ℤ f (subset_univ B) (subset_univ B') (mapsTo_univ _ _) hf 1 =
      relativeHomology.map ℤ f' (subset_univ B) (subset_univ B') (mapsTo_univ _ _) hf' 1)
    {w : B' → ℤ} (hw : ∀ a b, Joined a b → w a = w b) (γ : C(unitInterval, X)) (h0 : γ 0 ∈ B)
    (h1 : γ 1 ∈ B) :
    w ⟨f (γ 1), hf h1⟩ - w ⟨f (γ 0), hf h0⟩ = w ⟨f' (γ 1), hf' h1⟩ - w ⟨f' (γ 0), hf' h0⟩ := by
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_pointClass ℤ (M := ULift.{u} ℤ) (fun b => ⟨w b⟩)
    fun a b hab => congrArg ULift.up (hw a b hab)
  let σ : C(stdSimplex ℝ (Fin 2), X) := γ.comp stdSimplexHomeomorphUnitInterval
  have hface : ∀ (i : Fin 2) (x : stdSimplex ℝ (Fin 1)), σ (stdFace i x) ∈ B := fun i x => by
    rw [stdFace_zero_apply]
    fin_cases i
    exacts [h1, h0]
  have key : ∀ {k : C(X, Y)} (hk : MapsTo k B B'),
      Φ ((relativeHomology.boundary ℤ univ B' (subset_univ B') 0).hom
        ((relativeHomology.map ℤ k (subset_univ B) (subset_univ B') (mapsTo_univ _ _) hk 1).hom
          (relativeHomology.ofSimplex ℤ univ B (subset_univ B) 1 σ))) =
        ⟨w ⟨k (γ 1), hk h1⟩ - w ⟨k (γ 0), hk h0⟩⟩ := fun {k} hk => by
    rw [relativeHomology.map_ofSimplex ℤ (subset_univ B) 1 k (subset_univ B') (mapsTo_univ _ _) hk σ
      (fun _ => mem_univ _) (isCycle_toRelativeChainComplex_ofSimplex ℤ univ B (subset_univ B) 0 σ
        (fun _ => mem_univ _) hface),
      relativeHomology.boundary_ofSimplex_one ℤ univ B' (subset_univ B') (k.comp σ)
        (fun _ => mem_univ _) (hk h0) (hk h1), map_sub]
    exact congrArg₂ (· - ·) (hΦ _) (hΦ _)
  have := key hf
  rw [h, key hf'] at this
  exact (congrArg ULift.down this).symm

end Ends

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Dimension zero.**  The only map of a space with one point has local degree one. -/
theorem isOrientationPreservingAt_of_subsingleton [Subsingleton E] (g : E → E) (x : E) :
    IsOrientationPreservingAt g x := by
  have : IsEmpty {y : E // y ∈ ball x 1 \ {x}} := ⟨fun y => y.2.2 (Subsingleton.elim _ _)⟩
  exact ⟨continuous_of_discreteTopology.continuousAt, 1, one_pos, ⟨isEmptyElim, by fun_prop⟩,
    ⟨isEmptyElim, by fun_prop⟩, isEmptyElim, isEmptyElim, .refl _⟩

/-- **Dimension one.**  Let `E` be a real normed space of dimension one and `g : E → E` a map which
is continuous on an open neighbourhood `W` of `x` and takes the value `g x` there only at `x`.  If
`g` has the same action on the first homology of the pair `(W, W ∖ x)` as the translation by
`g x - x`, then `g` has local degree one at `x`. -/
theorem isOrientationPreservingAt_of_map_eq_of_finrank_eq_one (hE : finrank ℝ E = 1) {g : E → E}
    {W : Set E} (hW : IsOpen W) {x : W} {f t : C(W, E)} (hfg : ∀ y, f y = g y)
    (ht : ∀ y : W, t y = y + (g x - x)) (hf : MapsTo f {x}ᶜ {g x}ᶜ) (htx : MapsTo t {x}ᶜ {g x}ᶜ)
    (h : relativeHomology.map ℤ f (subset_univ {x}ᶜ) (subset_univ {g x}ᶜ) (mapsTo_univ _ _) hf 1 =
      relativeHomology.map ℤ t (subset_univ {x}ᶜ) (subset_univ {g x}ᶜ) (mapsTo_univ _ _) htx 1) :
    IsOrientationPreservingAt g x := by
  classical
  let l : E ≃L[ℝ] ℝ := (LinearEquiv.ofFinrankEq E ℝ (by simpa using hE)).toContinuousLinearEquiv
  have hl : ∀ {z : E}, l z = 0 ↔ z = 0 := l.map_eq_zero_iff
  -- the side of a point
  let w : ↥({g x}ᶜ : Set E) → ℤ := fun z => if 0 < l (z - g x) then 1 else 0
  have hwc : Continuous w := continuous_const.if (fun z hz => absurd (hl.1
    (frontier_lt_subset_eq continuous_const (by fun_prop) hz).symm) (sub_ne_zero.2 z.2))
      continuous_const
  have hw : ∀ a b, Joined a b → w a = w b := fun a b hab =>
    (hab.map hwc).eq_of_totallyDisconnectedSpace
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hW x x.2
  have hmem : ∀ y : {y : E // y ∈ ball (x : E) r \ {(x : E)}}, (y : E) ∈ W := fun y => hrW y.2.1
  have hne : ∀ y : {y : E // y ∈ ball (x : E) r \ {(x : E)}}, g y - g x ≠ 0 := fun y =>
    sub_ne_zero.2 (hfg ⟨y, hmem y⟩ ▸ hf fun h => y.2.2 (congrArg Subtype.val h))
  have hside : ∀ y : {y : E // y ∈ ball (x : E) r \ {(x : E)}},
      0 < l (g y - g x) * l (y - x) := fun y => by
    -- the segment from the point opposite to `y` to `y`
    have hγ : ∀ s : unitInterval, (x : E) + (2 * (s : ℝ) - 1) • ((y : E) - x) ∈ W := fun s => by
      refine hrW (mem_ball_iff_norm.2 ?_)
      rw [add_sub_cancel_left, norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans_lt (mem_ball_iff_norm.1 y.2.1)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [s.2.1, s.2.2]
    let γ : C(unitInterval, W) := ⟨fun s => ⟨_, hγ s⟩, by fun_prop⟩
    have h0 : (γ 0 : E) = x - (y - x) := by
      show (x : E) + (2 * (0 : ℝ) - 1) • ((y : E) - x) = _
      module
    have h1 : (γ 1 : E) = y := by
      show (x : E) + (2 * (1 : ℝ) - 1) • ((y : E) - x) = _
      module
    have hy : (y : E) - x ≠ 0 := sub_ne_zero.2 y.2.2
    have key := sub_eq_sub_of_map_eq hf htx h hw γ
      (fun h => hy (by simpa [h0] using congrArg Subtype.val h))
      (fun h => hy (by simpa [h1, sub_eq_zero] using congrArg Subtype.val h))
    have e0 : t (γ 0) - g x = -(y - x) := by rw [ht, h0]; abel
    have e1 : t (γ 1) - g x = y - x := by rw [ht, h1]; abel
    have e2 : f (γ 1) = g y := by rw [hfg, h1]
    have h3 := hl.not.2 (hne y)
    have h4 := hl.not.2 hy
    simp only [w, e0, e1, e2, map_neg, neg_pos] at key
    rcases lt_or_gt_of_ne h3 with h3 | h3 <;> rcases lt_or_gt_of_ne h4 with h4 | h4
    · exact mul_pos_of_neg_of_neg h3 h4
    · rw [if_neg h3.not_gt, if_pos h4, if_neg h4.not_gt] at key
      split_ifs at key <;> norm_num at key
    · rw [if_pos h3, if_neg h4.not_gt, if_pos h4] at key
      split_ifs at key <;> norm_num at key
    · exact mul_pos h3 h4
  have hgc : ContinuousOn g W := continuousOn_iff_continuous_domRestrict.2 (f.continuous.congr hfg)
  refine ⟨hgc.continuousAt (hW.mem_nhds x.2), r, hr, ⟨fun y => ⟨_, hne y⟩, ?_⟩,
    ⟨fun y => ⟨_, sub_ne_zero.2 y.2.2⟩, by fun_prop⟩, fun _ => rfl, fun _ => rfl,
    NonvanishingHomotopy.homotopic_of_segment fun s hs y h => ?_⟩
  · exact ((hgc.comp_continuous continuous_subtype_val hmem).sub continuous_const).subtype_mk _
  · have h1 : 0 < (1 - s) • (l (g y - g x) * l (g y - g x)) + s • (l (g y - g x) * l (y - x)) :=
      convex_Ioi (0 : ℝ) (mul_self_pos.2 (hl.not.2 (hne y))) (hside y) (sub_nonneg.2 hs.2) hs.1
        (sub_add_cancel 1 s)
    have h2 : (1 - s) * l (g y - g x) + s * l (y - x) = 0 := by
      simpa using congrArg l h
    refine h1.ne' ?_
    simp only [smul_eq_mul]
    linear_combination l (g y - g x) * h2

end ComparisonTheorems.LocalDegree
