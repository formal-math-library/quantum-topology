/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Reindex.CollarChart
import Canon.Lemmas.QuantumTrace.Reindex.SlideEnds
import Canon.Lemmas.Skein.EndNormal.Uniform
import Canon.Lemmas.Surface.IdealTriangulationBoundary
import Canon.Lemmas.Surface.IdealTriangulationEnds

/-!
# The collar normal form of a boundary tangle of a triangulated surface

Every boundary tangle of a smooth triangulated surface is isotopic to one whose bands leave the
boundary along collar lines of the boundary sides of the triangulation, at constant heights:
near the end `e` of the rectangle `j` the band is
`(τ, s) ↦ (lam.faceMap f (collarPoint k t (κ * τ)), h + ρ * s)`, where `(f, k)` is the boundary
side which carries the end, `t` its parameter on the side and `h` its height.  The ends lie on
the same boundary edges and at the same heights as before, and at pairwise different points;
the speed `κ` of each end and the half-height `ρ`, small enough, can be prescribed, so that two
tangles on the two sides of a seam can be brought to matching ends.

This is the form in which a tangle can be continued across a boundary edge into a triangle
glued on along the edge: the collar lines of the two sides of a glued edge fit together.

## Main results

* `Surface.IdealTriangulation.exists_collarPoint_of_mem_boundary`: a boundary point of a
  triangulated surface is a point of a boundary side.
* `Skein.exists_isOrientedHalfDisc_collar_halfPlanePt`: the collar chart of a boundary side in
  the coordinates of the half-plane.
* `Skein.IsTangleParam.exists_isotopicB_collarEnds`: the collar normal form.
* `Skein.IsTangleParam.exists_isotopicB_injective_ends`: a tangle is isotopic to one whose ends
  have pairwise different base points, over the same edges and at the same heights.
-/

open scoped Manifold ContDiff Topology
open Set Function Surface

noncomputable section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {F E : Type*}

/-- A boundary point of a triangulated surface is the point of a boundary side of a face at
some parameter `0 < t < 1`. -/
theorem Surface.IdealTriangulation.exists_collarPoint_of_mem_boundary
    (lam : Surface.IdealTriangulation S F E) {s : S} (hs : s ∈ (𝓡∂ 2).boundary S) :
    ∃ (f : F) (k : Fin 3) (t : ℝ), lam.IsBoundaryEdge (lam.side f k) ∧ 0 < t ∧ t < 1 ∧
      ∃ hx : collarPoint k t 0 ∈ idealTriangle, lam.faceMap f ⟨collarPoint k t 0, hx⟩ = s := by
  rw [lam.boundary_eq_iUnion_edgeSet] at hs
  obtain ⟨e, he, f, k, x, rfl, hx2, rfl⟩ := mem_iUnion₂.1 hs
  have key : ∀ k i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by decide
  have hsum : (x : Fin 3 → ℝ) k + (x : Fin 3 → ℝ) (k + 1) + (x : Fin 3 → ℝ) (k + 2) = 1 := by
    have h1 : ∑ i, (x : Fin 3 → ℝ) i = 1 := x.2.1.2
    rw [Fin.sum_univ_three] at h1
    rw [← h1]
    fin_cases k <;> simp <;> ring
  have hxe : (x : Fin 3 → ℝ) = collarPoint k ((x : Fin 3 → ℝ) (k + 1)) 0 := by
    funext i
    rcases key k i with rfl | rfl | rfl
    · rw [collarPoint_self]
      linarith
    · rw [collarPoint_add_one, sub_zero]
    · rw [collarPoint_add_two]
      exact hx2
  have hmem : collarPoint k ((x : Fin 3 → ℝ) (k + 1)) 0 ∈ idealTriangle := by
    rw [← hxe]
    exact x.2
  obtain ⟨ht0, ht1⟩ := (collarPoint_zero_mem_idealTriangle_iff k).1 hmem
  exact ⟨f, k, (x : Fin 3 → ℝ) (k + 1), he, ht0, ht1, hmem,
    congrArg (lam.faceMap f) (Subtype.ext hxe.symm)⟩

namespace Skein

open KRel

variable [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **The collar chart of a boundary side, in the coordinates of the half-plane.**  Let the
side `k` of the face `f` of a smooth ideal triangulation lie on a boundary edge, and let `t₀`
be a parameter of the side and `r > 0` a scale with `8 * r < t₀` and `t₀ + 4 * r < 1`.  There
is an orientation-preserving half-disc chart of the surface which sends the point `(x, y)` of
the half-plane with `0 ≤ x ≤ 3` and `|y| ≤ 3` to the point of the face on the collar line over
`t₀ - r * y`, at the distance `r * x` from the side. -/
theorem exists_isOrientedHalfDisc_collar_halfPlanePt (h : lam.IsSmooth (𝓡∂ 2) o) (f : F)
    (k : Fin 3) (hb : lam.IsBoundaryEdge (lam.side f k)) {t₀ r : ℝ} (hr : 0 < r)
    (h0 : 8 * r < t₀) (h1 : t₀ + 4 * r < 1) :
    ∃ ψ : EuclideanHalfSpace 2 → S, IsOrientedHalfDisc o ψ ∧
      ∀ x y : ℝ, 0 ≤ x → x ≤ 3 → |y| ≤ 3 →
        ∃ hx : collarPoint k (t₀ - r * y) (r * x) ∈ idealTriangle,
          ψ (halfPlanePt x y) = lam.faceMap f ⟨collarPoint k (t₀ - r * y) (r * x), hx⟩ := by
  obtain ⟨ψ, hψ, hψf⟩ := exists_isOrientedHalfDisc_collar h f k hb hr h0 h1
  refine ⟨ψ, hψ, fun x y hx0 hx3 hy => ?_⟩
  have hmem : halfPlanePt x y ∈ standardHalfDisc := by
    intro i
    fin_cases i
    · show |(halfPlanePt x y).val 0| ≤ 3
      rw [halfPlanePt_val_zero, max_eq_left hx0, abs_of_nonneg hx0]
      exact hx3
    · show |(halfPlanePt x y).val 1| ≤ 3
      rw [halfPlanePt_val_one]
      exact hy
  have key : ∃ hx : collarPoint k (t₀ - r * y) (r * max x 0) ∈ idealTriangle,
      ψ (halfPlanePt x y) = lam.faceMap f ⟨collarPoint k (t₀ - r * y) (r * max x 0), hx⟩ :=
    hψf _ hmem
  rw [max_eq_left hx0] at key
  exact key

/-- **The collar normal form of a boundary tangle.**  Let `lam` be a smooth ideal triangulation
of an oriented surface.  For every boundary tangle there are, for each end `e` of each
rectangle `j`, a boundary side `(f j e, k j e)` of the triangulation on whose edge the end lies
and a parameter `t j e` of that side, the places `(f j e, k j e, t j e)` of the ends being
pairwise different, and `ρ₁ > 0`, such that for every half-height `0 < ρ ≤ ρ₁` and all speeds
`κ j e > 0` the tangle is isotopic, for every labelling of its ends, to a tangle whose
rectangle `j` is, up to a distance `δ > 0` from its end `e`, the ribbon
`(τ, s) ↦ (lam.faceMap (f j e) (collarPoint (k j e) (t j e) (κ j e * τ)), h + ρ * s)` of
constant height over the collar line of the side over `t j e`, where `h` is the height of the
end point of the given tangle. -/
theorem IsTangleParam.exists_isotopicB_collarEnds [T2Space S] (hlam : lam.IsSmooth (𝓡∂ 2) o)
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) :
    ∃ (f : Fin m → Bool → F) (k : Fin m → Bool → Fin 3) (t : Fin m → Bool → ℝ),
      (∀ j e, lam.IsBoundaryEdge (lam.side (f j e) (k j e))) ∧
      (∀ j e, 0 < t j e ∧ t j e < 1) ∧
      (∀ j e, (a j (fromEnd e 0, 0)).1 ∈ lam.edgeSet (lam.side (f j e) (k j e))) ∧
      (∀ j e j' e', f j e = f j' e' → k j e = k j' e' → t j e = t j' e' → j = j' ∧ e = e') ∧
      ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₁ →
        ∀ κ : Fin m → Bool → ℝ, (∀ j e, 0 < κ j e) →
        ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ)
          (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c' a') (δ : ℝ), 0 < δ ∧
          (∀ {L : Type} (σ : Fin m → Bool → L),
            (StatedTangle.ofParam hp σ).IsotopicB (StatedTangle.ofParam h' σ)) ∧
          ∀ j e, ∀ τ ∈ Icc (0 : ℝ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
            ∃ hx : collarPoint (k j e) (t j e) (κ j e * τ) ∈ idealTriangle,
              a' j (fromEnd e τ, s) =
                (lam.faceMap (f j e) ⟨collarPoint (k j e) (t j e) (κ j e * τ), hx⟩,
                  (a j (fromEnd e 0, 0)).2 + ρ * s) := by
  classical
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h01 : ∀ e, fromEnd e 0 ∈ ({0, 1} : Set ℝ) := fun e => by cases e <;> simp
  -- the sides and the parameters of the end points
  have hside : ∀ j e, ∃ (f : F) (k : Fin 3) (t : ℝ), lam.IsBoundaryEdge (lam.side f k) ∧
      0 < t ∧ t < 1 ∧ ∃ hx : collarPoint k t 0 ∈ idealTriangle,
        lam.faceMap f ⟨collarPoint k t 0, hx⟩ = (a j (fromEnd e 0, 0)).1 := fun j e =>
    lam.exists_collarPoint_of_mem_boundary (hp.2.1 j _ (h01 e) 0 h0).1
  choose f k t₀ hb ht0 ht1 hx₀ hpt₀ using hside
  -- a scale for the charts
  obtain ⟨r, hr, hr0, hr1⟩ : ∃ r : ℝ, 0 < r ∧ (∀ j e, 9 * r < t₀ j e) ∧
      ∀ j e, t₀ j e + 5 * r < 1 := by
    set g : Fin m × Bool → ℝ := fun q => min (t₀ q.1 q.2 / 9) ((1 - t₀ q.1 q.2) / 5) with hg
    have hgpos : ∀ q, 0 < g q := fun q =>
      lt_min (div_pos (ht0 q.1 q.2) (by norm_num))
        (div_pos (by linarith [ht1 q.1 q.2]) (by norm_num))
    rcases isEmpty_or_nonempty (Fin m × Bool) with hemp | hne
    · exact ⟨1, one_pos, fun j e => (hemp.false (j, e)).elim,
        fun j e => (hemp.false (j, e)).elim⟩
    · obtain ⟨q₀, -, hq₀⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
      refine ⟨g q₀ / 2, half_pos (hgpos q₀), fun j e => ?_, fun j e => ?_⟩
      · have h1 : g q₀ ≤ g (j, e) := hq₀ (j, e) (Finset.mem_univ _)
        have h2 : g (j, e) ≤ t₀ j e / 9 := min_le_left _ _
        linarith [hgpos q₀]
      · have h1 : g q₀ ≤ g (j, e) := hq₀ (j, e) (Finset.mem_univ _)
        have h2 : g (j, e) ≤ (1 - t₀ j e) / 5 := min_le_right _ _
        linarith [hgpos q₀]
  -- the charts
  have hchart : ∀ j e, ∃ ψ : EuclideanHalfSpace 2 → S, IsOrientedHalfDisc o ψ ∧
      ∀ x y : ℝ, 0 ≤ x → x ≤ 3 → |y| ≤ 3 →
        ∃ hx : collarPoint (k j e) (t₀ j e - r * y) (r * x) ∈ idealTriangle,
          ψ (halfPlanePt x y) =
            lam.faceMap (f j e) ⟨collarPoint (k j e) (t₀ j e - r * y) (r * x), hx⟩ := fun j e =>
    exists_isOrientedHalfDisc_collar_halfPlanePt hlam (f j e) (k j e) (hb j e) hr
      (by linarith [hr0 j e]) (by linarith [hr1 j e])
  choose ψ hψ hψpt using hchart
  -- the ends are made straight in the charts
  have hend : ∀ j e, (a j (fromEnd e 0, 0)).1 = ψ j e (halfPlanePt 0 0) := by
    intro j e
    obtain ⟨hx, e1⟩ := hψpt j e 0 0 le_rfl (by norm_num) (by rw [abs_zero]; norm_num)
    rw [e1, ← hpt₀ j e]
    refine congrArg (lam.faceMap (f j e)) (Subtype.ext ?_)
    show collarPoint (k j e) (t₀ j e) 0 = collarPoint (k j e) (t₀ j e - r * 0) (r * 0)
    rw [mul_zero, sub_zero]
  obtain ⟨c₁, a₁, h₁, ρ₀, hρ₀, hiso₁, hstr₁⟩ := hp.exists_isotopicB_straightEnds hψ
    (y₀ := fun _ _ => 0) (fun _ _ => by rw [abs_zero]; norm_num) hend
  -- the ends are slid to pairwise different points
  obtain ⟨d, a₂, h₂, hd1, hiso₂, hstr₂, hinj⟩ :=
    h₁.exists_isotopicB_isStraightEnd_injective hψ hρ₀ hstr₁
      (fun q δ => (f q.1 q.2, k q.1 q.2, t₀ q.1 q.2 - r * δ)) (fun q δ δ' hδ => by
        have h1 : t₀ q.1 q.2 - r * δ = t₀ q.1 q.2 - r * δ' := (Prod.mk.inj (Prod.mk.inj hδ).2).2
        have h2 : r * δ = r * δ' := by linarith
        exact mul_left_cancel₀ hr.ne' h2)
  have hval₂ : ∀ j e, a₂ j (fromEnd e 0, 0) =
      (ψ j e (halfPlanePt 0 (d (j, e))), (a j (fromEnd e 0, 0)).2) := by
    intro j e
    obtain ⟨w, κ, hw, -, -, hwin⟩ := hstr₂ j e
    have h1 := hwin 0 ⟨le_rfl, hw.le⟩ 0 h0
    rwa [mul_zero, mul_zero, add_zero] at h1
  -- prescribed speed and height
  obtain ⟨ρ₁, hρ₁, hlin⟩ := h₂.exists_isotopicB_linearEnds hψ (y₀ := fun j e => d (j, e))
    (fun j e => lt_of_le_of_lt (hd1 (j, e)) (by norm_num))
    (fun j e => congrArg Prod.fst (hval₂ j e))
  have hdr : ∀ j e, |r * d (j, e)| ≤ r := fun j e => by
    rw [abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (hd1 (j, e))
  refine ⟨f, k, fun j e => t₀ j e - r * d (j, e), hb, fun j e => ?_, fun j e => ?_,
    fun j e j' e' hf hk ht' => ?_, ρ₁, hρ₁, fun ρ hρ hρρ₁ κ hκ => ?_⟩
  · have h1 := abs_le.1 (hdr j e)
    show 0 < t₀ j e - r * d (j, e) ∧ t₀ j e - r * d (j, e) < 1
    exact ⟨by linarith [hr0 j e, h1.2], by linarith [hr1 j e, h1.1]⟩
  · exact ⟨f j e, k j e, ⟨collarPoint (k j e) (t₀ j e) 0, hx₀ j e⟩, rfl,
      collarPoint_add_two _ _ _, hpt₀ j e⟩
  · have ht'' : t₀ j e - r * d (j, e) = t₀ j' e' - r * d (j', e') := ht'
    have h1 : (j, e) = (j', e') := hinj (j, e) (j', e') (by
      show (f j e, k j e, t₀ j e - r * d (j, e)) = (f j' e', k j' e', t₀ j' e' - r * d (j', e'))
      rw [hf, hk, ht''])
    exact Prod.mk.inj h1
  · obtain ⟨c', a₃, h₃, δ₃, hδ₃, hiso₃, hwin⟩ := hlin ρ hρ hρρ₁ (1 / r) (one_div_pos.2 hr)
    -- the speeds at the ends
    have hθex : ∀ j, ∃ (θ : ℝ → ℝ) (u : ℝ), ContDiff ℝ ∞ θ ∧ (∀ x, 0 < deriv θ x) ∧ 0 < u ∧
        (∀ x, x ≤ u → θ x = x / (1 / κ j false)) ∧
        ∀ x, 1 - u ≤ x → θ x = 1 - (1 - x) / (1 / κ j true) := fun j =>
      MonotoneInterpolation.exists_contDiff_endSlopes (one_div_pos.2 (hκ j false))
        (one_div_pos.2 (hκ j true))
    choose θ u hθ hθd hu hθ0 hθ1 using hθex
    have hθ00 : ∀ j, θ j 0 = 0 := fun j => by
      rw [hθ0 j 0 (hu j).le, zero_div]
    have hθ11 : ∀ j, θ j 1 = 1 := fun j => by
      rw [hθ1 j 1 (by linarith [hu j]), sub_self, zero_div, sub_zero]
    obtain ⟨h₄, hB, hE⟩ := h₃.comp_lengthwise hθ hθd hθ00 hθ11
    -- near an end the new parameter is a multiple of the distance from the end
    have hθend : ∀ j e, ∀ τ ∈ Icc (0 : ℝ) (u j),
        θ j (fromEnd e τ) = fromEnd e (κ j e * τ) := by
      intro j e τ hτ
      cases e
      · show θ j τ = κ j false * τ
        rw [hθ0 j τ hτ.2, div_div_eq_mul_div, div_one, mul_comm]
      · show θ j (1 - τ) = 1 - κ j true * τ
        rw [hθ1 j (1 - τ) (by linarith [hτ.2]), div_div_eq_mul_div, div_one]
        ring
    -- one distance for all ends
    obtain ⟨δ, hδ, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧
        ∀ j e, δ ≤ u j ∧ κ j e * δ ≤ δ₃ ∧ κ j e * δ ≤ 3 * r := by
      set g : Fin m × Bool → ℝ := fun q =>
        min (u q.1) (min (δ₃ / κ q.1 q.2) (3 * r / κ q.1 q.2)) with hg
      have hgpos : ∀ q, 0 < g q := fun q =>
        lt_min (hu q.1) (lt_min (div_pos hδ₃ (hκ q.1 q.2))
          (div_pos (by positivity) (hκ q.1 q.2)))
      have hgle : ∀ (q : Fin m × Bool) (x : ℝ), x ≤ g q →
          x ≤ u q.1 ∧ κ q.1 q.2 * x ≤ δ₃ ∧ κ q.1 q.2 * x ≤ 3 * r := by
        intro q x hx
        have h1 : x ≤ δ₃ / κ q.1 q.2 :=
          hx.trans ((min_le_right _ _).trans (min_le_left _ _))
        have h2 : x ≤ 3 * r / κ q.1 q.2 :=
          hx.trans ((min_le_right _ _).trans (min_le_right _ _))
        rw [le_div_iff₀ (hκ q.1 q.2)] at h1 h2
        exact ⟨hx.trans (min_le_left _ _), by linarith, by linarith⟩
      rcases isEmpty_or_nonempty (Fin m × Bool) with hemp | hne
      · exact ⟨1, one_pos, fun j e => (hemp.false (j, e)).elim⟩
      · obtain ⟨q₀, -, hq₀⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
        exact ⟨g q₀, hgpos q₀, fun j e => hgle (j, e) _ (hq₀ (j, e) (Finset.mem_univ _))⟩
    refine ⟨c', fun j p => a₃ j (θ j p.1, p.2), h₄, δ, hδ, fun σ => ?_,
      fun j e τ hτ s hs => ?_⟩
    · have e1 : StatedTangle.ofParam h₄ σ = StatedTangle.ofParam h₃ σ :=
        Subtype.ext (Prod.ext hB (hE σ))
      rw [e1]
      exact ((hiso₁ σ).trans (hiso₂ σ)).trans (hiso₃ σ)
    · obtain ⟨hδu, hδ3, hδr⟩ := hδle j e
      have hκle : κ j e * τ ≤ κ j e * δ := mul_le_mul_of_nonneg_left hτ.2 (hκ j e).le
      have hκτ : κ j e * τ ∈ Icc (0 : ℝ) δ₃ :=
        ⟨mul_nonneg (hκ j e).le hτ.1, hκle.trans hδ3⟩
      have e2 : r * (1 / r * (κ j e * τ)) = κ j e * τ := by
        rw [← mul_assoc, mul_one_div_cancel hr.ne', one_mul]
      have hτ3 : 1 / r * (κ j e * τ) ≤ 3 := by
        have h2 : r * (1 / r * (κ j e * τ)) ≤ r * 3 := by
          rw [e2]
          linarith
        exact le_of_mul_le_mul_left h2 hr
      obtain ⟨hx, e1⟩ := hψpt j e (1 / r * (κ j e * τ)) (d (j, e))
        (mul_nonneg (one_div_pos.2 hr).le hκτ.1) hτ3 ((hd1 (j, e)).trans (by norm_num))
      have hx' : collarPoint (k j e) (t₀ j e - r * d (j, e)) (κ j e * τ) ∈ idealTriangle := by
        rw [← e2]
        exact hx
      refine ⟨hx', ?_⟩
      show a₃ j (θ j (fromEnd e τ), s) = _
      rw [hθend j e τ ⟨hτ.1, hτ.2.trans hδu⟩, hwin j e _ hκτ s hs, hval₂ j e, e1]
      refine Prod.ext (congrArg (lam.faceMap (f j e)) (Subtype.ext ?_)) rfl
      show collarPoint (k j e) (t₀ j e - r * d (j, e)) (r * (1 / r * (κ j e * τ))) =
        collarPoint (k j e) (t₀ j e - r * d (j, e)) (κ j e * τ)
      rw [e2]

/-- **Ends with pairwise different base points.**  A tangle of a smoothly triangulated
surface is isotopic, with every state, to a tangle whose ends have pairwise different base
points, each end lying over the same edges and at the same height as before. -/
theorem IsTangleParam.exists_isotopicB_injective_ends [T2Space S]
    (hlam : lam.IsSmooth (𝓡∂ 2) o) {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) :
    ∃ (n' : ℕ) (c' : Fin n' → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ)
      (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c' a'),
      (∀ σ : Fin m → Bool → ℤˣ,
        (StatedTangle.ofParam hp σ).IsotopicB (StatedTangle.ofParam h' σ)) ∧
      (∀ (p : Fin m × Bool) (e : E), (a' p.1 (endParam p.2, 0)).1 ∈ lam.edgeSet e ↔
        (a p.1 (endParam p.2, 0)).1 ∈ lam.edgeSet e) ∧
      (∀ p : Fin m × Bool, (a' p.1 (endParam p.2, 0)).2 = (a p.1 (endParam p.2, 0)).2) ∧
      Injective fun p : Fin m × Bool => (a' p.1 (endParam p.2, 0)).1 := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨f, k, t, hb, -, hmem, hinj, ρ₁, hρ₁, hnorm⟩ := hp.exists_isotopicB_collarEnds hlam
  obtain ⟨c', a', h', δ, hδ, hiso, hform⟩ :=
    hnorm ρ₁ hρ₁ le_rfl (fun _ _ => 1) fun _ _ => one_pos
  -- the middle points of the ends of the new tangle
  have hmid : ∀ p : Fin m × Bool, ∃ x : idealTriangle,
      (x : Fin 3 → ℝ) (k p.1 p.2 + 2) = 0 ∧ (x : Fin 3 → ℝ) (k p.1 p.2 + 1) = t p.1 p.2 ∧
        a' p.1 (endParam p.2, 0) =
          (lam.faceMap (f p.1 p.2) x, (a p.1 (endParam p.2, 0)).2) := by
    intro p
    obtain ⟨hx, h⟩ := hform p.1 p.2 0 ⟨le_rfl, hδ.le⟩ 0 h0
    rw [fromEnd_zero] at h
    refine ⟨⟨_, hx⟩, ?_, ?_, h.trans (Prod.ext rfl (by simp))⟩
    · exact (collarPoint_add_two _ _ _).trans (mul_zero 1)
    · exact (collarPoint_add_one _ _ _).trans (by simp)
  choose x hx2 hx1 hmid using hmid
  have hbase' : ∀ p : Fin m × Bool,
      (a' p.1 (endParam p.2, 0)).1 ∈ lam.edgeSet (lam.side (f p.1 p.2) (k p.1 p.2)) :=
    fun p => by
      rw [hmid p]
      exact lam.faceMap_mem_edgeSet (hx2 p)
  have hbase : ∀ p : Fin m × Bool,
      (a p.1 (endParam p.2, 0)).1 ∈ lam.edgeSet (lam.side (f p.1 p.2) (k p.1 p.2)) :=
    fun p => by
      have := hmem p.1 p.2
      rwa [fromEnd_zero] at this
  have hedge : ∀ {e e' : E} {s : S}, s ∈ lam.edgeSet e → s ∈ lam.edgeSet e' → e = e' := by
    intro e e' s hs hs'
    by_contra hne
    exact Set.disjoint_left.1 (lam.edgeSet_disjoint hne) hs hs'
  refine ⟨n, c', a', h', fun σ => hiso σ, fun p e => ⟨fun h => ?_, fun h => ?_⟩,
    fun p => by rw [hmid p], fun p p' hpp => ?_⟩
  · rw [← hedge (hbase' p) h]
    exact hbase p
  · rw [← hedge (hbase p) h]
    exact hbase' p
  · have hpp' : lam.faceMap (f p.1 p.2) (x p) = lam.faceMap (f p'.1 p'.2) (x p') := by
      have h1 : (a' p.1 (endParam p.2, 0)).1 = (a' p'.1 (endParam p'.2, 0)).1 := hpp
      rwa [hmid p, hmid p'] at h1
    -- the two ends lie on the same boundary side
    have hside : lam.side (f p.1 p.2) (k p.1 p.2) = lam.side (f p'.1 p'.2) (k p'.1 p'.2) :=
      hedge (lam.faceMap_mem_edgeSet (hx2 p)) (hpp' ▸ lam.faceMap_mem_edgeSet (hx2 p'))
    have hfk := (hb p.1 p.2).unique (y₁ := (f p.1 p.2, k p.1 p.2))
      (y₂ := (f p'.1 p'.2, k p'.1 p'.2)) rfl hside.symm
    have hf : f p.1 p.2 = f p'.1 p'.2 := congrArg Prod.fst hfk
    have hk : k p.1 p.2 = k p'.1 p'.2 := congrArg Prod.snd hfk
    -- at the same parameter
    rw [← hf] at hpp'
    have hxx := lam.eq_of_faceMap_eq_of_isBoundaryEdge (hb p.1 p.2) (hx2 p) hpp'
    have ht : t p.1 p.2 = t p'.1 p'.2 := by
      rw [← hx1 p, ← hx1 p', hxx, hk]
    obtain ⟨h1, h2⟩ := hinj p.1 p.2 p'.1 p'.2 hf hk ht
    exact Prod.ext h1 h2

end Skein
