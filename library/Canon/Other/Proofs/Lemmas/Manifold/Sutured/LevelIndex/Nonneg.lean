import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Count.LevelLoop
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.LevelRegion
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.SideSplit
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.PartsRetreat

/-!
# The index of a taut piece is not negative

The sutures of a piece split its edge in the parts `R₊` and `R₋`, which in a taut piece with
sutures are incompressible off the filled sutures. So an essential curve that is alone in its
planar face crosses twice, and the index of a level sphere is not negative. Without sutures this
fails: a meridian disc of a solid torus has index minus two.

Original statement: the non-negativity in the level argument for the genus bound in zero surgery.

## Main results

* `Canon.Sutured.Piece.IsTaut.two_le_minCrossing_of_alone`
* `Canon.Sutured.Piece.IsTaut.levelIndex_nonneg`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {z : N → ℝ} {r : ℝ}

/-- The part `R₊` or `R₋` as a half of the edge. -/
private def half (P : Piece N) (e : Bool) : Set N :=
  bif e then {x | 0 ≤ P.sign x} else {x | P.sign x ≤ 0}

/-- Beside a suture a level loop is seen strictly on both sides. -/
private theorem mem_closure_diff_half (hl : P.IsRegularLevel z r)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hs : ∀ x, P.height x = 0 → P.sign x = 0 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x))
    {x : N} (hx : x ∈ P.sutures) (hxr : z x = r) (e : Bool) :
    x ∈ closure (connectedComponentIn (P.edge ∩ z ⁻¹' {r}) x \ P.half e) := by
  have hmem : x ∈ P.edge ∩ z ⁻¹' {r} := ⟨hx.1, hxr⟩
  obtain ⟨g, hg⟩ := hl.exists_isLevelLoop hz
    (show connectedComponentIn (P.edge ∩ z ⁻¹' {r}) x ∈ P.levelCurves z r from
      mem_image_of_mem _ hmem)
  obtain ⟨τ, hτ⟩ := hg.range_eq.superset (mem_connectedComponentIn hmem)
  obtain ⟨hne, hd⟩ := eventually_crossing hz hs hg.continuous hg.mem hg.injOn
    (show P.sign (g τ) = 0 by rw [hτ]; exact hx.2)
  have key : ∀ (S : Set ℝ) [(𝓝[S] τ).NeBot], (∀ᶠ t in 𝓝[S] τ, g t ∉ P.half e) →
      x ∈ closure (connectedComponentIn (P.edge ∩ z ⁻¹' {r}) x \ P.half e) := fun S _ h =>
    mem_closure_of_tendsto (hτ ▸ hg.continuous.continuousWithinAt (s := S) (x := τ))
      (h.mono fun t ht => ⟨hg.range_eq.subset (mem_range_self t), ht⟩)
  have hlt : 𝓝[<] τ ≤ 𝓝[≠] τ := nhdsWithin_mono τ fun t (ht : t < τ) => ht.ne
  have hgt : 𝓝[>] τ ≤ 𝓝[≠] τ := nhdsWithin_mono τ fun t (ht : τ < t) => ht.ne'
  rcases hd with hd | hd <;> cases e
  · refine key (Ioi τ) ?_
    filter_upwards [(hne.and hd).filter_mono hgt, self_mem_nhdsWithin] with t ht htτ
    exact not_le.2 (lt_of_le_of_ne (not_lt.1 fun h => (ht.2.1 h).asymm htτ) (Ne.symm ht.1))
  · refine key (Iio τ) ?_
    filter_upwards [hd.filter_mono hlt, self_mem_nhdsWithin] with t ht htτ
    exact not_le.2 (ht.2 htτ)
  · refine key (Iio τ) ?_
    filter_upwards [(hne.and hd).filter_mono hlt, self_mem_nhdsWithin] with t ht htτ
    exact not_le.2 (lt_of_le_of_ne (not_lt.1 fun h => (ht.2.1 h).asymm htτ) (Ne.symm ht.1))
  · refine key (Ioi τ) ?_
    filter_upwards [hd.filter_mono hgt, self_mem_nhdsWithin] with t ht htτ
    exact not_le.2 (ht.2 htτ)

omit [T2Space N] in
/-- A level sphere transversal to edge and sutures is a bordered level of the piece. -/
theorem IsRegularLevel.isBorderedLevel (hl : P.IsRegularLevel z r)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hsphere : Nonempty ((z ⁻¹' {r} : Set N) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hs : ∀ x, P.height x = 0 → P.sign x = 0 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x)) :
    P.pattern.IsBorderedLevel (z ⁻¹' {r}) where
  edge_subset x (hx : P.height x = 0) := hx.ge
  hasPlaneCharts_edge := P.hasPlaneCharts_edge
  filled_subset := P.filled_subset
  isClosed_filled := P.isClosed_filled
  finite_sutures := finite_sutures_inter_level hl hz hs
  bordered := hl.isBorderedRegion hz
  sphere := hsphere

variable [SigmaCompactSpace N]

/-- The parts split the pattern of a taut piece with sutures. -/
private theorem IsTaut.isSplit_half (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    (hne : P.sutures.Nonempty) (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) (hl : P.IsRegularLevel z r)
    (hs : ∀ x, P.height x = 0 → P.sign x = 0 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x)) :
    P.pattern.IsSplit (z ⁻¹' {r}) P.half where
  isClosed e := by
    cases e
    exacts [isClosed_le P.continuous_sign continuous_const,
      isClosed_le continuous_const P.continuous_sign]
  cover x _ := le_total 0 (P.sign x)
  inter x hx := ⟨hx.1, le_antisymm hx.2.2 hx.2.1⟩
  filled_nhds x hx := by
    obtain ⟨O, hO, hxO, hOc⟩ :=
      P.isCurve_sutures.exists_nhds_subset_component (P.filled_subset hx.1)
    filter_upwards [hO.mem_nhds hxO] with y hy hys
    exact P.filled_components x hx.1 (hOc ⟨hys, hy⟩)
  beside x hx e := mem_closure_diff_half hl hz hs (P.filled_subset hx.1) hx.2 e
  push e f hf hfs hfb := by
    have h : ∀ {R : Set N}, R ⊆ P.edge → Chartwise.DiscsRetreat P.side (R \ P.filled) →
        MapsTo f (sphere 0 1) (R \ P.filled) → ∃ f' : ℂ → N,
          ContinuousOn f' (closedBall 0 1) ∧ MapsTo f' (closedBall 0 1) (P.edge \ P.filled) ∧
            EqOn f' f (sphere 0 1) := fun hR hret hb =>
      let ⟨f', h₁, h₂, h₃⟩ := hret f hf hfs hb
      ⟨f', h₁, h₂.mono_right (sdiff_subset_sdiff_left hR), h₃⟩
    cases e
    · exact h (fun y hy => hy.1) (hP.discsRetreat_rMinus_diff_filled hN hne)
        fun w hw => ⟨⟨(hfb hw).1.1, (hfb hw).2⟩, (hfb hw).1.2⟩
    · exact h (fun y hy => hy.1) (hP.discsRetreat_rPlus_diff_filled hN hne)
        fun w hw => ⟨⟨(hfb hw).1.1, (hfb hw).2⟩, (hfb hw).1.2⟩

/-- In a taut piece with sutures an essential curve alone in its face crosses twice. -/
theorem IsTaut.two_le_minCrossing_of_alone (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    (hne : P.sutures.Nonempty) (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hsphere : Nonempty ((z ⁻¹' {r} : Set N) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hl : P.IsRegularLevel z r)
    (hs : ∀ x, P.height x = 0 → P.sign x = 0 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x)) :
    ∀ F ∈ P.pattern.kept (z ⁻¹' {r}), ∀ c ∈ P.essentialCurves z r, c ⊆ F →
      (∀ c' ∈ P.essentialCurves z r, c' ⊆ F → c' = c) → 2 ≤ P.minCrossing c :=
  (hl.isBorderedLevel hz hsphere hs).two_le_minCrossing_of_alone
    (hP.isSplit_half hN hne hz hl hs)

/-- The index of a level sphere in a taut piece with sutures, transversal to them, is not
negative. -/
theorem IsTaut.levelIndex_nonneg (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    (hne : P.sutures.Nonempty) (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hsphere : Nonempty ((z ⁻¹' {r} : Set N) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hl : P.IsRegularLevel z r)
    (hs : ∀ x, P.height x = 0 → P.sign x = 0 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x)) :
    0 ≤ P.levelIndex z r :=
  (hl.isBorderedLevel hz hsphere hs).index_nonneg (hP.isSplit_half hN hne hz hl hs)

end Canon.Sutured.Piece

end
