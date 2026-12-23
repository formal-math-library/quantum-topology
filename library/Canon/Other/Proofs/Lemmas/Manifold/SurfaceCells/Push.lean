import Mathlib.Analysis.Convex.Topology
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Pushing a compact manifold into its interior

On a compact manifold with corners the identity is homotopic to a map into the interior: finitely
many moves, each along segments of a chart towards an interior point of the model.
-/

noncomputable section

open Set Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon.SurfaceCells

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- A map homotopic to the identity that moves points only into the interior. -/
def IsPush (I : ModelWithCorners ℝ E H) (h : C(M, M)) : Prop :=
  (ContinuousMap.id M).Homotopic h ∧ (∀ x ∈ I.interior M, h x ∈ I.interior M) ∧
    ∀ x, h x = x ∨ h x ∈ I.interior M

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Pushes compose. -/
lemma IsPush.comp {h g : C(M, M)} (hh : IsPush I h) (hg : IsPush I g) : IsPush I (g.comp h) := by
  refine ⟨by simpa using hg.1.comp hh.1, fun x hx => hg.2.1 _ (hh.2.1 x hx), fun x => ?_⟩
  rcases hh.2.2 x with h' | h'
  · rw [ContinuousMap.comp_apply, h']
    exact hg.2.2 x
  · exact Or.inr (hg.2.1 _ h')

/-- Near each point there is a push that sends a neighbourhood into the interior. -/
lemma exists_isPush_nhds [T2Space M] (p : M) :
    ∃ N ∈ 𝓝 p, ∃ h : C(M, M), IsPush I h ∧ ∀ x ∈ N, h x ∈ I.interior M := by
  classical
  set φ := extChartAt I p
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) p)
  have hp : φ p ∈ range I :=
    extChartAt_target_subset_range p (φ.map_source (mem_extChartAt_source p))
  obtain ⟨c, hcb, hc⟩ : ∃ c, c ∈ ball (φ p) (ε / 2) ∧ c ∈ interior (range I) :=
    mem_closure_iff_nhds.1 (I.range_subset_closure_interior hp) _
      (Metric.ball_mem_nhds _ (half_pos hε))
  set ψ : E → ℝ := fun y => max 0 (1 - dist y (φ p) / (ε / 2)) / 2
  have hψ : Continuous ψ := by fun_prop
  have hψ0 : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ 1 / 2 := fun y => by
    refine ⟨by positivity, div_le_div_of_nonneg_right (max_le zero_le_one ?_) zero_le_two⟩
    linarith [div_nonneg (dist_nonneg (x := y) (y := φ p)) (half_pos hε).le]
  have hψsupp : ∀ y, ψ y ≠ 0 → dist y (φ p) < ε / 2 := fun y hy => by
    by_contra hc'
    refine hy ?_
    simp only [ψ, div_eq_zero_iff]
    exact Or.inl (max_eq_left (sub_nonpos.2 ((one_le_div (half_pos hε)).2 (not_lt.1 hc'))))
  set G : unitInterval × E → E := fun q => (1 - (q.1 : ℝ) * ψ q.2) • q.2 + ((q.1 : ℝ) * ψ q.2) • c
  have hG : Continuous G := by fun_prop
  have hGt : ∀ (t : unitInterval), ∀ y ∈ φ.target, G (t, y) ∈ φ.target := by
    intro t y hy
    rcases eq_or_ne (ψ y) 0 with h0 | h0
    · simpa [G, h0] using hy
    have hs : (t : ℝ) * ψ y ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg t.2.1 (hψ0 y).1, by
      nlinarith [t.2.1, t.2.2, (hψ0 y).1, (hψ0 y).2]⟩
    refine hsub ⟨?_, ?_⟩
    · refine (convex_ball (φ p) ε) (ball_subset_ball (by linarith) (mem_ball.2 (hψsupp y h0)))
        (ball_subset_ball (by linarith) hcb) (sub_nonneg.2 hs.2) hs.1 (by ring)
    · exact I.convex_range (extChartAt_target_subset_range p hy) (interior_subset hc)
        (sub_nonneg.2 hs.2) hs.1 (by ring)
  set F : unitInterval × M → M := fun q =>
    if q.2 ∈ φ.source then φ.symm (G (q.1, φ q.2)) else q.2
  set K : Set M := φ.symm '' (closedBall (φ p) (ε / 2) ∩ range I)
  have hKt : closedBall (φ p) (ε / 2) ∩ range I ⊆ φ.target := fun y hy =>
    hsub ⟨closedBall_subset_ball (by linarith) hy.1, hy.2⟩
  have hKc : IsClosed K := (((isCompact_closedBall _ _).inter_right
    I.isClosed_range).image_of_continuousOn
    ((continuousOn_extChartAt_symm p).mono hKt)).isClosed
  have hKs : K ⊆ φ.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact φ.map_target (hKt hy)
  have hid : ∀ q : unitInterval × M, q.2 ∉ K → F q = q.2 := by
    rintro ⟨t, x⟩ hx
    simp only [F]
    split_ifs with hs
    · have : ψ (φ x) = 0 := by_contra fun h0 => hx ⟨φ x, ⟨mem_closedBall.2 (hψsupp _ h0).le,
        extChartAt_target_subset_range p (φ.map_source hs)⟩, φ.left_inv hs⟩
      simp [G, this, φ.left_inv hs]
    · rfl
  have hFc : Continuous F := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    by_cases hq : q.2 ∈ φ.source
    · have ho : IsOpen (univ ×ˢ φ.source : Set (unitInterval × M)) :=
        isOpen_univ.prod (isOpen_extChartAt_source p)
      refine ContinuousOn.continuousAt ?_ (ho.mem_nhds ⟨trivial, hq⟩)
      refine ContinuousOn.congr (f := fun q => φ.symm (G (q.1, φ q.2))) ?_
        fun q hq => if_pos hq.2
      exact (continuousOn_extChartAt_symm p).comp
        (hG.comp_continuousOn (continuous_fst.continuousOn.prodMk
          ((continuousOn_extChartAt p).comp continuous_snd.continuousOn fun q hq => hq.2)))
        fun q hq => hGt q.1 _ (φ.map_source hq.2)
    · exact continuous_snd.continuousAt.congr (Filter.eventuallyEq_of_mem
        ((hKc.isOpen_compl.preimage continuous_snd).mem_nhds fun h => hq (hKs h))
        fun q hq => (hid q hq).symm)
  have hmove : ∀ x ∈ φ.source, (ψ (φ x) ≠ 0 ∨ x ∈ I.interior M) → F (1, x) ∈ I.interior M := by
    intro x hx hor
    have hmem := hGt 1 _ (φ.map_source hx)
    have hint : G (1, φ x) ∈ interior (range I) := by
      rcases eq_or_ne (ψ (φ x)) 0 with h0 | h0
      · have hxi : x ∈ I.interior M := hor.resolve_left (fun h => h h0)
        have hsrc : x ∈ (chartAt H p).source := by rwa [← extChartAt_source I]
        rw [show G (1, φ x) = φ x by simp [G, h0]]
        exact OpenPartialHomeomorph.interior_extend_target_subset_interior_range
          (chartAt H p) ((I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
            (chart_mem_atlas H p) hsrc).1 hxi)
      · exact I.convex_range.combo_self_interior_mem_interior
          (extChartAt_target_subset_range p (φ.map_source hx)) hc
          (by have := (hψ0 (φ x)).2; simp; linarith)
          (by simpa using lt_of_le_of_ne (hψ0 (φ x)).1 (Ne.symm h0)) (by ring)
    rw [show F (1, x) = φ.symm (G (1, φ x)) from if_pos hx]
    have hys : φ.symm (G (1, φ x)) ∈ (chartAt H p).source := by
      rw [← extChartAt_source I]; exact φ.map_target hmem
    refine (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H p) hys).2 ?_
    change φ (φ.symm (G (1, φ x))) ∈ interior φ.target
    rw [φ.right_inv hmem]
    obtain ⟨z, hz⟩ := interior_subset hint
    rw [← hz] at hint hmem ⊢
    exact (chartAt H p).mem_interior_extend_target (by simpa [φ] using hmem) hint
  let h : C(M, M) := ⟨fun x => F (1, x), hFc.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ p) (ε / 2), Filter.inter_mem (extChartAt_source_mem_nhds p)
    ((continuousAt_extChartAt p).preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hε))), h,
    ⟨⟨{ toFun := F, continuous_toFun := hFc, map_zero_left := fun x => ?_,
        map_one_left := fun x => rfl }⟩, fun x hx => ?_, fun x => ?_⟩, fun x hx => ?_⟩
  · change F (0, x) = x
    simp only [F]
    split_ifs with hs
    · simp [G, φ.left_inv hs]
    · rfl
  · by_cases hs : x ∈ φ.source
    · exact hmove x hs (Or.inr hx)
    · change F (1, x) ∈ _
      rwa [show F (1, x) = x from if_neg hs]
  · by_cases hxK : x ∈ φ.source ∧ ψ (φ x) ≠ 0
    · exact Or.inr (hmove x hxK.1 (Or.inl hxK.2))
    · refine Or.inl ?_
      change F (1, x) = x
      simp only [F]
      split_ifs with hs
      · simp [G, not_not.1 fun h0 => hxK ⟨hs, h0⟩, φ.left_inv hs]
      · rfl
  · refine hmove x hx.1 (Or.inl (ne_of_gt ?_))
    have : dist (φ x) (φ p) / (ε / 2) < 1 := (div_lt_one (half_pos hε)).2 hx.2
    exact div_pos (lt_max_of_lt_right (sub_pos.2 this)) two_pos

/-- A compact manifold is pushed into its interior by a homotopy of the identity. -/
theorem exists_homotopic_id_mem_interior [T2Space M] [CompactSpace M] :
    ∃ h : C(M, M), (ContinuousMap.id M).Homotopic h ∧ ∀ x, h x ∈ I.interior M := by
  obtain ⟨h, hh, hmem⟩ : ∃ h : C(M, M), IsPush I h ∧ ∀ x ∈ (univ : Set M), h x ∈ I.interior M := by
    refine isCompact_univ.induction_on
      (p := fun A => ∃ h : C(M, M), IsPush I h ∧ ∀ x ∈ A, h x ∈ I.interior M)
      ⟨ContinuousMap.id M, ⟨.refl _, fun _ h => h, fun x => Or.inl rfl⟩, fun x h => h.elim⟩
      (fun A B hAB ⟨h, hh, hA⟩ => ⟨h, hh, fun x hx => hA x (hAB hx)⟩)
      (fun A B ⟨h, hh, hA⟩ ⟨g, hg, hB⟩ => ⟨g.comp h, hh.comp hg, fun x hx => ?_⟩) fun p _ => ?_
    · rcases hx with hx | hx
      · exact hg.2.1 _ (hA x hx)
      · rcases hh.2.2 x with h' | h'
        · rw [ContinuousMap.comp_apply, h']
          exact hB x hx
        · exact hg.2.1 _ h'
    · obtain ⟨N, hN, h, hh, hmem⟩ := exists_isPush_nhds (I := I) p
      exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, h, hh, hmem⟩
  exact ⟨h, hh.1, fun x => hmem x trivial⟩

end Canon.SurfaceCells
