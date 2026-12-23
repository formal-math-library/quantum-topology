/-
The retraction of a collar onto the boundary, extended over the manifold.
-/
import Canon.Lemmas.Manifold.CollarNeighbourhood
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The retraction of a collar onto the boundary

A compact manifold with boundary has a smooth map to itself that sends an open neighbourhood of
the boundary into the boundary and is homotopic to the identity by a homotopy fixing the
boundary: it pushes a collar onto its bottom and is the identity far from the boundary.

## Main results

* `Manifold.exists_boundary_retraction`: the map and the homotopy.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Manifold

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

/-- **The retraction of a collar.** A compact manifold with boundary has a smooth self-map `r`
that sends an open neighbourhood of the boundary into the boundary, and a homotopy from the
identity to `r` that does not move the boundary. -/
theorem exists_boundary_retraction :
    ∃ (U : Set M) (r : M → M) (H : C(unitInterval × M, M)),
      IsOpen U ∧ (𝓡∂ (m + 1)).boundary M ⊆ U ∧
      ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ r ∧
      (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) = r x) ∧
      (∀ x ∈ U, r x ∈ (𝓡∂ (m + 1)).boundary M) ∧
      ∀ x ∈ (𝓡∂ (m + 1)).boundary M, ∀ s, H (s, x) = x := by
  classical
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary M) :=
    BoundaryChart.boundaryChartedSpace (m + 1) M
  have : IsManifold (𝓡 m) ∞ ((𝓡∂ (m + 1)).boundary M) :=
    BoundaryChart.isManifold_boundary (m + 1) M
  have : CompactSpace ((𝓡∂ (m + 1)).boundary M) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ (m + 1)) (M := M) (n := ∞) (by simp)).isCompact
  rcases isEmpty_or_nonempty ((𝓡∂ (m + 1)).boundary M) with hB | hB
  · refine ⟨∅, id, ⟨fun p => p.2, continuous_snd⟩, isOpen_empty, fun x hx => isEmptyElim
      (⟨x, hx⟩ : (𝓡∂ (m + 1)).boundary M), contMDiff_id, fun _ => rfl, fun _ => rfl,
      fun x hx => absurd hx (notMem_empty x), fun _ _ _ => rfl⟩
  obtain ⟨c, hloc, hopen, hc0, -⟩ := exists_collar_boundary_halfSpace (m := m) (M := M)
  -- the inverse of the collar, in coordinates
  let T : M → ℝ := fun y => halfLineCoord (Function.invFun c y).1
  let b : M → (𝓡∂ (m + 1)).boundary M := fun y => (Function.invFun c y).2
  have hg : ∀ p, Function.invFun c (c p) = p := Function.leftInverse_invFun hopen.injective
  have hinv : ∀ y ∈ range c,
      ContMDiffAt (𝓡∂ (m + 1)) ((𝓡∂ 1).prod (𝓡 m)) ∞ (Function.invFun c) y := by
    rintro _ ⟨p, rfl⟩
    exact contMDiffAt_of_leftInverse_of_isLocalDiffeomorph hloc hg p
  have hT : ∀ y ∈ range c, ContMDiffAt (𝓡∂ (m + 1)) 𝓘(ℝ) ∞ T y := fun y hy =>
    (contMDiff_halfLineCoord.comp contMDiff_fst).contMDiffAt.comp y (hinv y hy)
  have hb : ∀ y ∈ range c, ContMDiffAt (𝓡∂ (m + 1)) (𝓡 m) ∞ b y := fun y hy =>
    contMDiff_snd.contMDiffAt.comp y (hinv y hy)
  have hcb : ∀ y ∈ range c, c (halfLineMk (T y), b y) = y := by
    rintro _ ⟨p, rfl⟩
    simp only [T, b, hg, halfLineMk_coord]
  -- the profile: zero up to time one, the identity from time two
  let s : ℝ → ℝ := fun t => Real.smoothTransition (t - 1) * t
  have hs : ContDiff ℝ ∞ s :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul contDiff_id
  have hs0 : ∀ t, t ≤ 1 → s t = 0 := fun t ht => by
    simp [s, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ht)]
  have hs2 : ∀ t, 2 ≤ t → s t = t := fun t ht => by
    simp [s, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t - 1)]
  have hsnn : ∀ t, 0 ≤ t → 0 ≤ s t := fun t ht =>
    mul_nonneg (Real.smoothTransition.nonneg _) ht
  -- the compact part of the collar outside which nothing moves
  set L : Set M := (fun p : Icc (0 : ℝ) 2 × (𝓡∂ (m + 1)).boundary M =>
    c (halfLineMk p.1, p.2)) '' univ with hL
  have hLc : IsClosed L :=
    (isCompact_univ.image (hloc.contMDiff.continuous.comp
      ((continuous_halfLineMk.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        continuous_snd))).isClosed
  have hout : ∀ y ∈ range c, y ∉ L → 2 ≤ T y := fun y hy hyL => by
    by_contra h
    exact hyL ⟨(⟨T y, halfLineCoord_nonneg _, (not_le.1 h).le⟩, b y), mem_univ _, hcb y hy⟩
  let G : ℝ → M → M := fun u y =>
    if y ∈ range c then c (halfLineMk ((1 - u) * T y + u * s (T y)), b y) else y
  have hGout : ∀ u y, y ∉ L → G u y = y := fun u y hy => by
    by_cases h : y ∈ range c
    · simp only [G, if_pos h, hs2 _ (hout y h hy)]
      rw [show (1 - u) * T y + u * T y = T y by ring, hcb y h]
    · simp only [G, if_neg h]
  have hLsub : L ⊆ range c := by
    rintro _ ⟨p, -, rfl⟩
    exact mem_range_self _
  have hr : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (G 1) := by
    intro y
    by_cases hy : y ∈ L
    · have hyc := hLsub hy
      have h1 : ContMDiffAt (𝓡∂ (m + 1)) (𝓡∂ 1) ∞ (fun z => halfLineMk (s (T z))) y :=
        contMDiffAt_iff_halfLineCoord_comp.2
          ((hs.contMDiff.contMDiffAt.comp y (hT y hyc)).congr_of_eventuallyEq
            (Eventually.of_forall fun z =>
              halfLineCoord_mk_of_nonneg (hsnn _ (halfLineCoord_nonneg _))))
      refine (hloc.contMDiff.contMDiffAt.comp y (h1.prodMk (hb y hyc))).congr_of_eventuallyEq ?_
      filter_upwards [hopen.isOpen_range.mem_nhds hyc] with z hz
      simp only [G, if_pos hz, sub_self, zero_mul, one_mul, zero_add, Function.comp_apply]
    · refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hLc.isOpen_compl.mem_nhds hy] with z hz
      exact hGout 1 z hz
  have hH : Continuous fun p : unitInterval × M => G p.1 p.2 := by
    rw [continuous_iff_continuousAt]
    rintro ⟨u, y⟩
    by_cases hy : y ∈ L
    · have hyc := hLsub hy
      have hTc : ContinuousAt (fun p : unitInterval × M => T p.2) (u, y) :=
        (hT y hyc).continuousAt.comp' continuousAt_snd
      have hu : ContinuousAt (fun p : unitInterval × M => (p.1 : ℝ)) (u, y) :=
        (continuous_subtype_val.comp continuous_fst).continuousAt
      have h1 : ContinuousAt
          (fun p : unitInterval × M => (1 - (p.1 : ℝ)) * T p.2 + (p.1 : ℝ) * s (T p.2)) (u, y) :=
        ((continuousAt_const.sub hu).mul hTc).add
          (hu.mul (hs.continuous.continuousAt.comp' hTc))
      have h2 : ContinuousAt (fun p : unitInterval × M =>
          c (halfLineMk ((1 - (p.1 : ℝ)) * T p.2 + (p.1 : ℝ) * s (T p.2)), b p.2)) (u, y) :=
        hloc.contMDiff.continuous.continuousAt.comp'
          ((continuous_halfLineMk.continuousAt.comp' h1).prodMk
            ((hb y hyc).continuousAt.comp' continuousAt_snd))
      refine h2.congr ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (hopen.isOpen_range.mem_nhds hyc)]
        with p hp
      simp only [G, if_pos (show p.2 ∈ range c from hp)]
    · refine continuousAt_snd.congr ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (hLc.isOpen_compl.mem_nhds hy)] with p hp
      exact (hGout _ _ hp).symm
  have hfix : ∀ x ∈ (𝓡∂ (m + 1)).boundary M, ∀ u : ℝ, G u x = x := fun x hx u => by
    have hxc : c (halfLineMk 0, ⟨x, hx⟩) = x := hc0 ⟨x, hx⟩
    have hT0 : T x = 0 := by
      show halfLineCoord (Function.invFun c x).1 = 0
      rw [← hxc, hg, halfLineCoord_mk_of_nonneg le_rfl]
    have hbx : b x = ⟨x, hx⟩ := by
      show (Function.invFun c x).2 = ⟨x, hx⟩
      conv_lhs => rw [← hxc, hg]
    simp only [G, if_pos (show x ∈ range c from ⟨_, hxc⟩), hT0, hs0 0 zero_le_one, mul_zero,
      add_zero, hbx, hxc]
  refine ⟨c '' {p | halfLineCoord p.1 < 1}, G 1, ⟨fun p => G p.1 p.2, hH⟩,
    hopen.isOpenMap _ (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const),
    fun x hx => ⟨(halfLineMk 0, ⟨x, hx⟩), ?_, hc0 ⟨x, hx⟩⟩, hr, fun x => ?_, fun x => rfl, ?_,
    fun x hx u => hfix x hx u⟩
  · show halfLineCoord (halfLineMk 0) < 1
    rw [halfLineCoord_mk_of_nonneg le_rfl]
    exact zero_lt_one
  · show G ((0 : unitInterval) : ℝ) x = x
    by_cases h : x ∈ range c
    · simp only [G, if_pos h, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, hcb x h]
    · simp only [G, if_neg h]
  · rintro _ ⟨p, hp, rfl⟩
    have hp' : halfLineCoord p.1 < 1 := hp
    simp only [G, if_pos (mem_range_self p), T, hg, sub_self, zero_mul, one_mul, zero_add,
      hs0 _ hp'.le, hc0]
    exact (b (c p)).2

end Manifold

end
