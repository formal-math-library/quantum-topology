/-
The ends of the `N`-links of a marked 3-manifold on the marking.
-/
import Canon.Skein.NLink
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.HalfPlaneBand
import Canon.Lemmas.Skein.TrivialKnot
import Canon.Lemmas.Skein.TangleStack

/-!
# The ends of an `N`-link

Let `(M, N)` be a marked 3-manifold.  The ends of an `N`-link are the segments where its arcs
meet the marking.  An `N`-link *has simple ends* when it meets each connected component of `N`
in a connected set: at most one end lies on each component.

## Main statements

* `Skein.IsOrientedBall.disjoint_range_boundary`: an oriented coordinate ball does not meet the
  boundary.
* `Skein.IsNLinkParam.inter_marking_subset`: the points of an `N`-link on the marking lie on its
  ends.
* `Skein.IsNLinkParam.hasSimpleEnds_iff`: an `N`-link has simple ends exactly when its ends lie
  on pairwise different components of the marking.
* `Skein.hasSimpleEnds_iff_of_deformation`: a deformation through `N`-links keeps the simple
  ends.
* `Skein.bandSet_tiltedBand_pi_div_two`: the vertical band over the circle of radius `3/2`
  sweeps out the cylinder `x² + y² = 9/4`, `|z| ≤ 1/2`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- The tilted band of angle `π / 2` sweeps out the part `|z| ≤ 1/2` of the vertical cylinder
over the circle `x² + y² = 9/4`. -/
theorem bandSet_tiltedBand_pi_div_two :
    bandSet (fun _ : Fin 1 => tiltedBand (Real.pi / 2)) =
      {p : EuclideanSpace ℝ (Fin 3) | p 0 * p 0 + p 1 * p 1 = 9 / 4 ∧ |p 2| ≤ 1 / 2} := by
  ext p
  simp only [bandSet, mem_ofPred_eq]
  constructor
  · rintro ⟨-, s, t, ht, rfl⟩
    have h1 := Real.cos_sq_add_sin_sq (2 * Real.pi * s)
    rw [tiltedBand_pi_div_two]
    refine ⟨?_, ?_⟩
    · show 3 / 2 * Real.cos (2 * Real.pi * s) * (3 / 2 * Real.cos (2 * Real.pi * s)) +
        3 / 2 * Real.sin (2 * Real.pi * s) * (3 / 2 * Real.sin (2 * Real.pi * s)) = 9 / 4
      linear_combination (9 / 4 : ℝ) * h1
    · show |t / 2| ≤ 1 / 2
      rw [abs_div, abs_two]
      linarith
  · rintro ⟨h1, h2⟩
    set z : ℂ := ⟨p 0, p 1⟩ with hz
    have hn : ‖z‖ ^ 2 = (3 / 2 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, h1]
      norm_num
    have hn' : ‖z‖ = 3 / 2 :=
      (sq_eq_sq₀ (norm_nonneg z) (by norm_num)).1 hn
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hn'
      norm_num at hn'
    refine ⟨0, Complex.arg z / (2 * Real.pi), 2 * p 2, ?_, ?_⟩
    · rw [abs_mul, abs_two]
      linarith
    · have hpi := Real.pi_pos
      have harg : 2 * Real.pi * (Complex.arg z / (2 * Real.pi)) = Complex.arg z := by
        field_simp
      rw [tiltedBand_pi_div_two]
      ext k
      fin_cases k
      · show 3 / 2 * Real.cos (2 * Real.pi * (Complex.arg z / (2 * Real.pi))) = p 0
        rw [harg, Complex.cos_arg hz0, hn']
        show 3 / 2 * (p 0 / (3 / 2)) = p 0
        field_simp
      · show 3 / 2 * Real.sin (2 * Real.pi * (Complex.arg z / (2 * Real.pi))) = p 1
        rw [harg, Complex.sin_arg, hn']
        show 3 / 2 * (p 1 / (3 / 2)) = p 1
        field_simp
      · show 2 * p 2 / 2 = p 2
        ring

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {N : Set M}

/-! ### `N`-links as sets -/

/-- The empty set is an `N`-link. -/
theorem NLink.exists_carrier_eq_empty (S : MarkedThreeManifold M N) :
    ∃ L : NLink S, L.carrier = ∅ :=
  ⟨⟨∅, 0, 0, Fin.elim0, Fin.elim0,
    ⟨HalfPlaneBand.isBandSystem_elim0_right HalfPlaneBand.isBandFamily_elim0, fun j => j.elim0⟩,
    ((HalfPlaneBand.bandSystemSet_eq_empty_iff _ _).2 ⟨rfl, rfl⟩).symm⟩, rfl⟩

/-- The image of the vertical band over the circle of radius `3/2` under an oriented coordinate
ball is an `N`-link: a closed component in the interior. -/
theorem NLink.exists_carrier_eq_image_tiltedBand (S : MarkedThreeManifold M N)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall S.orientation φ) :
    ∃ L : NLink S, L.carrier = φ '' bandSet (fun _ : Fin 1 => tiltedBand (Real.pi / 2)) := by
  have hb := SkeinModule.isBandFamily_comp_tiltedBand hφ (Real.pi / 2)
  refine ⟨⟨_, 1, 0, _, Fin.elim0, ⟨HalfPlaneBand.isBandSystem_elim0_right hb, fun j => j.elim0⟩,
    ?_⟩, rfl⟩
  rw [HalfPlaneBand.bandSystemSet_elim0_right]
  exact (bandSet_comp φ fun _ : Fin 1 => tiltedBand (Real.pi / 2)).symm

/-! ### The ends of an `N`-link -/

omit [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- Two sets which agree outside `K` have the same intersection with a set that `K` does not
meet. -/
theorem inter_eq_of_sdiff_eq_of_disjoint {X Y K D : Set M} (h : X \ K = Y \ K)
    (hK : Disjoint K D) : X ∩ D = Y ∩ D := by
  ext x
  constructor
  · rintro ⟨hx, hD⟩
    have hxK : x ∉ K := fun hk => Set.disjoint_left.1 hK hk hD
    have : x ∈ Y \ K := h ▸ (⟨hx, hxK⟩ : x ∈ X \ K)
    exact ⟨this.1, hD⟩
  · rintro ⟨hx, hD⟩
    have hxK : x ∉ K := fun hk => Set.disjoint_left.1 hK hk hD
    have : x ∈ X \ K := h.symm ▸ (⟨hx, hxK⟩ : x ∈ Y \ K)
    exact ⟨this.1, hD⟩

omit [T2Space M] [SecondCountableTopology M] in
/-- An oriented coordinate ball of a 3-manifold with boundary lies in its interior: it does not
meet the boundary. -/
theorem IsOrientedBall.disjoint_range_boundary {o : Manifold.Orientation (𝓡∂ 3) M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ) :
    Disjoint (range φ) ((𝓡∂ 3).boundary M) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ hp
  exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint (φ p)).1
    (isInteriorPoint_of_preserves hφ.1 hφ.2.1 BoundarylessManifold.isInteriorPoint) hp

/-- The value of the first variable at the two ends of a band: `0` at the first end and `1` at
the second. -/
def bandEndTime (b : Bool) : ℝ :=
  if b then 1 else 0

/-- The first end is at the time `0`. -/
theorem bandEndTime_false : bandEndTime false = 0 := by
  simp [bandEndTime]

/-- The second end is at the time `1`. -/
theorem bandEndTime_true : bandEndTime true = 1 := by
  simp [bandEndTime]

/-- The time of an end is `0` or `1`. -/
theorem bandEndTime_mem (b : Bool) : bandEndTime b ∈ ({0, 1} : Set ℝ) := by
  cases b <;> simp [bandEndTime]

/-- The time of an end lies in `[0, 1]`. -/
theorem bandEndTime_mem_Icc (b : Bool) : bandEndTime b ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp [bandEndTime]

/-- The two ends of a band have different times. -/
theorem bandEndTime_injective : Function.Injective bandEndTime := by
  intro b b' h
  cases b <;> cases b' <;> simp [bandEndTime] at h ⊢

/-- The end `e = (j, b)` of a system of rectangles: the side `t = 0` (for `b = false`) or
`t = 1` (for `b = true`) of the `j`-th rectangle. -/
def endSet {m : ℕ} (a : Fin m → ℝ × ℝ → M) (e : Fin m × Bool) : Set M :=
  (fun s => a e.1 (bandEndTime e.2, s)) '' Icc (-1 : ℝ) 1

namespace IsNLinkParam

variable {S : MarkedThreeManifold M N} {n m : ℕ} {c : Fin n → ℝ × ℝ → M}
  {a : Fin m → ℝ × ℝ → M}

omit [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The middle point of an end lies on the end. -/
theorem mid_mem_endSet (a : Fin m → ℝ × ℝ → M) (e : Fin m × Bool) :
    a e.1 (bandEndTime e.2, 0) ∈ endSet a e :=
  ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩

/-- The ends of an `N`-link lie on the marking. -/
theorem endSet_subset_marking (hP : IsNLinkParam S c a) (e : Fin m × Bool) : endSet a e ⊆ N := by
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨h, -⟩ := hP.2 e.1 (bandEndTime e.2) (bandEndTime_mem e.2) s hs
  exact h

omit [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The ends are part of the bands. -/
theorem endSet_subset_bandSystemSet (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M)
    (e : Fin m × Bool) : endSet a e ⊆ bandSystemSet c a := by
  rintro _ ⟨s, hs, rfl⟩
  exact HalfPlaneBand.arc_mem_bandSystemSet c a e.1 ⟨bandEndTime_mem_Icc e.2, hs⟩

/-- A point of an `N`-link on the marking lies on one of its ends. -/
theorem inter_marking_subset (hP : IsNLinkParam S c a) :
    bandSystemSet c a ∩ N ⊆ ⋃ e, endSet a e := by
  rintro x ⟨hx, hN⟩
  have hb : x ∈ (𝓡∂ 3).boundary M := S.subset_boundary hN
  rcases hx with hx | hx
  · exact absurd hb (((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).1
      (HalfPlaneBand.bandSet_subset_interior hP.1.1 hx))
  · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
    rcases (hP.1.2.2.2.2.1 j p hp).1 hb with h0 | h1
    · refine mem_iUnion.2 ⟨(j, false), p.2, hp.2, ?_⟩
      simp only [bandEndTime_false, ← h0]
    · refine mem_iUnion.2 ⟨(j, true), p.2, hp.2, ?_⟩
      simp only [bandEndTime_true, ← h1]

/-- A side of a rectangle of an `N`-link is a continuous image of the interval `[-1, 1]`. -/
theorem continuousOn_end (hP : IsNLinkParam S c a) (e : Fin m × Bool) :
    ContinuousOn (fun s => a e.1 (bandEndTime e.2, s)) (Icc (-1 : ℝ) 1) :=
  (hP.1.2.1 e.1).continuousOn.comp (Continuous.prodMk continuous_const continuous_id).continuousOn
    fun _ hs => ⟨bandEndTime_mem_Icc e.2, hs⟩

/-- An end of an `N`-link is compact. -/
theorem isCompact_endSet (hP : IsNLinkParam S c a) (e : Fin m × Bool) :
    IsCompact (endSet a e) :=
  isCompact_Icc.image_of_continuousOn (hP.continuousOn_end e)

/-- An end of an `N`-link is connected. -/
theorem isPreconnected_endSet (hP : IsNLinkParam S c a) (e : Fin m × Bool) :
    IsPreconnected (endSet a e) :=
  isPreconnected_Icc.image _ (hP.continuousOn_end e)

/-- Different ends of an `N`-link are disjoint. -/
theorem disjoint_endSet (hP : IsNLinkParam S c a) {e e' : Fin m × Bool} (h : e ≠ e') :
    Disjoint (endSet a e) (endSet a e') := by
  rw [Set.disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', h'⟩
  obtain ⟨hj, hp⟩ := hP.1.2.2.2.1 e'.1 e.1 _ ⟨bandEndTime_mem_Icc e'.2, hs'⟩ _
    ⟨bandEndTime_mem_Icc e.2, hs⟩ h'
  exact h (Prod.ext hj.symm (bandEndTime_injective (congrArg Prod.fst hp).symm))

/-- An end which meets a connected component of the marking lies in it, and this component is
the one of the middle point of the end. -/
theorem connectedComponentIn_eq_of_mem (hP : IsNLinkParam S c a) {e : Fin m × Bool} {x y : M}
    (hy : y ∈ endSet a e) (hyx : y ∈ connectedComponentIn N x) :
    endSet a e ⊆ connectedComponentIn N x ∧
      connectedComponentIn N x = connectedComponentIn N (a e.1 (bandEndTime e.2, 0)) := by
  have hsub : endSet a e ⊆ connectedComponentIn N x := by
    rw [connectedComponentIn_eq hyx]
    exact (hP.isPreconnected_endSet e).subset_connectedComponentIn hy (hP.endSet_subset_marking e)
  exact ⟨hsub, connectedComponentIn_eq (hsub (mid_mem_endSet a e))⟩

/-- **Simple ends.**  An `N`-link meets every connected component of the marking in a connected
set exactly when its ends lie on pairwise different components of the marking. -/
theorem hasSimpleEnds_iff (hP : IsNLinkParam S c a) :
    (∀ x, IsPreconnected (bandSystemSet c a ∩ connectedComponentIn N x)) ↔
      ∀ e e' : Fin m × Bool, connectedComponentIn N (a e.1 (bandEndTime e.2, 0)) =
        connectedComponentIn N (a e'.1 (bandEndTime e'.2, 0)) → e = e' := by
  constructor
  · intro H e e' hee
    by_contra hne
    have hx₀ : a e.1 (bandEndTime e.2, 0) ∈ N := hP.endSet_subset_marking e (mid_mem_endSet a e)
    have hx₁ : a e'.1 (bandEndTime e'.2, 0) ∈ N := hP.endSet_subset_marking e' (mid_mem_endSet a e')
    have hU : IsClosed (endSet a e) := (hP.isCompact_endSet e).isClosed
    have hV : IsClosed (⋃ e'' : {e'' : Fin m × Bool // e'' ≠ e}, endSet a e''.1) :=
      (isCompact_iUnion fun e'' : {e'' : Fin m × Bool // e'' ≠ e} =>
        hP.isCompact_endSet e''.1).isClosed
    have hcov : bandSystemSet c a ∩ connectedComponentIn N (a e.1 (bandEndTime e.2, 0)) ⊆
        endSet a e ∪ ⋃ e'' : {e'' : Fin m × Bool // e'' ≠ e}, endSet a e''.1 := by
      rintro y ⟨hy, hyC⟩
      obtain ⟨e'', he''⟩ := mem_iUnion.1
        (hP.inter_marking_subset ⟨hy, connectedComponentIn_subset N _ hyC⟩)
      by_cases h : e'' = e
      · exact Or.inl (h ▸ he'')
      · exact Or.inr (mem_iUnion.2 ⟨⟨e'', h⟩, he''⟩)
    obtain ⟨y, -, hyU, hyV⟩ := (isPreconnected_closed_iff.1 (H (a e.1 (bandEndTime e.2, 0))))
      _ _ hU hV hcov
      ⟨_, ⟨endSet_subset_bandSystemSet c a e (mid_mem_endSet a e),
        mem_connectedComponentIn hx₀⟩, mid_mem_endSet a e⟩
      ⟨_, ⟨endSet_subset_bandSystemSet c a e' (mid_mem_endSet a e'),
        hee ▸ mem_connectedComponentIn hx₁⟩,
        mem_iUnion.2 ⟨⟨e', fun h => hne h.symm⟩, mid_mem_endSet a e'⟩⟩
    obtain ⟨e'', he''⟩ := mem_iUnion.1 hyV
    exact Set.disjoint_left.1 (hP.disjoint_endSet e''.2) he'' hyU
  · intro H x
    by_cases hex : ∃ e, (endSet a e ∩ connectedComponentIn N x).Nonempty
    · obtain ⟨e, y₀, hy₀, hy₀x⟩ := hex
      obtain ⟨hsub, hC⟩ := hP.connectedComponentIn_eq_of_mem hy₀ hy₀x
      have hset : bandSystemSet c a ∩ connectedComponentIn N x = endSet a e := by
        refine Subset.antisymm ?_ (subset_inter (endSet_subset_bandSystemSet c a e) hsub)
        rintro y ⟨hy, hyx⟩
        obtain ⟨e', he'⟩ := mem_iUnion.1
          (hP.inter_marking_subset ⟨hy, connectedComponentIn_subset N _ hyx⟩)
        obtain ⟨-, hC'⟩ := hP.connectedComponentIn_eq_of_mem he' hyx
        rw [H e e' (hC.symm.trans hC')]
        exact he'
      rw [hset]
      exact hP.isPreconnected_endSet e
    · have hset : bandSystemSet c a ∩ connectedComponentIn N x = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro y ⟨hy, hyx⟩
        obtain ⟨e, he⟩ := mem_iUnion.1
          (hP.inter_marking_subset ⟨hy, connectedComponentIn_subset N _ hyx⟩)
        exact hex ⟨e, y, he, hyx⟩
      rw [hset]
      exact isPreconnected_empty

end IsNLinkParam

/-! ### Deformations -/

section Deformation

variable {S : MarkedThreeManifold M N}

omit [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] in
/-- Whether a set meets every connected component of the marking in a connected set depends
only on the points of the set on the marking. -/
theorem forall_isPreconnected_inter_congr {B B' : Set M} (h : B ∩ N = B' ∩ N) :
    (∀ x, IsPreconnected (B ∩ connectedComponentIn N x)) ↔
      ∀ x, IsPreconnected (B' ∩ connectedComponentIn N x) := by
  have key : ∀ (X : Set M) (x : M),
      X ∩ connectedComponentIn N x = X ∩ N ∩ connectedComponentIn N x := fun X x => by
    rw [inter_assoc, inter_eq_self_of_subset_right (connectedComponentIn_subset N x)]
  constructor
  · intro H x
    rw [key, ← h, ← key]
    exact H x
  · intro H x
    rw [key, h, ← key]
    exact H x

/-- Along a deformation through `N`-links, the simple ends are kept: the link at the time `0`
meets every component of the marking in a connected set exactly when the link at the time `1`
does. -/
theorem hasSimpleEnds_iff_of_deformation {n m : ℕ} {c : ℝ → Fin n → ℝ × ℝ → M}
    {a : ℝ → Fin m → ℝ × ℝ → M} (hsm : IsSmoothBandDeformation (𝓡∂ 3) c a)
    (hP : ∀ u ∈ Icc (0 : ℝ) 1, IsNLinkParam S (c u) (a u)) :
    (∀ x, IsPreconnected (bandSystemSet (c 0) (a 0) ∩ connectedComponentIn N x)) ↔
      ∀ x, IsPreconnected (bandSystemSet (c 1) (a 1) ∩ connectedComponentIn N x) := by
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- the middle point of an end stays in one component of the marking
  have key : ∀ e : Fin m × Bool, connectedComponentIn N (a 0 e.1 (bandEndTime e.2, 0)) =
      connectedComponentIn N (a 1 e.1 (bandEndTime e.2, 0)) := by
    intro e
    have hcont : ContinuousOn (fun u : ℝ => a u e.1 (bandEndTime e.2, 0)) (Icc 0 1) :=
      (hsm.2 e.1).continuousOn.comp
        (f := fun u : ℝ => ((u, (bandEndTime e.2, (0 : ℝ))) : ℝ × ℝ × ℝ))
        (Continuous.prodMk continuous_id continuous_const).continuousOn
        fun u _ => ⟨mem_univ _, bandEndTime_mem_Icc e.2, hz⟩
    have hsub : (fun u : ℝ => a u e.1 (bandEndTime e.2, 0)) '' Icc 0 1 ⊆ N := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨h, -⟩ := (hP u hu).2 e.1 (bandEndTime e.2) (bandEndTime_mem e.2) 0 hz
      exact h
    exact connectedComponentIn_eq ((isPreconnected_Icc.image _ hcont).subset_connectedComponentIn
      (mem_image_of_mem _ z0) hsub (mem_image_of_mem _ z1))
  rw [(hP 0 z0).hasSimpleEnds_iff, (hP 1 z1).hasSimpleEnds_iff]
  constructor
  · intro H e e' h
    exact H e e' (by rw [key e, key e', h])
  · intro H e e' h
    exact H e e' (by rw [← key e, ← key e', h])

end Deformation

end Skein
