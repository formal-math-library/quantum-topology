/-
The ends of a surface as unions of standard cylinders between bicollared levels.
-/
import Canon.Lemmas.Bordism.AnnulusCylinder
import Canon.Lemmas.Skein.FiniteGeneration.EndBordism
import Canon.Lemmas.Skein.FiniteGeneration.LevelCollarExists

/-!
# Exhaustion of the ends by standard cylinders

Let `F` be an oriented surface without boundary with charts `e j` of its ends
(`Surface.IsEndCharts`) and `f` a smooth function on `F` with compact sublevel sets and regular
values above every bound.  This file cuts each end into annuli along a sequence of bicollared
levels which tends to infinity, and writes each annulus as the image of the standard cylinder
over the circle, with the collars of the cylinder going to the bicollars of the two levels read
through given parametrisations of the level circles.

## Main results

* `Surface.IsEndLevel.exists_cylinder_endAnnulus`: the annulus of an end between two bicollared
  levels is the image of the cylinder over the circle under a smooth injective map, an
  orientation-preserving local diffeomorphism at the interior points, which carries the collars
  of the cylinder to the bicollars of the two levels read through given parametrisations of the
  two level circles.
* `Surface.IsEndCharts.exists_strictMono_isEndLevel`: a strictly increasing sequence of
  bicollared levels in the ends, tending to infinity.
* `Surface.IsEndLevel.endAnnulus_inter_endAnnulus`, `Surface.IsEndLevel.disjoint_endAnnulus_of_lt`:
  consecutive annuli of an end meet in the level circle between them, and the others are
  disjoint.
* `Surface.IsEndCharts.iUnion_endAnnulus`: the annuli of an end between the levels of such a
  sequence cover the closed end beyond the first level.
-/

open scoped Manifold ContDiff Topology
open Set Metric Jordan

noncomputable section

namespace Surface

variable {F : Type} [TopologicalSpace F] [T2Space F] [LocallyCompactSpace F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  [BoundarylessManifold (𝓡∂ 2) F] {o : Manifold.Orientation (𝓡∂ 2) F} {f : F → ℝ} {c : ℝ}
  {ι : Type*} [Finite ι] {e : ι → OpenPartialHomeomorph ℂ F}

namespace IsEndLevel

/-- **The annulus of an end is a standard cylinder.**  For two levels `c < c'` in the ends with
bicollars, and parametrisations `φ`, `φ'` by the circle of the two level circles that cut off the
puncture `j`, the annulus `Surface.endAnnulus (e j) f c c'` is the image of the cylinder over the
circle under a smooth injective map `i`, which is an orientation-preserving local diffeomorphism
at the interior points of the cylinder.  Near the ends, `i` carries the collars of the cylinder
to the bicollars of the two levels read through the parametrisations: the incoming collar goes
to `(t, w) ↦ β (t, φ w)` at the level `c`, and the outgoing collar to `(t, w) ↦ β' (-t, φ' w)`
at the level `c'`. -/
theorem exists_cylinder_endAnnulus {c' : ℝ} (h : IsEndLevel e f c) (h' : IsEndLevel e f c')
    (D : LevelCollar o f c) (D' : LevelCollar o f c') (hcc : c < c') (j : ι)
    {φ : C(Circle, D.L.carrier)} {φ' : C(Circle, D'.L.carrier)}
    (hφ : BordismB.ClosedOrientedManifold.IsParam D.L (h.endComponent D j) φ)
    (hφ' : BordismB.ClosedOrientedManifold.IsParam D'.L (h'.endComponent D' j) φ') :
    ∃ i : (BordismB.cylinder BordismB.circle).carrier → F,
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ i ∧ Function.Injective i ∧
      Set.range i = endAnnulus (e j) f c c' ∧
      (∀ w ∈ (𝓡∂ 2).interior (BordismB.cylinder BordismB.circle).carrier,
        IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ i w ∧
          (BordismB.cylinder BordismB.circle).orientation.PreservesAt o i w) ∧
      ∃ ε : ℝ, 0 < ε ∧
        (∀ p : EuclideanHalfSpace 1 × BordismB.circle.carrier, p.1.1 0 < ε →
          i ((BordismB.cylinder BordismB.circle).inCollar p) = D.β (p.1.1 0, φ p.2)) ∧
        ∀ p : EuclideanHalfSpace 1 × BordismB.circle.carrier, p.1.1 0 < ε →
          i ((BordismB.cylinder BordismB.circle).outCollar p) = D'.β (-(p.1.1 0), φ' p.2) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨X, i, h1, h2, h3, h4, ⟨Ψ⟩, ε, hε, h6, h7⟩ :=
    h.exists_bordism_endAnnulus_of_isParam h' D D' hcc j hφ hφ'
  obtain ⟨ψ, hψ, ⟨ε₁, hε₁, hin⟩, ε₂, hε₂, hout⟩ :=
    BordismB.equiv_cylinder_of_homeomorph_annulus X Ψ
  refine ⟨i ∘ ψ.symm, h1.comp ψ.symm.contMDiff, h2.comp ψ.symm.injective, ?_, fun w hw => ?_,
    min ε (min ε₁ ε₂), lt_min hε (lt_min hε₁ hε₂), fun p hp => ?_, fun p hp => ?_⟩
  · exact (ψ.symm.surjective.range_comp i).trans h3
  · have hloc : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ ψ.symm w := ψ.symm.isLocalDiffeomorph w
    have hw' : ψ.symm w ∈ (𝓡∂ 2).interior X.carrier := (hloc.isInteriorPoint_iff hn).1 hw
    obtain ⟨hl, hp⟩ := h4 _ hw'
    exact ⟨IsLocalDiffeomorphAt.comp (𝓡∂ 2) F hloc hl, hp.comp (hψ.diffeomorph_symm w) (hl.mdifferentiableAt hn)
      (hloc.mdifferentiableAt hn)⟩
  · have hp₁ : p.1.1 0 < ε₁ := lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_left _ _))
    show i (ψ.symm ((BordismB.cylinder BordismB.circle).inCollar p)) = _
    rw [← hin p hp₁, ψ.symm_apply_apply]
    exact h6 p (lt_of_lt_of_le hp (min_le_left _ _))
  · have hp₂ : p.1.1 0 < ε₂ := lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_right _ _))
    show i (ψ.symm ((BordismB.cylinder BordismB.circle).outCollar p)) = _
    rw [← hout p hp₂, ψ.symm_apply_apply]
    exact h7 p (lt_of_lt_of_le hp (min_le_left _ _))

omit [BoundarylessManifold (𝓡∂ 2) F] [T2Space F] [LocallyCompactSpace F] [Finite ι] in
/-- **Consecutive annuli of an end meet in the level circle between them.**  For three levels
`c < c' < c''` in the ends with bicollars, the annulus between `c` and `c'` and the annulus
between `c'` and `c''` of the end `j` meet exactly in the image of the curve that cuts off the
puncture at the level `c'`. -/
theorem endAnnulus_inter_endAnnulus {c' c'' : ℝ} (h : IsEndLevel e f c)
    (h' : IsEndLevel e f c') (h'' : IsEndLevel e f c'') (D : LevelCollar o f c)
    (D' : LevelCollar o f c') (D'' : LevelCollar o f c'') (hcc : c < c') (hcc' : c' < c'')
    (j : ι) :
    endAnnulus (e j) f c c' ∩ endAnnulus (e j) f c' c'' = e j '' endCurve (e j) f c' := by
  have hJ' := h'.isJordanCurve_endCurve D' j
  have h0' : (0 : ℂ) ∈ inside (endCurve (e j) f c') := h'.zero_mem_inside_endCurve D' j
  have h0'' : (0 : ℂ) ∈ inside (endCurve (e j) f c'') := h''.zero_mem_inside_endCurve D'' j
  have hsub : closure (inside (endCurve (e j) f c')) ⊆ inside (endCurve (e j) f c) :=
    h.closure_inside_endCurve_subset h' D D' hcc j
  have hsub' : closure (inside (endCurve (e j) f c'')) ⊆ inside (endCurve (e j) f c') :=
    h'.closure_inside_endCurve_subset h'' D' D'' hcc' j
  have hsrc : ∀ z : ℂ, z ∉ inside (endCurve (e j) f c') → z ∈ (e j).source := fun z hz =>
    h.isEndCharts.mem_source fun hz0 => hz (hz0 ▸ h0')
  have hsrc' : ∀ z : ℂ, z ∉ inside (endCurve (e j) f c'') → z ∈ (e j).source := fun z hz =>
    h.isEndCharts.mem_source fun hz0 => hz (hz0 ▸ h0'')
  ext x
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, w, hw, hzw⟩
    obtain rfl : w = z := (e j).injOn (hsrc' w hw.2) (hsrc z hz.2) hzw
    refine ⟨w, ?_, rfl⟩
    have hw' := hw.1
    rw [hJ'.closure_inside] at hw'
    exact hw'.resolve_left hz.2
  · rintro ⟨z, hz, rfl⟩
    have hzc : z ∈ closure (inside (endCurve (e j) f c')) := by
      rw [hJ'.closure_inside]
      exact Or.inr hz
    have hzn : z ∉ inside (endCurve (e j) f c') := fun hzi =>
      (disjoint_inside _).le_bot ⟨hzi, hz⟩
    exact ⟨⟨z, ⟨subset_closure (hsub hzc), hzn⟩, rfl⟩,
      ⟨z, ⟨hzc, fun hzi => hzn (hsub' (subset_closure hzi))⟩, rfl⟩⟩

omit [BoundarylessManifold (𝓡∂ 2) F] [T2Space F] [LocallyCompactSpace F] [Finite ι] in
/-- **Annuli of an end which are not consecutive are disjoint.**  For levels `c' < c''` in the
ends with bicollars, an annulus of the end `j` which ends at the level `c'` is disjoint from an
annulus of the same end which starts at the level `c''`. -/
theorem disjoint_endAnnulus_of_lt {c₀ c' c'' c₁ : ℝ} (h' : IsEndLevel e f c')
    (h'' : IsEndLevel e f c'') (D' : LevelCollar o f c') (D'' : LevelCollar o f c'')
    (hcc : c' < c'') (h₁ : IsEndLevel e f c₁) (D₁ : LevelCollar o f c₁) (j : ι) :
    Disjoint (endAnnulus (e j) f c₀ c') (endAnnulus (e j) f c'' c₁) := by
  have h0' : (0 : ℂ) ∈ inside (endCurve (e j) f c') := h'.zero_mem_inside_endCurve D' j
  have h0₁ : (0 : ℂ) ∈ inside (endCurve (e j) f c₁) := h₁.zero_mem_inside_endCurve D₁ j
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hzw⟩
  have hzs : z ∈ (e j).source := h'.isEndCharts.mem_source fun hz0 => hz.2 (hz0 ▸ h0')
  have hws : w ∈ (e j).source := h'.isEndCharts.mem_source fun hw0 => hw.2 (hw0 ▸ h0₁)
  obtain rfl : w = z := (e j).injOn hws hzs hzw
  exact hz.2 (h'.closure_inside_endCurve_subset h'' D' D'' hcc j hw.1)

end IsEndLevel

namespace IsEndCharts

omit [LocallyCompactSpace F] [Finite ι] in
/-- **A sequence of bicollared levels in the ends.**  Let `f` be a smooth function on `F` with
compact sublevel sets and with regular values above every bound.  Then there is a strictly
increasing sequence of levels `c n ≥ n` of `f` which lie in the ends and have bicollars. -/
theorem exists_strictMono_isEndLevel [SigmaCompactSpace F] (he : IsEndCharts e)
    (o : Manifold.Orientation (𝓡∂ 2) F) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (hproper : ∀ a, IsCompact (f ⁻¹' Iic a))
    (hreg : ∀ c₀ : ℝ, ∃ c > c₀, ∀ x, f x = c → mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ c : ℕ → ℝ, StrictMono c ∧ (∀ n : ℕ, (n : ℝ) ≤ c n) ∧
      ∀ n, IsEndLevel e f (c n) ∧ Nonempty (LevelCollar o f (c n)) := by
  obtain ⟨a, ha⟩ := he.exists_forall_isEndLevel hf.continuous hproper
  choose next hnext hregnext using hreg
  let c : ℕ → ℝ := fun n => Nat.rec (next (max a 0)) (fun k ck => next (max ck (k + 1))) n
  have hc0 : c 0 = next (max a 0) := rfl
  have hcs : ∀ n, c (n + 1) = next (max (c n) (n + 1)) := fun n => rfl
  have hlt : ∀ n, c n < c (n + 1) := fun n => by
    rw [hcs]
    exact (le_max_left _ _).trans_lt (hnext _)
  have hmono : StrictMono c := strictMono_nat_of_lt_succ hlt
  have hge : ∀ n : ℕ, (n : ℝ) ≤ c n := by
    intro n
    cases n with
    | zero =>
      rw [hc0, Nat.cast_zero]
      exact ((le_max_right a 0).trans_lt (hnext _)).le
    | succ k =>
      rw [hcs, Nat.cast_succ]
      exact ((le_max_right _ _).trans_lt (hnext _)).le
  have hgt : ∀ n, a < c n := by
    intro n
    have h0 : a < c 0 := by
      rw [hc0]
      exact (le_max_left a 0).trans_lt (hnext _)
    exact h0.trans_le (hmono.monotone (Nat.zero_le n))
  have hr : ∀ n, ∀ x, f x = c n → mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f x ≠ 0 := by
    intro n
    cases n with
    | zero => exact hregnext _
    | succ k => exact hregnext _
  exact ⟨c, hmono, hge, fun n => ⟨ha _ (hgt n), nonempty_levelCollar o hf hproper (hr n)⟩⟩

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  [BoundarylessManifold (𝓡∂ 2) F] in
/-- **The pieces at the levels of a sequence tending to infinity exhaust the surface.**  Every
compact subset of `F` lies in the interior of the piece cut off at some level of a sequence
`c n ≥ n` of levels in the ends. -/
theorem exists_subset_interior_endPiece (he : IsEndCharts e) (hf : Continuous f) {c : ℕ → ℝ}
    (hge : ∀ n : ℕ, (n : ℝ) ≤ c n) (hc : ∀ n, IsEndLevel e f (c n)) {K : Set F} (hK : IsCompact K) :
    ∃ n, K ⊆ interior (endPiece e f (c n)) := by
  obtain ⟨b, hb⟩ := he.exists_forall_subset_interior_endPiece hf hK
  obtain ⟨n, hn⟩ := exists_nat_gt b
  exact ⟨n, hb _ (hn.trans_le (hge n)) (hc n)⟩

omit [BoundarylessManifold (𝓡∂ 2) F] in
/-- **The annuli of an end cover the closed end.**  For a strictly increasing sequence `c n ≥ n`
of bicollared levels in the ends, the annuli of the end `j` between consecutive levels cover the
closed end beyond the first level: the image under the end chart of the closed punctured disc
bounded by the curve that cuts off the puncture at the level `c 0`. -/
theorem iUnion_endAnnulus (he : IsEndCharts e) (hf : Continuous f) {c : ℕ → ℝ}
    (hmono : StrictMono c) (hge : ∀ n : ℕ, (n : ℝ) ≤ c n) (hc : ∀ n, IsEndLevel e f (c n))
    (D : ∀ n, LevelCollar o f (c n)) (j : ι) :
    ⋃ n, endAnnulus (e j) f (c n) (c (n + 1)) =
      e j '' (closure (inside (endCurve (e j) f (c 0))) \ {0}) := by
  have hnest : ∀ n m, n < m → closure (inside (endCurve (e j) f (c m))) ⊆
      inside (endCurve (e j) f (c n)) := fun n m hnm =>
    (hc n).closure_inside_endCurve_subset (hc m) (D n) (D m) (hmono hnm) j
  have hzero : ∀ n, (0 : ℂ) ∈ inside (endCurve (e j) f (c n)) := fun n =>
    (hc n).zero_mem_inside_endCurve (D n) j
  refine Subset.antisymm (iUnion_subset fun n => image_mono fun z hz => ⟨?_, ?_⟩) ?_
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hz.1
    · exact subset_closure (hnest 0 n hn hz.1)
  · exact fun hz0 => hz.2 (hz0 ▸ hzero (n + 1))
  · rintro _ ⟨z, ⟨hzc, hz0⟩, rfl⟩
    have hzs : z ∈ (e j).source := he.mem_source hz0
    -- the point leaves the closed discs of the high levels
    obtain ⟨m, hm⟩ := he.exists_subset_interior_endPiece hf hge hc
      (isCompact_singleton (x := e j z))
    have hzm : z ∉ closure (inside (endCurve (e j) f (c m))) := by
      intro hzm
      have hmem := hm rfl
      rw [(hc m).interior_endPiece] at hmem
      exact hmem (mem_iUnion.2 ⟨j, z, ⟨hzm, hz0⟩, rfl⟩)
    have hex : ∃ k, z ∉ inside (endCurve (e j) f (c (k + 1))) :=
      ⟨m, fun hzi => hzm (subset_closure (hnest m (m + 1) (Nat.lt_succ_self m) (subset_closure hzi)))⟩
    classical
    have hspec := Nat.find_spec hex
    refine mem_iUnion.2 ⟨Nat.find hex, z, ⟨?_, hspec⟩, rfl⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]
      exact hzc
    · have hlt : Nat.find hex - 1 < Nat.find hex := Nat.sub_lt hpos one_pos
      have hin := not_not.1 (Nat.find_min hex hlt)
      rw [Nat.sub_add_cancel hpos] at hin
      exact subset_closure hin

end IsEndCharts

end Surface
