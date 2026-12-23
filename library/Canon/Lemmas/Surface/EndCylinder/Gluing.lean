/-
The end of a surface beyond a bicollared level is a half-open cylinder.
-/
import Canon.Lemmas.Manifold.LevelBicollar.LevelManifold
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Surface.EndCylinder.Concatenation
import Canon.Lemmas.Surface.EndCylinder.Exhaustion
import Canon.Lemmas.Surface.EndCylinder.UnitSpeed

/-!
# The ends of a surface are half-open cylinders

Let `F` be an oriented surface without boundary with charts `e j` of its ends, and `c 0 < c 1 < …`
a sequence of bicollared levels of a function `f` in the ends, with `c n ≥ n`.  The annulus of
the end `j` between two consecutive levels is a cylinder
(`Surface.IsEndLevel.exists_cylinder_endAnnulus`), with level coordinates which near the two
level circles are the bicollars of the levels (`BordismB.exists_levelCoord_of_collars`).  The
coordinates of consecutive annuli agree near the circle between them, so they can be
concatenated (`Topology.slabConcat`): the end `j` beyond the level `c 0` is the image of the
half-open cylinder `(c 0, ∞) × S¹` under an injective orientation-preserving local
diffeomorphism, which extends a little below the level `c 0` and is there the bicollar of that
level, read through a parametrisation of the level circle.

## Main results

* `Surface.LevelCollar.preservesAt_β_of_nonneg`: the bicollar of a level preserves orientation
  above the level, for the product of the orientations of the line and of the level manifold.
* `Surface.exists_endTube`: the coordinates of the end, on the tube `ℝ × S¹`.
* `Surface.exists_endCylinder`: the same with the orientation clause stated for the half-open
  cylinder `[0, ∞) × S¹`, glued along the level `c 0`.
-/

open scoped Manifold ContDiff Topology
open Set Metric Jordan Manifold

noncomputable section

namespace Surface

variable {F : Type} [TopologicalSpace F] [T2Space F] [LocallyCompactSpace F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  [BoundarylessManifold (𝓡∂ 2) F] {o : Manifold.Orientation (𝓡∂ 2) F} {f : F → ℝ}
  {ι : Type*} [Finite ι] {e : ι → OpenPartialHomeomorph ℂ F}

omit [T2Space F] [LocallyCompactSpace F] [BoundarylessManifold (𝓡∂ 2) F] in
/-- The bicollar of a level preserves orientation at the points above the level, the level
included, for the product of the orientation of the line and the orientation of the level
manifold. -/
theorem LevelCollar.preservesAt_β_of_nonneg {c : ℝ} (D : LevelCollar o f c)
    {p : ℝ × D.L.carrier} (h0 : 0 ≤ p.1) (hp : p.1 < D.δ) :
    (lineOrientation.prod D.L.orientation).PreservesAt o D.β p := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hw : halfLineCoord (halfLineMk p.1) = p.1 := halfLineCoord_mk_of_nonneg h0
  have hpt : Prod.map halfLineCoord (id : D.L.carrier → D.L.carrier) (halfLineMk p.1, p.2) = p :=
    Prod.ext hw rfl
  have hjd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1))
      (Prod.map halfLineCoord (id : D.L.carrier → D.L.carrier)) (halfLineMk p.1, p.2) :=
    (hasMFDerivAt_halfLineCoord _).mdifferentiableAt.prodMap mdifferentiableAt_id
  have hj : (BordismB.halfLine.prod D.L.orientation).PreservesAt
      (lineOrientation.prod D.L.orientation)
      (Prod.map halfLineCoord (id : D.L.carrier → D.L.carrier)) (halfLineMk p.1, p.2) :=
    Orientation.PreservesAt.prodMap (preservesAt_halfLineCoord _)
      (Orientation.preservesAt_id _ _) (hasMFDerivAt_halfLineCoord _).mdifferentiableAt
      mdifferentiableAt_id
  have hβd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) D.β
      (Prod.map halfLineCoord (id : D.L.carrier → D.L.carrier) (halfLineMk p.1, p.2)) := by
    rw [hpt]
    exact (D.isLocalDiffeomorphAt_β p (by rwa [abs_of_nonneg h0])).mdifferentiableAt hn
  have key := Orientation.PreservesAt.of_comp_right hj
    (D.preservesAt_β (halfLineMk p.1, p.2) (show halfLineCoord (halfLineMk p.1) < D.δ by
      rwa [hw])) hβd hjd
  rwa [hpt] at key

/-- **The end of a surface beyond a bicollared level is a half-open cylinder.**  Let
`c 0 < c 1 < …` be bicollared levels in the ends of the oriented surface `F`, with `c n ≥ n`,
and `φ n` a parametrisation by the circle of the level circle which cuts off the puncture `j` at
the level `c n`.  Then there are a map `Ψ : ℝ × S¹ → F` and `ε > 0` such that where
`c 0 - ε < s` the map `Ψ` is an injective local diffeomorphism which preserves orientation; in
the window `|s - c 0| < ε` it is the bicollar `β` of the level `c 0` read through `φ 0`, that is
`Ψ (c 0 + s, w) = β (s, φ 0 w)`; and the image of `(c 0, ∞) × S¹` is the end `j` beyond the
level `c 0`: the image under the end chart `e j` of the punctured disc bounded by the curve that
cuts off the puncture at that level. -/
theorem exists_endTube {c : ℕ → ℝ} (hmono : StrictMono c) (hge : ∀ n : ℕ, (n : ℝ) ≤ c n)
    (hc : ∀ n, IsEndLevel e f (c n)) (D : ∀ n, LevelCollar o f (c n)) (j : ι)
    {φ : ∀ n, C(Circle, (D n).L.carrier)}
    (hφ : ∀ n, BordismB.ClosedOrientedManifold.IsParam (D n).L
      ((hc n).endComponent (D n) j) (φ n)) :
    ∃ (Ψ : ℝ × Circle → F) (ε : ℝ), 0 < ε ∧ ε ≤ (D 0).δ ∧
      (∀ p : ℝ × Circle, c 0 - ε < p.1 →
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ Ψ p ∧
          (lineOrientation.prod BordismB.circle.orientation).PreservesAt o Ψ p) ∧
      InjOn Ψ {p | c 0 - ε < p.1} ∧
      (∀ (s : ℝ) (w : Circle), |s| < ε → Ψ (c 0 + s, w) = (D 0).β (s, φ 0 w)) ∧
      Ψ '' {p | c 0 < p.1} = e j '' (inside (endCurve (e j) f (c 0)) \ {0}) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have he : IsEndCharts e := (hc 0).isEndCharts
  have hf : Continuous f := (hc 0).continuous
  have hlt : ∀ n, c n < c (n + 1) := fun n => hmono (Nat.lt_succ_self n)
  -- the bicollars of the levels, read through the parametrisations of the circles of the end
  let β : ℕ → ℝ × Circle → F := fun n p => (D n).β (p.1, φ n p.2)
  have hmk : ∀ n (w : Circle),
      ConnectedComponents.mk (φ n w) = (hc n).endComponent (D n) j := fun n w =>
    ((hφ n).eq_mk w).symm
  have hβloc : ∀ n (p : ℝ × Circle), |p.1| < (D n).δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ (β n) p := by
    intro n p hp
    have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
        (Prod.map (id : ℝ → ℝ) (φ n)) (p.1, p.2) :=
      IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.1)
        ((hφ n).isLocalDiffeomorph p.2)
    exact h1.comp (𝓡∂ 2) F ((D n).isLocalDiffeomorphAt_β (p.1, φ n p.2) hp)
  -- each annulus of the end is a cylinder, with level coordinates
  have hann : ∀ n, ∃ (κ : ℝ × Circle → F) (η : ℝ), 0 < η ∧
      η ≤ min (D n).δ (D (n + 1)).δ ∧ η ≤ c (n + 1) - c n ∧
      (∀ p : ℝ × Circle, c n - η < p.1 → p.1 < c (n + 1) + η →
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ κ p) ∧
      InjOn κ {p | c n ≤ p.1 ∧ p.1 ≤ c (n + 1)} ∧
      κ '' {p | c n ≤ p.1 ∧ p.1 ≤ c (n + 1)} = endAnnulus (e j) f (c n) (c (n + 1)) ∧
      (∀ (s : ℝ) (w : Circle), |s| < η → κ (c n + s, w) = β n (s, w)) ∧
      ∀ (s : ℝ) (w : Circle), |s| < η → κ (c (n + 1) + s, w) = β (n + 1) (s, w) := by
    intro n
    obtain ⟨i, -, hi2, hi3, hi4, ε, hε, hi6, hi7⟩ :=
      (hc n).exists_cylinder_endAnnulus (hc (n + 1)) (D n) (D (n + 1)) (hlt n) j (hφ n)
        (hφ (n + 1))
    obtain ⟨κ, η, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      BordismB.exists_levelCoord_of_collars (M := BordismB.circle) (hlt n) hi2
        (fun w hw => (hi4 w hw).1) (β := β n) (β' := β (n + 1))
        (lt_min (D n).δ_pos (D (n + 1)).δ_pos) hε
        (fun p hp => hβloc n p (hp.trans_le (min_le_left _ _)))
        (fun p hp => hβloc (n + 1) p (hp.trans_le (min_le_right _ _))) hi6 hi7
    exact ⟨κ, η, h1, h2, h3, h4, h5, h6.trans hi3, h7, h8⟩
  choose κ η hη hηδ hηc hκloc hκinj hκimg hκlo hκhi using hann
  have hδ0 : η 0 ≤ (D 0).δ := (hηδ 0).trans (min_le_left _ _)
  have hη01 : η 0 ≤ c 1 - c 0 := hηc 0
  -- consecutive coordinates agree near the level between them
  have hu : ∀ s : ℝ, ∃ n, s < c (n + 1) := fun s => by
    obtain ⟨n, hsn⟩ := exists_nat_gt s
    exact ⟨n, hsn.trans_le ((hge n).trans (hlt n).le)⟩
  let εs : ℕ → ℝ := fun n => min (η (n - 1)) (η n)
  have hεs : ∀ n, 0 < εs n := fun n => lt_min (hη _) (hη _)
  have hseam : ∀ n, ∀ p : ℝ × Circle, |p.1 - c (n + 1)| < εs (n + 1) → κ n p = κ (n + 1) p := by
    intro n p hp
    have hp1 : |p.1 - c (n + 1)| < η n := hp.trans_le (min_le_left _ _)
    have hp2 : |p.1 - c (n + 1)| < η (n + 1) := hp.trans_le (min_le_right _ _)
    have h1 := hκhi n (p.1 - c (n + 1)) p.2 hp1
    have h2 := hκlo (n + 1) (p.1 - c (n + 1)) p.2 hp2
    rw [add_sub_cancel] at h1 h2
    exact h1.trans h2.symm
  -- the concatenation
  set Ψ : ℝ × Circle → F := Topology.slabConcat c κ with hΨ
  have hΨslab : ∀ n (p : ℝ × Circle), c n ≤ p.1 → p.1 ≤ c (n + 1) → Ψ p = κ n p :=
    fun n p h1 h2 => Topology.slabConcat_of_mem hmono hεs hseam h1 h2
  have hwin : ∀ (s : ℝ) (w : Circle), |s| < η 0 → Ψ (c 0 + s, w) = (D 0).β (s, φ 0 w) := by
    intro s w hs
    have h1 : (c 0 + s, w).1 < c 1 := by
      show c 0 + s < c 1
      linarith [(abs_lt.1 hs).2]
    rw [hΨ, Topology.slabConcat_of_lt h1]
    exact hκlo 0 s w hs
  have hΨloc : ∀ p : ℝ × Circle, c 0 - η 0 < p.1 →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ Ψ p := by
    intro p hp
    have hev := Topology.slabConcat_eventuallyEq hmono hu hεs hseam p
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq ?_ hev.symm
    have hlt' := Topology.lt_of_slabIndex hu p.1
    rcases le_or_gt (c 0) p.1 with h0 | h0
    · have hle := Topology.le_of_slabIndex hu h0
      have hpos := hη (Topology.slabIndex c p.1)
      exact hκloc _ p (by linarith) (by linarith)
    · have hidx : Topology.slabIndex c p.1 = 0 := Topology.slabIndex_eq_zero (h0.trans (hlt 0))
      rw [hidx]
      exact hκloc 0 p hp (by linarith [hη 0, hlt 0])
  -- the level circles
  have hcirc : ∀ n, κ n '' {p | p.1 = c n} = e j '' endCurve (e j) f (c n) := by
    intro n
    have h0 : |(0 : ℝ)| < η n := by
      rw [abs_zero]
      exact hη n
    rw [(hc n).image_endCurve (D n) j]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      have hpe : p = (c n + 0, p.2) := Prod.ext (by rw [add_zero]; exact hp) rfl
      have h2 : κ n p = β n (0, p.2) := (congrArg (κ n) hpe).trans (hκlo n 0 p.2 h0)
      rw [h2]
      exact ⟨(0, φ n p.2), ⟨rfl, hmk n p.2⟩, rfl⟩
    · rintro _ ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩
      obtain rfl : s = 0 := hs
      have hy' : y ∈ range (φ n) := by
        rw [(hφ n).range_eq]
        exact hy
      obtain ⟨w, rfl⟩ := hy'
      exact ⟨(c n + 0, w), add_zero (c n), hκlo n 0 w h0⟩
  -- different annuli only meet along the circle between them
  have hsep : ∀ m n, m < n → ∀ p q : ℝ × Circle, c m ≤ p.1 → p.1 ≤ c (m + 1) → c n ≤ q.1 →
      q.1 ≤ c (n + 1) → κ m p = κ n q → n = m + 1 ∧ q.1 = c n := by
    intro m n hmn p q hp hp' hq hq' hpq
    have hx : κ m p ∈ endAnnulus (e j) f (c m) (c (m + 1)) :=
      (hκimg m).subset (mem_image_of_mem _ ⟨hp, hp'⟩)
    have hx' : κ m p ∈ endAnnulus (e j) f (c n) (c (n + 1)) := by
      rw [hpq]
      exact (hκimg n).subset (mem_image_of_mem _ ⟨hq, hq'⟩)
    have hnm : n = m + 1 := by
      by_contra hne
      have hlt2 : m + 1 < n := lt_of_le_of_ne hmn (Ne.symm hne)
      exact ((hc (m + 1)).disjoint_endAnnulus_of_lt (hc n) (D (m + 1)) (D n) (hmono hlt2)
        (hc (n + 1)) (D (n + 1)) j).le_bot ⟨hx, hx'⟩
    subst hnm
    refine ⟨rfl, ?_⟩
    have hxc : κ m p ∈ e j '' endCurve (e j) f (c (m + 1)) := by
      rw [← (hc m).endAnnulus_inter_endAnnulus (hc (m + 1)) (hc (m + 1 + 1)) (D m) (D (m + 1))
        (D (m + 1 + 1)) (hlt m) (hlt (m + 1)) j]
      exact ⟨hx, hx'⟩
    rw [← hcirc (m + 1)] at hxc
    obtain ⟨q', hq'c, hq'x⟩ := hxc
    have hq'c' : q'.1 = c (m + 1) := hq'c
    have hqq : q = q' := hκinj (m + 1) ⟨hq, hq'⟩ ⟨hq'c'.ge, hq'c'.le.trans (hlt (m + 1)).le⟩
      (hpq.symm.trans hq'x.symm)
    rw [hqq]
    exact hq'c'
  have hΨinj : InjOn Ψ {p | c 0 ≤ p.1} :=
    Topology.injOn_slabConcat hmono hu hεs hseam hκinj hsep
  -- the images of the closed end, of the first circle and of the open end
  have hΨimg : Ψ '' {p | c 0 ≤ p.1} =
      e j '' (closure (inside (endCurve (e j) f (c 0))) \ {0}) := by
    rw [hΨ, Topology.image_slabConcat hmono hu hεs hseam,
      ← he.iUnion_endAnnulus hf hmono hge hc D j]
    exact iUnion_congr fun n => hκimg n
  have hΨcirc : Ψ '' {p | p.1 = c 0} = e j '' endCurve (e j) f (c 0) := by
    rw [← hcirc 0]
    refine image_congr fun p hp => ?_
    have hp' : p.1 = c 0 := hp
    exact hΨslab 0 p hp'.ge (hp'.le.trans (hlt 0).le)
  have hJ := (hc 0).isJordanCurve_endCurve (D 0) j
  have h0in : (0 : ℂ) ∈ inside (endCurve (e j) f (c 0)) :=
    (hc 0).zero_mem_inside_endCurve (D 0) j
  have hdisj : ∀ z, z ∈ inside (endCurve (e j) f (c 0)) → z ∉ endCurve (e j) f (c 0) :=
    fun z hz hz' => (disjoint_inside _).le_bot ⟨hz, hz'⟩
  have hΨend : Ψ '' {p | c 0 < p.1} = e j '' (inside (endCurve (e j) f (c 0)) \ {0}) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      have hp' : c 0 < p.1 := hp
      have hmem : Ψ p ∈ e j '' (closure (inside (endCurve (e j) f (c 0))) \ {0}) :=
        hΨimg.subset (mem_image_of_mem _ hp'.le)
      obtain ⟨z, ⟨hzc, hz0⟩, hz⟩ := hmem
      rw [hJ.closure_inside] at hzc
      rcases hzc with hzi | hzσ
      · exact ⟨z, ⟨hzi, hz0⟩, hz⟩
      · exfalso
        have hmem' : Ψ p ∈ Ψ '' {p | p.1 = c 0} := by
          rw [hΨcirc, ← hz]
          exact mem_image_of_mem _ hzσ
        obtain ⟨q, hq, hqp⟩ := hmem'
        have hq' : q.1 = c 0 := hq
        have hqp' : q = p := hΨinj (show c 0 ≤ q.1 from hq'.ge) (show c 0 ≤ p.1 from hp'.le) hqp
        rw [← hqp', hq'] at hp'
        exact lt_irrefl _ hp'
    · rintro _ ⟨z, ⟨hzi, hz0⟩, rfl⟩
      have hmem : e j z ∈ Ψ '' {p | c 0 ≤ p.1} := by
        rw [hΨimg]
        exact ⟨z, ⟨subset_closure hzi, hz0⟩, rfl⟩
      obtain ⟨p, hp, hpz⟩ := hmem
      have hp' : c 0 ≤ p.1 := hp
      refine ⟨p, ?_, hpz⟩
      rcases hp'.lt_or_eq with hlt0 | heq0
      · exact hlt0
      · exfalso
        have hmem' : e j z ∈ e j '' endCurve (e j) f (c 0) := by
          rw [← hΨcirc, ← hpz]
          exact mem_image_of_mem _ heq0.symm
        obtain ⟨z', hz', hzz⟩ := hmem'
        have hz'0 : z' ≠ 0 := fun h => hdisj 0 h0in (h ▸ hz')
        have hz'z : z' = z := (e j).injOn (he.mem_source hz'0) (he.mem_source hz0) hzz
        exact hdisj z hzi (hz'z ▸ hz')
  -- below the level the coordinates stay in the piece, above it they leave it
  have hwin' : ∀ p : ℝ × Circle, |p.1 - c 0| < η 0 → Ψ p = (D 0).β (p.1 - c 0, φ 0 p.2) := by
    intro p hp
    have h := hwin (p.1 - c 0) p.2 hp
    rwa [add_sub_cancel] at h
  have hpiece : ∀ p : ℝ × Circle, c 0 - η 0 < p.1 → p.1 ≤ c 0 → Ψ p ∈ endPiece e f (c 0) := by
    intro p hp hp'
    have hs : |p.1 - c 0| < η 0 := by
      rw [abs_lt]
      constructor <;> linarith [hη 0]
    rw [hwin' p hs]
    exact ((hc 0).β_mem_endPiece_iff (D 0) (hmk 0 p.2) (hs.trans_le hδ0)).2 (by linarith)
  have hnotpiece : ∀ p : ℝ × Circle, c 0 < p.1 → Ψ p ∉ endPiece e f (c 0) := by
    intro p hp hmem
    have hmem' : Ψ p ∉ ⋃ j, e j '' (inside (endCurve (e j) f (c 0)) \ {0}) := hmem
    exact hmem' (mem_iUnion.2 ⟨j, hΨend.subset (mem_image_of_mem _ hp)⟩)
  have hinjall : InjOn Ψ {p | c 0 - η 0 < p.1} := by
    intro p hp q hq hpq
    have hp' : c 0 - η 0 < p.1 := hp
    have hq' : c 0 - η 0 < q.1 := hq
    rcases le_or_gt p.1 (c 0) with hp0 | hp0 <;> rcases le_or_gt q.1 (c 0) with hq0 | hq0
    · -- both in the window of the bicollar
      have hsp : |p.1 - c 0| < η 0 := by
        rw [abs_lt]
        constructor <;> linarith [hη 0]
      have hsq : |q.1 - c 0| < η 0 := by
        rw [abs_lt]
        constructor <;> linarith [hη 0]
      have h3 : (D 0).β (p.1 - c 0, φ 0 p.2) = (D 0).β (q.1 - c 0, φ 0 q.2) := by
        rw [← hwin' p hsp, ← hwin' q hsq]
        exact hpq
      have h4 := (D 0).injOn_β (show |(p.1 - c 0, φ 0 p.2).1| < (D 0).δ from hsp.trans_le hδ0)
        (show |(q.1 - c 0, φ 0 q.2).1| < (D 0).δ from hsq.trans_le hδ0) h3
      have h5 : p.1 - c 0 = q.1 - c 0 := congrArg Prod.fst h4
      have h6 : φ 0 p.2 = φ 0 q.2 := congrArg Prod.snd h4
      exact Prod.ext (by linarith) ((hφ 0).injective h6)
    · exact absurd (hpq ▸ hpiece p hp' hp0) (hnotpiece q hq0)
    · exact absurd (hpq.symm ▸ hpiece q hq' hq0) (hnotpiece p hp0)
    · exact hΨinj hp0.le hq0.le hpq
  -- orientation: at one point of the level circle, then everywhere by connectedness
  have hΨo : ∀ p : ℝ × Circle, c 0 - η 0 < p.1 →
      (lineOrientation.prod Surface.circleOrientation).PreservesAt o Ψ p := by
    have hC : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    have hU : IsPreconnected {p : ℝ × Circle | c 0 - η 0 < p.1} := by
      have hset : {p : ℝ × Circle | c 0 - η 0 < p.1} = Ioi (c 0 - η 0) ×ˢ univ := by
        ext p
        simp
      rw [hset]
      exact isPreconnected_Ioi.prod isPreconnected_univ
    have hx₀ : ((c 0, (1 : Circle)) : ℝ × Circle) ∈ {p : ℝ × Circle | c 0 - η 0 < p.1} := by
      show c 0 - η 0 < c 0
      linarith [hη 0]
    have hbase : (lineOrientation.prod Surface.circleOrientation).PreservesAt o Ψ
        (c 0, (1 : Circle)) := by
      have hd : HasDerivAt (fun t : ℝ => t - c 0) 1 (c 0) := (hasDerivAt_id (c 0)).sub_const (c 0)
      have hd1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t - c 0) (c 0) :=
        hd.differentiableAt.mdifferentiableAt
      have hd2 : MDifferentiableAt (𝓡 1) (𝓡 1) (φ 0) (1 : Circle) :=
        ((hφ 0).isLocalDiffeomorph (1 : Circle)).mdifferentiableAt hn
      have hfd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1))
          (Prod.map (fun t : ℝ => t - c 0) (φ 0)) ((c 0, (1 : Circle)) : ℝ × Circle) :=
        hd1.prodMap hd2
      have h1 : (lineOrientation.prod Surface.circleOrientation).PreservesAt
          (lineOrientation.prod (D 0).L.orientation) (Prod.map (fun t : ℝ => t - c 0) (φ 0))
          ((c 0, (1 : Circle)) : ℝ × Circle) :=
        Orientation.PreservesAt.prodMap
          (Orientation.preservesAt_ofModel_of_hasDerivAt_pos hd one_pos _)
          ((hφ 0).preserves (1 : Circle)) hd1 hd2
      have hpt : Prod.map (fun t : ℝ => t - c 0) (φ 0) ((c 0, (1 : Circle)) : ℝ × Circle) =
          (0, φ 0 1) :=
        Prod.ext (sub_self (c 0)) rfl
      have h2 : (lineOrientation.prod (D 0).L.orientation).PreservesAt o (D 0).β
          (Prod.map (fun t : ℝ => t - c 0) (φ 0) ((c 0, (1 : Circle)) : ℝ × Circle)) := by
        rw [hpt]
        exact (D 0).preservesAt_β_of_nonneg le_rfl (D 0).δ_pos
      have h2d : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) (D 0).β
          (Prod.map (fun t : ℝ => t - c 0) (φ 0) ((c 0, (1 : Circle)) : ℝ × Circle)) := by
        rw [hpt]
        exact ((D 0).isLocalDiffeomorphAt_β (0, φ 0 1) ((D 0).abs_zero_lt _)).mdifferentiableAt hn
      have h3 : (lineOrientation.prod Surface.circleOrientation).PreservesAt o
          ((D 0).β ∘ Prod.map (fun t : ℝ => t - c 0) (φ 0)) ((c 0, (1 : Circle)) : ℝ × Circle) :=
        Orientation.PreservesAt.comp h2 h1 h2d hfd
      refine h3.congr_of_eventuallyEq ?_
      have hopen : IsOpen {q : ℝ × Circle | |q.1 - c 0| < η 0} :=
        isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const
      have hmem : ((c 0, (1 : Circle)) : ℝ × Circle) ∈ {q : ℝ × Circle | |q.1 - c 0| < η 0} := by
        show |c 0 - c 0| < η 0
        rw [sub_self, abs_zero]
        exact hη 0
      filter_upwards [hopen.mem_nhds hmem] with q hq
      exact (hwin' q hq).symm
    intro p hp
    exact Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hU
      (fun x hx => hΨloc x hx) hx₀ hbase hp
  exact ⟨Ψ, η 0, hη 0, hδ0, fun p hp => ⟨hΨloc p hp, hΨo p hp⟩, hinjall, hwin, hΨend⟩

/-- **The end of a surface beyond a bicollared level is a half-open cylinder**, glued along the
level.  In the situation of `Surface.exists_endTube`, the map `(t, w) ↦ Ψ (c 0 + t, w)` from the
half-open cylinder `[0, ∞) × S¹` to the surface preserves orientation at every point, the points
of the boundary circle included. -/
theorem exists_endCylinder {c : ℕ → ℝ} (hmono : StrictMono c) (hge : ∀ n : ℕ, (n : ℝ) ≤ c n)
    (hc : ∀ n, IsEndLevel e f (c n)) (D : ∀ n, LevelCollar o f (c n)) (j : ι)
    {φ : ∀ n, C(Circle, (D n).L.carrier)}
    (hφ : ∀ n, BordismB.ClosedOrientedManifold.IsParam (D n).L
      ((hc n).endComponent (D n) j) (φ n)) :
    ∃ (Ψ : ℝ × Circle → F) (ε : ℝ), 0 < ε ∧
      (∀ p : ℝ × Circle, c 0 - ε < p.1 →
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ Ψ p) ∧
      InjOn Ψ {p | c 0 - ε < p.1} ∧
      (∀ (s : ℝ) (w : Circle), |s| < ε → Ψ (c 0 + s, w) = (D 0).β (s, φ 0 w)) ∧
      Ψ '' {p | c 0 < p.1} = e j '' (inside (endCurve (e j) f (c 0)) \ {0}) ∧
      ∀ p : EuclideanHalfSpace 1 × Circle,
        (BordismB.halfLine.prod BordismB.circle.orientation).PreservesAt o
          (fun q : EuclideanHalfSpace 1 × Circle => Ψ (c 0 + q.1.1 0, q.2)) p := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨Ψ, ε, hε, -, h1, h2, h3, h4⟩ := exists_endTube hmono hge hc D j hφ
  refine ⟨Ψ, ε, hε, fun p hp => (h1 p hp).1, h2, h3, h4, fun p => ?_⟩
  have hpos : c 0 - ε < c 0 + halfLineCoord p.1 := by
    linarith [halfLineCoord_nonneg p.1]
  have hd : HasDerivAt (fun t : ℝ => c 0 + t) 1 (halfLineCoord p.1) :=
    (hasDerivAt_id (halfLineCoord p.1)).const_add (c 0)
  have hd1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => c 0 + t) (halfLineCoord p.1) :=
    hd.differentiableAt.mdifferentiableAt
  have hsd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1))
      (Prod.map (fun t : ℝ => c 0 + t) (id : Circle → Circle))
      ((halfLineCoord p.1, p.2) : ℝ × Circle) :=
    hd1.prodMap mdifferentiableAt_id
  have hshift : (lineOrientation.prod Surface.circleOrientation).PreservesAt
      (lineOrientation.prod Surface.circleOrientation)
      (Prod.map (fun t : ℝ => c 0 + t) (id : Circle → Circle))
      ((halfLineCoord p.1, p.2) : ℝ × Circle) :=
    Orientation.PreservesAt.prodMap
      (Orientation.preservesAt_ofModel_of_hasDerivAt_pos hd one_pos _)
      (Orientation.preservesAt_id _ _) hd1 mdifferentiableAt_id
  have hΨd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) Ψ
      (Prod.map (fun t : ℝ => c 0 + t) (id : Circle → Circle)
        ((halfLineCoord p.1, p.2) : ℝ × Circle)) :=
    (h1 _ hpos).1.mdifferentiableAt hn
  have hΨo : (lineOrientation.prod Surface.circleOrientation).PreservesAt o Ψ
      (Prod.map (fun t : ℝ => c 0 + t) (id : Circle → Circle)
        ((halfLineCoord p.1, p.2) : ℝ × Circle)) :=
    (h1 _ hpos).2
  have hline : (lineOrientation.prod Surface.circleOrientation).PreservesAt o
      (fun q : ℝ × Circle => Ψ (c 0 + q.1, q.2)) ((halfLineCoord p.1, p.2) : ℝ × Circle) :=
    Orientation.PreservesAt.comp (g := Ψ)
      (f := Prod.map (fun t : ℝ => c 0 + t) (id : Circle → Circle)) hΨo hshift hΨd hsd
  have hfin : (BordismB.halfLine.prod Surface.circleOrientation).PreservesAt o
      (fun q : EuclideanHalfSpace 1 × Circle => Ψ (c 0 + q.1.1 0, q.2)) p :=
    Orientation.PreservesAt.halfCollar (β := fun q : ℝ × Circle => Ψ (c 0 + q.1, q.2)) hline
      (hΨd.comp _ hsd)
  exact hfin

end Surface
