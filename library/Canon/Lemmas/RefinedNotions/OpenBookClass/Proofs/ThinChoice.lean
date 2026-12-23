/-
The choices behind circles of discs of the tunnels of a book that stay close to the page over it.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.FeetOrientation
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.FootPositions
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.GenericBelt
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ThinBook
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ThinDoubled
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ThinZone
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.WayOut

/-!
# A choice of thin circles

On the surface of a book circles over the tunnels consist of thin arcs over the page and their
mirror images.  The arcs are so thin that they miss ways to a given point from places on the
tunnels.

## Main definitions

* `RefinedNotions.OpenBookClass.ThinChoice F w`: the circles, with all choices for them.

## Main results

* `RefinedNotions.OpenBookClass.nonempty_thinChoice`: there are such choices.
-/

open Set Filter Function Topology Manifold3 FloerAnalysis HeegaardFloer Metric
open FloerAnalysis.Surgery hiding endHeight
open FarFloer.LensSpace
open FurtherProofs.ContactClass FurtherProofs.ContactClass.BookFrame
open Isotopy (IsBand bandDeriv)
open Manifold3.TunnelFilling (IsTunnelCharts)
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S}

/-- Circles of thin arcs over the tunnels and their mirror images, with all choices for them, and
sets that join places on the tunnels to the point `w` off the arcs and the lower circles. -/
structure ThinChoice (F : WindingFrame B.Surface (B.number + 1)) (w : B.Surface) where
  /-- The width of the band of the meridian. -/
  δ : ℝ
  /-- The angles in this band. -/
  σ : ℝ × ℝ → ℝ
  /-- The size of the arcs. -/
  R : ℝ
  /-- The height on the tunnels up to which lower circles are graphs. -/
  q : ℝ
  /-- The positions of the feet of the tunnels. -/
  a : Fin B.number × Bool → ℝ → ℝ
  /-- The angles of the arcs on the feet. -/
  A : Fin B.number × Bool → ℝ
  /-- Coordinates of the tunnels. -/
  N : Fin B.number → ℝ × ℝ → B.Surface
  /-- Their signs. -/
  κ : Fin B.number → ℝ
  /-- The graphs of the lower circles in these coordinates. -/
  f : Fin B.number → ℝ → ℝ
  /-- The ways to `w`. -/
  way : Fin B.number × Bool → Set B.Surface
  /-- The circles. -/
  circle : Fin B.number → Circle → B.Surface
  /-- The arcs over the page. -/
  arc : Fin B.number → ℝ → B.Surface
  isTubeFrame : IsTubeFrame (backTube B.tube) B.tunnel B.inclusion F B.place δ σ
  strip_eq : ∀ (k : Fin B.number × Bool) x,
    B.strip k.1 (x, endHeight k.2) = rimPoint B.tube (a k x, 0)
  isLegData : IsLegData (B.place + δ / 32) (15 / 32 * δ) R a fun j =>
    thinAngle (f j) (κ j) R fun s => A (j, s)
  strictAnti : ∀ k, StrictAnti fun x => κ k.1 * endHeight k.2 * a k x
  radius_le : R ≤ q
  height_mem : q ∈ Ioo (0 : ℝ) 1
  angle_mem : ∀ k, A k ∈ Icc (1 : ℝ) (11 / 8)
  cos_angle : ∀ k, 1 / 4 < Real.cos (A k)
  isBand : ∀ j, IsBand (N j)
  band_eq : ∀ j (p : ℝ × ℝ), |p.2| < 1 →
    B.inclusion (N j p) = B.tunnel j (sidePoint (p.2 / 2) (Circle.exp p.1))
  sign_sq : ∀ j, κ j ^ 2 = 1
  sign_pos : ∀ j (p : ℝ × ℝ), |p.2| < 1 → 0 < κ j *
    signedArea (bandDeriv (N j) p ((1 : ℝ), (0 : ℝ))) (bandDeriv (N j) p ((0 : ℝ), (1 : ℝ)))
  contDiffOn_graph : ∀ j, ContDiffOn ℝ ∞ (f j) (ball 0 q)
  graph_le : ∀ j z, |z| ≤ q → |f j z| ≤ 1 / 8
  mem_lower_iff : ∀ i j, ∀ s ∈ Icc (-(π / 2)) (π / 2), ∀ z : ℝ, |z| ≤ q →
    (N j (s, z) ∈ range (F.lower i.castSucc) ↔ i = j ∧ s = f j z)
  isCompact_way : ∀ k, IsCompact (way k)
  isPreconnected_way : ∀ k, IsPreconnected (way k)
  mem_way : ∀ k, w ∈ way k
  band_mem_way : ∀ k x, κ k.1 * endHeight k.2 * x ∈ Icc (1 / 4 : ℝ) (3 / 4) →
    N k.1 (x, endHeight k.2 * q) ∈ way k
  lower_notMem_way : ∀ k i, ∀ p ∈ range (F.lower i), p ∉ way k
  arc_notMem_way : ∀ k j, ∀ t ∈ Icc (-3 : ℝ) 3, arc j t ∉ way k
  isEmbedding : ∀ j, IsEmbedding (circle j)
  pairwise_disjoint : Pairwise fun i j => Disjoint (range (circle i)) (range (circle j))
  disc : ∀ j, Bridge.BoundsSingularDisc (tunnelBody (backTube B.tube) B.tunnel)
    (B.inclusion '' range (circle j))
  disjoint_long : ∀ j, Disjoint (range (circle j)) (range F.long)
  band_notMem : ∀ j s, ∀ t ∈ Icc (-(1 / 32) : ℝ) (7 / 8), F.band F.μ (s, t) ∉ range (circle j)
  inter_last_subset : ∀ j, range (circle j) ∩ range (F.lower (Fin.last B.number)) ⊆
    (fun t => F.band F.μ (0, t)) '' Ioo (-(1 / 2)) (-(1 / 32))
  arc_eq : ∀ j, ∀ t ∈ Icc (-3 : ℝ) 3, B.inclusion (arc j t) =
    thinArc B.tube B.turn B.strip (B.place + δ / 32) (15 / 32 * δ) R a
      (fun j => thinAngle (f j) (κ j) R fun s => A (j, s)) j t
  mem_circle_iff : ∀ j p, p ∈ range (circle j) ↔ p ∈ arc j '' Icc (-3) 3 ∨
    ∃ t ∈ Icc (-3 : ℝ) 3, B.inclusion p = mirror ρ B.turn (B.inclusion (arc j t))
  notMem_core : ∀ i j k, ∀ p ∈ range (circle i), p ∈ range (F.lower j) → p ∉ range (F.core k)

/-- The feet of the tunnels are away from the meridian. -/
theorem ThinChoice.notMem_feet {F : WindingFrame B.Surface (B.number + 1)} {w : B.Surface}
    (Θ : ThinChoice F w) (p : ℝ × ℝ)
    (hp : |p.1 - (B.place + Θ.δ / 32)| ≤ 2 * (15 / 32 * Θ.δ)) :
    rimPoint B.tube p ∉ ⋃ i, B.tunnel i '' closedFeet :=
  notMem_feet_of_abs_le Θ.isTubeFrame p hp

/-- The angles of the cosines between a quarter and a half. -/
theorem arccos_mem {x : ℝ} (hx : x ∈ Ioo (1 / 4 : ℝ) (1 / 2)) :
    Real.arccos x ∈ Icc (1 : ℝ) (11 / 8) := by
  have hπ := Real.pi_gt_three
  constructor
  · rw [← Real.arccos_cos zero_le_one (by linarith)]
    refine Real.arccos_le_arccos (hx.2.le.trans ?_)
    linarith [Real.one_sub_sq_div_two_le_cos (x := 1)]
  · rw [← Real.arccos_cos (x := 11 / 8) (by norm_num) (by linarith)]
    refine Real.arccos_le_arccos (le_trans ?_ hx.1.le)
    rw [← Real.sin_pi_div_two_sub]
    linarith [Real.sin_le (x := π / 2 - 11 / 8) (by linarith), Real.pi_lt_d2]

variable {F : WindingFrame B.Surface (B.number + 1)}

/-- **There are thin circles.** -/
theorem nonempty_thinChoice (hF : B.IsFrame F) {w : B.Surface}
    (hw : w ∉ upperArcs ρ B.inclusion B.band) (hwL : ∀ i, w ∉ range (F.lower i)) :
    Nonempty (ThinChoice F w) := by
  have hπ := Real.pi_gt_three
  have := X.t2Space
  have h := B.isPageTunnels
  obtain ⟨δ, σ, hT⟩ := hF.exists_isTubeFrame
  have hδ := hT.pos
  obtain ⟨b, hb⟩ : ∃ b, b = B.place + δ / 32 := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η, η = 15 / 32 * δ := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hfeet := notMem_feet_of_abs_le hT
  rw [← hb, ← hη] at hfeet
  -- the positions of the feet and coordinates of the tunnels
  obtain ⟨a, hac, hae, ham, hai, hal⟩ := exists_positions h hη0 hfeet
  have hφ : IsTunnelCharts (backTube B.tube).closedTube B.tunnel :=
    (closedTube_backTube B.tube).symm ▸ h.isTunnelCharts
  choose N hN hNι using fun j => exists_sideBand B.isCollar hφ B.toLevel j
  replace hNι : ∀ j (p : ℝ × ℝ), |p.2| < 1 →
    B.inclusion (N j p) = B.tunnel j (sidePoint (p.2 / 2) (Circle.exp p.1)) := hNι
  choose f r hr hr1 hf0 hf hf2 hfL using fun j => hF.exists_upperGraph j (hN j) (hNι j)
  have hsign : ∀ j, ∃ κ : ℝ, κ ^ 2 = 1 ∧ ∀ p : ℝ × ℝ, |p.2| < 1 →
      0 < κ * signedArea (bandDeriv (N j) p ((1 : ℝ), (0 : ℝ)))
        (bandDeriv (N j) p ((0 : ℝ), (1 : ℝ))) := fun j => by
    rcases forall_pos_or_forall_neg (hN j) with h1 | h1
    · exact ⟨1, by norm_num, fun p hp => mul_pos one_pos (h1 p hp)⟩
    · exact ⟨-1, by norm_num, fun p hp => mul_pos_of_neg_of_neg (by norm_num) (h1 p hp)⟩
  choose κ hκ2 hκ using hsign
  -- the angles of the legs
  have ha01 : ∀ k, (a k 0 - b) / (2 * π) ∈ Ioo (0 : ℝ) 1 := fun k => by
    have h1 := ham k 0 (by simp)
    constructor
    · exact div_pos (by linarith [h1.1]) (by linarith)
    · rw [div_lt_one (by linarith)]
      linarith [h1.2]
  obtain ⟨ε, hε, hB⟩ := exists_notMem_lower_belt hF hκ2 fun j => ha01 (j, false)
  have hx : ∀ k, 1 / 4 + ε * ((a k 0 - b) / (2 * π)) / 4 ∈ Ioo (1 / 4 : ℝ) (1 / 2) := fun k =>
    ⟨by linarith [mul_pos hε.1 (ha01 k).1],
      by linarith [mul_lt_one_of_nonneg_of_lt_one_left hε.1.le hε.2 (ha01 k).2.le]⟩
  obtain ⟨A, hA⟩ : ∃ A : Fin B.number × Bool → ℝ,
      A = fun k => Real.arccos (1 / 4 + ε * ((a k 0 - b) / (2 * π)) / 4) := ⟨_, rfl⟩
  have hAc : ∀ k, Real.cos (A k) = 1 / 4 + ε * ((a k 0 - b) / (2 * π)) / 4 := fun k => by
    rw [hA, Real.cos_arccos (by linarith [(hx k).1]) (by linarith [(hx k).2])]
  have hA1 : ∀ k, A k ∈ Icc (1 : ℝ) (11 / 8) := fun k => hA ▸ arccos_mem (hx k)
  have hA4 : ∀ k, 1 / 4 < Real.cos (A k) := fun k => hAc k ▸ (hx k).1
  -- the ways out
  obtain ⟨q, hq, hqr, hqf⟩ : ∃ q ∈ Ioo (0 : ℝ) 1, (∀ j, q < r j) ∧
      ∀ j z, |z| ≤ q → |f j z| ≤ 1 / 8 := by
    have h1 : ∀ j, ∀ᶠ q in 𝓝[>] (0 : ℝ), q < r j ∧ ∀ z, |z| ≤ q → |f j z| ≤ 1 / 8 := fun j => by
      have h2 := ((hf j).continuousOn.continuousAt (ball_mem_nhds 0 (hr j))).abs
      obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1
        (h2.eventually_lt continuousAt_const (show |f j 0| < 1 / 8 by simp [hf0]))
      filter_upwards [Ioo_mem_nhdsGT (lt_min hε (hr j))] with q hq
      refine ⟨hq.2.trans_le (min_le_right _ _), fun z hz => (h3 ?_).le⟩
      rw [Real.dist_eq, sub_zero]
      exact hz.trans_lt (hq.2.trans_le (min_le_left _ _))
    obtain ⟨q, hq, h2⟩ := (Eventually.and (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))
      (eventually_all.2 h1)).exists
    exact ⟨q, hq, fun j => (h2 j).1, fun j => (h2 j).2⟩
  have hend : ∀ k : Fin B.number × Bool, |endHeight k.2 * q| = q ∧
      (κ k.1 * endHeight k.2) * (κ k.1 * endHeight k.2) = 1 := fun k => by
    have h1 : |endHeight k.2| = 1 := by cases k.2 <;> simp [endHeight]
    refine ⟨by rw [abs_mul, h1, one_mul, abs_of_pos hq.1], ?_⟩
    rw [mul_mul_mul_comm, ← sq, hκ2, one_mul, ← abs_mul_abs_self, h1, one_mul]
  have hway : ∀ k : Fin B.number × Bool, ∃ P, IsCompact P ∧ IsPreconnected P ∧ insert w
      ((fun y => N k.1 (κ k.1 * endHeight k.2 * y, endHeight k.2 * q)) '' Icc (1 / 4) (3 / 4)) ⊆ P ∧
        P ⊆ ((⋃ i, range (F.lower i)) ∪ upperArcs ρ B.inclusion B.band)ᶜ := fun k => by
    have h1 : Continuous fun y => N k.1 (κ k.1 * endHeight k.2 * y, endHeight k.2 * q) :=
      (hN k.1).contMDiff.continuous.comp (by fun_prop)
    refine exists_wayOut hF (isCompact_Icc.image h1) ((isConnected_Icc (by norm_num)).image _
      h1.continuousOn) (insert_subset ?_ ?_)
    · rintro (h2 | h2)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h2
        exact hwL i hi
      · exact hw h2
    · rintro _ ⟨y, hy, rfl⟩ (h2 | h2)
      · have h3 : |κ k.1 * endHeight k.2 * y| = y := by
          rcases mul_self_eq_one_iff.1 (hend k).2 with h | h <;>
            simp [h, abs_of_nonneg (by linarith [hy.1] : 0 ≤ y)]
        have h4 := abs_le.1 h3.le
        obtain ⟨i, hi⟩ := mem_iUnion.1 h2
        induction i using Fin.lastCases with
        | last =>
          rw [hF.mem_last_iff, hNι _ _ ((hend k).1.trans_lt hq.2), B.angle_sidePoint_eq_neg_one_iff,
            Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at hi
          · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.2], by linarith [hy.2]⟩).ne' hi
          · rw [abs_div, abs_two, (hend k).1]
            linarith [hq.2]
        | cast i =>
          have h5 := ((hfL k.1 i _ ⟨by linarith [hy.2], by linarith [hy.2]⟩ _ (by
            rw [mem_ball_zero_iff]
            exact (hend k).1.trans_lt (hqr k.1))).1 hi).2
          rw [h5] at h3
          linarith [hqf k.1 _ (hend k).1.le, hy.1]
      · obtain ⟨j, s, -, e⟩ := (mem_upperArcs_iff hF hNι).1 h2
        have h3 := congrArg B.inclusion e
        rw [hNι _ _ (by simp), hNι _ _ ((hend k).1.trans_lt hq.2)] at h3
        have h4 := (B.eq_of_tunnel_eq (by simp) h3).2.1
        have h5 := (hend k).1
        rw [show endHeight k.2 * q = 0 by simpa using h4.symm, abs_zero] at h5
        exact hq.1.ne h5
  choose P hPc hPp hPC hPL using hway
  -- the size of the legs
  obtain ⟨μ, hμ, hzone⟩ := exists_thinZone hF (Z := ⋃ k, P k) (isClosed_iUnion_of_finite
    fun k => (hPc k).isClosed) (disjoint_left.2 fun p hp h1 => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hp
      exact hPL k hk (h1.imp (fun h2 => mem_iUnion.2 ⟨_, h2⟩) id))
  obtain ⟨R, hR, hRq, hRμ⟩ : ∃ R ∈ Ioc (0 : ℝ) 1, R ≤ q ∧ R ≤ μ :=
    ⟨min (min q μ) 1, ⟨by have := hq.1; positivity, min_le_right _ _⟩,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _)⟩
  have hD : IsLegData b η R a fun j => thinAngle (f j) (κ j) R fun s => A (j, s) := by
    refine isLegData_thinAngle hη0 hR hac (fun k x x' e => (hai k k x x' e).2) ham
      (fun k k' hk e => hk (hai k k' 0 0 e).1) hal hκ2 (fun j => (hf j).continuousOn.mono
        fun z hz => ?_) (fun j z hz => (hqf j z ?_).trans_lt (by norm_num))
          (fun k => ⟨by linarith [(hA1 k).1], by linarith [(hA1 k).2]⟩) hA4 fun k k' hk => ?_
    · rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg hz.1]
      linarith [hz.2, hqr j, hR.1]
    · rw [abs_of_nonneg hz.1]
      linarith [hz.2, hR.1]
    · rw [hAc, hAc]
      have := hε.1
      gcongr
  obtain ⟨c, γ, hce, hcd, hcdisc, hlong, hband, hlast, hγ, hc⟩ :=
    exists_circles_of_isLegData hF hT hae (hb ▸ hη ▸ hD)
  subst hb hη
  refine ⟨{
    δ := δ, σ := σ, R := R, q := q, a := a, A := A, N := N, κ := κ, f := f, way := P, circle := c,
    arc := γ
    isTubeFrame := hT
    strip_eq := hae
    isLegData := hD
    strictAnti := fun k =>
      strictAnti_position (hN k.1) (hNι k.1) (hκ k.1 _ (by simp)) k.2 (hac k) (hae k)
    radius_le := hRq
    height_mem := hq
    angle_mem := hA1
    cos_angle := hA4
    isBand := hN
    band_eq := hNι
    sign_sq := hκ2
    sign_pos := hκ
    contDiffOn_graph := fun j => (hf j).mono (ball_subset_ball (hqr j).le)
    graph_le := hqf
    mem_lower_iff := fun i j s hs z hz => hfL j i s hs z (by
      rw [mem_ball_zero_iff]
      exact hz.trans_lt (hqr j))
    isCompact_way := hPc
    isPreconnected_way := hPp
    mem_way := fun k => hPC k (mem_insert _ _)
    band_mem_way := fun k x hx => ?_
    lower_notMem_way := fun k i p hp hk => hPL k hk (Or.inl (mem_iUnion.2 ⟨i, hp⟩))
    arc_notMem_way := fun k j t ht hk => ?_
    isEmbedding := hce
    pairwise_disjoint := hcd
    disc := hcdisc
    disjoint_long := hlong
    band_notMem := hband
    inter_last_subset := hlast
    arc_eq := hγ
    mem_circle_iff := hc
    notMem_core := fun i j k p hp hj => thinCircle_notMem_core hae hD hfeet hγ hc hκ2 hA4 hF hA1
      hT.index_eq hband (fun i j p hp => hB i j p (by rw [hp, hA])) hp hj }⟩
  · refine hPC k (mem_insert_of_mem _ ⟨_, hx, ?_⟩)
    simp only
    rw [← mul_assoc, (hend k).2, one_mul]
  · obtain ⟨h1, h2⟩ := hzone _ (mem_iUnion.2 ⟨k, hk⟩)
    rcases thinArc_cases h hae hD hfeet j ht with ⟨p, -, hp, hpR, -, e⟩ | ⟨i, z, s, hz, hs, hzs, e⟩
    · exact h1 p ⟨hp.1, hpR.trans hRμ⟩ ((hγ j t ht).trans e)
    · have h3 : (Circle.exp s : ℂ).re = Real.cos s := by
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      exact h2 i z (Circle.exp s) hz.le (h3 ▸ (Real.cos_pos_of_mem_Ioo (abs_lt.1 hs)).le)
        (h3 ▸ hzs.trans hRμ) ((hγ j t ht).trans e)

end RefinedNotions.OpenBookClass

end
