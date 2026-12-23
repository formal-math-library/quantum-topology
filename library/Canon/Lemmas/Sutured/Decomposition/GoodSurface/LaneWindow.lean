/-
Windows made from lanes.
-/
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.LaneClimb
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Nodes
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Shrink

/-!
# From a lane to a window

A lane which falls through the edges and the suture of an annulus and through some levels of the
surface, and meets the walls nowhere else, becomes a window of the surface with shortened fibres:
squash the half-space about the segment and turn its height around.  The height of the boundary
keeps its sign between its nodes, so it tells the parts there.

## Main results

* `Sutured.GoodSurface.exists_window`: the window.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Sutured.GoodSurface

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

private theorem node_lt {n : ℕ} {p : ℕ → ℝ} (hp : ∀ k < n, p k < p (k + 1)) :
    ∀ j, ∀ i < j, j ≤ n → p i < p j
  | 0, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | j + 1, i, hi, hj => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact (node_lt hp j i h (by omega)).trans (hp j (by omega))
    · exact h ▸ hp j (by omega)

private theorem node_injective {n : ℕ} {p : ℕ → ℝ} (hp : ∀ k < n, p k < p (k + 1)) {i j : ℕ}
    (hi : i ≤ n) (hj : j ≤ n) (h : p i = p j) : i = j := by
  rcases lt_trichotomy i j with l | l | l
  · exact absurd h (node_lt hp j i l hj).ne
  · exact l
  · exact absurd h (node_lt hp i j l hi).ne'

/-- A height on the manifold that tells the parts of its boundary. -/
private theorem exists_height (hT : γ.tori = ∅) :
    ∃ H : M → ℝ, ContinuousOn H ((𝓡∂ 3).boundary M) ∧
      (∀ i q, H (γ.collar i q) = Profile.saturate q.2) ∧
      ∀ q ∈ (𝓡∂ 3).boundary M, (q ∈ γ.rPlus ↔ 1 ≤ H q) ∧ (q ∈ γ.rMinus ↔ H q ≤ -1) ∧
        (q ∈ γ.annuli ↔ |H q| ≤ 1) ∧
        (H q ∈ ({-1, 0, 1} : Set ℝ) → ∃ i z, q = γ.collar i (z, H q)) := by
  obtain ⟨T, hTs, hcol, hparts, -⟩ := γ.exists_heightCoordinate hT
  have he : ∀ q (hq : q ∈ (𝓡∂ 3).boundary M), extend Subtype.val T 0 q = T ⟨q, hq⟩ :=
    fun q hq => Subtype.val_injective.extend_apply T 0 ⟨q, hq⟩
  refine ⟨extend Subtype.val T 0, ?_, fun i q => ?_, fun q hq => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact hTs.continuous.congr fun y => (he y.1 y.2).symm
  · rw [he _ (γ.collar_subset i (mem_range_self q))]
    exact hcol i q
  · rw [he q hq]
    obtain ⟨h₁, h₂, h₃⟩ := hparts ⟨q, hq⟩
    refine ⟨h₁, h₂, h₃, fun hc => ?_⟩
    obtain ⟨i, ⟨z, t⟩, ht, htq⟩ := mem_iUnion.1 (h₃.2 (by
      rw [mem_insert_iff, mem_insert_iff, mem_singleton_iff] at hc
      rcases hc with h | h | h <;> norm_num [h]))
    have hTt : T ⟨q, hq⟩ = t := by
      rw [show (⟨q, hq⟩ : (𝓡∂ 3).boundary M) = γ.collarToBoundary i (z, t) from
        Subtype.ext htq.symm, hcol, Profile.saturate_of_abs_le]
      exact (abs_le.2 ⟨ht.1, ht.2⟩).trans (by norm_num)
    exact ⟨i, z, by rw [hTt]; exact htq.symm⟩

/-- A function with one zero, through which it falls, has the signs of a falling one. -/
private theorem pos_iff_of_unique_zero {g : ℝ → ℝ} {A B p : ℝ} (hg : ContinuousOn g (Icc A B))
    (hp : p ∈ Ioo A B) (hz : ∀ v ∈ Icc A B, v ≠ p → g v ≠ 0)
    (hnear : ∀ᶠ v in 𝓝 p, g v = p - v) {v : ℝ} (hv : v ∈ Icc A B) :
    (0 < g v ↔ v < p) ∧ (g v = 0 ↔ v = p) := by
  obtain ⟨δ, hδ, hn⟩ := Metric.eventually_nhds_iff.1 hnear
  refine ⟨?_, fun h => by_contra fun hne => hz v hv hne h,
    fun h => by rw [h, hn (Metric.mem_ball_self hδ : p ∈ Metric.ball p δ), sub_self]⟩
  rcases lt_trichotomy v p with h | rfl | h
  · refine iff_of_true ?_ h
    obtain ⟨w, hw, hw'⟩ := exists_between (max_lt h (show p - δ < p by linarith))
    rw [max_lt_iff] at hw
    have hgw : g w = p - w := hn (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hw.1, hw.2])
    by_contra hle
    have hsub : Icc v w ⊆ Icc A B := Icc_subset_Icc hv.1 (by linarith [hp.2])
    obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc hw.1.le (hg.mono hsub)
      (show (0 : ℝ) ∈ Icc (g v) (g w) from ⟨not_lt.1 hle, by linarith⟩)
    exact hz u (hsub hu) (by linarith [hu.2]) hu0
  · simp [hn (Metric.mem_ball_self hδ : v ∈ Metric.ball v δ)]
  · refine iff_of_false (fun hpos => ?_) h.not_gt
    obtain ⟨w, hw', hw⟩ := exists_between (lt_min h (show p < p + δ by linarith))
    rw [lt_min_iff] at hw
    have hgw : g w = p - w := hn (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hw.1, hw.2])
    have hsub : Icc w v ⊆ Icc A B := Icc_subset_Icc (by linarith [hp.1]) hv.2
    obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc hw.1.le (hg.mono hsub)
      (show (0 : ℝ) ∈ Icc (g w) (g v) from ⟨by linarith, hpos.le⟩)
    exact hz u (hsub hu) (by linarith [hu.1]) hu0

/-- Near a lane with one crossing of the height `c` the side of that height is read off the
lane's parameter. -/
private theorem eventually_side {L : EuclideanHalfSpace 3 → M} {A B p c : ℝ}
    (hL : IsLaneOn L A B) {H : M → ℝ} (hH : ContinuousOn H ((𝓡∂ 3).boundary M))
    (hcol : ∀ i q, H (γ.collar i q) = Profile.saturate q.2) (hw : IsWallAt γ L p c)
    (hp : p ∈ Ioo A B) (hc : |c| ≤ 1) (hz : ∀ v ∈ Icc A B, v ≠ p → H (L (point 0 0 v)) ≠ c)
    {v : ℝ} (hv : v ∈ Icc A B) :
    ∀ᶠ y in 𝓝 (point 0 0 v), y.1 0 = 0 →
      (c < H (L y) ↔ y.1 2 < p) ∧ (H (L y) = c ↔ y.1 2 = p) := by
  obtain ⟨i, z, hwz⟩ := hw
  have hcoord : ∀ j, Continuous fun y : EuclideanHalfSpace 3 => y.1 j := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      continuous_subtype_val
  have hform : ∀ᶠ y in 𝓝 (point 0 0 p), y.1 0 = 0 → H (L y) = c - (y.1 2 - p) := by
    filter_upwards [hwz, (hcoord 2).continuousAt.eventually
      (Metric.ball_mem_nhds ((point 0 0 p).1 2) (by norm_num : (0 : ℝ) < 1 / 2))] with y hy hy2 hy0
    rw [hy hy0, hcol, Profile.saturate_of_abs_le]
    rw [Real.dist_eq, val_point] at hy2
    have := abs_sub c (y.1 2 - p)
    have h2 : |y.1 2 - p| < 1 / 2 := by simpa using hy2
    show |c - (y.1 2 - p)| ≤ 3 / 2
    linarith
  set π : EuclideanHalfSpace 3 → EuclideanHalfSpace 3 := fun y => point 0 (y.1 1) (y.1 2)
  have hπ : Continuous π :=
    continuous_point.comp (continuous_const.prodMk ((hcoord 1).prodMk (hcoord 2)))
  have hπax : ∀ w, π (point 0 0 w) = point 0 0 w := fun w => by simp [π]
  have hcont : ∀ w ∈ Icc A B, ContinuousAt (fun y => H (L (π y))) (point 0 0 w) := fun w hw => by
    have hb : ∀ᶠ y in 𝓝 (point 0 0 w), L (π y) ∈ (𝓡∂ 3).boundary M := by
      have := hπ.continuousAt.tendsto.eventually (show ∀ᶠ y in 𝓝 (π (point 0 0 w)), y.1 0 = 0 →
        L y ∈ (𝓡∂ 3).boundary M by rw [hπax]; exact hL.boundary w hw)
      exact this.mono fun y hy => hy (by simp [π])
    have hLc : ContinuousAt (fun y => L (π y)) (point 0 0 w) :=
      ContinuousAt.comp_of_eq (hL.smooth w hw).self_of_nhds.continuousAt hπ.continuousAt (hπax w)
    exact (hH _ hb.self_of_nhds).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hLc, hb⟩)
  have hline : Continuous fun w : ℝ => point 0 0 w :=
    continuous_point.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have key := pos_iff_of_unique_zero (g := fun w => H (L (point 0 0 w)) - c)
    (fun w hw => ((((hcont w hw).comp hline.continuousAt).congr
      (Eventually.of_forall fun u => by simp [hπax])).sub continuousAt_const).continuousWithinAt)
    hp (fun w hw hne => sub_ne_zero.2 (hz w hw hne))
    ((hline.continuousAt.eventually hform).mono fun w hw => by
      rw [hw (by simp)]
      simp) hv
  simp only [sub_pos, sub_eq_zero] at key
  by_cases hvp : v = p
  · subst hvp
    filter_upwards [hform] with y hy hy0
    rw [hy hy0]
    constructor <;> constructor <;> intro h <;> linarith
  have hne : H (L (point 0 0 v)) ≠ c := fun h => hvp (key.2.1 h)
  have hat : ∀ᶠ y in 𝓝 (point 0 0 v), (c < H (L (π y)) ↔ y.1 2 < p) ∧ H (L (π y)) ≠ c ∧
      y.1 2 ≠ p := by
    have h2 : (point 0 0 v).1 2 = v := by simp
    rcases lt_or_gt_of_ne hvp with hlt | hgt
    · filter_upwards [(hcont v hv).eventually (lt_mem_nhds (show c < H (L (π (point 0 0 v))) by
        rw [hπax]; exact key.1.2 hlt)), (hcoord 2).continuousAt.eventually
          (gt_mem_nhds (show (point 0 0 v).1 2 < p by rwa [h2]))] with y hy hy'
      exact ⟨iff_of_true hy hy', hy.ne', hy'.ne⟩
    · have hlt' : H (L (π (point 0 0 v))) < c := by
        rw [hπax]
        exact lt_of_le_of_ne (not_lt.1 fun h => (key.1.1 h).not_gt hgt) hne
      filter_upwards [(hcont v hv).eventually (gt_mem_nhds hlt'), (hcoord 2).continuousAt.eventually
        (lt_mem_nhds (show p < (point 0 0 v).1 2 by rwa [h2]))] with y hy hy'
      exact ⟨iff_of_false hy.not_gt hy'.not_gt, hy.ne, hy'.ne'⟩
  filter_upwards [hat] with y ⟨h1, h2, h3⟩ hy0
  have e : π y = y := by
    refine Eq.trans ?_ (point_coords y)
    simp [π, hy0]
  rw [e] at h1 h2
  exact ⟨h1, iff_of_false h2 h3⟩

/-- A short band about the surface avoids a compact set off it. -/
private theorem exists_band (S : DecomposingSurface γ) {K : Set M} (hK : IsCompact K)
    (hd : Disjoint K S.carrier) :
    ∃ τ > 0, ∀ p t, |t| ≤ τ → S.tube (p, t) ∉ K := by
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := S.Surface))
    (isCompact_singleton (x := (0 : ℝ))) (hK.isClosed.isOpen_compl.preimage
      S.isDecomposingTube.1.continuous) (by
        rintro ⟨p, t⟩ ⟨-, (rfl : t = 0)⟩ hpK
        exact disjoint_left.1 hd hpK ⟨(p, 0), rfl, rfl⟩)
  obtain ⟨r, hr, hrv⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hv.mem_nhds (hv0 rfl : (0 : ℝ) ∈ v))
  exact ⟨r, hr, fun p t ht => huv ⟨hu (mem_univ p),
    hrv (by rwa [Metric.mem_closedBall, Real.dist_0_eq_abs])⟩⟩

/-- **A window from a lane.**  A lane falling through `1`, `0`, `-1` and levels of the surface,
which meets the walls in those nodes only, gives a thin window of the surface with short fibres, in
which every level lies on the curve through its node. -/
theorem exists_window (S : DecomposingSurface γ) (hT : γ.tori = ∅)
    {L : EuclideanHalfSpace 3 → M} {A B : ℝ} (hL : IsLaneOn L A B) {n : ℕ} {p h : ℕ → ℝ}
    (hp : ∀ k < n, p k < p (k + 1)) (hA : A < p 0) (hB : p n < B)
    (hh : ∀ k < n, h (k + 1) < h k) (hh3 : ∀ k ≤ n, |h k| ≤ 3)
    (hstrata : ∀ c ∈ ({-1, 0, 1} : Set ℝ), ∃ k ≤ n, h k = c)
    (hwall : ∀ k ≤ n, h k ∈ ({-1, 0, 1} : Set ℝ) →
      IsWallAt γ L (p k) (h k) ∧ L (point 0 0 (p k)) ∉ S.carrier)
    (hlevel : ∀ k ≤ n, h k ∉ ({-1, 0, 1} : Set ℝ) → IsLevelAt S L (p k) ∧
      ∀ i, L (point 0 0 (p k)) ∉ γ.collar i '' {q | q.2 ∈ ({-1, 0, 1} : Set ℝ)})
    (hoff : ∀ v ∈ Icc A B, (∀ k ≤ n, v ≠ p k) → L (point 0 0 v) ∉ walls S)
    {w : ℝ} (hw : 0 < w) :
    ∃ (κ : ℝ) (hκ : κ ∈ Ioc (0 : ℝ) 1) (W : Window (S.shrink hT hκ)),
      (W.levels : Set ℝ) = h '' Iic n \ {-1, 0, 1} ∧ W.width ≤ w ∧
      ∀ k ≤ n, ∀ x y, W.chart y = curvePoint (S.shrink hT hκ) x → y.1 2 = h k →
        L (point 0 0 (p k)) ∈ curve (S.shrink hT hκ) x := by
  classical
  obtain ⟨H, hH, hcol, hparts⟩ := exists_height (γ := γ) hT
  have hq : ∀ k < n, -h k < -h (k + 1) := fun k hk => neg_lt_neg (hh k hk)
  obtain ⟨ψ, s, hs, hψ, hψ', hψr, hψg⟩ :=
    exists_profile (q := fun k => -h k) hp hq hA hB
  have hψm := strictMono_of_deriv_pos hψ'
  have hψk : ∀ k ≤ n, ψ (-h k) = p k := fun k hk => by simpa using (hψg k hk).self_of_nhds
  have hpI : ∀ k ≤ n, p k ∈ Ioo A B := fun k hk => by
    constructor
    · rcases Nat.eq_zero_or_pos k with rfl | h0
      · exact hA
      · exact hA.trans (node_lt hp k 0 h0 hk)
    · rcases Nat.eq_or_lt_of_le hk with rfl | h0
      · exact hB
      · exact (node_lt hp n k h0 le_rfl).trans hB
  set Z : Set ℝ := {-1, 0, 1}
  have hinj : ∀ i ≤ n, ∀ j ≤ n, h i = h j → i = j := fun i hi j hj e =>
    node_injective (p := fun k => -h k) hq hi hj (congrArg Neg.neg e)
  have hcoord : ∀ j, Continuous fun y : EuclideanHalfSpace 3 => y.1 j := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      continuous_subtype_val
  have hline : Continuous fun v : ℝ => point 0 0 v :=
    continuous_point.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hax : ∀ v, (point 0 0 v).1 2 = v := fun v => by simp
  -- off the level nodes the lane avoids the surface
  have hcar : ∀ v ∈ Icc A B, (∀ k ≤ n, h k ∉ Z → v ≠ p k) → L (point 0 0 v) ∉ S.carrier := by
    intro v hv hne
    by_cases hnode : ∀ k ≤ n, v ≠ p k
    · exact fun hc => hoff v hv hnode (Or.inl hc)
    · push Not at hnode
      obtain ⟨k, hk, rfl⟩ := hnode
      exact (hwall k hk (by_contra fun hkZ => hne k hk hkZ rfl)).2
  -- the height takes a value of `Z` at its node only
  have hzero : ∀ k ≤ n, h k ∈ Z → ∀ v ∈ Icc A B, v ≠ p k → H (L (point 0 0 v)) ≠ h k := by
    intro k hk hkZ v hv hne hHe
    have hb : L (point 0 0 v) ∈ (𝓡∂ 3).boundary M :=
      (hL.boundary v hv).self_of_nhds (by simp)
    obtain ⟨i, z, he⟩ := (hparts _ hb).2.2.2 (hHe ▸ hkZ)
    by_cases hnode : ∀ j ≤ n, v ≠ p j
    · exact hoff v hv hnode (Or.inr (mem_iUnion.2 ⟨i, (z, _), hHe ▸ hkZ, he.symm⟩))
    push Not at hnode
    obtain ⟨j, hj, rfl⟩ := hnode
    by_cases hjZ : h j ∈ Z
    · obtain ⟨i', z', hwz⟩ := (hwall j hj hjZ).1
      have he' := hwz.self_of_nhds (by simp)
      rw [hax, sub_self, sub_zero] at he'
      refine hne (congrArg p (hinj j hj k hk ?_))
      rw [← hHe, he', hcol, Profile.saturate_of_abs_le]
      rcases hjZ with e | e | (e : h j = 1) <;> norm_num [e]
    · exact (hlevel j hj hjZ).2 i ⟨(z, _), hHe ▸ hkZ, he.symm⟩
  -- product coordinates at the levels
  have hlev : ∀ k, k ≤ n → h k ∉ Z → ∃ (Q : ℝ × ℝ → S.Surface) (δ : ℝ), 0 < δ ∧
      ∀ v, |v - p k| ≤ δ → ∀ᶠ y in 𝓝 (point 0 0 v),
        L y = S.tube (Q (y.1 0, y.1 1), p k - y.1 2) := fun k hk hkZ => by
    obtain ⟨Q, hQ⟩ := (hlevel k hk hkZ).1
    obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
      ((hline.tendsto (p k)).eventually hQ.eventually_nhds)
    exact ⟨Q, δ, hδ, fun v hv => hball (by rwa [Metric.mem_closedBall, Real.dist_eq])⟩
  choose Q δ hδ hQ using hlev
  -- the half-width of the affine strips
  have hη' : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ k ∈ Finset.range (n + 1),
      (∀ hk hkZ, s * η ≤ δ k hk hkZ) ∧
        ∀ t, |t - -h k| ≤ η → ψ t = p k + s * (t - -h k) := by
    refine (Finset.eventually_all _).2 fun k hk => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    refine Eventually.and ?_ ?_
    · by_cases hkZ : h k ∉ Z
      · refine ((((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (mul_zero s)).eventually
          (eventually_le_nhds (hδ k hk hkZ))).filter_mono nhdsWithin_le_nhds).mono ?_
        exact fun η hη _ _ => hη
      · exact Eventually.of_forall fun η _ hkZ' => absurd hkZ' hkZ
    · obtain ⟨r, hr, hg⟩ := Metric.eventually_nhds_iff.1 (hψg k hk)
      filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hr)] with η hη t ht
      exact hg (by rw [Real.dist_eq]; exact ht.trans_lt hη)
  obtain ⟨η, hηk, hη⟩ := (hη'.and self_mem_nhdsWithin).exists
  replace hηk : ∀ k ≤ n, (∀ hk hkZ, s * η ≤ δ k hk hkZ) ∧
      ∀ t, |t - -h k| ≤ η → ψ t = p k + s * (t - -h k) := fun k hk =>
    hηk k (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  -- the band avoids the rest of the lane
  set Kv : Set ℝ := Icc A B ∩ ⋂ k, ⋂ (_ : k ≤ n ∧ h k ∉ Z), {v | s * η ≤ |v - p k|}
  have hKc : IsCompact Kv := isCompact_Icc.inter_right (isClosed_iInter fun k =>
    isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop))
  obtain ⟨τ, hτ, hband⟩ := exists_band S
    (hKc.image_of_continuousOn (f := fun v => L (point 0 0 v)) fun v hv =>
      ((hL.smooth v hv.1).self_of_nhds.continuousAt.comp
        hline.continuousAt).continuousWithinAt) (by
      refine disjoint_left.2 ?_
      rintro _ ⟨v, ⟨hv, hvK⟩, rfl⟩
      refine hcar v hv fun k hk hkZ he => ?_
      have := mem_iInter₂.1 hvK k ⟨hk, hkZ⟩
      simp only [mem_ofPred_eq, he, sub_self, abs_zero] at this
      exact (mul_pos hs hη).not_ge this)
  have hbc : IsClosed (S.tube '' (univ ×ˢ Icc (-τ) τ)) :=
    ((isCompact_univ.prod isCompact_Icc).image S.isDecomposingTube.1.continuous).isClosed
  have hinjT := S.isDecomposingTube.2.1.injective
  -- what holds near the segment
  let P : EuclideanHalfSpace 3 → Prop := fun y =>
    (∀ k, k ≤ n → h k ∈ Z → y.1 0 = 0 →
      (h k < H (L y) ↔ y.1 2 < p k) ∧ (H (L y) = h k ↔ y.1 2 = p k)) ∧
    (∀ k hk hkZ, |y.1 2 - p k| < s * η →
      L y = S.tube (Q k hk hkZ (y.1 0, y.1 1), p k - y.1 2)) ∧
    (L y ∈ S.tube '' (univ ×ˢ Icc (-τ) τ) → ∃ k ≤ n, h k ∉ Z ∧ |y.1 2 - p k| < s * η) ∧
    (y.1 0 = 0 → L y ∈ (𝓡∂ 3).boundary M)
  have hP : ∀ v ∈ Icc A B, ∀ᶠ y in 𝓝 (point 0 0 v), P y := by
    intro v hv
    refine Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ (hL.boundary v hv)))
    · refine ((Finset.eventually_all (Finset.range (n + 1))).2 fun k hk =>
        show ∀ᶠ y in 𝓝 (point 0 0 v), h k ∈ Z → y.1 0 = 0 →
          (h k < H (L y) ↔ y.1 2 < p k) ∧ (H (L y) = h k ↔ y.1 2 = p k) from ?_).mono
        fun y hy k hk => hy k (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
      rw [Finset.mem_range, Nat.lt_succ_iff] at hk
      by_cases hkZ : h k ∈ Z
      · refine (eventually_side hL hH hcol (hwall k hk hkZ).1 (hpI k hk) ?_ (hzero k hk hkZ)
          hv).mono fun y hy _ => hy
        rcases hkZ with e | e | (e : h k = 1) <;> norm_num [e]
      · exact Eventually.of_forall fun y h => absurd h hkZ
    · refine ((Finset.eventually_all (Finset.range (n + 1))).2 fun k hk =>
        show ∀ᶠ y in 𝓝 (point 0 0 v), ∀ hk hkZ, |y.1 2 - p k| < s * η →
          L y = S.tube (Q k hk hkZ (y.1 0, y.1 1), p k - y.1 2) from ?_).mono
        fun y hy k hk => hy k (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) hk
      rw [Finset.mem_range, Nat.lt_succ_iff] at hk
      by_cases hkZ : h k ∈ Z
      · exact Eventually.of_forall fun y _ h => absurd hkZ h
      by_cases hvk : |v - p k| ≤ δ k hk hkZ
      · exact (hQ k hk hkZ v hvk).mono fun y hy _ _ _ => hy
      · filter_upwards [(((hcoord 2).sub continuous_const).abs.continuousAt).eventually
          (lt_mem_nhds (show δ k hk hkZ < |(point 0 0 v).1 2 - p k| by
            rw [hax]; exact not_le.1 hvk))] with y hy _ _ hy'
        exact absurd (hy'.trans_le ((hηk k hk).1 hk hkZ)) hy.not_gt
    · by_cases hvK : ∃ k ≤ n, h k ∉ Z ∧ |v - p k| < s * η
      · obtain ⟨k, hk, hkZ, hvk⟩ := hvK
        filter_upwards [(((hcoord 2).sub continuous_const).abs.continuousAt).eventually
          (gt_mem_nhds (show |(point 0 0 v).1 2 - p k| < s * η by rwa [hax]))] with y hy _
        exact ⟨k, hk, hkZ, hy⟩
      · push Not at hvK
        have hmem : L (point 0 0 v) ∉ S.tube '' (univ ×ˢ Icc (-τ) τ) := by
          rintro ⟨⟨q, t⟩, ⟨-, ht⟩, he⟩
          exact hband q t (abs_le.2 ht) ⟨v, ⟨hv, mem_iInter₂.2 fun k hk => hvK k hk.1 hk.2⟩,
            he.symm⟩
        filter_upwards [(hL.smooth v hv).self_of_nhds.continuousAt.eventually
          (hbc.isOpen_compl.mem_nhds hmem)] with y hy h
        exact absurd h hy
  obtain ⟨ε, hε, -, hemb, hsm, hbij, hPx⟩ := hL.exists_chart hψ hψ' hψr hP
  -- the width
  set F : Finset ℝ := (Finset.range (n + 1)).image h
  have hF : ∀ c, c ∈ F ↔ ∃ k ≤ n, h k = c := fun c => by
    simp [F]
  have hwid : ∀ᶠ d in 𝓝[>] (0 : ℝ), d < w ∧ 2 * d < η ∧ s * d < 1 ∧ 2 * (s * d) < τ ∧
      ∀ a ∈ F, ∀ b ∈ F, a ≠ b → 4 * d * 2 < |a - b| := by
    refine nhdsWithin_le_nhds ?_
    have hlt : ∀ {f : ℝ → ℝ} {r : ℝ}, Continuous f → f 0 < r → ∀ᶠ d in 𝓝 (0 : ℝ), f d < r :=
      fun hf hr => hf.continuousAt.eventually (gt_mem_nhds hr)
    refine (hlt continuous_id hw).and ((hlt (by fun_prop) (by simpa using hη)).and
      ((hlt (by fun_prop) (by simp)).and ((hlt (by fun_prop) (by simpa using hτ)).and ?_)))
    refine (Finset.eventually_all _).2 fun a _ => (Finset.eventually_all _).2 fun b _ => ?_
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ h => absurd hab h
    · exact (hlt (by fun_prop) (by simpa using sub_ne_zero.2 hab)).mono fun _ h _ => h
  obtain ⟨d, ⟨hdw, hdη, hd1, hdτ, hsep⟩, hd⟩ := (hwid.and self_mem_nhdsWithin).exists
  have hκ : s * d ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos hs hd, hd1.le⟩
  -- the chart
  set flip : EuclideanHalfSpace 3 → EuclideanHalfSpace 3 := fun x =>
    point (x.1 0) (x.1 1) (-x.1 2) with hflip
  have hfl : ∀ x, (flip x).1 = !₂[x.1 0, x.1 1, -x.1 2] := fun x => by
    rw [hflip, val_point, max_eq_left x.2]
  have hflflip : ∀ x, flip (flip x) = x := fun x => by
    refine Subtype.ext ?_
    rw [hfl, hfl]
    ext i
    fin_cases i <;> simp
  have hfls : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ flip := by
    have hp3 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => !₂[y 0, y 1, -y 2] := by
      refine (PiLp.contDiff_toLp).comp (contDiff_pi.2 fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
    have := Manifold.HalfSpace.contMDiff_symm_comp (hp3.contMDiff.comp (𝓡∂ 3).contMDiff)
      fun x : EuclideanHalfSpace 3 => by simpa using x.2
    refine this.congr fun x => Subtype.ext ?_
    rw [hfl]
    exact (Manifold.HalfSpace.val_symm (by simpa using x.2)).symm
  let Φ : EuclideanHalfSpace 3 ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ EuclideanHalfSpace 3 :=
    ⟨⟨flip, flip, hflflip, hflflip⟩, hfls, hfls⟩
  set sq : EuclideanHalfSpace 3 → EuclideanHalfSpace 3 := fun x => squash ε ψ (flip x)
  set chart : EuclideanHalfSpace 3 → M := fun x => L (sq x)
  have hsq : ∀ x, (sq x).1 = !₂[ε * Real.arctan (x.1 0), ε * Real.arctan (x.1 1), ψ (-x.1 2)] :=
    fun x => by
      rw [val_squash hε.le]
      simp [hfl]
  have hchart : Topology.IsOpenEmbedding chart :=
    hemb.comp Φ.toHomeomorph.isOpenEmbedding
  have hchs : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ chart := hsm.comp hfls
  have hchd : ∀ x, Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) chart x) := fun x => by
    rw [show chart = (L ∘ squash ε ψ) ∘ Φ from rfl, mfderiv_comp x
      ((hsm _).mdifferentiableAt (by simp)) (Φ.mdifferentiable (by simp) x)]
    exact (hbij _).comp
      ((Φ.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hchb : ∀ x, x.1 0 = 0 → chart x ∈ (𝓡∂ 3).boundary M := fun x hx => by
    have hy0 : (sq x).1 0 = 0 := by simp [hsq, hx]
    exact (hPx (flip x)).2.2.2 hy0
  have hint : ∀ x, chart x ∈ (𝓡∂ 3).boundary M → x.1 0 = 0 := fun x hb => by
    by_contra hx
    obtain ⟨Ψ, hxΨ, hΨ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary
      hchs (hchd x) (Eventually.of_forall fun y hy =>
        hchb y (Manifold.HalfSpace.mem_boundary_iff.1 hy))
    have : (𝓡∂ 3).IsInteriorPoint (chart x) :=
      (IsLocalDiffeomorphAt.isInteriorPoint_iff (n := ∞) (by simp)
        (⟨Ψ, hxΨ, hΨ⟩ : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ chart x)).1
        (Manifold.HalfSpace.mem_interior_iff.2 (lt_of_le_of_ne x.2 (Ne.symm hx)))
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 this hb
  -- the height of the chart against `-1`, `0` and `1`
  have hside : ∀ x, x.1 0 = 0 → ∀ c ∈ Z, (c < H (chart x) ↔ c < x.1 2) ∧
      (H (chart x) = c ↔ x.1 2 = c) := by
    intro x hx c hc
    obtain ⟨k, hk, rfl⟩ := hstrata c hc
    obtain ⟨h₁, h₂⟩ := (hPx (flip x)).1 k hk hc (show (sq x).1 0 = 0 by simp [hsq, hx])
    have e2 : (sq x).1 2 = ψ (-x.1 2) := by simp [hsq]
    rw [show squash ε ψ (flip x) = sq x from rfl, e2, ← hψk k hk] at h₁ h₂
    exact ⟨h₁.trans (hψm.lt_iff_lt.trans neg_lt_neg_iff),
      h₂.trans (hψm.injective.eq_iff.trans neg_inj)⟩
  have hle : ∀ x, x.1 0 = 0 → ∀ c ∈ Z, (c ≤ H (chart x) ↔ c ≤ x.1 2) ∧
      (H (chart x) ≤ c ↔ x.1 2 ≤ c) := fun x hx c hc => by
    obtain ⟨h₁, h₂⟩ := hside x hx c hc
    exact ⟨by rw [le_iff_lt_or_eq, le_iff_lt_or_eq, h₁, eq_comm, h₂, eq_comm],
      by rw [← not_lt, ← not_lt (a := c), h₁]⟩
  -- the levels
  have hnear : ∀ x k (hk : k ≤ n) (hkZ : h k ∉ Z), |x.1 2 - h k| ≤ 2 * d → chart x =
      S.tube (Q k hk hkZ (ε * Real.arctan (x.1 0), ε * Real.arctan (x.1 1)),
        s * (x.1 2 - h k)) := by
    intro x k hk hkZ hx
    have e2 : (sq x).1 2 = p k + s * (-x.1 2 - -h k) := by
      rw [← (hηk k hk).2 _ (by
        rw [show -x.1 2 - -h k = -(x.1 2 - h k) by ring, abs_neg]
        linarith)]
      simp [hsq]
    have hlt : |(sq x).1 2 - p k| < s * η := by
      rw [e2, add_sub_cancel_left, abs_mul, abs_of_pos hs,
        show -x.1 2 - -h k = -(x.1 2 - h k) by ring, abs_neg]
      exact mul_lt_mul_of_pos_left (hx.trans_lt hdη) hs
    have := (hPx (flip x)).2.1 k hk hkZ hlt
    show L (sq x) = _
    rw [show sq x = squash ε ψ (flip x) from rfl, this, show squash ε ψ (flip x) = sq x from rfl,
      e2]
    simp only [hsq]
    congr 2
    simp
    ring
  have hfar : ∀ x q t, |t| < 2 → chart x = S.tube (q, s * d * t) → ∃ k, ∃ (hk : k ≤ n)
      (hkZ : h k ∉ Z), x.1 2 = h k + d * t ∧
        q = Q k hk hkZ (ε * Real.arctan (x.1 0), ε * Real.arctan (x.1 1)) := by
    intro x q t ht he
    obtain ⟨k, hk, hkZ, hlt⟩ := (hPx (flip x)).2.2.1 ⟨(q, s * d * t), ⟨mem_univ q, abs_le.1 (by
      rw [abs_mul, abs_of_pos hκ.1]
      exact (mul_le_mul_of_nonneg_left ht.le hκ.1.le).trans (by linarith))⟩, he.symm⟩
    have := (hPx (flip x)).2.1 k hk hkZ hlt
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hinjT ((he.symm.trans this :
      S.tube (q, s * d * t) = S.tube _)))
    refine ⟨k, hk, hkZ, ?_, by
      rw [show squash ε ψ (flip x) = sq x from rfl] at e1
      simpa [hsq] using e1⟩
    simp only at e2
    rw [show squash ε ψ (flip x) = sq x from rfl] at e2
    have hdt : |d * t| ≤ η := by
      rw [abs_mul, abs_of_pos hd]
      exact (mul_le_mul_of_nonneg_left ht.le hd.le).trans (by linarith)
    have e3 : ψ (-x.1 2) = ψ (-(h k + d * t)) := by
      rw [(hηk k hk).2 (-(h k + d * t)) (by
        rw [show -(h k + d * t) - -h k = -(d * t) by ring, abs_neg]
        exact hdt)]
      simp [hsq] at e2
      linear_combination e2
    exact neg_inj.1 (hψm.injective e3)
  have hsub : ∀ {q}, q ∈ γ.rPlus ∪ γ.rMinus ∪ γ.annuli → q ∈ (𝓡∂ 3).boundary M := by
    rintro q ((hm | hm) | hm)
    · exact γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl hm)))
    · exact γ.boundary_eq.superset (Or.inl (Or.inl (Or.inr hm)))
    · obtain ⟨i, a, -, rfl⟩ := mem_iUnion.1 hm
      exact γ.collar_subset i (mem_range_self a)
  have hZ : (-1 : ℝ) ∈ Z ∧ (0 : ℝ) ∈ Z ∧ (1 : ℝ) ∈ Z := by simp [Z]
  have hplus : ∀ x, chart x ∈ γ.rPlus ↔ x.1 0 = 0 ∧ 1 ≤ x.1 2 := fun x => by
    refine ⟨fun hm => ?_, fun ⟨h0, h1⟩ => (hparts _ (hchb x h0)).1.2 ((hle x h0 1 hZ.2.2).1.2 h1)⟩
    have hb := hsub (Or.inl (Or.inl hm))
    exact ⟨hint x hb, (hle x (hint x hb) 1 hZ.2.2).1.1 ((hparts _ hb).1.1 hm)⟩
  have hminus : ∀ x, chart x ∈ γ.rMinus ↔ x.1 0 = 0 ∧ x.1 2 ≤ -1 := fun x => by
    refine ⟨fun hm => ?_, fun ⟨h0, h1⟩ => (hparts _ (hchb x h0)).2.1.2 ((hle x h0 _ hZ.1).2.2 h1)⟩
    have hb := hsub (Or.inl (Or.inr hm))
    exact ⟨hint x hb, (hle x (hint x hb) _ hZ.1).2.1 ((hparts _ hb).2.1.1 hm)⟩
  have hann : ∀ x, chart x ∈ γ.annuli ↔ x.1 0 = 0 ∧ |x.1 2| ≤ 1 := fun x => by
    refine ⟨fun hm => ?_, fun ⟨h0, h1⟩ => (hparts _ (hchb x h0)).2.2.1.2 (abs_le.2
      ⟨(hle x h0 _ hZ.1).1.2 (abs_le.1 h1).1, (hle x h0 _ hZ.2.2).2.2 (abs_le.1 h1).2⟩)⟩
    have hb := hsub (Or.inr hm)
    have h1 := abs_le.1 ((hparts _ hb).2.2.1.1 hm)
    exact ⟨hint x hb, abs_le.2 ⟨(hle x (hint x hb) _ hZ.1).1.1 h1.1,
      (hle x (hint x hb) _ hZ.2.2).2.1 h1.2⟩⟩
  have hsut : ∀ x, (∃ i z, γ.suture i z = chart x) ↔ x.1 0 = 0 ∧ x.1 2 = 0 := fun x => by
    constructor
    · rintro ⟨i, z, he⟩
      have hb : chart x ∈ (𝓡∂ 3).boundary M := he ▸ γ.collar_subset i (mem_range_self _)
      refine ⟨hint x hb, (hside x (hint x hb) 0 hZ.2.1).2.1 ?_⟩
      rw [← he]
      exact (hcol i (z, 0)).trans (Profile.saturate_of_abs_le (by norm_num))
    · rintro ⟨h0, h1⟩
      have hH0 := (hside x h0 0 hZ.2.1).2.2 h1
      obtain ⟨i, z, he⟩ := (hparts _ (hchb x h0)).2.2.2 (hH0 ▸ hZ.2.1)
      exact ⟨i, z, by rw [he, hH0]; rfl⟩
  have hlevels : ∀ x, chart x ∈ S.carrier ↔ ∃ k ≤ n, h k ∉ Z ∧ x.1 2 = h k := fun x => by
    constructor
    · rintro ⟨⟨q, t⟩, (rfl : t = 0), he⟩
      obtain ⟨k, hk, hkZ, hxk, -⟩ := hfar x q 0 (by norm_num) (by rw [mul_zero]; exact he.symm)
      exact ⟨k, hk, hkZ, by simpa using hxk⟩
    · rintro ⟨k, hk, hkZ, hxk⟩
      rw [hnear x k hk hkZ (by rw [hxk, sub_self, abs_zero]; linarith), hxk, sub_self, mul_zero]
      exact mem_image_of_mem S.tube rfl
  have heq : ∀ q x t, |t| < 2 → chart x = S.tube (q, s * d * 0) →
      S.tube (q, s * d * t) = chart (raise x (d * t)) := fun q x t ht hx => by
    obtain ⟨k, hk, hkZ, hxk, rfl⟩ := hfar x q 0 (by norm_num) hx
    have e : ∀ j, (raise x (d * t)).1 j = ![x.1 0, x.1 1, x.1 2 + d * t] j := fun j => by
      rw [raise, val_point, max_eq_left x.2]
    rw [hnear _ k hk hkZ (by
      rw [e, show (![x.1 0, x.1 1, x.1 2 + d * t] : Fin 3 → ℝ) 2 - h k = d * t by simp [hxk],
        abs_mul, abs_of_pos hd]
      nlinarith [abs_nonneg t])]
    simp only [e]
    congr 2
    simp [hxk, mul_assoc]
  refine ⟨s * d, hκ,
    { chart := chart
      isOpenEmbedding := hchart
      contMDiff := hchs
      bijective_mfderiv := hchd
      levels := F.filter (· ∉ Z)
      width := d
      margin := 2
      width_pos := hd
      one_lt_margin := one_lt_two
      abs_level_le := fun c hc => by
        obtain ⟨k, hk, rfl⟩ := (hF c).1 (Finset.mem_filter.1 hc).1
        exact hh3 k hk
      separated := fun a ha b hb hne =>
        hsep a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 hne
      separated_strata := fun c hc b hb => hsep c (Finset.mem_filter.1 hc).1 b
        ((hF b).2 (hstrata b hb)) fun e => (Finset.mem_filter.1 hc).2 (e ▸ hb)
      mem_rPlus_iff := hplus
      mem_rMinus_iff := hminus
      mem_annuli_iff := hann
      mem_suture_iff := hsut
      mem_carrier_iff := fun x => ?_
      tube_mem_iff := fun q t ht => ⟨?_, ?_⟩
      tube_eq := fun q x t ht hx => heq q x t ht hx }, ?_, hdw.le, ?_⟩
  · rw [S.carrier_shrink hT hκ, hlevels, Finset.mem_filter, hF]
    exact ⟨fun ⟨k, hk, hkZ, e⟩ => ⟨⟨k, hk, e.symm⟩, e ▸ hkZ⟩,
      fun ⟨⟨k, hk, e⟩, hxZ⟩ => ⟨k, hk, e ▸ hxZ, e.symm⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨k, hk, hkZ, -, rfl⟩ := hfar x q t ht hx
    refine ⟨point (x.1 0) (x.1 1) (h k), ?_⟩
    show chart _ = S.tube (_, s * d * 0)
    rw [hnear _ k hk hkZ (by simpa using hd.le)]
    simp [max_eq_left x.2]
  · rintro ⟨x, hx⟩
    exact ⟨_, (heq q x t ht hx).symm⟩
  · ext c
    simp only [Finset.coe_filter, Set.mem_sdiff, mem_image, mem_Iic, mem_ofPred_eq, hF]
  intro k hk x y hy hyk
  have hy' : chart y = S.tube (x.1, s * d * 0) := hy
  have hb : chart y ∈ (𝓡∂ 3).boundary M := hy' ▸ tube_mem_boundary S x _
  obtain ⟨j, hj, hjZ, hyj⟩ := (hlevels y).1 (by
    rw [hy', mul_zero]
    exact mem_image_of_mem S.tube rfl)
  have hkZ : h k ∉ Z := hyk ▸ hyj ▸ hjZ
  set S' := S.shrink hT hκ
  have hpc : Continuous fun u : ℝ => chart (point 0 u (h k)) :=
    hchart.continuous.comp
      (continuous_point.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
  have hrange : range (fun u : ℝ => chart (point 0 u (h k))) ⊆ range (curvePoint S') := by
    rintro _ ⟨u, rfl⟩
    rw [range_curvePoint, S.carrier_shrink hT hκ]
    exact ⟨(hlevels _).2 ⟨k, hk, hkZ, by simp⟩, hchb _ (by simp)⟩
  have hL0 : chart (point 0 0 (h k)) = L (point 0 0 (p k)) := by
    refine congrArg L (Subtype.ext ?_)
    rw [hsq]
    simp [hψk k hk]
  obtain ⟨x', hx'⟩ := hrange ⟨0, rfl⟩
  refine hL0 ▸ ⟨x', ?_, hx'⟩
  have hcon : IsPreconnected (curvePoint S' ⁻¹' range fun u : ℝ => chart (point 0 u (h k))) := by
    rw [← (isEmbedding_curvePoint S').isInducing.isPreconnected_image,
      image_preimage_eq_of_subset hrange]
    exact isPreconnected_range hpc
  refine hcon.subset_connectedComponent ?_ (show x' ∈ _ from ⟨0, hx'.symm⟩)
  refine ⟨y.1 1, (congrArg chart ?_).trans hy⟩
  refine Eq.trans ?_ (point_coords y)
  rw [hint y hb, hyk]

end Sutured.GoodSurface
