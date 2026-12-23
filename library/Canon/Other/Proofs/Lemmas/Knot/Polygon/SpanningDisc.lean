import Canon.Other.Proofs.Lemmas.Knot.Polygon.EdgeCycle
import Canon.Other.Proofs.Lemmas.Knot.Polygon.Straighten
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Refine
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Rings
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Secant
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# An unknotted polygon spans a disc

If the small smoothings of an embedded polygon are unknots, a refinement of the polygon with the
same points spans an embedded disc of triangles. The round disc, triangulated finely, is carried
to the smoothed polygon by the secant map of the inverse of an isotopy, and a piecewise affine
map straightens the rounded corners. Splitting edges then removes the chords between rim vertices
and gives every triangle a vertex off the rim.

## Main results

* `Canon.Knot.exists_map_circle`
* `Canon.Polygon.IsEmbedded.exists_spanningDisc`
-/

noncomputable section

open Set Filter Topology

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The round circle, parametrised by turns. -/
private abbrev circ : ℝ → E := Link.unitCircleAt 0

/-- An unknot is the image of the round circle under a continuously differentiable map of space
with such an inverse. -/
theorem Knot.exists_map_circle {K : Knot} (h : K.1.IsUnknot) :
    ∃ (Φ Ψ : E → E) (σ : CircleReparam), ContDiff ℝ 1 Φ ∧ ContDiff ℝ 1 Ψ ∧
      Function.LeftInverse Ψ Φ ∧ ∀ t, K.curve t = Φ (circ (σ.toFun t)) := by
  obtain ⟨r, e, ψ, g, H⟩ := h
  have hF : ContDiff ℝ 1 (ψ.invFun 1) ∧ ContDiff ℝ 1 (ψ.toFun 1) :=
    ⟨(ψ.smooth_inv.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id),
      (ψ.smooth.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)⟩
  let i₀ : Fin K.1.numComponents := ⟨0, Nat.one_pos.trans_eq (K.2 : K.1.numComponents = 1).symm⟩
  have key : ∀ t, (if r i₀ then K.curve (-t) else K.curve t) =
      ψ.invFun 1 (circ ((g i₀).toFun t)) := fun t => by
    have h1 : ψ.toFun 1 (if r i₀ then K.curve (-t) else K.curve t) =
        Link.unitCircleAt ((e i₀ : ℕ) : ℝ) ((g i₀).toFun t) := H i₀ t
    have h0 : (e i₀ : ℕ) = 0 := Nat.lt_one_iff.1 (e i₀).isLt
    rw [h0, Nat.cast_zero] at h1
    rw [← ψ.left_inv 1 (if r i₀ then K.curve (-t) else K.curve t), h1]
  by_cases hr : r i₀ = true
  swap
  · exact ⟨ψ.invFun 1, ψ.toFun 1, g i₀, hF.1, hF.2, ψ.right_inv 1,
      fun t => by simpa [hr] using key t⟩
  -- the reflection that turns the circle round
  let R : E → E := fun z => !₂[z 0, -z 1, z 2]
  have hR : ContDiff ℝ 1 R := contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp [R] <;> fun_prop
  have hRR : ∀ z, R (R z) = z := fun z => by ext j; fin_cases j <;> simp [R]
  have hcirc : ∀ s, R (circ (-s)) = circ s := fun s => by
    ext j; fin_cases j <;> simp [R, Link.unitCircleAt]
  refine ⟨fun z => ψ.invFun 1 (R z), fun z => R (ψ.toFun 1 z), (g i₀).flip, hF.1.comp hR,
    hR.comp hF.2, fun z => by simp [ψ.right_inv, hRR], fun t => ?_⟩
  have h1 := key (-t)
  simp only [hr, if_true, neg_neg] at h1
  rw [h1, ← hcirc ((g i₀).toFun (-t))]
  rfl

namespace Polygon

variable {m : ℕ} {p : ℕ → E}

/-- A polygon whose knots are unknots has a refinement spanning an embedded disc with no chord
between rim vertices, each triangle with a vertex off the rim. -/
theorem IsEmbedded.exists_spanningDisc (he : IsEmbedded m p) {K : Knot}
    (hK : K.type = type p he) (hu : K.1.IsUnknot) :
    ∃ (T : Finset (Finset E)) (n : ℕ) (q : ℕ → E), IsRefinement m p n q ∧
      PLDisc.IsSpanningDisc T id n q ∧
      (∀ e ∈ TriangleSurface.edges T,
        e ⊆ TriangleSurface.vertices (TriangleSurface.boundary T) →
          e ∈ TriangleSurface.boundary T) ∧
      ∀ t ∈ T, ∃ v ∈ t, v ∉ TriangleSurface.vertices (TriangleSurface.boundary T) := by
  classical
  obtain ⟨τ, hτ, hbend⟩ := he.exists_isTimed_bend
  obtain ⟨δ₁, hδ₁, hstraight⟩ := he.exists_straightening hτ hbend
  obtain ⟨δ₀, hδ₀, hknot⟩ := exists_knot_type he hτ
  obtain ⟨δ, hδ1, hδ2, hgap⟩ : ∃ δ, δ ∈ Ioo 0 δ₁ ∧ δ ∈ Ioo 0 δ₀ ∧
      ∀ j ∈ Iio m, δ < τ (j + 1) - τ j := by
    have h1 : ∀ {c : ℝ}, 0 < c → ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 c := fun hc => Ioo_mem_nhdsGT hc
    exact ((h1 hδ₁).and ((h1 hδ₀).and ((finite_Iio m).eventually_all.2 fun j hj =>
      (h1 (sub_pos.2 (hτ.time_lt j hj))).mono fun _ h => h.2))).exists
  set S := curve m p τ (smoothedMax δ)
  set P := curve m p τ (max · 0)
  obtain ⟨K', hK'S, hK't⟩ := hknot δ hδ2
  have hu' : K'.1.IsUnknot := Link.IsIsotopicUnoriented.trans
    (Link.IsIsotopic.isIsotopicUnoriented (Quotient.exact (hK't.trans hK.symm))) hu
  obtain ⟨Φ, Ψ, σ, hΦ, hΨ, hΨΦ, hcurve⟩ := Knot.exists_map_circle hu'
  -- the map expands by a definite factor on the round ball
  obtain ⟨κ, hκ, hexp⟩ : ∃ κ > 0, ∀ a ∈ Metric.closedBall (0 : E) 1,
      ∀ b ∈ Metric.closedBall (0 : E) 1, κ * ‖a - b‖ ≤ ‖Φ a - Φ b‖ := by
    obtain ⟨C, hC⟩ := hΨ.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      ((isCompact_closedBall (0 : E) 1).image hΦ.continuous)
    refine ⟨((C : ℝ) + 1)⁻¹, by positivity, fun a ha b hb => ?_⟩
    have := hC.norm_sub_le (mem_image_of_mem Φ ha) (mem_image_of_mem Φ hb)
    rw [hΨΦ, hΨΦ] at this
    rw [inv_mul_le_iff₀ (by positivity)]
    exact this.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _))
  obtain ⟨h₀, hh₀, hsec⟩ := PLDisc.exists_secant_isEmbedded hΦ
    (isCompact_closedBall (0 : E) 1) hκ hexp
  -- fine nodes containing the times of the rounded corners
  set η := min (1 / 8) (h₀ / (4 * Real.pi))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨ε, hε, hmod⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
      σ.smooth.continuous.continuousOn) η hη
  obtain ⟨G₀, hG₀⟩ := exists_nat_one_div_lt hε
  obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt (half_pos hh₀)
  set D : Finset ℝ := (Finset.range (G₀ + 2)).image (fun i : ℕ => (i : ℝ) / (G₀ + 1)) ∪
    (Finset.range m).biUnion fun j => {τ j, τ j + δ, τ (j + 1) - δ, τ (j + 1)}
  have hD01 : (D : Set ℝ) ⊆ Icc 0 1 := fun x hx => by
    simp only [D, Finset.coe_union, Finset.coe_image, mem_union, mem_image, Finset.mem_coe,
      Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with ⟨i, hi, rfl⟩ | ⟨j, hj, hx⟩
    · refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
      exact_mod_cast Nat.lt_succ_iff.1 hi
    · have := hgap j hj
      have := hτ.time_mem hj.le
      have := hτ.time_mem (j := j + 1) hj
      have := hδ1.1
      rcases hx with rfl | rfl | rfl | rfl <;> constructor <;> linarith
  have hDτ : ∀ j < m, τ j ∈ D ∧ τ j + δ ∈ D ∧ τ (j + 1) - δ ∈ D ∧ τ (j + 1) ∈ D := fun j hj => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, by simp⟩)
  obtain ⟨N, t, ht0, htN, htlt, htmem, htgap⟩ : ∃ (N : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t N = 1 ∧
      (∀ k < N, t k < t (k + 1)) ∧ (∀ k, t k ∈ D) ∧
      ∀ k < N, ∀ s ∈ D, s ≤ t k ∨ t (k + 1) ≤ s := by
    have h0 : (0 : ℝ) ∈ D := hτ.time_zero ▸ (hDτ 0 he.pos).1
    have h1 : (1 : ℝ) ∈ D := by
      have := (hDτ (m - 1) (Nat.sub_lt he.pos one_pos)).2.2.2
      rwa [show m - 1 + 1 = m from Nat.sub_add_cancel (show 1 ≤ m from he.pos),
        hτ.time_last] at this
    have hcard : 0 < D.card := Finset.card_pos.2 ⟨0, h0⟩
    let f : ℕ → Fin D.card := fun k => ⟨min k (D.card - 1), by omega⟩
    let o := D.orderEmbOfFin rfl
    have hsurj : ∀ s ∈ D, ∃ i, o i = s := fun s hs => by
      show s ∈ range o
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 hs
    have hmem : ∀ i, o i ∈ D := Finset.orderEmbOfFin_mem D rfl
    refine ⟨D.card - 1, o ∘ f, ?_, ?_, fun k hk => o.strictMono ?_, fun k => hmem _,
      fun k hk s hs => ?_⟩
    · obtain ⟨i, hi⟩ := hsurj 0 h0
      refine le_antisymm ?_ (hD01 (hmem _)).1
      rw [← hi]
      exact o.monotone (Fin.le_def.2 (by simp [f]))
    · obtain ⟨i, hi⟩ := hsurj 1 h1
      refine le_antisymm (hD01 (hmem _)).2 ?_
      rw [← hi]
      exact o.monotone (Fin.le_def.2 (by simp [f]; omega))
    · simp [f, Fin.lt_def]; omega
    · obtain ⟨i, rfl⟩ := hsurj s hs
      rcases Nat.lt_or_ge k (i : ℕ) with h | h
      · exact .inr (o.monotone (Fin.le_def.2 (by simp [f]; omega)))
      · exact .inl (o.monotone (Fin.le_def.2 (by simp [f]; omega)))
  have htmesh : ∀ k < N, |t (k + 1) - t k| < ε := fun k hk => by
    have h01 := hD01 (htmem k)
    have h01' := hD01 (htmem (k + 1))
    have hG : (0 : ℝ) < (G₀ : ℝ) + 1 := by positivity
    set i := ⌊t k * (G₀ + 1)⌋₊
    have hfl : (i : ℝ) ≤ t k * (G₀ + 1) := Nat.floor_le (by have := h01.1; positivity)
    have hlt : t k * (G₀ + 1) < i + 1 := Nat.lt_floor_add_one _
    have hi : i < G₀ + 1 := by
      have : (i : ℝ) < ((G₀ + 1 : ℕ) : ℝ) := by
        push_cast; nlinarith [htlt k hk, h01'.2]
      exact_mod_cast this
    have hnode : ((i + 1 : ℕ) : ℝ) / (G₀ + 1) ∈ D := Finset.mem_union_left _
      (Finset.mem_image.2 ⟨i + 1, Finset.mem_range.2 (by omega), rfl⟩)
    rw [abs_of_pos (sub_pos.2 (htlt k hk))]
    rcases htgap k hk _ hnode with h | h
    · rw [div_le_iff₀ hG] at h; push_cast at h; linarith
    · refine lt_of_le_of_lt ?_ hG₀
      rw [le_div_iff₀ hG] at h ⊢
      push_cast at h
      nlinarith
  set θ := fun k => σ.toFun (t k)
  have hθη : ∀ k < N, θ (k + 1) - θ k ≤ η := fun k hk => by
    have := hmod _ (hD01 (htmem (k + 1))) _ (hD01 (htmem k))
      (by rw [Real.dist_eq]; exact htmesh k hk)
    rw [Real.dist_eq] at this
    exact ((le_abs_self _).trans_lt this).le
  have hpart : PLDisc.IsPartition N θ := ⟨fun k hk => σ.strictMono (htlt k hk),
    by simp only [θ, htN, ht0]; simpa using σ.map_add_one 0,
    fun k hk => (hθη k hk).trans (min_le_left _ _)⟩
  -- the disc on the smoothed polygon
  obtain ⟨T₀, hT₀, hin, hcov, hfat⟩ := hpart.exists_fine hθη M₀.succ_pos
  have hball : convexHull ℝ ((fun k => circ (θ k)) '' Iio N ∪ {0}) ⊆
      Metric.closedBall (0 : E) 1 := by
    refine convexHull_min (union_subset (image_subset_iff.2 fun k _ => ?_) ?_)
      (convex_closedBall _ _)
    · simp [PLDisc.norm_unitCircleAt]
    · simp
  have hsmall : 1 / ((M₀ + 1 : ℕ) : ℝ) + 2 * Real.pi * η ≤ h₀ := by
    have : 2 * Real.pi * η ≤ h₀ / 2 := by
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq ?_
      field_simp
      ring
    push_cast
    linarith
  have hΦT : PLDisc.IsEmbedded T₀ Φ := hsec T₀ _ hT₀.toIsEmbedded (convex_convexHull ℝ _) hball hin
    hcov fun s hs => by
      obtain ⟨x, y, z, rfl, hy, hz, hang⟩ := hfat s hs
      exact ⟨x, y, z, rfl, hy.trans hsmall, hz.trans hsmall, hang⟩
  set q₀ := fun k => S (t k)
  have hq₀Φ : q₀ = fun k => Φ (circ (θ k)) := funext fun k => by
    simp only [q₀, θ, S, ← hK'S, hcurve]
  have hdisc₀ : PLDisc.IsSpanningDisc T₀ Φ N q₀ := by
    refine ⟨hΦT, hT₀.degree_le, hT₀.connected, hT₀.acyclic, ?_⟩
    have := congrArg (fun A : Set (Set E) => Set.image Φ '' A) hT₀.boundary_image
    simpa [Set.image_image, Set.image_pair, hq₀Φ] using this
  have hN := hpart.eight_le
  have hcycle : PLDisc.IsEdgeCycle T₀ N fun k => circ (θ k) := by
    refine ⟨by omega, hpart.isEmbedded_polygon.closed,
      fun i hi j hj e => hpart.eq_of_circ_eq hi hj e, fun i hi => ?_⟩
    obtain ⟨e, he', hei⟩ := hT₀.boundary_image.ge ⟨i, hi, rfl⟩
    simp only [Set.image_id] at hei
    have : e = {circ (θ i), circ (θ (i + 1))} := Finset.coe_injective (by simpa using hei)
    exact this ▸ TriangleSurface.boundary_subset_edges (Finset.mem_coe.1 he')
  have hq₀ : IsEmbedded N q₀ := hq₀Φ ▸ hcycle.isEmbedded hΦT
  -- straighten the corners
  obtain ⟨G, hG, hGinj, hGmap⟩ := hstraight δ hδ1 D hD01 hDτ
  obtain ⟨T₁, n, q, hq, hdisc, hpts, hedge, -⟩ :=
    (hdisc₀.image hq₀.pos).exists_map hq₀ hG hGinj
  have hseg : ∀ k < N,
      G '' segment ℝ (q₀ k) (q₀ (k + 1)) = segment ℝ (P (t k)) (P (t (k + 1))) := fun k hk => by
    rw [segment_eq_image', segment_eq_image', image_image]
    exact image_congr fun c hc =>
      hGmap _ (htmem k) _ (htmem (k + 1)) (htlt k hk) (htgap k hk) c hc
  have honEdge : ∀ k < N, ∃ i < m, τ i ≤ t k ∧ t (k + 1) ≤ τ (i + 1) := fun k hk => by
    obtain ⟨i, hi, h1, h2⟩ :=
      hτ.exists_time_mem ⟨(hD01 (htmem k)).1, (htlt k hk).trans_le (hD01 (htmem (k + 1))).2⟩
    exact ⟨i, hi, h1, (htgap k hk _ (hDτ i hi).2.2.2).resolve_left h2.not_ge⟩
  have hedge₀ : ∀ k < N, ∃ i < m,
      G '' segment ℝ (q₀ k) (q₀ (k + 1)) ⊆ segment ℝ (p i) (p (i + 1)) := fun k hk => by
    obtain ⟨i, hi, h1, h2⟩ := honEdge k hk
    exact ⟨i, hi, hseg k hk ▸ (hτ.curve_max_chord hi h1 (htlt k hk).le h2).2⟩
  have href : IsRefinement m p n q := by
    refine ⟨hq, fun i hi => ?_, hpts.trans (subset_antisymm ?_ ?_)⟩
    · obtain ⟨k, hk, hik⟩ := hedge i hi
      obtain ⟨j, hj, hkj⟩ := hedge₀ k hk
      exact ⟨j, hj, hik.trans hkj⟩
    · rw [pointSet, image_iUnion₂]
      refine iUnion₂_subset fun k hk => ?_
      obtain ⟨j, hj, hkj⟩ := hedge₀ k hk
      exact hkj.trans
        (subset_biUnion_of_mem (u := fun j => segment ℝ (p j) (p (j + 1))) (mem_Iio.2 hj))
    · refine iUnion₂_subset fun i hi z hz => ?_
      rw [segment_eq_image'] at hz
      obtain ⟨c, hc, rfl⟩ := hz
      dsimp only
      set s := τ i + c * (τ (i + 1) - τ i)
      have hg := sub_pos.2 (hτ.time_lt i hi)
      have hsi : s ∈ Icc (τ i) (τ (i + 1)) := ⟨le_add_of_nonneg_right (mul_nonneg hc.1 hg.le),
        by simp only [s]; nlinarith [hc.2]⟩
      have hz : P s = p i + c • (p (i + 1) - p i) := by
        simp only [P]
        rw [hτ.curve_max_eq_of_mem_Icc hi hsi, velocity_of_lt hi, smul_smul]
        congr 2
        simp only [s]
        field_simp
        ring
      have hs01 : s ∈ Icc (0 : ℝ) 1 :=
        ⟨(hτ.time_mem (mem_Iio.1 hi).le).1.trans hsi.1, hsi.2.trans (hτ.time_mem hi).2⟩
      have hex : ∃ k, s ≤ t (k + 1) :=
        ⟨N - 1, by rw [Nat.sub_add_cancel (by omega), htN]; exact hs01.2⟩
      obtain ⟨k, hk, hks, hsk⟩ : ∃ k < N, t k ≤ s ∧ s ≤ t (k + 1) := by
        refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
        · have : s ≤ t (N - 1 + 1) := by rw [Nat.sub_add_cancel (by omega), htN]; exact hs01.2
          exact (Nat.find_min' hex this).trans_lt (by omega)
        · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
          · rw [h0, ht0]; exact hs01.1
          · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
            rw [Nat.sub_add_cancel h0] at this
            exact (not_le.1 this).le
      rw [pointSet, image_iUnion₂]
      refine mem_biUnion (mem_Iio.2 hk) ?_
      rw [hseg k hk, segment_eq_image', ← hz]
      obtain ⟨j, hj, h1, h2⟩ := honEdge k hk
      have hd := sub_pos.2 (htlt k hk)
      have hc' : (s - t k) / (t (k + 1) - t k) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.2 hks) hd.le, (div_le_one hd).2 (by linarith)⟩
      refine ⟨_, hc', ?_⟩
      simp only [P]
      rw [← (hτ.curve_max_chord hj h1 (htlt k hk).le h2).1 _ hc', div_mul_cancel₀ _ hd.ne',
        add_sub_cancel]
  obtain ⟨T, n', q', hr, hT, hchord, hoff, -⟩ := hdisc.exists_offRim hq
  exact ⟨T, n', q', href.trans hr, hT, hchord, hoff⟩

end Polygon

end Canon
