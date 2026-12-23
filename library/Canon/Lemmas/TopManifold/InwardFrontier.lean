/-
The frontier of a closed set with an inward direction is locally flat.
-/
import Canon.Lemmas.TopManifold.FullDimensionClopen
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Frontiers of sets with an inward direction are locally flat

A vector `u` points into a set `W` at the point `p` when all points of `W` near `p` move into the
interior of `W` as soon as they move in the direction `u`.  If `W` is closed, then its frontier is
near `p` the graph of a continuous function over a hyperplane, so it is locally flat.

Products and finite unions of sets into which one direction points have this direction too.  This
applies to unions of boxes with parallel faces.

## Main definitions

* `TopManifold.IsInwardAt W p u`

## Main results

* `TopManifold.IsInwardAt.hasFlatChartAt_frontier`
* `TopManifold.IsInwardAt.union`, `TopManifold.IsInwardAt.prod`, `TopManifold.IsInwardAt.reProdIm`,
  `TopManifold.isInwardAt_Icc`
-/

open Set Topology Filter Module

namespace TopManifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The vector `u` points into the set `W` at the point `p`: points of `W` near `p` that move a
little in the direction `u` are interior points of `W`. -/
def IsInwardAt (W : Set E) (p u : E) : Prop :=
  ∀ᶠ x : E × ℝ in 𝓝 p ×ˢ 𝓝[>] 0, x.1 ∈ W → x.1 + x.2 • u ∈ interior W

/-- A direction that points into two sets points into their union. -/
theorem IsInwardAt.union {V W : Set E} {p u : E} (hV : IsInwardAt V p u) (hW : IsInwardAt W p u) :
    IsInwardAt (V ∪ W) p u := by
  filter_upwards [hV, hW] with x h1 h2
  rintro (h | h)
  · exact interior_mono subset_union_left (h1 h)
  · exact interior_mono subset_union_right (h2 h)

/-- Directions that point into two sets give one that points into their product. -/
theorem IsInwardAt.prod {V : Set E} {W : Set F} {p u : E} {q v : F} (hV : IsInwardAt V p u)
    (hW : IsInwardAt W q v) : IsInwardAt (V ×ˢ W) (p, q) (u, v) := by
  have h1 : Tendsto (fun x : (E × F) × ℝ => (x.1.1, x.2)) (𝓝 (p, q) ×ˢ 𝓝[>] 0)
      (𝓝 p ×ˢ 𝓝[>] 0) :=
    ((continuous_fst.tendsto _).comp tendsto_fst).prodMk tendsto_snd
  have h2 : Tendsto (fun x : (E × F) × ℝ => (x.1.2, x.2)) (𝓝 (p, q) ×ˢ 𝓝[>] 0)
      (𝓝 q ×ˢ 𝓝[>] 0) :=
    ((continuous_snd.tendsto _).comp tendsto_fst).prodMk tendsto_snd
  filter_upwards [h1.eventually hV, h2.eventually hW] with x h3 h4 hx
  rw [interior_prod_eq]
  exact ⟨h3 hx.1, h4 hx.2⟩

/-- Directions that point into two sets of real numbers give one that points into the set of the
complex numbers with real part in the first one and imaginary part in the second one. -/
theorem IsInwardAt.reProdIm {V W : Set ℝ} {z w : ℂ} (hV : IsInwardAt V z.re w.re)
    (hW : IsInwardAt W z.im w.im) : IsInwardAt (V ×ℂ W) z w := by
  have h1 : Tendsto (fun x : ℂ × ℝ => (x.1.re, x.2)) (𝓝 z ×ˢ 𝓝[>] 0) (𝓝 z.re ×ˢ 𝓝[>] 0) :=
    ((Complex.continuous_re.tendsto _).comp tendsto_fst).prodMk tendsto_snd
  have h2 : Tendsto (fun x : ℂ × ℝ => (x.1.im, x.2)) (𝓝 z ×ˢ 𝓝[>] 0) (𝓝 z.im ×ˢ 𝓝[>] 0) :=
    ((Complex.continuous_im.tendsto _).comp tendsto_fst).prodMk tendsto_snd
  filter_upwards [h1.eventually hV, h2.eventually hW] with x h3 h4 hx
  rw [Complex.interior_reProdIm]
  exact ⟨by simpa using h3 hx.1, by simpa using h4 hx.2⟩

/-- Every direction points into the whole space. -/
theorem isInwardAt_univ (p u : E) : IsInwardAt univ p u := by
  simp [IsInwardAt]

/-- A direction points into a set of real numbers at a point off it. -/
theorem isInwardAt_of_notMem {W : Set E} (hW : IsClosed W) {p : E} (hp : p ∉ W) (u : E) :
    IsInwardAt W p u := by
  have h : ∀ᶠ q in 𝓝 p, q ∉ W := hW.isOpen_compl.mem_nhds hp
  filter_upwards [h.prod_inl _] with x hx hx'
  exact absurd hx' hx

/-- Every direction points into a set at an interior point. -/
theorem isInwardAt_of_mem_interior {W : Set E} {p : E} (hp : p ∈ interior W) (u : E) :
    IsInwardAt W p u := by
  have h : Tendsto (fun x : E × ℝ => x.1 + x.2 • u) (𝓝 p ×ˢ 𝓝[>] 0) (𝓝 p) := by
    have : Tendsto (fun x : E × ℝ => x.1 + x.2 • u) (𝓝 (p, 0)) (𝓝 (p + (0 : ℝ) • u)) :=
      (by fun_prop : Continuous fun x : E × ℝ => x.1 + x.2 • u).tendsto _
    rw [zero_smul, add_zero, nhds_prod_eq] at this
    exact this.mono_left (prod_mono_right _ nhdsWithin_le_nhds)
  filter_upwards [h (isOpen_interior.mem_nhds hp)] with x hx _
  exact hx

/-- A direction that points into two sets points into their intersection. -/
theorem IsInwardAt.inter {V W : Set E} {p u : E} (hV : IsInwardAt V p u) (hW : IsInwardAt W p u) :
    IsInwardAt (V ∩ W) p u := by
  filter_upwards [hV, hW] with x h1 h2 hx
  rw [interior_inter]
  exact ⟨h1 hx.1, h2 hx.2⟩

/-- The directions that point into an upper half-line. -/
theorem isInwardAt_Ici {a x u : ℝ} (h : x = a → 0 < u) : IsInwardAt (Ici a) x u := by
  rcases lt_trichotomy x a with hx | rfl | hx
  · exact isInwardAt_of_notMem isClosed_Ici (not_le.2 hx) u
  · have h0 : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := eventually_mem_nhdsWithin
    filter_upwards [h0.prod_inr _] with y hy hy'
    have h1 : x ≤ y.1 := hy'
    have h2 : 0 < y.2 * u := mul_pos hy (h rfl)
    rw [interior_Ici, mem_Ioi, smul_eq_mul]
    linarith
  · exact isInwardAt_of_mem_interior (by rwa [interior_Ici]) u

/-- The directions that point into a lower half-line. -/
theorem isInwardAt_Iic {b x u : ℝ} (h : x = b → u < 0) : IsInwardAt (Iic b) x u := by
  rcases lt_trichotomy x b with hx | rfl | hx
  · exact isInwardAt_of_mem_interior (by rwa [interior_Iic]) u
  · have h0 : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := eventually_mem_nhdsWithin
    filter_upwards [h0.prod_inr _] with y hy hy'
    have h1 : y.1 ≤ x := hy'
    have h2 : y.2 * u < 0 := mul_neg_of_pos_of_neg hy (h rfl)
    rw [interior_Iic, mem_Iio, smul_eq_mul]
    linarith
  · exact isInwardAt_of_notMem isClosed_Iic (not_le.2 hx) u

/-- The directions that point into an interval. -/
theorem isInwardAt_Icc {a b x u : ℝ} (ha : x = a → 0 < u) (hb : x = b → u < 0) :
    IsInwardAt (Icc a b) x u :=
  (isInwardAt_Ici ha).inter (isInwardAt_Iic hb)

/-- Near a point of the frontier at which the direction `u` points into the closed set `W`, every
short segment in the direction `u` enters `W` once, and the place depends continuously on the
segment. -/
theorem IsInwardAt.exists_entry {W : Set E} (hW : IsClosed W) {p u : E} (hu : IsInwardAt W p u)
    (hp : p ∈ frontier W) : ∃ V : Set E, IsOpen V ∧ p ∈ V ∧ ∃ δ > 0, ∃ τ : E → ℝ, τ p = 0 ∧
      ContinuousOn τ V ∧ ∀ y ∈ V, ∀ s ∈ Ioo (-δ) δ, (y + s • u ∈ frontier W ↔ s = τ y) := by
  obtain ⟨P, hP, Q, hQ, h⟩ := eventually_prod_iff.1 hu
  obtain ⟨r, hr, hPr⟩ := Metric.eventually_nhds_iff.1 hP
  obtain ⟨δ₀, hδ₀, hQδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hQ
  have hδ₀ : 0 < δ₀ := hδ₀
  have hkey : ∀ q, dist q p < r → q ∈ W → ∀ s, 0 < s → s < δ₀ → q + s • u ∈ interior W :=
    fun q hq hqW s hs hs' => h (hPr hq) (hQδ ⟨hs, hs'⟩) hqW
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ > 0, 2 * δ < δ₀ ∧ δ * ‖u‖ < r / 2 := by
    refine ⟨min (δ₀ / 4) (r / (4 * (‖u‖ + 1))), by positivity, ?_, ?_⟩
    · linarith [min_le_left (δ₀ / 4) (r / (4 * (‖u‖ + 1)))]
    · have h1 : min (δ₀ / 4) (r / (4 * (‖u‖ + 1))) * (‖u‖ + 1) ≤ r / 4 := by
        refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
        rw [← div_div, div_mul_cancel₀ _ (by positivity)]
      have h2 : 0 < min (δ₀ / 4) (r / (4 * (‖u‖ + 1))) := by positivity
      nlinarith
  have hmove : ∀ y, dist y p < r / 2 → ∀ s ∈ Icc (-δ) δ, dist (y + s • u) p < r := by
    intro y hy s hs
    have h1 : dist (y + s • u) y = |s| * ‖u‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have h2 : |s| * ‖u‖ ≤ δ * ‖u‖ :=
      mul_le_mul_of_nonneg_right (abs_le.2 hs) (norm_nonneg u)
    linarith [dist_triangle (y + s • u) y p]
  have hup : ∀ y, dist y p < r / 2 → ∀ s ∈ Icc (-δ) δ, ∀ s' ∈ Icc (-δ) δ, s < s' → y + s • u ∈ W →
      y + s' • u ∈ interior W := by
    intro y hy s hs s' hs' hss hyW
    have := hkey _ (hmove y hy s hs) hyW (s' - s) (by linarith) (by linarith [hs.1, hs'.2])
    rwa [add_assoc, ← add_smul, add_sub_cancel] at this
  have hpW : p ∈ W := hW.frontier_subset hp
  have hpi : p ∉ interior W := hp.2
  have hp0 : dist p p < r / 2 := by simpa using hr
  set V : Set E := {y | dist y p < r / 2 ∧ y + (-δ) • u ∉ W ∧ y + δ • u ∈ interior W} with hV
  have hVo : IsOpen V := Metric.isOpen_ball.inter
    ((hW.isOpen_compl.preimage (by fun_prop : Continuous fun y : E => y + (-δ) • u)).inter
      (isOpen_interior.preimage (by fun_prop : Continuous fun y : E => y + δ • u)))
  have hpV : p ∈ V := by
    refine ⟨hp0, fun h => hpi ?_, ?_⟩
    · simpa using hup p hp0 (-δ) ⟨le_rfl, by linarith⟩ 0 ⟨by linarith, hδ.le⟩ (by linarith) h
    · exact hup p hp0 0 ⟨by linarith, hδ.le⟩ δ ⟨by linarith, le_rfl⟩ hδ (by simpa using hpW)
  set A : E → Set ℝ := fun y => {s ∈ Icc (-δ) δ | y + s • u ∈ W} with hA
  have hbdd : ∀ y, BddBelow (A y) := fun y => ⟨-δ, fun s hs => hs.1.1⟩
  have hmem : ∀ y ∈ V, sInf (A y) ∈ A y := fun y hy => by
    refine IsClosed.csInf_mem ?_ ⟨δ, ⟨by linarith, le_rfl⟩, interior_subset hy.2.2⟩ (hbdd y)
    exact isClosed_Icc.inter (hW.preimage (by fun_prop : Continuous fun s : ℝ => y + s • u))
  have hgt : ∀ y ∈ V, -δ < sInf (A y) := fun y hy =>
    lt_of_le_of_ne (hmem y hy).1.1 fun h => hy.2.1 (h ▸ (hmem y hy).2)
  have hiff : ∀ y ∈ V, ∀ s ∈ Icc (-δ) δ, (y + s • u ∈ W ↔ sInf (A y) ≤ s) := by
    intro y hy s hs
    refine ⟨fun h => csInf_le (hbdd y) ⟨hs, h⟩, fun h => ?_⟩
    rcases h.eq_or_lt with h | h
    · exact h ▸ (hmem y hy).2
    · exact interior_subset (hup y hy.1 _ (hmem y hy).1 s hs h (hmem y hy).2)
  have hfr : ∀ y ∈ V, ∀ s ∈ Ioo (-δ) δ, (y + s • u ∈ frontier W ↔ s = sInf (A y)) := by
    intro y hy s hs
    have hs' := Ioo_subset_Icc_self hs
    rw [frontier, hW.closure_eq, Set.mem_sdiff, hiff y hy s hs']
    constructor
    · rintro ⟨h1, h2⟩
      refine (h1.eq_or_lt.resolve_right fun h => h2 ?_).symm
      exact hup y hy.1 _ (hmem y hy).1 s hs' h (hmem y hy).2
    · rintro rfl
      refine ⟨le_rfl, fun h => ?_⟩
      have h1 : ∀ᶠ s in 𝓝 (sInf (A y)), y + s • u ∈ interior W :=
        (by fun_prop : Continuous fun s : ℝ => y + s • u).continuousAt
          (isOpen_interior.mem_nhds h)
      obtain ⟨a, ha, ha'⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
        (Ioo_mem_nhdsLT (hgt y hy))).exists
      have := (hiff y hy a ⟨ha'.1.le, ha'.2.le.trans hs'.2⟩).1 (interior_subset ha)
      linarith [ha'.2]
  refine ⟨V, hVo, hpV, δ, hδ, fun y => sInf (A y), ?_, ?_, hfr⟩
  · exact ((hfr p hpV 0 ⟨by linarith, hδ⟩).1 (by simpa using hp)).symm
  intro y hy
  refine ContinuousAt.continuousWithinAt (tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩)
  · rcases lt_or_ge a (-δ) with h | h
    · filter_upwards [hVo.mem_nhds hy] with x hx
      exact h.trans (hgt x hx)
    · have ha' : a ∈ Icc (-δ) δ := ⟨h, ha.le.trans (hmem y hy).1.2⟩
      have h1 : y + a • u ∉ W := fun h => not_le.2 ha ((hiff y hy a ha').1 h)
      have h2 : Continuous fun x : E => x + a • u := by fun_prop
      filter_upwards [hVo.mem_nhds hy, h2.continuousAt (hW.isOpen_compl.mem_nhds h1)] with x hx hx'
      exact not_le.1 fun h => hx' ((hiff x hx a ha').2 h)
  · rcases lt_or_ge δ b with h | h
    · filter_upwards [hVo.mem_nhds hy] with x hx
      exact (hmem x hx).1.2.trans_lt h
    · obtain ⟨c, hc, hcb⟩ := exists_between hb
      have hc' : c ∈ Icc (-δ) δ := ⟨(hgt y hy).le.trans hc.le, hcb.le.trans h⟩
      have h1 : y + c • u ∈ interior W := hup y hy.1 _ (hmem y hy).1 c hc' hc (hmem y hy).2
      have h2 : Continuous fun x : E => x + c • u := by fun_prop
      filter_upwards [hVo.mem_nhds hy, h2.continuousAt (isOpen_interior.mem_nhds h1)] with x hx hx'
      exact ((hiff x hx c hc').1 (interior_subset hx')).trans_lt hcb

/-- The frontier of a closed set is locally flat at each point at which a direction points into the
set. -/
theorem IsInwardAt.hasFlatChartAt_frontier [FiniteDimensional ℝ E] {k : ℕ}
    (hk : finrank ℝ E = k + 1) {W : Set E} (hW : IsClosed W) {p u : E} (hu : IsInwardAt W p u)
    (hp : p ∈ frontier W) : HasFlatChartAt (k + 1) k (frontier W) p := by
  obtain ⟨V, hVo, hpV, δ, hδ, τ, hτp, hτ, hfr⟩ := hu.exists_entry hW hp
  have hu0 : u ≠ 0 := by
    rintro rfl
    have h1 := (hfr p hpV (δ / 2) ⟨by linarith, by linarith⟩).1 (by simpa using hp)
    linarith
  obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := ℝ) hu0
  have hinv : Function.RightInverse (ContinuousLinearMap.toSpanSingleton ℝ u) f := fun s => by
    simp [hf]
  have hker : finrank ℝ f.ker = finrank ℝ (EuclideanSpace ℝ (Fin k)) := by
    have h1 := (ContinuousLinearEquiv.equivOfRightInverse f _ hinv).toLinearEquiv.finrank_eq
    rw [finrank_prod, finrank_self, hk] at h1
    rw [finrank_euclideanSpace, Fintype.card_fin]
    omega
  let A : f.ker ≃L[ℝ] EuclideanSpace ℝ (Fin k) := ContinuousLinearEquiv.ofFinrankEq hker
  let L : EuclideanSpace ℝ (Fin k) × ℝ ≃ₜ E :=
    ((Homeomorph.prodComm _ _).trans ((Homeomorph.refl ℝ).prodCongr A.symm.toHomeomorph)).trans
      ((ContinuousLinearEquiv.equivOfRightInverse f _ hinv).symm.toHomeomorph.trans
        (Homeomorph.addLeft p))
  have hL : ∀ v s, L (v, s) = L (v, 0) + s • u := fun v s => by
    change p + (s • u + (A.symm v : E)) = p + ((0 : ℝ) • u + (A.symm v : E)) + s • u
    rw [zero_smul, zero_add]
    abel
  have hL0 : L (0, 0) = p := by
    change p + ((0 : ℝ) • u + (A.symm 0 : E)) = p
    simp
  let Y : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin k)) :=
    ⟨{v | L (v, 0) ∈ V}, hVo.preimage (by fun_prop)⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin k)) ∈ Y := by
    change L (0, 0) ∈ V
    rwa [hL0]
  let h : Y → ℝ := fun v => τ (L (v, 0))
  have hh : Continuous h := hτ.comp_continuous (by fun_prop) fun v => v.2
  let e : Y × ℝ ≃ₜ Y × ℝ :=
    { toFun := fun x => (x.1, x.2 + h x.1)
      invFun := fun x => (x.1, x.2 - h x.1)
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hc : IsOpenEmbedding fun x : Y × ℝ => L (x.1, x.2 + h x.1) :=
    L.isOpenEmbedding.comp ((Y.isOpen.isOpenEmbedding_subtypeVal.prodMap .id).comp
      e.isOpenEmbedding)
  have key := hasFlatChartAt_of_bicollar (k := k) hc ⟨0, h0⟩
  have hp' : L (0, 0 + h ⟨0, h0⟩) = p := by
    change L (0, 0 + τ (L (0, 0))) = p
    rw [hL0, hτp, add_zero, hL0]
  rw [hp'] at key
  refine key.of_inter_eq (W := L '' ((Y : Set _) ×ˢ Ioo (-δ) δ))
    (L.isOpenMap _ (Y.isOpen.prod isOpen_Ioo)) ⟨(0, 0), ⟨h0, by linarith, hδ⟩, hL0⟩ ?_
  ext q
  constructor
  · rintro ⟨⟨y, rfl⟩, ⟨v, s⟩, hv, hvs⟩
    refine ⟨?_, (v, s), hv, hvs⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (L.injective hvs)
    dsimp only at hv ⊢
    rw [hL, hfr _ hv.1 _ hv.2, zero_add]
  · rintro ⟨hq, ⟨v, s⟩, hv, rfl⟩
    refine ⟨⟨⟨v, hv.1⟩, ?_⟩, (v, s), hv, rfl⟩
    rw [hL, hfr _ hv.1 _ hv.2] at hq
    exact congrArg (fun a => L (v, a)) ((zero_add _).trans hq.symm)

end TopManifold
