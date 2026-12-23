/-
The double cover of a hypersurface by its sides is a covering with two sheets.
-/
import Canon.Published3.Topology.TransverseCover
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Covering.Basic

/-!
# Sides of a locally flat hypersurface

At each point of a locally flat hypersurface there are exactly two sides, and the points of the
hypersurface with a side form a covering space with two sheets.

## Main results

* `Published3.IsFlatChart.mem_iff`: a flat chart carries a point to the hyperplane exactly when it
  lies on the hypersurface.
* `Published3.isSideAt_iff`: the sides at a point are the upper and the lower side of any flat
  chart.
* `Published3.TransverseCover.isCoveringMap_proj`: the double cover is a covering.
-/

namespace Published3

open Set Topology Filter

variable {M : Type*} [TopologicalSpace M] {k : ℕ} {S : Set M}
  {Φ Ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (k + 1)))}

/-- A vector lies in the coordinate hyperplane when its last coordinate vanishes. -/
theorem mem_coordPlane_succ_iff {y : EuclideanSpace ℝ (Fin (k + 1))} :
    y ∈ TopManifold.coordPlane (k + 1) k ↔ y (Fin.last k) = 0 := by
  refine ⟨fun h => h _ le_rfl, fun h i hi => ?_⟩
  obtain rfl : i = Fin.last k := Fin.ext (le_antisymm (Fin.le_last i) hi)
  exact h

/-- A flat chart carries a point to the model plane exactly when it lies in the subset. -/
theorem IsFlatChart.mem_iff_mem_coordPlane {n l : ℕ}
    {Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (h : IsFlatChart n l S Φ) {x : M}
    (hx : x ∈ Φ.source) : x ∈ S ↔ Φ x ∈ TopManifold.coordPlane n l := by
  constructor
  · intro hS
    have h1 : Φ x ∈ Φ '' (Φ.source ∩ S) := mem_image_of_mem Φ ⟨hx, hS⟩
    rw [h] at h1
    exact h1.2
  · intro hc
    have h1 : Φ x ∈ Φ '' (Φ.source ∩ S) := by
      rw [h]
      exact ⟨Φ.map_source hx, hc⟩
    obtain ⟨y, hy, hxy⟩ := h1
    rw [← Φ.injOn hy.1 hx hxy]
    exact hy.2

/-- A flat chart carries a point to the hyperplane exactly when it lies on the hypersurface. -/
theorem IsFlatChart.mem_iff (h : IsFlatChart (k + 1) k S Φ) {x : M} (hx : x ∈ Φ.source) :
    x ∈ S ↔ Φ x (Fin.last k) = 0 :=
  (h.mem_iff_mem_coordPlane hx).trans mem_coordPlane_succ_iff

/-- The part of the domain of a chart above the hyperplane. -/
def aboveHyperplane (Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (k + 1)))) : Set M :=
  {p | p ∈ Φ.source ∧ 0 < Φ p (Fin.last k)}

/-- The reflection of `ℝᵏ⁺¹` in the coordinate hyperplane. -/
def hyperplaneReflection : EuclideanSpace ℝ (Fin (k + 1)) ≃ₜ EuclideanSpace ℝ (Fin (k + 1)) where
  toFun y := WithLp.toLp 2 fun i => if i = Fin.last k then -y i else y i
  invFun y := WithLp.toLp 2 fun i => if i = Fin.last k then -y i else y i
  left_inv y := by
    ext i
    by_cases h : i = Fin.last k <;> simp [h]
  right_inv y := by
    ext i
    by_cases h : i = Fin.last k <;> simp [h]
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    split_ifs <;> fun_prop
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    split_ifs <;> fun_prop

theorem hyperplaneReflection_apply_last (y : EuclideanSpace ℝ (Fin (k + 1))) :
    hyperplaneReflection y (Fin.last k) = -y (Fin.last k) := by
  simp [hyperplaneReflection]

/-- The chart `Φ` turned upside down. -/
def flipChart (Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (k + 1)))) :
    OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (k + 1))) :=
  Φ.transHomeomorph hyperplaneReflection

theorem flipChart_apply_last (x : M) : flipChart Φ x (Fin.last k) = -Φ x (Fin.last k) :=
  hyperplaneReflection_apply_last _

/-- A chart turned upside down is flat when the chart is. -/
theorem IsFlatChart.flip (h : IsFlatChart (k + 1) k S Φ) :
    IsFlatChart (k + 1) k S (flipChart Φ) := by
  change (hyperplaneReflection ∘ Φ) '' (Φ.source ∩ S) = hyperplaneReflection.symm ⁻¹' Φ.target ∩ _
  rw [image_comp, h]
  ext y
  constructor
  · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rwa [mem_preimage, Homeomorph.symm_apply_apply]
    · rw [mem_coordPlane_succ_iff] at hz' ⊢
      rw [hyperplaneReflection_apply_last, hz', neg_zero]
  · rintro ⟨hy, hy'⟩
    refine ⟨hyperplaneReflection.symm y, ⟨hy, ?_⟩, hyperplaneReflection.apply_symm_apply y⟩
    rw [mem_coordPlane_succ_iff] at hy' ⊢
    have h1 := hyperplaneReflection_apply_last (hyperplaneReflection.symm y)
    rw [hyperplaneReflection.apply_symm_apply, hy'] at h1
    linarith

/-- Each neighbourhood of a point `x` contains a connected set that is a neighbourhood of `x` in the
part above the hyperplane. -/
theorem exists_isPreconnected_mem_upperSide {x : M} (hx : x ∈ Φ.source)
    (h0 : Φ x (Fin.last k) = 0) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ C ⊆ U ∩ aboveHyperplane Φ, C.Nonempty ∧ IsPreconnected C ∧ C ∈ upperSide Φ x := by
  have h1 : Φ.target ∩ Φ.symm ⁻¹' U ∈ 𝓝 (Φ x) := by
    refine inter_mem (Φ.open_target.mem_nhds (Φ.map_source hx)) ?_
    have h2 := Φ.continuousAt_symm (Φ.map_source hx)
    rw [ContinuousAt, Φ.left_inv hx] at h2
    exact h2 hU
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.1 h1
  set H : Set (EuclideanSpace ℝ (Fin (k + 1))) := Metric.ball (Φ x) r ∩ {y | 0 < y (Fin.last k)}
  have hH : H ⊆ Φ.target := fun y hy => (hB hy.1).1
  refine ⟨Φ.symm '' H, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨(hB hy.1).2, Φ.map_target (hH hy), ?_⟩
    rw [Φ.right_inv (hH hy)]
    exact hy.2
  · refine ⟨_, Φ x + EuclideanSpace.single (Fin.last k) (r / 2), ⟨?_, ?_⟩, rfl⟩
    · rw [Metric.mem_ball, dist_self_add_left, PiLp.norm_single, Real.norm_eq_abs,
        abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    · simpa [h0] using hr
  · have hc : Convex ℝ H := (convex_ball _ _).inter
      (convex_halfSpace_gt (f := fun y : EuclideanSpace ℝ (Fin (k + 1)) => y (Fin.last k))
        ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)
    exact hc.isPreconnected.image _ (Φ.continuousOn_symm.mono hH)
  · have hV : Φ.source ∩ Φ ⁻¹' Metric.ball (Φ x) r ∈ 𝓝 x := inter_mem (Φ.open_source.mem_nhds hx)
      ((Φ.continuousAt hx).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨_, hV, ?_⟩
    rintro p ⟨hp, hp'⟩
    exact ⟨Φ p, ⟨hp.2, hp'.2⟩, Φ.left_inv hp.1⟩

/-- The side of a chart at a point of the hyperplane is a proper filter. -/
theorem upperSide_neBot {x : M} (hx : x ∈ Φ.source) (h0 : Φ x (Fin.last k) = 0) :
    (upperSide Φ x).NeBot := by
  refine ⟨fun h => ?_⟩
  have h1 : (∅ : Set M) ∈ upperSide Φ x := by
    rw [h]
    exact mem_bot
  obtain ⟨U, hU, hU'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
  obtain ⟨C, hC, ⟨p, hp⟩, -, -⟩ := exists_isPreconnected_mem_upperSide hx h0 hU
  exact hU' (hC hp)

/-- Near a point of the hypersurface the upper side of one flat chart lies above or below another.
-/
theorem above_mem_upperSide_or (hΦ : IsFlatChart (k + 1) k S Φ) (hΨ : IsFlatChart (k + 1) k S Ψ)
    {x : M} (hxS : x ∈ S) (hx : x ∈ Φ.source) (hx' : x ∈ Ψ.source) :
    aboveHyperplane Ψ ∈ upperSide Φ x ∨ aboveHyperplane (flipChart Ψ) ∈ upperSide Φ x := by
  obtain ⟨C, hC, -, hconn, hmem⟩ := exists_isPreconnected_mem_upperSide hx ((hΦ.mem_iff hx).1 hxS)
    (Ψ.open_source.mem_nhds hx')
  have hne : ∀ p ∈ C, Ψ p (Fin.last k) ≠ 0 := by
    intro p hp h
    have h1 := (hΦ.mem_iff (hC hp).2.1).1 ((hΨ.mem_iff (hC hp).1).2 h)
    exact (hC hp).2.2.ne' h1
  have hcont : ContinuousOn (fun p => Ψ p (Fin.last k)) C :=
    (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last k)).continuous.comp_continuousOn
      (Ψ.continuousOn.mono fun p hp => (hC hp).1)
  by_cases h : ∀ p ∈ C, 0 < Ψ p (Fin.last k)
  · exact Or.inl (mem_of_superset hmem fun p hp => ⟨(hC hp).1, h p hp⟩)
  · push Not at h
    obtain ⟨q, hq, hq0⟩ := h
    refine Or.inr (mem_of_superset hmem fun p hp => ⟨(hC hp).1, ?_⟩)
    rw [flipChart_apply_last]
    by_contra hp0
    have hp1 : 0 ≤ Ψ p (Fin.last k) := by linarith
    obtain ⟨c, hc, hc0⟩ := hconn.intermediate_value hq hp hcont ⟨hq0, hp1⟩
    exact hne c hc hc0

/-- The upper and the lower side of a chart at a point of the hyperplane are different. -/
theorem upperSide_ne_upperSide_flipChart {x : M} (hx : x ∈ Φ.source) (h0 : Φ x (Fin.last k) = 0) :
    upperSide Φ x ≠ upperSide (flipChart Φ) x := by
  intro h
  have h1 : aboveHyperplane (flipChart Φ) ∈ upperSide Φ x := by
    rw [h]
    exact self_mem_nhdsWithin
  have h2 : aboveHyperplane Φ ∈ upperSide Φ x := self_mem_nhdsWithin
  have := upperSide_neBot hx h0
  obtain ⟨p, hp, hp'⟩ := (upperSide Φ x).nonempty_of_mem (inter_mem h1 h2)
  have h3 := hp.2
  rw [flipChart_apply_last] at h3
  linarith [hp'.2]

/-- If near a point the upper side of one flat chart lies above another, then the two upper sides
are the same. -/
theorem upperSide_eq_of_above_mem (hΦ : IsFlatChart (k + 1) k S Φ)
    (hΨ : IsFlatChart (k + 1) k S Ψ) {x : M} (hxS : x ∈ S) (hx : x ∈ Φ.source) (hx' : x ∈ Ψ.source)
    (h : aboveHyperplane Ψ ∈ upperSide Φ x) : upperSide Φ x = upperSide Ψ x := by
  have hle : upperSide Φ x ≤ upperSide Ψ x :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.2 h)
  refine le_antisymm hle (le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_))
  rcases above_mem_upperSide_or hΨ hΦ hxS hx' hx with h1 | h1
  · exact h1
  · exfalso
    have := upperSide_neBot hx ((hΦ.mem_iff hx).1 hxS)
    obtain ⟨p, hp, hp'⟩ := (upperSide Φ x).nonempty_of_mem
      (inter_mem (hle h1) (self_mem_nhdsWithin : aboveHyperplane Φ ∈ upperSide Φ x))
    have h3 := hp.2
    rw [flipChart_apply_last] at h3
    linarith [hp'.2]

/-- The sides of a hypersurface at a point are the upper and the lower side of any flat chart. -/
theorem isSideAt_iff (hΦ : IsFlatChart (k + 1) k S Φ) {x : M} (hxS : x ∈ S) (hx : x ∈ Φ.source)
    {F : Filter M} :
    IsSideAt k S x F ↔ F = upperSide Φ x ∨ F = upperSide (flipChart Φ) x := by
  constructor
  · rintro ⟨Ψ, hΨ, hx', rfl⟩
    rcases above_mem_upperSide_or hΨ hΦ hxS hx' hx with h | h
    · exact Or.inl (upperSide_eq_of_above_mem hΨ hΦ hxS hx' hx h)
    · exact Or.inr (upperSide_eq_of_above_mem hΨ hΦ.flip hxS hx' hx h)
  · rintro (rfl | rfl)
    · exact ⟨Φ, hΦ, hx, rfl⟩
    · exact ⟨_, hΦ.flip, hx, rfl⟩

/-- Two flat charts that have the same upper side at a point have it at all points nearby. -/
theorem eventually_upperSide_eq {x : M} (h : upperSide Φ x = upperSide Ψ x) :
    ∀ᶠ y in 𝓝 x, upperSide Φ y = upperSide Ψ y := by
  have h1 : aboveHyperplane Ψ ∈ upperSide Φ x := by
    rw [h]
    exact self_mem_nhdsWithin
  have h2 : aboveHyperplane Φ ∈ upperSide Ψ x := by
    rw [← h]
    exact self_mem_nhdsWithin
  filter_upwards [eventually_eventually_nhds.2 (eventually_nhdsWithin_iff.1 h1),
    eventually_eventually_nhds.2 (eventually_nhdsWithin_iff.1 h2)] with y hy hy'
  refine le_antisymm (le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_))
    (le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_))
  · exact eventually_nhdsWithin_iff.2 hy
  · exact eventually_nhdsWithin_iff.2 hy'

namespace TransverseCover

/-- A set of points with a side is open when it is open in every sheet. -/
theorem isOpen_iff {U : Set (TransverseCover k S)} : IsOpen U ↔ ∀ Φ, IsOpen (sheet Φ ⁻¹' U) :=
  isOpen_iSup_iff.trans (forall_congr' fun _ => isOpen_coinduced)

/-- The sheet of a flat chart is continuous. -/
theorem continuous_sheet (Φ : {Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (k + 1))) //
    IsFlatChart (k + 1) k S Φ}) : Continuous (sheet Φ) :=
  continuous_iff_coinduced_le.2 (le_iSup (fun Φ => TopologicalSpace.coinduced (sheet Φ) _) Φ)

/-- The projection of the double cover is continuous. -/
theorem continuous_proj : Continuous (proj : TransverseCover k S → S) :=
  continuous_iSup_dom.2 fun _ => continuous_coinduced_dom.2 continuous_subtype_val

/-- The points whose side is the upper side of a given flat chart form an open set. -/
theorem isOpen_range_sheet (Φ : {Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (k + 1))) //
    IsFlatChart (k + 1) k S Φ}) : IsOpen (range (sheet Φ)) := by
  refine isOpen_iff.2 fun Ψ => isOpen_iff_mem_nhds.2 ?_
  rintro y ⟨x, hx⟩
  have h1 : x.1 = y.1 := congrArg proj hx
  have h2 : upperSide Φ.1 x.1 = upperSide Ψ.1 y.1 := congrArg (fun p => p.1.2) hx
  rw [h1] at h2
  have hc : Continuous fun z : {x : S // (x : M) ∈ Ψ.1.source} => (z.1 : M) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hs : (y.1 : M) ∈ Φ.1.source := h1 ▸ x.2
  filter_upwards [hc.continuousAt.eventually (eventually_upperSide_eq h2),
    hc.continuousAt.eventually (Φ.1.open_source.mem_nhds hs)] with z hz hz'
  exact ⟨⟨z.1, hz'⟩, Subtype.ext (Prod.ext rfl hz)⟩

/-- A point over the domain of a flat chart lies in the sheet of this chart exactly when its side is
the upper side of the chart. -/
theorem mem_range_sheet_iff (hΦ : IsFlatChart (k + 1) k S Φ) {p : TransverseCover k S}
    (hp : (proj p : M) ∈ Φ.source) : p ∈ range (sheet ⟨Φ, hΦ⟩) ↔ p.1.2 = upperSide Φ p.1.1 :=
  ⟨fun ⟨_, hx⟩ => hx ▸ rfl, fun h => ⟨⟨p.1.1, hp⟩, Subtype.ext (Prod.ext rfl h.symm)⟩⟩

/-- The lower side of a flat chart is not its upper side. -/
theorem upperSide_flipChart_ne (hΦ : IsFlatChart (k + 1) k S Φ) (x : {x : S | (x : M) ∈ Φ.source}) :
    upperSide (flipChart Φ) x ≠ upperSide Φ x :=
  (upperSide_ne_upperSide_flipChart x.2 ((hΦ.mem_iff x.2).1 x.1.2)).symm

open Classical in
/-- Over the domain of a flat chart the double cover is the product with two points. -/
noncomputable def homeomorphProd (hΦ : IsFlatChart (k + 1) k S Φ) :
    (proj ⁻¹' {x : S | (x : M) ∈ Φ.source} : Set (TransverseCover k S)) ≃ₜ
      {x : S | (x : M) ∈ Φ.source} × Bool where
  toFun p := (⟨proj p.1, p.2⟩, decide (p.1.1.2 = upperSide Φ p.1.1.1))
  invFun q := ⟨if q.2 then sheet ⟨Φ, hΦ⟩ q.1 else sheet ⟨_, hΦ.flip⟩ q.1, by
    split_ifs <;> exact q.1.2⟩
  left_inv := by
    rintro ⟨⟨⟨x, F⟩, hF⟩, hx⟩
    refine Subtype.ext ?_
    rcases (isSideAt_iff hΦ x.2 hx).1 hF with h | h
    · obtain rfl : F = upperSide Φ x := h
      exact if_pos (decide_eq_true rfl)
    · obtain rfl : F = upperSide (flipChart Φ) x := h
      exact if_neg (by simpa using upperSide_flipChart_ne hΦ ⟨x, hx⟩)
  right_inv := by
    rintro ⟨x, b⟩
    cases b
    · exact Prod.ext rfl (decide_eq_false (upperSide_flipChart_ne hΦ x))
    · exact Prod.ext rfl (decide_eq_true rfl)
  continuous_toFun := by
    refine ((continuous_proj.comp continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_bool_rng true).2 ⟨⟨?_⟩, ?_⟩)
    · convert (isOpen_range_sheet ⟨_, hΦ.flip⟩).preimage
        (continuous_subtype_val (p := (· ∈ proj ⁻¹' {x : S | (x : M) ∈ Φ.source}))) using 1
      ext p
      refine (not_congr decide_eq_true_iff).trans (Iff.trans ?_
        (mem_range_sheet_iff hΦ.flip p.2).symm)
      refine ⟨((isSideAt_iff hΦ p.1.1.1.2 p.2).1 p.1.2).resolve_left, fun h => ?_⟩
      rw [h]
      exact upperSide_flipChart_ne hΦ ⟨_, p.2⟩
    · convert (isOpen_range_sheet ⟨Φ, hΦ⟩).preimage
        (continuous_subtype_val (p := (· ∈ proj ⁻¹' {x : S | (x : M) ∈ Φ.source}))) using 1
      ext p
      exact decide_eq_true_iff.trans (mem_range_sheet_iff hΦ p.2).symm
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_prod_of_discrete_right.2 fun b => ?_) _
    cases b
    · exact continuous_sheet ⟨_, hΦ.flip⟩
    · exact continuous_sheet ⟨Φ, hΦ⟩

/-- The points with a side form a covering space with two sheets of a locally flat hypersurface. -/
theorem isCoveringMap_proj (hS : ∀ x ∈ S, ∃ Φ : OpenPartialHomeomorph M
    (EuclideanSpace ℝ (Fin (k + 1))), IsFlatChart (k + 1) k S Φ ∧ x ∈ Φ.source) :
    IsCoveringMap (proj : TransverseCover k S → S) := by
  intro x
  obtain ⟨Φ, hΦ, hx⟩ := hS x x.2
  have hU : IsOpen {x : S | (x : M) ∈ Φ.source} := Φ.open_source.preimage continuous_subtype_val
  have h : IsEvenlyCovered (proj : TransverseCover k S → S) x Bool :=
    ⟨inferInstance, _, hx, hU, hU.preimage continuous_proj, homeomorphProd hΦ, fun _ => rfl⟩
  exact h.to_isEvenlyCovered_preimage

end TransverseCover

end Published3
