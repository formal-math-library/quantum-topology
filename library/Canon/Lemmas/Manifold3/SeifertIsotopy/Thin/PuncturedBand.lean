/-
The band of a regular level less a closed subset of the level.
-/
import Canon.Lemmas.FundamentalGroup.FlowCollar
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.BandFlow
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Metrizable.Basic

/-!
# A level less a closed set

Let `K` be a closed subset of a level of a height with a band flow. The level less `K` has a
product band in the complement of `K`. The open side of the level together with the band over
a clopen part of the level less `K` deforms into the open side: push upward by an amount that
vanishes on `K`. So it is path connected with that side, and has its fundamental group.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.levelBand`
* `Manifold3.SeifertIsotopy.Thin.sideUnion`

## Main results

* `Manifold3.SeifertIsotopy.Thin.isOpenEmbedding_levelBand`
* `Manifold3.SeifertIsotopy.Thin.isPathConnected_sideUnion`
* `Manifold3.SeifertIsotopy.Thin.bijective_map_sideUnion`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology
open scoped unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type*} [TopologicalSpace M] {h : M → ℝ} {Θ : ℝ → M → M} {t δ : ℝ} {K : Set M}

/-- The shift of the band at the parameter `s`. -/
def bandShift (δ s : ℝ) : ℝ :=
  δ * (s / (1 + |s|))

theorem abs_bandShift_lt (hδ : 0 < δ) (s : ℝ) : |bandShift δ s| < δ := by
  rw [bandShift, abs_mul, abs_div, abs_of_pos hδ, abs_of_pos (show (0 : ℝ) < 1 + |s| by positivity)]
  exact mul_lt_of_lt_one_right hδ ((div_lt_one (by positivity)).2 (by linarith))

/-- The band flow with its direction reversed. -/
theorem IsBandFlow.neg (hΘ : IsBandFlow h Θ t δ) :
    IsBandFlow (fun x => -h x) (fun s => Θ (-s)) (-t) δ where
  pos := hΘ.pos
  continuous := hΘ.continuous.comp (continuous_fst.neg.prodMk continuous_snd)
  map_zero x := by rw [neg_zero]; exact hΘ.map_zero x
  map_add a b x := by rw [neg_add]; exact hΘ.map_add _ _ x
  height s x hx hs := by
    rw [abs_sub_comm, neg_sub_neg] at hx
    rw [abs_sub_comm, show -t - (-h x + s) = h x + -s - t by ring] at hs
    show -h (Θ (-s) x) = -h x + s
    rw [hΘ.height (-s) x hx hs]
    ring

/-- The foot on the level of a point of the band. -/
theorem IsBandFlow.height_foot (hΘ : IsBandFlow h Θ t δ) {x : M} (hx : |h x - t| ≤ δ) :
    h (Θ (-(h x - t)) x) = t := by
  rw [hΘ.height _ _ hx (by simp [hΘ.pos.le])]
  ring

theorem IsBandFlow.flow_back (hΘ : IsBandFlow h Θ t δ) (s : ℝ) (x : M) :
    Θ s (Θ (-s) x) = x := by
  rw [← hΘ.map_add, add_neg_cancel, hΘ.map_zero]

variable (hΘ : IsBandFlow h Θ t δ) (hK : K ⊆ h ⁻¹' {t})
include hΘ hK

omit hK in
theorem height_levelBand {p : M} (hp : h p = t) (s : ℝ) :
    h (Θ (bandShift δ s) p) = t + bandShift δ s := by
  rw [hΘ.height _ _ (by simp [hp, hΘ.pos.le]) (by
    rw [hp, add_sub_cancel_left]; exact (abs_bandShift_lt hΘ.pos s).le), hp]

/-- The band of the level less `K` in the complement of `K`. -/
def levelBand : C(↥(h ⁻¹' {t} \ K) × ℝ, ↥Kᶜ) where
  toFun a := ⟨Θ (bandShift δ a.2) a.1, fun hmem => a.1.2.2 (by
    have h0 : bandShift δ a.2 = 0 := by
      have := (height_levelBand hΘ a.1.2.1 a.2).symm.trans (hK hmem)
      linarith
    rwa [h0, hΘ.map_zero] at hmem)⟩
  continuous_toFun := by
    have hs : Continuous fun a : ↥(h ⁻¹' {t} \ K) × ℝ => bandShift δ a.2 :=
      continuous_const.mul ((continuous_snd).div
        ((continuous_const (y := (1 : ℝ))).add continuous_snd.abs) fun a => by positivity)
    exact (hΘ.continuous.comp
      (hs.prodMk (continuous_subtype_val.comp continuous_fst))).subtype_mk _

theorem levelBand_zero (p : ↥(h ⁻¹' {t} \ K)) : (levelBand hΘ hK (p, 0) : M) = p := by
  show Θ (bandShift δ 0) p = p
  rw [bandShift, zero_div, mul_zero, hΘ.map_zero]

theorem levelBand_height (a : ↥(h ⁻¹' {t} \ K) × ℝ) :
    h (levelBand hΘ hK a) = t + bandShift δ a.2 :=
  height_levelBand hΘ a.1.2.1 a.2

theorem levelBand_foot (a : ↥(h ⁻¹' {t} \ K) × ℝ) :
    Θ (-(h (levelBand hΘ hK a) - t)) (levelBand hΘ hK a) = a.1 := by
  rw [levelBand_height hΘ hK a, add_sub_cancel_left]
  show Θ _ (Θ _ _) = _
  rw [← hΘ.map_add, neg_add_cancel, hΘ.map_zero]

/-- The points of the band over a part `Q` of the level less `K`. -/
theorem mem_levelBand_image {Q : Set ↥(h ⁻¹' {t} \ K)} {x : ↥Kᶜ} :
    x ∈ levelBand hΘ hK '' (Q ×ˢ univ) ↔
      |h x - t| < δ ∧ ∃ q ∈ Q, (q : M) = Θ (-(h x - t)) x := by
  constructor
  · rintro ⟨a, ⟨ha, -⟩, rfl⟩
    refine ⟨?_, a.1, ha, (levelBand_foot hΘ hK a).symm⟩
    rw [levelBand_height hΘ hK a, add_sub_cancel_left]
    exact abs_bandShift_lt hΘ.pos _
  · rintro ⟨hx, q, hq, hqx⟩
    have hd : 0 < δ - |h x - t| := sub_pos.2 hx
    refine ⟨(q, (h x - t) / (δ - |h x - t|)), ⟨hq, trivial⟩, Subtype.ext ?_⟩
    show Θ (bandShift δ _) q = x
    rw [hqx, show bandShift δ ((h x - t) / (δ - |h x - t|)) = h x - t by
      rw [bandShift, abs_div, abs_of_pos hd]
      field_simp
      ring]
    exact hΘ.flow_back _ _

variable (hh : Continuous h)
include hh

/-- The band is an open embedding. -/
theorem isOpenEmbedding_levelBand (hKc : IsClosed K) : IsOpenEmbedding (levelBand hΘ hK) := by
  set e := levelBand hΘ hK
  let F : ↥Kᶜ → M := fun x => Θ (-(h x - t)) x
  have hF : Continuous F :=
    hΘ.continuous.comp (((hh.comp continuous_subtype_val).sub continuous_const).neg.prodMk
      continuous_subtype_val)
  set W : Set ↥Kᶜ := {x | |h x - t| < δ ∧ F x ∉ K}
  have hW : IsOpen W :=
    (isOpen_lt ((hh.comp continuous_subtype_val).sub continuous_const).abs continuous_const).inter
      (hKc.isOpen_compl.preimage hF)
  have hmem : ∀ a, e a ∈ W := fun a => by
    obtain ⟨h1, q, -, hq⟩ := (mem_levelBand_image hΘ hK (Q := univ) (x := e a)).1
      ⟨a, ⟨trivial, trivial⟩, rfl⟩
    exact ⟨h1, fun hc => q.2.2 (by rw [hq]; exact hc)⟩
  let H : ↥(h ⁻¹' {t} \ K) × ℝ ≃ₜ W :=
    { toFun := fun a => ⟨e a, hmem a⟩
      invFun := fun x => (⟨F x.1, hΘ.height_foot x.2.1.le, x.2.2⟩,
        (h x.1 - t) / (δ - |h x.1 - t|))
      left_inv := fun a => by
        refine Prod.ext (Subtype.ext (levelBand_foot hΘ hK a)) ?_
        show (h (e a) - t) / (δ - |h (e a) - t|) = a.2
        rw [levelBand_height hΘ hK a, add_sub_cancel_left, bandShift]
        have hs : (0 : ℝ) < 1 + |a.2| := by positivity
        have := hΘ.pos
        rw [abs_mul, abs_div, abs_of_pos hΘ.pos, abs_of_pos hs]
        field_simp
        ring
      right_inv := fun x => by
        have hd : 0 < δ - |h x.1 - t| := sub_pos.2 x.2.1
        refine Subtype.ext (Subtype.ext ?_)
        show Θ (bandShift δ _) (F x.1) = x.1
        rw [show bandShift δ ((h x.1 - t) / (δ - |h x.1 - t|)) = h x.1 - t by
          rw [bandShift, abs_div, abs_of_pos hd]
          field_simp
          ring]
        exact hΘ.flow_back _ _
      continuous_toFun := e.continuous.subtype_mk _
      continuous_invFun := by
        have h1 : Continuous fun x : W => h x.1 - t :=
          (hh.comp (continuous_subtype_val.comp continuous_subtype_val)).sub continuous_const
        exact ((hF.comp continuous_subtype_val).subtype_mk _).prodMk
          (h1.div (continuous_const.sub h1.abs) fun x => (sub_pos.2 x.2.1).ne') }
  exact hW.isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding

omit hh in
/-- The open upper side with the band over a part of the level. -/
def sideUnion (Q : Set ↥(h ⁻¹' {t} \ K)) : Set ↥Kᶜ :=
  {x : ↥Kᶜ | t < h x} ∪ levelBand hΘ hK '' (Q ×ˢ univ)

omit hh hΘ [TopologicalSpace M] in
/-- The open side lies off `K`. -/
theorem subset_compl_of_lt : {x : M | t < h x} ⊆ Kᶜ := fun _ hx hxK =>
  (ne_of_gt (show t < h _ from hx)) (hK hxK)

variable [TopologicalSpace.MetrizableSpace M] {Q : Set ↥(h ⁻¹' {t} \ K)}

/-- The deformation of the union of a side and a band into the side, fixing high points. -/
theorem exists_sideUnion_deformation (hKc : IsClosed K) :
    ∃ H : C(↥(sideUnion hΘ hK Q) × I, ↥(sideUnion hΘ hK Q)), (∀ x, H (x, 0) = x) ∧
      (∀ x, t < h (H (x, 1)).1.1) ∧ (∀ x s, t < h x.1.1 → t < h (H (x, s)).1.1) ∧
      ∀ x s, t + δ / 2 ≤ h x.1.1 → H (x, s) = x := by
  let := TopologicalSpace.metrizableSpaceMetric M
  have := hΘ.pos
  obtain ⟨ρ, hρc, hρ0, hρle, hρpos⟩ : ∃ ρ : M → ℝ, Continuous ρ ∧ (∀ x, 0 ≤ ρ x) ∧
      (∀ x, ρ x ≤ δ / 2) ∧ ∀ x, x ∉ K → 0 < ρ x := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => δ / 2, continuous_const, fun _ => by positivity, fun _ => le_rfl,
        fun _ _ => by positivity⟩
    · refine ⟨fun x => min (δ / 2) (Metric.infDist x K),
        continuous_const.min (Metric.continuous_infDist_pt _), fun x => le_min (by positivity)
          Metric.infDist_nonneg, fun x => min_le_left _ _, fun x hx => lt_min (by positivity) ?_⟩
      exact (hKc.notMem_iff_infDist_pos hne).1 hx
  let a : ↥Kᶜ → ℝ := fun x => max 0 (ρ (Θ (-(h x - t)) x) - (h x - t))
  have ha : Continuous a := continuous_const.max ((hρc.comp (hΘ.continuous.comp
    (((hh.comp continuous_subtype_val).sub continuous_const).neg.prodMk
      continuous_subtype_val))).sub ((hh.comp continuous_subtype_val).sub continuous_const))
  -- a point that moves lies in the band and climbs
  have key : ∀ (x : ↥(sideUnion hΘ hK Q)) (s : I), a x = 0 ∨ |h x.1 - t| < δ ∧
      h (Θ (s * a x) x.1) = h x.1 + s * a x ∧ h x.1 + s * a x - t < δ := by
    intro x s
    rcases (le_max_left (0 : ℝ) _).eq_or_lt with h0 | h0
    · exact Or.inl h0.symm
    refine Or.inr ?_
    have ha' : a x = ρ (Θ (-(h x.1 - t)) x.1) - (h x.1 - t) :=
      max_eq_right (le_of_not_ge fun hc => by rw [max_eq_left hc] at h0; exact lt_irrefl _ h0)
    have h0' : 0 < a x := h0
    have hlo : -δ < h x.1 - t := by
      rcases x.2 with hx | hx
      · have : t < h x.1 := hx
        linarith
      · exact (abs_lt.1 ((mem_levelBand_image hΘ hK).1 hx).1).1
    have hhi : h x.1 - t < δ := by linarith [hρle (Θ (-(h x.1 - t)) x.1)]
    have hs : h x.1 + s * a x - t < δ := by
      have : (s : ℝ) * a x ≤ a x := mul_le_of_le_one_left h0'.le s.2.2
      linarith [hρle (Θ (-(h x.1 - t)) x.1)]
    refine ⟨abs_lt.2 ⟨hlo, hhi⟩, hΘ.height _ _ (abs_le.2 ⟨hlo.le, hhi.le⟩) (abs_le.2 ⟨?_, hs.le⟩),
      hs⟩
    linarith [mul_nonneg s.2.1 h0'.le]
  have hmem : ∀ (x : ↥(sideUnion hΘ hK Q)) (s : I),
      ∃ hn : Θ (s * a x) x.1 ∉ K, (⟨_, hn⟩ : ↥Kᶜ) ∈ sideUnion hΘ hK Q := by
    intro x s
    rcases key x s with h0 | ⟨hx, hheight, hs⟩
    · rw [h0, mul_zero, hΘ.map_zero]
      exact ⟨x.1.2, x.2⟩
    by_cases hup : t < h (Θ (s * a x) x.1)
    · exact ⟨fun hc => hup.ne' (hK hc), Or.inl hup⟩
    have hle : h x.1 ≤ t := by
      have : 0 ≤ (s : ℝ) * a x := mul_nonneg s.2.1 (le_max_left _ _)
      linarith
    obtain ⟨-, q, hq, hqx⟩ := (mem_levelBand_image hΘ hK).1
      (x.2.resolve_left (not_lt.2 hle))
    have hfoot : Θ (-(h (Θ (s * a x) x.1) - t)) (Θ (s * a x) x.1) = q := by
      rw [← hΘ.map_add, hheight, hqx]
      ring_nf
    have hn : Θ (s * a x) x.1 ∉ K := fun hc => q.2.2 (by
      rw [← hfoot, show h (Θ (s * a x) x.1) = t from hK hc, sub_self, neg_zero, hΘ.map_zero]
      exact hc)
    refine ⟨hn, Or.inr ((mem_levelBand_image hΘ hK).2 ⟨?_, q, hq, hfoot.symm⟩)⟩
    rw [hheight, abs_lt]
    have : 0 ≤ (s : ℝ) * a x := mul_nonneg s.2.1 (le_max_left _ _)
    exact ⟨by linarith [(abs_lt.1 hx).1], hs⟩
  refine ⟨⟨fun p => ⟨⟨Θ (p.2 * a p.1) p.1.1, (hmem p.1 p.2).1⟩, (hmem p.1 p.2).2⟩,
    ((hΘ.continuous.comp (((continuous_subtype_val.comp continuous_snd).mul
      (ha.comp (continuous_subtype_val.comp continuous_fst))).prodMk
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)))).subtype_mk
          _).subtype_mk _⟩, fun x => ?_, fun x => ?_, fun x s hx => ?_, fun x s hx => ?_⟩
  · exact Subtype.ext (Subtype.ext (by simp [hΘ.map_zero]))
  · show t < h (Θ ((1 : I) * a x) x.1)
    rcases key x 1 with h0 | ⟨hx, hheight, -⟩
    · rw [h0, mul_zero, hΘ.map_zero]
      by_contra hn
      obtain ⟨-, q, -, hqx⟩ := (mem_levelBand_image hΘ hK).1 (x.2.resolve_left hn)
      have h1 : 0 < ρ (Θ (-(h x.1 - t)) x.1) := hρpos _ (hqx ▸ q.2.2)
      have h2 : ρ (Θ (-(h x.1 - t)) x.1) - (h x.1 - t) ≤ a x := le_max_right _ _
      linarith [not_lt.1 hn]
    · rw [hheight]
      have h2 : ρ (Θ (-(h x.1 - t)) x.1) - (h x.1 - t) ≤ a x := le_max_right _ _
      by_cases hup : t < h x.1
      · linarith [(le_max_left _ _ : 0 ≤ a x), show ((1 : I) : ℝ) = 1 from rfl,
          show ((1 : I) : ℝ) * a x = a x from one_mul _]
      · obtain ⟨-, q, -, hqx⟩ := (mem_levelBand_image hΘ hK).1 (x.2.resolve_left hup)
        have h1 : 0 < ρ (Θ (-(h x.1 - t)) x.1) := hρpos _ (hqx ▸ q.2.2)
        linarith [show ((1 : I) : ℝ) * a x = a x from one_mul _]
  · show t < h (Θ (s * a x) x.1)
    rcases key x s with h0 | ⟨-, hheight, -⟩
    · rwa [h0, mul_zero, hΘ.map_zero]
    · rw [hheight]
      linarith [mul_nonneg s.2.1 (le_max_left _ _ : 0 ≤ a x)]
  · have h0 : a x = 0 := max_eq_left (by linarith [hρle (Θ (-(h x.1 - t)) x.1)])
    exact Subtype.ext (Subtype.ext (by simp [h0, hΘ.map_zero]))

/-- The union is path connected with the side. -/
theorem isPathConnected_sideUnion (hKc : IsClosed K) (hside : IsPathConnected {x : M | t < h x}) :
    IsPathConnected (sideUnion hΘ hK Q) := by
  obtain ⟨H, h0, h1, -, -⟩ := exists_sideUnion_deformation hΘ hK hh (Q := Q) hKc
  refine IsPathConnected.of_deformation (A := {x : ↥Kᶜ | t < h x}) ?_ subset_union_left H h0 h1
  rw [IsEmbedding.subtypeVal.isPathConnected_iff]
  convert hside using 1
  ext x
  exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy,
    fun hx => ⟨⟨x, subset_compl_of_lt hK hx⟩, hx, rfl⟩⟩

omit hh [TopologicalSpace.MetrizableSpace M] in
/-- The side in the union. -/
def sideMap (Q : Set ↥(h ⁻¹' {t} \ K)) : C(↥{x : M | t < h x}, ↥(sideUnion hΘ hK Q)) :=
  ⟨fun x => ⟨⟨x, subset_compl_of_lt hK x.2⟩, Or.inl x.2⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩

/-- At a high point the union has the group of the side. -/
theorem bijective_map_sideUnion (hKc : IsClosed K) (x : {x : M | t < h x})
    (hx : t + δ / 2 ≤ h x) : Bijective (FundamentalGroup.map (sideMap hΘ hK Q) x) := by
  obtain ⟨H, h0, h1, h2, h3⟩ := exists_sideUnion_deformation hΘ hK hh (Q := Q) hKc
  let r : C(↥(sideUnion hΘ hK Q), ↥{x : M | t < h x}) :=
    ⟨fun y => ⟨(H (y, 1)).1.1, h1 y⟩, (continuous_subtype_val.comp (continuous_subtype_val.comp
      (H.continuous.comp (continuous_id.prodMk continuous_const)))).subtype_mk _⟩
  have hfix : ∀ s, H (sideMap hΘ hK Q x, s) = sideMap hΘ hK Q x := fun s => h3 _ s hx
  have hb := FundamentalGroup.bijective_mapOfEq_of_homotopicRel (sideMap hΘ hK Q) r (x := x) rfl
    (Subtype.ext (congrArg (fun y : ↥(sideUnion hΘ hK Q) => y.1.1) (hfix 1)))
    ⟨{ toFun := fun p => ⟨(H (sideMap hΘ hK Q p.2, σ p.1)).1.1, h2 _ _ p.2.2⟩
       continuous_toFun := (continuous_subtype_val.comp (continuous_subtype_val.comp
        (H.continuous.comp (((sideMap hΘ hK Q).continuous.comp continuous_snd).prodMk
          (unitInterval.continuous_symm.comp continuous_fst))))).subtype_mk _
       map_zero_left := fun y => Subtype.ext (by rw [unitInterval.symm_zero]; rfl)
       map_one_left := fun y => Subtype.ext ((congrArg (fun z : ↥(sideUnion hΘ hK Q) => z.1.1)
        (show H (sideMap hΘ hK Q y, σ 1) = sideMap hΘ hK Q y by
          rw [unitInterval.symm_one]; exact h0 _)))
       prop' := fun s y hy => by
        rw [mem_singleton_iff] at hy
        subst hy
        exact Subtype.ext ((congrArg (fun z : ↥(sideUnion hΘ hK Q) => z.1.1) (hfix _)).trans
          (congrArg (fun z : ↥(sideUnion hΘ hK Q) => z.1.1) (hfix 1)).symm) }⟩
    ⟨{ toFun := fun p => H (p.2, σ p.1)
       continuous_toFun := H.continuous.comp
        (continuous_snd.prodMk (unitInterval.continuous_symm.comp continuous_fst))
       map_zero_left := fun y => by rw [unitInterval.symm_zero]; rfl
       map_one_left := fun y => by rw [unitInterval.symm_one]; exact h0 y
       prop' := fun s y hy => by
        rw [mem_singleton_iff] at hy
        subst hy
        exact (hfix _).trans (hfix 1).symm }⟩
  exact (funext fun p => FundamentalGroup.mapOfEq_rfl_apply (sideMap hΘ hK Q) p) ▸ hb

end Manifold3.SeifertIsotopy.Thin

end
