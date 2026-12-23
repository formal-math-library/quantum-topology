/-
From the bands of a blown up fat graph back to the surface glued from a folding.
-/
import Canon.Lemmas.Surface.Collar.ConeBack
import Canon.Lemmas.Surface.FatGraph.Gluing.Frame
import Canon.Lemmas.Surface.FatGraph.Gluing.Place

/-!
# Unfolding

A point of a band has an angle and a level in the cone of the profile, and the points above the
profile with this angle and level are one point of the glued surface: where there are several
they are on the profile and at one point of its tree.  So the thickening maps back to the glued
surface, and over the points above the profiles this undoes the maps to the bands.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.FatGraph.FatMap.Folding.Frame.exists_unfold`.
-/

noncomputable section

open Set Filter OnePoint
open scoped Topology

namespace Surface

namespace Contour

variable {D : Type} [Finite D] {π : Equiv.Perm D} {ℓ : D → ℝ}

/-- Every position is on an arc. -/
theorem exists_arc_liesAt (hℓ : ∀ d, 0 < ℓ d) (d : D) (x : ℝ) :
    ∃ a, LiesAt π ℓ d x a := by
  obtain ⟨n, k, t, -, ht, hx⟩ := exists_lift (π := π) hℓ d x
  exact ⟨((π ^ n) d, t), n, k, rfl, Ico_subset_Icc_self ht, hx.symm⟩

end Contour

namespace FatGraph

namespace FatMap

namespace Folding

open Rectangles

variable {G : FatGraph} {g : FatMap G G} {R : g.Folding}

/-- Bottom points of one node of the tree along a cycle are one point. -/
theorem cycleLinePt_tie (T : R.along.Tips) (d : G.Dart) {U V : ℝ}
    (h : T.profile d U = T.profile d V)
    (hb : ∀ W ∈ uIcc U V, T.profile d U ≤ T.profile d W) :
    R.cycleLinePt d U 0 = R.cycleLinePt d V 0 := by
  obtain ⟨a, ha⟩ := Contour.exists_arc_liesAt (π := G.nextPerm) R.len_pos d
    (R.along.profilePos d U)
  obtain ⟨b, hb'⟩ := Contour.exists_arc_liesAt (π := G.nextPerm) R.len_pos d
    (R.along.profilePos d V)
  have a2 := ha.choose_spec.choose_spec.2.1
  have b2 := hb'.choose_spec.choose_spec.2.1
  rw [R.cycleLinePt_zero d U ha, R.cycleLinePt_zero d V hb',
    R.spot_eq_iff (R.inRect_longPt a2) (R.inRect_longPt b2)]
  exact .rel _ _ (Glued.long _ _ _ _ a2 b2
    (ha.rel R.len_pos hb' (T.lineRel_of_tie R.len_pos h hb)))

/-- Bottom points of one node of the tree round a vertex are one point. -/
theorem vertexLinePt_tie (T : R.cross.Tips) (d : G.Dart) {U V : ℝ}
    (h : T.profile d U = T.profile d V)
    (hb : ∀ W ∈ uIcc U V, T.profile d U ≤ T.profile d W) :
    R.vertexLinePt d U 0 = R.vertexLinePt d V 0 := by
  obtain ⟨a, ha⟩ := Contour.exists_arc_liesAt (π := G.σ) R.wid_pos d (R.cross.profilePos d U)
  obtain ⟨b, hb'⟩ := Contour.exists_arc_liesAt (π := G.σ) R.wid_pos d (R.cross.profilePos d V)
  have a2 := ha.choose_spec.choose_spec.2.1
  have b2 := hb'.choose_spec.choose_spec.2.1
  rw [R.vertexLinePt_zero d U ha, R.vertexLinePt_zero d V hb',
    R.spot_eq_iff (R.inRect_shortPt a2) (R.inRect_shortPt b2)]
  exact .rel _ _ (Glued.short _ _ _ _ a2 b2
    (ha.rel R.wid_pos hb' (T.lineRel_of_tie R.wid_pos h hb)))

namespace Frame

variable (F : R.Frame)

/-- The point of the surface at an angle and a share of the top level along a cycle. -/
def cycleBack (d : G.Dart) (θ σ : ℝ) : R.panels.Space :=
  Collar.coneBack (R.cycleLinePt d) (F.alongTips.profile d) F.level θ σ

/-- The point of the surface at an angle and a share of the top level round a vertex. -/
def vertexBack (d : G.Dart) (θ σ : ℝ) : R.panels.Space :=
  Collar.coneBack (R.vertexLinePt d) (F.crossTips.profile d) F.level θ σ

theorem cycleBack_zpow (d : G.Dart) (n : ℤ) (θ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    F.cycleBack ((G.nextPerm ^ n) d) θ σ = F.cycleBack d (θ + 2 * n) σ := by
  unfold cycleBack
  rw [show F.alongTips.profile ((G.nextPerm ^ n) d) = fun U =>
      F.alongTips.profile d (U + 2 * n) from funext (F.alongTips.profile_zpow d n),
    show R.cycleLinePt ((G.nextPerm ^ n) d) = fun U l => R.cycleLinePt d (U + 2 * n) l from
      funext fun U => funext fun l => R.cycleLinePt_zpow d n U l]
  exact (F.isHeight_along d).coneBack_shift (F.along_profile_lt d)
    (fun _ _ => cycleLinePt_tie F.alongTips d) _ θ hσ

theorem vertexBack_zpow (d : G.Dart) (n : ℤ) (θ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    F.vertexBack ((G.σ ^ n) d) θ σ = F.vertexBack d (θ + 2 * n) σ := by
  unfold vertexBack
  rw [show F.crossTips.profile ((G.σ ^ n) d) = fun U => F.crossTips.profile d (U + 2 * n) from
      funext (F.crossTips.profile_zpow d n),
    show R.vertexLinePt ((G.σ ^ n) d) = fun U l => R.vertexLinePt d (U + 2 * n) l from
      funext fun U => funext fun l => R.vertexLinePt_zpow d n U l]
  exact (F.isHeight_cross d).coneBack_shift (F.cross_profile_lt d)
    (fun _ _ => vertexLinePt_tie F.crossTips d) _ θ hσ

theorem cycleBack_top (e : G.Dart) {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) :
    F.cycleBack e v 1 = F.vertexBack e v 1 := by
  rw [cycleBack, (F.isHeight_along e).coneBack_top (F.along_profile_lt e)
      (fun _ _ => cycleLinePt_tie F.alongTips e), vertexBack,
    (F.isHeight_cross e).coneBack_top (F.cross_profile_lt e)
      (fun _ _ => vertexLinePt_tie F.crossTips e)]
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have := R.cycleLinePt_eq (d := e) (k := 0) hv h1.2
  have := R.vertexLinePt_eq (d := e) (k := 0) hv h1
  simp_all [cyclePlace_one]

theorem isSectorFun_back : IsSectorFun
    (fun e v r => F.cycleBack e v (1 / (1 + r))) (fun e v s => F.vertexBack e v s)
    (fun e v r => F.vertexBack e v (1 / (2 * (1 + r)))) where
  cycle_next e r hr := by
    have := F.cycleBack_zpow e 1 (-1) (σ := 1 / (1 + r)) (by positivity)
    rw [zpow_one] at this
    rw [show G.next e = G.nextPerm e from rfl, this]
    norm_num
  vertex_σ e s hs := by
    have := F.vertexBack_zpow e 1 (-1) hs.1
    rw [zpow_one] at this
    rw [this]
    norm_num
  inner_σ e _ r hr := by
    have := F.vertexBack_zpow e 1 (-1) (σ := 1 / (2 * (1 + r))) (by positivity)
    rw [zpow_one] at this
    rw [this]
    norm_num
  cycle_zero e v hv := by simp [F.cycleBack_top e hv]
  inner_zero e _ v _ := by norm_num
  vertex_zero e _ v _ := Collar.coneBack_zero v 0

/-- **The unfolding** undoes the maps to the bands. -/
theorem exists_unfold : ∃ φ : G.blowUp.Thickening → R.panels.Space,
    (∀ d U s, F.alongTips.profile d U ≤ s → s ≤ F.level → ∀ z : G.blowUp.Thickening,
        F.cycleVal d U s = ↑z →
      φ z = R.cycleLinePt d U (Collar.share (F.alongTips.profile d) F.level U s)) ∧
    ∀ d U s, F.crossTips.profile d U ≤ s → s ≤ F.level → ∀ z : G.blowUp.Thickening,
        F.vertexVal d U s = ↑z →
      φ z = R.vertexLinePt d U (Collar.share (F.crossTips.profile d) F.level U s) := by
  obtain ⟨φ, hC, hV, hJ⟩ := exists_extend_sectors F.isSectorFun_back
  refine ⟨φ, fun d U s hUs hs z hz => ?_, fun d U s hUs hs z hz => ?_⟩
  · rw [← (F.isHeight_along d).coneBack_angle (F.along_profile_lt d)
      (fun _ _ => cycleLinePt_tie F.alongTips d) hUs]
    show φ z = F.cycleBack d _ _
    have hpos := F.level_pos d
    have h0 : 0 ≤ s := ((F.isHeight_along d).nonneg U).trans hUs
    rw [Frame.cycleVal, Collar.coneRead] at hz
    set θ := Collar.angle (F.alongTips.profile d) F.level U s
    set σ := s / F.level
    have hσ1 : σ ≤ 1 := (div_le_one hpos).2 hs
    unfold cycleBand at hz
    split_ifs at hz with hσ
    · exact absurd hz (infty_ne_coe z)
    have hσ0 : 0 < σ := not_le.1 hσ
    rw [← OnePoint.coe_injective hz,
      hC _ _ (Ico_subset_Icc_self (Contour.blockIndex_spec θ)) _
        (by rw [sub_nonneg, le_div_iff₀ hσ0, one_mul]; exact hσ1)]
    show F.cycleBack _ _ (1 / (1 + (1 / σ - 1))) = _
    rw [add_sub_cancel, one_div_one_div, F.cycleBack_zpow _ _ _ hσ0.le, sub_add_cancel]
  · rw [← (F.isHeight_cross d).coneBack_angle (F.cross_profile_lt d)
      (fun _ _ => vertexLinePt_tie F.crossTips d) hUs]
    show φ z = F.vertexBack d _ _
    have hpos := F.level_pos d
    rw [Frame.vertexVal, Collar.coneRead] at hz
    set θ := Collar.angle (F.crossTips.profile d) F.level U s
    set σ := s / F.level
    have hσ1 : σ ≤ 1 := (div_le_one hpos).2 hs
    have hσn : 0 ≤ σ := div_nonneg (((F.isHeight_cross d).nonneg U).trans hUs) hpos.le
    have hv := Ico_subset_Icc_self (Contour.blockIndex_spec θ)
    unfold vertexBand vertexSector at hz
    split_ifs at hz with he h0 h2
    · exact absurd hz (infty_ne_coe z)
    · have hσ0 : 0 < σ := not_le.1 h0
      rw [← OnePoint.coe_injective hz, hJ _ he _ hv _
        (by rw [sub_nonneg, le_div_iff₀ (by positivity), one_mul]; linarith)]
      show F.vertexBack _ _ (1 / (2 * (1 + (1 / (2 * σ) - 1)))) = _
      rw [show 1 / (2 * (1 + (1 / (2 * σ) - 1))) = σ by field_simp; ring,
        F.vertexBack_zpow _ _ _ hσn, sub_add_cancel]
    · rw [← OnePoint.coe_injective hz, hV _ _ hv _ ⟨hσn, hσ1⟩ fun _ => not_lt.1 h2,
        F.vertexBack_zpow _ _ _ hσn, sub_add_cancel]
    · rw [← OnePoint.coe_injective hz, hV _ _ hv _ ⟨hσn, hσ1⟩ fun h => absurd h he,
        F.vertexBack_zpow _ _ _ hσn, sub_add_cancel]

end Frame

end Folding

end FatMap

end FatGraph

end Surface

end
