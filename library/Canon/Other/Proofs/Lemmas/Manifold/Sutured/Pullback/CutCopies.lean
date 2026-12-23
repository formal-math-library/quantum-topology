import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.CutParts
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.FineCut

/-!
# The two copies of the sheet in the edge of a cut

Above the small height the edge of a fine cut consists of two copies of the sheet there, along the
lines of its band, one where the cut suture function is positive and one where it is negative. At
the height a point of a copy over a window point lies over the component of the sheet through the
rim point, and the sheet above the height is a retract of the sheet along the collar.

## Main definitions

* `Canon.Sutured.Piece.sheetAbove`

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsFine.exists_copy_pos`, `exists_copy_neg`
* `Canon.Sutured.CutCollar.mem_component_collar`
* `Canon.Sutured.CutCollar.exists_retraction`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ}

/-- The sheet above the height `c`. -/
def Piece.sheetAbove (P : Piece N) (φ : N → ℂ) (c : ℝ) : Set N :=
  {z | z ∈ P.sheet φ ∧ c ≤ P.height z}

namespace CutCollar

variable {C : CutCollar P φ}

/-- A point at a small height over a window point and in the band of the sheet lies over the
component, in the sheet above the height, of the collar point of the rim. -/
theorem mem_component_collar {c : ℝ} (hc0 : 0 < c) (hc : 4 * c ≤ C.depth) {l : P.rim φ}
    {s t : Ioo (-1 : ℝ) 1} (ht : C.depth * t.1 = c)
    {p : {l // l ∈ P.sheet φ ∧ 0 < P.height l} × Ioo (-1 : ℝ) 1}
    (hp : C.sheetBand p = C.collar (C.window (l, s), t)) :
    p.1.1 ∈ connectedComponentIn (P.sheetAbove φ c) (C.collar ((⟨l.1, l.2.1⟩ : P.edge), t)) := by
  have ht0 : 0 ≤ t.1 := nonneg_of_mul_nonneg_right (ht ▸ hc0.le) C.depth_pos
  let seg : unitInterval → N := fun u => C.collar (C.window (l,
    ⟨u.1 * s.1, by nlinarith [u.2.1, u.2.2, s.2.1, s.2.2],
      by nlinarith [u.2.1, u.2.2, s.2.1, s.2.2]⟩),
    t)
  have hseg : Continuous seg := C.isOpenEmbedding_collar.continuous.comp
    ((C.isOpenEmbedding_window.continuous.comp (continuous_const.prodMk
      ((continuous_subtype_val.mul continuous_const).subtype_mk _))).prodMk continuous_const)
  have hH : ∀ u, P.height (seg u) = c := fun u => by rw [C.height_collar, ht]
  have hex : ∀ u, ∃ q, C.sheetBand q = seg u := fun u => by
    refine C.mem_range_sheetBand _ (by rw [hH]; exact hc0) ?_ ?_
    · rw [C.apply_collar_window _ _ ht0, C.im_window, abs_mul, abs_of_pos C.width_pos]
      refine mul_lt_of_lt_one_right C.width_pos ?_
      rw [abs_mul, abs_of_nonneg u.2.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) u.2.2)
        (abs_lt.2 ⟨s.2.1, s.2.2⟩)
    · rw [C.apply_collar_window _ _ ht0]
      exact C.re_window_pos _ _
  choose q hq using hex
  have hqc : Continuous q := C.isOpenEmbedding_sheetBand.isEmbedding.continuous_iff.2
    (hseg.congr fun u => (hq u).symm)
  have hqH : ∀ u, c ≤ P.height (q u).1.1 := fun u => by
    rcases lt_or_ge (P.height (q u).1.1) C.depth with h | h
    · rw [← C.height_sheetBand_eq _ (q u).2 h, show ((q u).1, (q u).2) = q u from rfl, hq, hH]
    · linarith
  set R := range fun u => (q u).1.1
  have hR : IsPreconnected R := isPreconnected_range
    ((continuous_subtype_val.comp continuous_fst).comp hqc)
  have hRsub : R ⊆ P.sheetAbove φ c := by
    rintro _ ⟨u, rfl⟩
    exact ⟨(q u).1.2.1, hqH u⟩
  have h0 : seg 0 = C.collar ((⟨l.1, l.2.1⟩ : P.edge), t) := by
    show C.collar (C.window (l, _), t) = _
    rw [← C.window_zero_eq l]
    exact congrArg (fun u => C.collar (C.window (l, u), t)) (Subtype.ext (zero_mul _))
  have hq0 : (q 0).1.1 = C.collar ((⟨l.1, l.2.1⟩ : P.edge), t) := by
    have hmem := C.collar_mem_sheet (x := (⟨l.1, l.2.1⟩ : P.edge)) l.2.2 ht0
    have hpos : 0 < P.height (C.collar ((⟨l.1, l.2.1⟩ : P.edge), t)) := by
      rw [C.height_collar, ht]; exact hc0
    have := C.isOpenEmbedding_sheetBand.injective ((hq 0).trans (h0.trans
      (C.sheetBand_zero ⟨_, hmem, hpos⟩).symm))
    rw [this]
  have hq1 : q 1 = p := C.isOpenEmbedding_sheetBand.injective ((hq 1).trans (by
    rw [hp]
    exact congrArg (fun u => C.collar (C.window (l, u), t)) (Subtype.ext (one_mul _))))
  rw [← hq0, ← hq1]
  exact hR.subset_connectedComponentIn ⟨0, rfl⟩ hRsub ⟨1, rfl⟩

/-- The sheet retracts along the collar onto its part above a small height, the rim to the points
at that height over it. -/
theorem exists_retraction [T2Space N] (hφ : P.IsSheet φ) {c : ℝ} (hc0 : 0 < c)
    (hc : c < C.depth) :
    ∃ r : N → N, ContinuousOn r (P.sheet φ) ∧ MapsTo r (P.sheet φ) (P.sheetAbove φ c) ∧
      EqOn r id (P.sheetAbove φ c) ∧
      ∀ (x : P.edge) (t : Ioo (-1 : ℝ) 1), φ x.1 = 1 → C.depth * t.1 = c →
        r x.1 = C.collar (x, t) := by
  classical
  have hd := C.depth_pos
  let tc : Ioo (-1 : ℝ) 1 := ⟨c / C.depth, by linarith [div_pos hc0 hd], (div_lt_one hd).2 hc⟩
  have htc : C.depth * tc.1 = c := mul_div_cancel₀ _ hd.ne'
  set B₀ := {z | z ∈ P.sheet φ ∧ P.height z ≤ c}
  have hex : ∀ z : B₀, ∃ p : P.edge × Ioo (-1 : ℝ) 1, φ p.1.1 = 1 ∧ C.collar p = z.1 := fun z => by
    obtain ⟨x, hx, t, -, e⟩ := C.exists_collar_eq_of_mem_sheet z.2.1 (z.2.2.trans_lt hc)
    exact ⟨(x, t), hx, e⟩
  choose p hp1 hp using hex
  have hpc : Continuous p := C.isOpenEmbedding_collar.isEmbedding.continuous_iff.2
    (continuous_subtype_val.congr fun z => (hp z).symm)
  let g : N → N := fun z => if h : z ∈ B₀ then C.collar ((p ⟨z, h⟩).1, tc) else z
  have hg : ∀ z : B₀, g z.1 = C.collar ((p z).1, tc) := fun z => dif_pos z.2
  have hgB : ContinuousOn g B₀ := continuousOn_iff_continuous_domRestrict.2
    ((C.isOpenEmbedding_collar.continuous.comp (hpc.fst.prodMk continuous_const)).congr
      fun z => (hg z).symm)
  let r : N → N := fun z => if c ≤ P.height z then z else g z
  have htop : ∀ z ∈ B₀, c ≤ P.height z → g z = z := fun z hz hh => by
    have e := hp ⟨z, hz⟩
    rw [hg ⟨z, hz⟩]
    have h1 : C.depth * (p ⟨z, hz⟩).2.1 = c := by
      rw [← C.height_collar (p ⟨z, hz⟩).1, show ((p ⟨z, hz⟩).1, (p ⟨z, hz⟩).2) = p ⟨z, hz⟩ from rfl,
        e]
      exact le_antisymm hz.2 hh
    refine Eq.trans ?_ e
    exact congrArg C.collar (Prod.ext rfl (Subtype.ext (mul_left_cancel₀ hd.ne'
        (htc.trans h1.symm))))
  have hrB : EqOn r g B₀ := fun z hz => by
    show (if _ then _ else _) = _
    split
    · next h => exact (htop z hz h).symm
    · rfl
  have hS : IsClosed (P.sheet φ) := (isClosed_le continuous_const P.continuous_height).inter
    (isClosed_eq hφ.contMDiff.continuous continuous_const)
  refine ⟨r, ?_, fun z hz => ?_, fun z hz => if_pos hz.2, fun x t hx ht => ?_⟩
  · rw [show P.sheet φ = P.sheetAbove φ c ∪ B₀ from Set.ext fun z =>
      ⟨fun h => (le_total c (P.height z)).imp (fun h' => ⟨h, h'⟩) fun h' => ⟨h, h'⟩,
        fun h => h.elim And.left And.left⟩]
    exact (continuousOn_id.congr fun z hz => if_pos hz.2).union_of_isClosed (hgB.congr hrB)
      (hS.inter (isClosed_le continuous_const P.continuous_height))
      (hS.inter (isClosed_le P.continuous_height continuous_const))
  · by_cases h : c ≤ P.height z
    · rw [show r z = z from if_pos h]
      exact ⟨hz, h⟩
    · have hB' : z ∈ B₀ := ⟨hz, (not_le.1 h).le⟩
      rw [hrB hB', hg ⟨z, hB'⟩]
      exact ⟨C.collar_mem_sheet (hp1 _) (by show 0 ≤ c / C.depth; positivity),
        by rw [C.height_collar, htc]⟩
  · have hx' : P.height x.1 = 0 := x.2
    have hB' : x.1 ∈ B₀ := ⟨⟨hx'.ge, hx⟩, show P.height x.1 ≤ c by rw [hx']; exact hc0.le⟩
    have hx0 : C.collar (x, ⟨0, by norm_num⟩) = x.1 := C.collar_zero x
    have := C.isOpenEmbedding_collar.injective ((hp ⟨x.1, hB'⟩).trans hx0.symm)
    rw [hrB hB', hg ⟨x.1, hB'⟩, this]
    exact congrArg C.collar (Prod.ext rfl (Subtype.ext (mul_left_cancel₀ hd.ne'
        (htc.trans ht.symm))))

/-- Above the height either side of a thin cut is a copy of the sheet along its band. -/
theorem Bounds.IsThin.exists_copy [T2Space N] {B : C.Bounds} {c ε : ℝ} (hB : B.IsThin c ε)
    (hd : 4 * c ≤ C.depth) (hφ : P.IsSheet φ) (e : Bool) :
    ∃ E : {z // z ∈ P.cutAbove φ c ε ∧ 0 < (bif e then 1 else -1) * (φ z).im} ≃ₜ P.sheetAbove φ c,
      (∀ z, ∃ (l : {l // l ∈ P.sheet φ ∧ 0 < P.height l}) (s : Ioo (-1 : ℝ) 1),
        l.1 = (E z).1 ∧ 0 < (bif e then 1 else -1) * s.1 ∧ C.sheetBand (l, s) = z.1) ∧
      ∀ z, P.height (E z).1 = c ↔ P.height z.1 = c := by
  have hc := hB.height_pos
  set σ : ℝ := bif e then 1 else -1 with hσ
  obtain ⟨E, hE⟩ := hB.exists_sheetGraph hφ e (a := c) (by linarith) (by linarith)
  have hsrc : {z | z ∈ P.cutAbove φ c ε ∧ 0 < σ * (φ z).im} =
      {z | P.cutHeight φ ε z = 0 ∧ c ≤ P.height z ∧ 0 ≤ σ * (φ z).im} := Set.ext fun z =>
    ⟨fun h => ⟨h.1.1, h.1.2, h.2.le⟩, fun h => ⟨⟨h.1, h.2.1⟩, lt_of_le_of_ne h.2.2 fun h0 => by
      have hne := (hB.near_sheet hφ h.1 (by linarith [h.2.1])).2.2.2.2
      exact hne ((mul_eq_zero.1 h0.symm).resolve_left (by cases e <;> simp [σ]))⟩⟩
  refine ⟨(Homeomorph.setCongr hsrc).trans E, fun z => ?_, fun z => ?_⟩
  all_goals obtain ⟨⟨l, s⟩, hz, hl⟩ := hE (Homeomorph.setCongr hsrc z)
  all_goals replace hz : C.sheetBand (l, s) = z.1 := hz
  · refine ⟨l, s, hl, ?_, hz⟩
    have h := z.2.2
    rw [← hz, C.im_sheetBand, mul_left_comm] at h
    exact pos_of_mul_pos_right h C.width_pos.le
  · change P.height (E (Homeomorph.setCongr hsrc z)).1 = c ↔ _
    rw [← show l.1 = (E (Homeomorph.setCongr hsrc z)).1 from hl, ← hz]
    rcases lt_or_ge (P.height l.1) C.depth with h | h
    · rw [C.height_sheetBand_eq l s h]
    · have := C.depth_le_height_sheetBand l s h
      exact iff_of_false (fun e => by linarith) fun e => by linarith

namespace Bounds.IsFine

variable [T2Space N] {B : C.Bounds} {c ε : ℝ} (hB : B.IsFine c ε)
include hB

/-- Above the height the part where the cut suture function is positive is a copy of the sheet. -/
theorem exists_copy_pos (hφ : P.IsSheet φ) :
    ∃ e : {z // z ∈ P.cutAbove φ c ε ∧ 0 < P.cutSign φ z} ≃ₜ P.sheetAbove φ c,
      (∀ z, ∃ (l : {l // l ∈ P.sheet φ ∧ 0 < P.height l}) (s : Ioo (-1 : ℝ) 1),
        l.1 = (e z).1 ∧ s.1 < 0 ∧ C.sheetBand (l, s) = z.1) ∧
      ∀ z, P.height (e z).1 = c ↔ P.height z.1 = c := by
  obtain ⟨E, hE, het⟩ := hB.toIsThin.exists_copy hB.four_mul_height_le hφ false
  have hsrc : {z | z ∈ P.cutAbove φ c ε ∧ 0 < P.cutSign φ z} =
      {z | z ∈ P.cutAbove φ c ε ∧ 0 < (bif false then (1 : ℝ) else -1) * (φ z).im} :=
    Set.ext fun z => and_congr_right fun h => by
      have hm := hB.cutSign_mul_im_neg hφ h.1 (by linarith [h.2, hB.height_pos])
      simp only [cond_false, neg_one_mul, neg_pos]
      exact ⟨fun hs => neg_of_mul_neg_right hm hs.le, fun hi => pos_of_mul_neg_left hm hi.le⟩
  refine ⟨(Homeomorph.setCongr hsrc).trans E, fun z => ?_, fun z => het _⟩
  obtain ⟨l, s, hl, hs, hz⟩ := hE (Homeomorph.setCongr hsrc z)
  exact ⟨l, s, hl, by simpa using hs, hz⟩

/-- Above the height the part where the cut suture function is negative is a copy of the sheet. -/
theorem exists_copy_neg (hφ : P.IsSheet φ) :
    ∃ e : {z // z ∈ P.cutAbove φ c ε ∧ P.cutSign φ z < 0} ≃ₜ P.sheetAbove φ c,
      (∀ z, ∃ (l : {l // l ∈ P.sheet φ ∧ 0 < P.height l}) (s : Ioo (-1 : ℝ) 1),
        l.1 = (e z).1 ∧ 0 < s.1 ∧ C.sheetBand (l, s) = z.1) ∧
      ∀ z, P.height (e z).1 = c ↔ P.height z.1 = c := by
  obtain ⟨E, hE, het⟩ := hB.toIsThin.exists_copy hB.four_mul_height_le hφ true
  have hsrc : {z | z ∈ P.cutAbove φ c ε ∧ P.cutSign φ z < 0} =
      {z | z ∈ P.cutAbove φ c ε ∧ 0 < (bif true then (1 : ℝ) else -1) * (φ z).im} :=
    Set.ext fun z => and_congr_right fun h => by
      have hm := hB.cutSign_mul_im_neg hφ h.1 (by linarith [h.2, hB.height_pos])
      simp only [cond_true, one_mul]
      exact ⟨fun hs => pos_of_mul_neg_right hm hs.le, fun hi => neg_of_mul_neg_left hm hi.le⟩
  refine ⟨(Homeomorph.setCongr hsrc).trans E, fun z => ?_, fun z => het _⟩
  obtain ⟨l, s, hl, hs, hz⟩ := hE (Homeomorph.setCongr hsrc z)
  exact ⟨l, s, hl, by simpa using hs, hz⟩

end Bounds.IsFine

end CutCollar

end Canon.Sutured

end
