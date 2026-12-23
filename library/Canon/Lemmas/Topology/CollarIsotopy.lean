/-
A homeomorphism of collared spaces is isotopic to one that is a product in the collars.
-/
import Canon.Lemmas.Topology.CollarRetraction
import Mathlib.Topology.UnitInterval

/-!
# Straightening a homeomorphism in collars by an isotopy

Retracting the part of depth at most `s` of a collar onto the bottom, and recording the depth cut
off at `s`, embeds the space for every `s`, also for `s = 0`, where it is the identity.  A
homeomorphism that carries bottom onto bottom is transported by these embeddings to a family of
bijections that starts at it and ends at a product in the unit collars.

Route: Alexander's trick along the collars; no uniqueness of collars is used.

## Main results

* `Manifold.exists_isotopy_collarPush`
-/

open Set Filter
open Topology unitInterval

namespace Manifold

variable {B X : Type*} [TopologicalSpace B] [CompactSpace B] [TopologicalSpace X] [T2Space X]
  {c : EuclideanHalfSpace 1 × B → X}

/-- The height after retracting the part of depth at most `s` onto the bottom. -/
private noncomputable def slideTo (s r : ℝ) : ℝ := max 0 (min r (3 / 2 * (r - s)))

/-- The retraction of the half-line is continuous in the cut-off and the depth together. -/
private theorem continuous_slideTo : Continuous fun p : ℝ × ℝ => slideTo p.1 p.2 := by
  unfold slideTo
  fun_prop

/-- Depths up to the cut-off are sent to zero. -/
private theorem slideTo_of_le {s r : ℝ} (hr : r ≤ s) : slideTo s r = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

/-- Depths from three times the cut-off on are unchanged. -/
private theorem slideTo_of_three_le {s r : ℝ} (hr : 3 * s ≤ r) (hr0 : 0 ≤ r) :
    slideTo s r = r := by
  rw [slideTo, min_eq_left (by linarith), max_eq_right hr0]

/-- Past the cut-off the retraction of the half-line increases strictly. -/
private theorem strictMonoOn_slideTo {s : ℝ} (hs : 0 ≤ s) : StrictMonoOn (slideTo s) (Ici s) := by
  intro a (ha : s ≤ a) b (hb : s ≤ b) hab
  simp only [slideTo]
  rw [max_eq_right (le_min (hs.trans ha) (by linarith)),
    max_eq_right (le_min (hs.trans hb) (by linarith))]
  exact min_lt_min hab (by linarith)

/-- Every depth is the image of one past the cut-off. -/
private theorem exists_slideTo_eq {s y : ℝ} (hy : 0 ≤ y) :
    ∃ r, s ≤ r ∧ slideTo s r = y := by
  rcases le_or_gt (3 * s) y with h | h
  · exact ⟨y, by linarith, slideTo_of_three_le h hy⟩
  · refine ⟨s + 2 / 3 * y, by linarith, ?_⟩
    rw [slideTo, show 3 / 2 * (s + 2 / 3 * y - s) = y by ring, min_eq_right (by linarith),
      max_eq_right hy]

/-- The retraction of depth `s` and the depth cut off at `s`. -/
private noncomputable def retractTo (c : EuclideanHalfSpace 1 × B → X) (s : ℝ) : X → X × ℝ :=
  Function.extend c
    (fun p => (c (halfLineMk (slideTo s (halfLineCoord p.1)), p.2), min (halfLineCoord p.1) s))
    fun x => (x, s)

omit [TopologicalSpace B] [CompactSpace B] [TopologicalSpace X] [T2Space X] in
/-- On the collar the retraction cuts the depth off and records the part cut off. -/
private theorem retractTo_apply (hc : Function.Injective c) (s : ℝ)
    (p : EuclideanHalfSpace 1 × B) :
    retractTo c s (c p) =
      (c (halfLineMk (slideTo s (halfLineCoord p.1)), p.2), min (halfLineCoord p.1) s) :=
  hc.extend_apply _ _ p

omit [TopologicalSpace B] [CompactSpace B] [TopologicalSpace X] [T2Space X] in
/-- Outside the collar the retraction changes nothing and records the full cut-off. -/
private theorem retractTo_of_notMem {s : ℝ} {x : X} (hx : x ∉ range c) :
    retractTo c s x = (x, s) :=
  Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hx ⟨p, hp⟩

/-- The retraction is continuous in the cut-off and the point together. -/
private theorem continuous_retractTo (hc : IsOpenEmbedding c) :
    Continuous fun q : I × X => retractTo c q.1 q.2 := by
  have hK : IsClosed (c '' ({r | halfLineCoord r ≤ 3} ×ˢ univ)) := by
    refine ((IsCompact.prod ?_ isCompact_univ).image hc.continuous).isClosed
    have : {r : EuclideanHalfSpace 1 | halfLineCoord r ≤ 3} = halfLineMk '' Icc 0 3 := by
      ext r
      refine ⟨fun hr => ⟨_, ⟨halfLineCoord_nonneg r, hr⟩, halfLineMk_coord r⟩, ?_⟩
      rintro ⟨t, ht, rfl⟩
      show halfLineCoord _ ≤ 3
      rw [halfLineCoord_mk_of_nonneg ht.1]
      exact ht.2
    rw [this]
    exact isCompact_Icc.image continuous_halfLineMk
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases hq : q.2 ∈ range c
  · obtain ⟨s, x⟩ := q
    obtain ⟨p, rfl⟩ : x ∈ range c := hq
    refine ((IsOpenEmbedding.id (X := I)).prodMap hc).continuousAt_iff (x := (s, p)) |>.1 ?_
    have hs : Continuous fun w : I × EuclideanHalfSpace 1 × B => ((w.1 : ℝ), halfLineCoord w.2.1) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_halfLineCoord.comp (continuous_fst.comp continuous_snd))
    refine (Continuous.congr ?_ fun w : I × EuclideanHalfSpace 1 × B =>
      (retractTo_apply hc.injective w.1 w.2).symm).continuousAt
    exact (hc.continuous.comp (((continuous_halfLineMk.comp (continuous_slideTo.comp hs))).prodMk
      (continuous_snd.comp continuous_snd))).prodMk (hs.snd.min hs.fst)
  · refine (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)).continuousAt.congr
      (eventually_of_mem ((hK.isOpen_compl.preimage continuous_snd).mem_nhds
        fun h => hq (image_subset_range _ _ h)) fun w hw => ?_)
    by_cases hwc : w.2 ∈ range c
    · obtain ⟨p, hp⟩ := hwc
      have h3 : 3 ≤ halfLineCoord p.1 := le_of_not_ge fun h => hw ⟨p, ⟨h, trivial⟩, hp⟩
      show (w.2, (w.1 : ℝ)) = retractTo c w.1 w.2
      rw [← hp, retractTo_apply hc.injective, slideTo_of_three_le (by linarith [w.1.2.2])
        (halfLineCoord_nonneg _), halfLineMk_coord, min_eq_right (by linarith [w.1.2.2])]
    · exact (retractTo_of_notMem hwc).symm

omit [TopologicalSpace B] [CompactSpace B] [TopologicalSpace X] [T2Space X] in
/-- For a nonnegative cut-off the retraction is injective. -/
private theorem injective_retractTo (hc : Function.Injective c) {s : ℝ} (hs : 0 ≤ s) :
    Function.Injective (retractTo c s) := by
  intro x y h
  by_cases hx : x ∈ range c <;> by_cases hy : y ∈ range c
  · obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    rw [retractTo_apply hc, retractTo_apply hc, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h1' := Prod.mk.inj (hc h1)
    have h3 : slideTo s (halfLineCoord p.1) = slideTo s (halfLineCoord q.1) := by
      have h0 := congrArg halfLineCoord h1'.1
      have hnn : ∀ r, 0 ≤ slideTo s r := fun r => le_max_left _ _
      rwa [halfLineCoord_mk_of_nonneg (hnn _), halfLineCoord_mk_of_nonneg (hnn _)] at h0
    refine congrArg c (Prod.ext (halfLine_ext ?_) h1'.2)
    rcases lt_or_ge (halfLineCoord p.1) s with hp | hp
    · rw [min_eq_left hp.le] at h2
      rcases le_total (halfLineCoord q.1) s with hq | hq
      · rwa [min_eq_left hq] at h2
      · rw [min_eq_right hq] at h2
        linarith
    · rw [min_eq_right hp] at h2
      exact (strictMonoOn_slideTo hs).injOn hp (h2.le.trans (min_le_left _ _)) h3
  · obtain ⟨p, rfl⟩ := hx
    rw [retractTo_apply hc, retractTo_of_notMem hy] at h
    exact absurd ⟨_, (Prod.mk.inj h).1⟩ hy
  · obtain ⟨q, rfl⟩ := hy
    rw [retractTo_apply hc, retractTo_of_notMem hx] at h
    exact absurd ⟨_, (Prod.mk.inj h).1.symm⟩ hx
  · rw [retractTo_of_notMem hx, retractTo_of_notMem hy] at h
    exact (Prod.mk.inj h).1

omit [TopologicalSpace B] [CompactSpace B] [TopologicalSpace X] [T2Space X] in
/-- For the cut-off zero the retraction is the identity and records zero. -/
private theorem retractTo_zero (hc : Function.Injective c) (x : X) :
    retractTo c 0 x = (x, 0) := by
  by_cases hx : x ∈ range c
  · obtain ⟨p, rfl⟩ := hx
    rw [retractTo_apply hc, slideTo_of_three_le (by simpa using halfLineCoord_nonneg p.1)
      (halfLineCoord_nonneg _), halfLineMk_coord, min_eq_right (halfLineCoord_nonneg _)]
  · exact retractTo_of_notMem hx

omit [TopologicalSpace B] [CompactSpace B] [TopologicalSpace X] [T2Space X] in
/-- The image of the retraction of depth `s`. -/
private theorem mem_range_retractTo (hc : Function.Injective c) {s : ℝ} (hs : 0 ≤ s) {y : X}
    {d : ℝ} : (y, d) ∈ range (retractTo c s) ↔
      d ∈ Icc 0 s ∧ (d = s ∨ ∃ b, y = c (halfLineMk 0, b)) := by
  constructor
  · rintro ⟨x, hx⟩
    by_cases hxc : x ∈ range c
    · obtain ⟨⟨r, b⟩, rfl⟩ := hxc
      rw [retractTo_apply hc, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      refine ⟨⟨le_min (halfLineCoord_nonneg r) hs, min_le_right _ _⟩, ?_⟩
      rcases le_total s (halfLineCoord r) with h | h
      · exact .inl (min_eq_right h)
      · exact .inr ⟨b, by rw [slideTo_of_le h]⟩
    · rw [retractTo_of_notMem hxc, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact ⟨⟨hs, le_rfl⟩, .inl rfl⟩
  · rintro ⟨hd, rfl | ⟨b, rfl⟩⟩
    · by_cases hy : y ∈ range c
      · obtain ⟨⟨q, b⟩, rfl⟩ := hy
        obtain ⟨r, hr, hrq⟩ := exists_slideTo_eq (s := d) (halfLineCoord_nonneg q)
        refine ⟨c (halfLineMk r, b), ?_⟩
        rw [retractTo_apply hc, halfLineCoord_mk_of_nonneg (hs.trans hr), hrq, halfLineMk_coord,
          min_eq_right hr]
      · exact ⟨y, retractTo_of_notMem hy⟩
    · refine ⟨c (halfLineMk d, b), ?_⟩
      rw [retractTo_apply hc, halfLineCoord_mk_of_nonneg hd.1, slideTo_of_le hd.2,
        min_eq_left hd.2]

/-- **Straightening a homeomorphism in collars by an isotopy.**  A homeomorphism of collared
compact spaces that carries bottom onto bottom is joined through bijections to one that is a
product in the unit collars. -/
theorem exists_isotopy_collarPush [CompactSpace X] {B' Y : Type*} [TopologicalSpace B']
    [CompactSpace B'] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {cY : EuclideanHalfSpace 1 × B' → Y} (hc : IsOpenEmbedding c) (hcY : IsOpenEmbedding cY)
    (e : X ≃ₜ Y) (e' : B ≃ B') (hbot : ∀ b, e (c (halfLineMk 0, b)) = cY (halfLineMk 0, e' b)) :
    ∃ F : C(I × X, Y), (∀ s, Function.Bijective fun x => F (s, x)) ∧ (∀ x, F (0, x) = e x) ∧
      ∀ r b, halfLineCoord r ≤ 1 → F (1, c (r, b)) = cY (r, e' b) := by
  let Θ : I × Y → I × Y × ℝ := fun q => (q.1, retractTo cY q.1 q.2)
  have hΘ : IsClosedEmbedding Θ :=
    (continuous_fst.prodMk (continuous_retractTo hcY)).isClosedEmbedding fun p q h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext h1 (injective_retractTo hcY.injective q.1.2.1 (by rwa [h1] at h2))
  have hbot' : ∀ y, (∃ b, y = c (halfLineMk 0, b)) ↔ ∃ b, e y = cY (halfLineMk 0, b) := fun y =>
    ⟨fun ⟨b, hb⟩ => ⟨e' b, hb ▸ hbot b⟩, fun ⟨b, hb⟩ =>
      ⟨e'.symm b, e.injective (by rw [hbot, e'.apply_symm_apply, hb])⟩⟩
  have hex : ∀ q : I × X,
      ∃ y, retractTo cY q.1 y = (e (retractTo c q.1 q.2).1, (retractTo c q.1 q.2).2) := fun q => by
    obtain ⟨hd, hor⟩ := (mem_range_retractTo hc.injective q.1.2.1).1
      (mem_range_self (f := retractTo c q.1) q.2)
    exact (mem_range_retractTo hcY.injective q.1.2.1).2 ⟨hd, hor.imp id (hbot' _).1⟩
  choose F hF using hex
  have hR := continuous_retractTo hc
  have hFc : Continuous F := by
    have h : Continuous fun q : I × X => (q.1, F q) := by
      refine hΘ.isEmbedding.continuous_iff.2 ((continuous_fst.prodMk
        ((e.continuous.comp hR.fst).prodMk hR.snd)).congr fun q => ?_)
      show _ = (q.1, retractTo cY q.1 (F q))
      rw [hF]
      rfl
    exact h.snd
  refine ⟨⟨F, hFc⟩, fun s => ⟨fun x y h => ?_, fun y => ?_⟩, fun x => ?_, fun r b hr => ?_⟩
  · have h' := (hF (s, x)).symm.trans ((congrArg _ h).trans (hF (s, y)))
    obtain ⟨h1, h2⟩ := Prod.mk.inj h'
    exact injective_retractTo hc.injective s.2.1 (Prod.ext (e.injective h1) h2)
  · obtain ⟨hd, hor⟩ := (mem_range_retractTo hcY.injective s.2.1).1
      (mem_range_self (f := retractTo cY s) y)
    obtain ⟨x, hx⟩ : (e.symm (retractTo cY s y).1, (retractTo cY s y).2) ∈ range (retractTo c s) :=
      (mem_range_retractTo hc.injective s.2.1).2
        ⟨hd, hor.imp id fun h => (hbot' _).2 (by rwa [e.apply_symm_apply])⟩
    refine ⟨x, injective_retractTo hcY.injective s.2.1 ((hF (s, x)).trans ?_)⟩
    simp [hx]
  · refine injective_retractTo hcY.injective le_rfl ((hF (0, x)).trans ?_)
    show (e (retractTo c 0 x).1, (retractTo c 0 x).2) = retractTo cY 0 (e x)
    rw [retractTo_zero hc.injective, retractTo_zero hcY.injective]
  · refine injective_retractTo hcY.injective zero_le_one ((hF (1, c (r, b))).trans ?_)
    show (e (retractTo c (1 : ℝ) (c (r, b))).1, (retractTo c (1 : ℝ) (c (r, b))).2) = _
    rw [retractTo_apply hc.injective, retractTo_apply hcY.injective, slideTo_of_le hr, hbot]

end Manifold
