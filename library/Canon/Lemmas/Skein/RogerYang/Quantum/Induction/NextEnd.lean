/-
The ends of a link above a height at a puncture, and the lowest of them made straight.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Parity
import Canon.Lemmas.Skein.RogerYang.Quantum.TopPair

/-!
# The next end above a height

The lowest end above a height at a puncture which is free of the link is made straight by a
motion which fixes everything up to that height.

## Main definitions and statements

* `Skein.RogerYang.Quantum.endsAbove`: the ends above a height at a puncture.
* `Skein.RogerYang.Quantum.height_le_of_endsAbove_eq_empty`: with none the link is below it.
* `Skein.RogerYang.Quantum.exists_straightNext`: the lowest of them made straight.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.RogerYang.Quantum

open Straighten Merge

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar} {v : Sbar} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}

open scoped _root_.Classical in
/-- The ends of `a` over `v` whose middle point is above the height `y`. -/
def endsAbove (a : Fin m → ℝ × ℝ → Sbar × ℝ) (v : Sbar) (y : ℝ) : Finset (Fin m × Bool) :=
  Finset.univ.filter fun q => endPoint (a q.1) q.2 = v ∧ y < (a q.1 (endFlip q.2 (0, 0))).2

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
theorem mem_endsAbove {y : ℝ} {q : Fin m × Bool} : q ∈ endsAbove a v y ↔
    endPoint (a q.1) q.2 = v ∧ y < (a q.1 (endFlip q.2 (0, 0))).2 := by
  simp [endsAbove]

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- An end which does not contain a point over its puncture is on one side of it. -/
theorem height_side (hP : IsLinkParam V c a) {y : ℝ} (hy : (v, y) ∉ bandSystemSet c a)
    {q : Fin m × Bool} (hq : endPoint (a q.1) q.2 = v) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    y ≠ (a q.1 (endFlip q.2 (0, s))).2 ∧ (y < (a q.1 (endFlip q.2 (0, s))).2 ↔
      y < (a q.1 (endFlip q.2 (0, 0))).2) := by
  have hne : ∀ t ∈ Icc (-1 : ℝ) 1, y ≠ (a q.1 (endFlip q.2 (0, t))).2 := fun t ht e =>
    hy (Or.inr (mem_iUnion.2 ⟨q.1, _, endFlip_zero_mem_bandRect q.2 ht,
      Prod.ext ((fst_apply_end hP q ht).trans hq) e.symm⟩))
  have hc : ContinuousOn (fun t => (a q.1 (endFlip q.2 (0, t))).2) (Icc (-1 : ℝ) 1) :=
    continuous_snd.comp_continuousOn ((hP.isArcParam q.1).contMDiffOn.continuousOn.comp
      ((contDiff_endFlip q.2).continuous.comp (Continuous.prodMk_right 0)).continuousOn
      fun t ht => endFlip_zero_mem_bandRect q.2 ht)
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hoc := (isPreconnected_Icc.image _ hc).ordConnected
  refine ⟨hne s hs, fun h => ?_, fun h => ?_⟩ <;> by_contra hcon
  · obtain ⟨t, ht, e⟩ := hoc.out (mem_image_of_mem _ h0) (mem_image_of_mem _ hs)
      ⟨not_lt.1 hcon, h.le⟩
    exact hne t ht e.symm
  · obtain ⟨t, ht, e⟩ := hoc.out (mem_image_of_mem _ hs) (mem_image_of_mem _ h0)
      ⟨not_lt.1 hcon, h.le⟩
    exact hne t ht e.symm

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- Without ends above a free height the link over the puncture is below it. -/
theorem height_le_of_endsAbove_eq_empty (hP : IsLinkParam V c a) (hv : v ∈ V) {top : ℝ}
    (hfree : (v, top) ∉ bandSystemSet c a) (h : endsAbove a v top = ∅) {y : ℝ}
    (hy : (v, y) ∈ bandSystemSet c a) : y ≤ top := by
  rcases hy with hy | hy
  · exact absurd hv (hP.2.1 _ hy)
  obtain ⟨k, p, hp, e⟩ := mem_iUnion.1 hy
  obtain ⟨b, hpe, hpb⟩ := exists_end_of_mem hP hp (by rw [e]; exact hv)
  have hq : endPoint (a k) b = v := hpb.symm.trans (by rw [e])
  rw [hpe] at e
  by_contra hlt
  have h0 := ((height_side hP hfree (q := (k, b)) hq hp.2).2).1 (by
    rw [e]; exact not_le.1 hlt)
  exact (Finset.eq_empty_iff_forall_notMem.1 h (k, b)) (mem_endsAbove.2 ⟨hq, h0⟩)

/-- **The next end made straight.**  A motion which fixes everything up to a free height makes
the lowest end above it straight, with no other end up to a higher height, above which are fewer
ends. -/
theorem exists_straightNext (hP : IsLinkParam V c a) (hv : v ∈ V)
    {χ : OpenPartialHomeomorph Sbar ℂ} (hχ : IsEndChart V χ v) {ζ : ℂ} (hζ : ζ ≠ 0) {top : ℝ}
    (hfree : (v, top) ∉ bandSystemSet c a) (hne : endsAbove a v top ≠ ∅) :
    ∃ (Ξ : ℝ → (Sbar × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ (Sbar × ℝ))
      (q : Fin m × Bool) (μ w δ hi : ℝ), IsMotion V Ξ ∧ (∀ u x, x.2 ≤ top → Ξ u x = x) ∧
      top < μ - w ∧ μ + w < hi ∧ IsStraightEnd χ (Ξ 1 ∘ a q.1 ∘ endFlip q.2) δ ζ μ w ∧
      (∀ k, ∀ p ∈ bandRect, (Ξ 1 (a k p)).1 = v → (Ξ 1 (a k p)).2 ∈ Icc top hi →
        k = q.1 ∧ (endFlip q.2 p).1 = 0) ∧
      ∀ y, μ + w ≤ y → (endsAbove (fun j => Ξ 1 ∘ a j) v y).card < (endsAbove a v top).card := by
  classical
  obtain ⟨q, hq, hmin⟩ := (endsAbove a v top).exists_min_image (fun r => endCentre (a r.1) r.2)
    (Finset.nonempty_iff_ne_empty.2 hne)
  obtain ⟨hqv, hqt⟩ := mem_endsAbove.1 hq
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  set μ := endCentre (a q.1) q.2 with hμ
  set w := endHalfWidth (a q.1) q.2 with hw
  have hdown : (a q.1 (endFlip q.2 (0, -1))).2 = μ - w ∧
      (a q.1 (endFlip q.2 (0, 1))).2 = μ + w := by
    constructor <;> simp only [μ, w, endCentre, endHalfWidth] <;> ring
  have hlo : top < μ - w := hdown.1 ▸ ((height_side hP hfree hqv (by norm_num)).2).2 hqt
  -- the other ends above are higher
  obtain ⟨hi₀, hhi₀, hother⟩ : ∃ hi₀, μ + w < hi₀ ∧ ∀ r ∈ endsAbove a v top, r ≠ q →
      ∀ s ∈ Icc (-1 : ℝ) 1, hi₀ < (a r.1 (endFlip r.2 (0, s))).2 := by
    have hev : ∀ᶠ x in 𝓝[>] (μ + w), μ + w < x ∧ ∀ r : Fin m × Bool, r ∈ endsAbove a v top →
        r ≠ q → x < (a r.1 (endFlip r.2 (0, -1))).2 := by
      refine eventually_mem_nhdsWithin.and (eventually_all.2 fun r => ?_)
      by_cases hr : r ∈ endsAbove a v top ∧ r ≠ q
      · obtain ⟨hrA, hrq⟩ := hr
        have hrv := (mem_endsAbove.1 hrA).1
        have hlt : μ < endCentre (a r.1) r.2 := (hmin r hrA).lt_of_ne fun e =>
          hrq (eq_of_endCentre_eq hP (hqv.trans hrv.symm) e).symm
        have h := height_lt_height hP (hqv.trans hrv.symm) hlt
          (right_mem_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1))
          (left_mem_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1))
        rw [hdown.2] at h
        filter_upwards [Ioo_mem_nhdsGT h] with x hx _ _
        exact hx.2
      · exact Eventually.of_forall fun x h₁ h₂ => absurd ⟨h₁, h₂⟩ hr
    obtain ⟨x, hx, hx'⟩ := hev.exists
    refine ⟨x, hx, fun r hr hrq s hs => (hx' r hr hrq).trans_le ?_⟩
    have hI := height_mem_segment hP r hs
    simp only [endCentre, endHalfWidth] at hI
    linarith [hI.1]
  obtain ⟨hi, hhi, hhi'⟩ := exists_between hhi₀
  obtain ⟨Ξ, hΞ, hfix, δ, hst⟩ := exists_motion_straightEnd hP q.1 q.2 (hqv.symm ▸ hχ) hζ
    (O := χ.source ×ˢ Ioo top hi₀) (χ.open_source.prod isOpen_Ioo) fun s hs =>
      ⟨by rw [fst_apply_end hP q hs, hqv]; exact hχ.mem_source,
        hlo.trans_le (height_mem_segment hP q hs).1,
        (height_mem_segment hP q hs).2.trans_lt hhi₀⟩
  have hlow : ∀ u x, x.2 ≤ top → Ξ u x = x := fun u x hx =>
    hfix u x fun h => h.2.1.not_ge hx
  refine ⟨Ξ, q, μ, w, δ, hi, hΞ, hlow, hlo, hhi, hst, fun k p hp hfst hI => ?_, fun y hy => ?_⟩
  · have hpv : (a k p).1 ∈ V := (hΞ.fst_mem_iff 1 _).1 (hfst.symm ▸ hv)
    obtain ⟨b, hpe, hpb⟩ := exists_end_of_mem hP hp hpv
    have hb : endPoint (a k) b = v := by
      rw [← hpb, ← hfst, hΞ.fst_apply 1 _ hpv]
    by_cases hkq : (k, b) = q
    · subst hkq
      refine ⟨rfl, ?_⟩
      rw [hpe, endFlip_endFlip]
    refine absurd hI ?_
    have hval : Ξ 1 (a k p) = a k p := by
      refine hfix 1 _ fun h => ?_
      rw [hpe] at h
      have h1 := ((height_side hP hfree (q := (k, b)) hb hp.2).2).1 h.2.1
      exact (h.2.2.trans (hother (k, b) (mem_endsAbove.2 ⟨hb, h1⟩) hkq p.2 hp.2)).false
    rw [hval, hpe]
    rintro ⟨hI1, hI2⟩
    obtain ⟨hne', hiff⟩ := height_side hP hfree (q := (k, b)) hb hp.2
    have h1 := hiff.1 (lt_of_le_of_ne hI1 hne')
    linarith [hother (k, b) (mem_endsAbove.2 ⟨hb, h1⟩) hkq p.2 hp.2]
  · refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨q, hq, fun h => ?_⟩)
    · intro r hr
      obtain ⟨hr1, hr2⟩ := mem_endsAbove.1 hr
      have hmem := (fst_end hP r h0).1 ▸ (fst_end hP r h0).2
      have hr1' : endPoint (a r.1) r.2 = v := by
        rw [← hr1]
        exact (hΞ.fst_apply 1 (a r.1 (endFlip r.2 (0, 0))) hmem).symm
      refine mem_endsAbove.2 ⟨hr1', ?_⟩
      by_contra hcon
      simp only [Function.comp_apply] at hr2
      rw [hlow 1 _ (not_lt.1 hcon)] at hr2
      linarith [not_lt.1 hcon, hst.2.2.1]
    · obtain ⟨-, hq2⟩ := mem_endsAbove.1 h
      have e : ((Ξ 1 ∘ a q.1) (endFlip q.2 (0, 0))).2 = μ + w * 0 := hst.height_zero h0
      simp only [Function.comp_apply] at hq2 e
      linarith [hst.2.2.1]

end Skein.RogerYang.Quantum
