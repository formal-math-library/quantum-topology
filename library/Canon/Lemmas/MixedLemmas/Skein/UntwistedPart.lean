/-
Rectangles inside the rectangles of a system of bands.
-/
import Canon.Lemmas.Skein.TangleStack
import Canon.Skein.MarkedLink

/-!
# Parts of rectangles

A rectangle inside a rectangle of a system of bands, from end to end, gives a system of bands again,
and a part of an untwisted rectangle is untwisted.

## Main results

* `MixedLemmas.Skein.isBandSystem_comp_rect`: parts of the rectangles of a system of bands.
* `MixedLemmas.Skein.isUntwistedBand_comp`: parts of untwisted rectangles.
-/

open Set Function _root_.Skein
open scoped Manifold ContDiff

namespace MixedLemmas.Skein

/-- The points of the two ends of the rectangle. -/
theorem mem_bandRect_end {t s : ℝ} (ht : t = 0 ∨ t = 1) (hs : s ∈ Icc (-1 : ℝ) 1) :
    (t, s) ∈ bandRect := by
  rcases ht with rfl | rfl
  exacts [⟨⟨le_rfl, zero_le_one⟩, hs⟩, ⟨⟨zero_le_one, le_rfl⟩, hs⟩]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Parts of the rectangles of a system of bands, which run from end to end, are a system of
bands together with its annuli. -/
theorem isBandSystem_comp_rect {n m m' : ℕ} {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M}
    (h : IsBandSystem I c a) {τ : Fin m' → Fin m} (hτ : Injective τ)
    {Λ : Fin m' → ℝ × ℝ → ℝ × ℝ} (hΛ : ∀ j, ContDiffOn ℝ ∞ (Λ j) bandRect)
    (hm : ∀ j, MapsTo (Λ j) bandRect bandRect) (hi : ∀ j, InjOn (Λ j) bandRect)
    (hd : ∀ j, ∀ p ∈ bandRect, Injective (fderivWithin ℝ (Λ j) bandRect p))
    (he : ∀ j, ∀ p ∈ bandRect, (Λ j p).1 = 0 ∨ (Λ j p).1 = 1 ↔ p.1 = 0 ∨ p.1 = 1) :
    IsBandSystem I c fun j => a (τ j) ∘ Λ j := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, fun j => (h2 _).comp (hΛ j).contMDiffOn (hm j), fun j p hp => ?_,
    fun i j p hp q hq hpq => ?_, fun j p hp => (h5 _ _ (hm j hp)).trans (he j p hp),
    h6.mono_right (iUnion_subset fun j => ?_)⟩
  · show Injective (mfderivWithin _ _ (a (τ j) ∘ Λ j) bandRect p)
    rw [mfderivWithin_comp p ((h2 _).mdifferentiableOn (by simp) _ (hm j hp))
      ((hΛ j).differentiableOn (by simp) p hp).mdifferentiableWithinAt (hm j)
      (TangleStack.uniqueMDiffOn_bandRect p hp), mfderivWithin_eq_fderivWithin]
    exact (h3 _ _ (hm j hp)).comp (hd j p hp)
  · obtain ⟨hij, h7⟩ := h4 _ _ _ (hm i hp) _ (hm j hq) hpq
    obtain rfl := hτ hij
    exact ⟨rfl, hi i hp hq h7⟩
  · rw [image_comp]
    exact (image_mono (hm j).image_subset).trans (subset_iUnion (fun j => a j '' bandRect) (τ j))

/-- **A part of an untwisted rectangle**, which runs from end to end, is untwisted. -/
theorem isUntwistedBand_comp {g : ℝ × ℝ → M × ℝ} (hg : IsUntwistedBand I g) {Λ : ℝ × ℝ → ℝ × ℝ}
    (hΛ : ContDiffOn ℝ ∞ Λ bandRect) (hm : MapsTo Λ bandRect bandRect) (hi : InjOn Λ bandRect)
    (hd : ∀ p ∈ bandRect, Injective (fderivWithin ℝ Λ bandRect p))
    (he : ∀ p ∈ bandRect, (Λ p).1 = 0 ∨ (Λ p).1 = 1 ↔ p.1 = 0 ∨ p.1 = 1) :
    IsUntwistedBand I (g ∘ Λ) := by
  obtain ⟨G, ⟨-, hs⟩, hb, hG, h0, hf⟩ := hg
  refine ⟨fun u j => G u j ∘ Λ, ⟨fun i => i.elim0, fun j => ?_⟩, fun u hu =>
    isBandSystem_comp_rect (hb u hu) injective_id (fun _ => hΛ) (fun _ => hm) (fun _ => hi)
      (fun _ => hd) fun _ => he,
    fun u hu p hp hp' => hG u hu _ (hm hp) ((he p hp).2 hp'), fun p hp => h0 _ (hm hp),
    fun p hp => ?_⟩
  · exact (hs j).comp (f := fun q : ℝ × ℝ × ℝ => (q.1, Λ q.2))
      ((contDiffOn_fst.prodMk (hΛ.comp contDiffOn_snd fun q hq => hq.2)).contMDiffOn)
      fun q hq => ⟨trivial, hm hq.2⟩
  · show Injective (mfderivWithin _ I ((Prod.fst ∘ G 1 0) ∘ Λ) bandRect p)
    rw [mfderivWithin_comp p ((contMDiff_fst.comp_contMDiffOn
      ((hb 1 (right_mem_Icc.2 zero_le_one)).2.1 0)).mdifferentiableOn (by simp) _ (hm hp))
      (hΛ.differentiableOn (by simp) p hp).mdifferentiableWithinAt hm
      (TangleStack.uniqueMDiffOn_bandRect p hp), mfderivWithin_eq_fderivWithin]
    exact (hf _ (hm hp)).comp (hd p hp)

end MixedLemmas.Skein
