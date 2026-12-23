/-
Families of bands of a manifold from local pieces on the closed strip.
-/
import Canon.Lemmas.Skein.StripExtension
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Bands of a manifold from local pieces

A band of a manifold `M` is a smooth map of the whole plane `ℝ × ℝ`, but only its values on the
closed strip `ℝ × [-1, 1]` matter.  When a band is put together from pieces (lengthwise pieces of
other bands, strips seen through a chart), the pieces agree on the closed strip only.  This file
shows that maps of the closed strip which are given, near every point of the strip, by a smooth
map with injective differential, and which are jointly injective modulo the period, extend to a
family of bands of `M`.  It is the manifold version of `Skein.exists_isBandFamily_of_local`.

## Main results

* `Skein.mfderiv_eq_of_eqOn_strip_nhds`: two maps which agree near a point of the closed strip,
  on the strip, have the same differential at this point.
* `Skein.exists_isBandFamily_of_local_strip`: a family of bands from local pieces.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Two maps into a manifold which agree, on the closed strip `|t| ≤ 1`, near a point of the
strip have the same differential at this point: the closed strip is a set of unique
differentiability. -/
theorem mfderiv_eq_of_eqOn_strip_nhds {f g : ℝ × ℝ → M} {s t : ℝ} {O : Set (ℝ × ℝ)}
    (hO : O ∈ 𝓝 ((s, t) : ℝ × ℝ)) (ht : |t| ≤ 1)
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I f (s, t))
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I g (s, t))
    (h : ∀ q ∈ O, |q.2| ≤ 1 → f q = g q) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s, t) = mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, t) := by
  have hud : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) (s, t) :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
      (uniqueDiffWithinAt_univ.prod (uniqueDiffOn_Icc (by norm_num) t (abs_le.1 ht)))
  have hev : f =ᶠ[𝓝[(univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1] ((s, t) : ℝ × ℝ)] g := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hO, self_mem_nhdsWithin] with q hq hq'
    exact h q hq (abs_le.2 hq'.2)
  rw [← mfderivWithin_eq_mfderiv hud hf, ← mfderivWithin_eq_mfderiv hud hg]
  exact hev.mfderivWithin_eq (h _ (mem_of_mem_nhds hO) ht)

/-- **Bands of a manifold from local pieces.**  Maps `F i` of the closed strip `ℝ × [-1, 1]`
into the interior of the manifold `M` which have period `1`, agree near every point of the
strip, on the strip, with a smooth map whose differential at the point is injective, and are
jointly injective modulo the period, extend to a family of bands of `M`.  Outside the closed
strip the local pieces need not agree. -/
theorem exists_isBandFamily_of_local_strip [IsManifold I ∞ M] {n : ℕ}
    (F : Fin n → ℝ × ℝ → M)
    (hper : ∀ i s t, |t| ≤ 1 → F i (s + 1, t) = F i (s, t))
    (hint : ∀ i s t, |t| ≤ 1 → I.IsInteriorPoint (F i (s, t)))
    (hloc : ∀ i s t, |t| ≤ 1 → ∃ O ∈ 𝓝 ((s, t) : ℝ × ℝ), ∃ R : ℝ × ℝ → M,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ R O ∧ (∀ q ∈ O, |q.2| ≤ 1 → F i q = R q) ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I R (s, t)))
    (hinj : ∀ i j s t s' t', |t| ≤ 1 → |t'| ≤ 1 → F i (s, t) = F j (s', t') →
      i = j ∧ t = t' ∧ ∃ k : ℤ, s' = s + k) :
    ∃ b : Fin n → ℝ × ℝ → M, IsBandFamily I b ∧ ∀ i s t, |t| ≤ 1 → b i (s, t) = F i (s, t) := by
  have hex : ∀ i, ∃ β : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ β ∧
      (∀ s t, β (s + 1, t) = β (s, t)) ∧ ∀ s t, |t| ≤ 1 → β (s, t) = F i (s, t) := fun i =>
    exists_contMDiff_periodic_eqOn_strip (F i) (hper i) (hint i) fun s t ht => by
      obtain ⟨O, hO, R, hR, hFR, -⟩ := hloc i s t ht
      exact ⟨O, hO, R, hR, hFR⟩
  choose b hb hbper hbF using hex
  refine ⟨b, ⟨hb, hbper, fun i s t ht => ?_, fun i j s t s' t' ht ht' h => ?_,
    fun i s t ht => ?_⟩, hbF⟩
  · obtain ⟨O, hO, R, hR, hFR, hRinj⟩ := hloc i s t ht
    rw [mfderiv_eq_of_eqOn_strip_nhds hO ht ((hb i).mdifferentiableAt (by simp))
      ((hR.contMDiffAt hO).mdifferentiableAt (by simp))
      fun q hq hq1 => (hbF i q.1 q.2 hq1).trans (hFR q hq hq1)]
    exact hRinj
  · rw [hbF i s t ht, hbF j s' t' ht'] at h
    exact hinj i j s t s' t' ht ht' h
  · rw [hbF i s t ht]
    exact hint i s t ht

end Skein
