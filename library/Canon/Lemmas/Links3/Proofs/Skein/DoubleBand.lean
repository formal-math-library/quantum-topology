/-
The double of a family of bands is the parallel cable with two copies of every band.
-/
import Canon.Lemmas.Skein.Cable
import Canon.Lemmas.Skein.LinkingSign.DoublePushOff

/-!
# The double of a family of bands and the parallel cable

`Skein.doubleBand b` replaces every band of a family by its two lengthwise sub-bands of quarter
width about the levels `-1/2` and `1/2`.  The official parallel cable `Skein.cable I b k`, taken
with two copies of every band, consists of the sub-bands over the two outer thirds of the strip.
The two are different subsets of the same bands.  As framed links they are the same up to
isotopy: the framed link swept out by the double is joined to the cable by an isotopy of bands,
which moves the two sub-bands inside the given band.

## Main results

* `Published3.Links.bandSet_doubleBand_eq`: the double as the image of two parallel strips.
* `Published3.Links.cable_two_bandIsotopic_doubleBand`: the isotopy, for every family of bands in
  a Hausdorff manifold.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

omit [TopologicalSpace M] in
/-- The double of a family of bands is the image of the two strips `ℝ × [-3/4, -1/4]` and
`ℝ × [1/4, 3/4]` under the bands. -/
theorem bandSet_doubleBand_eq (b : Fin n → ℝ × ℝ → M) :
    bandSet (doubleBand b) = ⋃ i, b i '' (univ ×ˢ ⋃ j ∈ Finset.range 2,
      Icc (-3/4 + (j : ℝ)) (-1/4 + (j : ℝ))) := by
  rw [bandSet_doubleBand]
  ext x
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro (⟨i, s, t, ht, rfl⟩ | ⟨i, s, t, ht, rfl⟩) <;> rw [abs_le] at ht
    · refine ⟨i, (s, -1/2 + t/4), ⟨mem_univ _, mem_iUnion₂.2 ⟨0, by simp, ?_⟩⟩, rfl⟩
      constructor <;> push_cast <;> linarith [ht.1, ht.2]
    · refine ⟨i, (s, 1/2 + t/4), ⟨mem_univ _, mem_iUnion₂.2 ⟨1, by simp, ?_⟩⟩, rfl⟩
      constructor <;> push_cast <;> linarith [ht.1, ht.2]
  · rintro ⟨i, ⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    obtain ⟨j, hj, h1, h2⟩ := mem_iUnion₂.1 ht
    have hj2 : j < 2 := Finset.mem_range.1 hj
    interval_cases j
    · push_cast at h1 h2
      refine Or.inl ⟨i, s, 4 * t + 2, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
      exact congrArg (fun r => b i (s, r)) (by ring)
    · push_cast at h1 h2
      refine Or.inr ⟨i, s, 4 * t - 2, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
      exact congrArg (fun r => b i (s, r)) (by ring)

/-- **The double is the official cable with two copies of every band, up to isotopy.**  For a
family of bands `b` in a Hausdorff manifold, the parallel cable `cable I b k` with `k i = 2` for
every `i` is joined by an isotopy of bands to the framed link swept out by the double of `b`. -/
theorem cable_two_bandIsotopic_doubleBand [IsManifold I ∞ M] [T2Space M] {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) :
    (cable I b fun _ => 2).BandIsotopic (FramedLink.ofSet I (bandSet (doubleBand b))) := by
  refine FramedLink.cable_bandIsotopic hb (fun _ => 2) (fun _ j => -3/4 + (j : ℝ))
    (fun _ j => -1/4 + (j : ℝ)) (fun _ j _ => by linarith)
    (fun _ j _ => by have := Nat.cast_nonneg (α := ℝ) j; linarith) (fun _ j hj => ?_)
    (fun _ j' _ j hj => ?_) _ ?_
  · have : (j : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hj
    linarith
  · have : (j : ℝ) + 1 ≤ j' := by exact_mod_cast hj
    linarith
  · rw [FramedLink.coe_ofSet_bandSet hb.doubleBand, bandSet_doubleBand_eq]

end Published3.Links
