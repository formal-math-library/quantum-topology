import Canon.Lemmas.Skein.Cable
import Canon.Skein.CableOf

/-!
# Parallel copies of a framed link

Up to isotopy, the links that consist of `k` parallel copies of a framed link are those made of any
`k` disjoint sub-bands of each of its bands.

## Main results

* `Skein.FramedLink.exists_isCableOf_isotopic_iff`
-/

open Set
open scoped Manifold ContDiff

namespace Skein.FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- **Parallel copies of a framed link.**  Let `L` consist of the bands `b`, and let `P` consist of
`k` sub-bands of every band, over disjoint intervals `[u j, v j]` in their order.  Then the links
isotopic to `P` are those isotopic to `k` parallel copies of `L`. -/
theorem exists_isCableOf_isotopic_iff {n k : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {L P : FramedLink I M} (hL : (L : Set M) = bandSet b) {u v : ℕ → ℝ}
    (huv : ∀ j < k, u j < v j) (hlo : ∀ j < k, -1 ≤ u j) (hhi : ∀ j < k, v j ≤ 1)
    (hord : ∀ j' < k, ∀ j < j', v j < u j')
    (hP : (P : Set M) = ⋃ i, b i '' (univ ×ˢ ⋃ j ∈ Finset.range k, Icc (u j) (v j)))
    (L' : FramedLink I M) : (∃ C : FramedLink I M, C.IsCableOf k L ∧ C.IsotopicB L') ↔
      P.IsotopicB L' := by
  have h : (cable I b fun _ => k).IsotopicB P :=
    (cable_bandIsotopic hb (fun _ => k) (fun _ => u) (fun _ => v) (fun _ => huv) (fun _ => hlo)
      (fun _ => hhi) (fun _ => hord) P hP).isotopic
  constructor
  · rintro ⟨_, ⟨n', b', hb', hL', rfl⟩, hC⟩
    have h' := isotopic_cable_const hb hb' (hL.symm.trans hL') k
    exact .trans _ _ _ (.symm _ _ h) (.trans _ _ _ (.symm _ _ h') hC)
  · exact fun hC => ⟨_, ⟨n, b, hb, hL, rfl⟩, .trans _ _ _ h hC⟩

end Skein.FramedLink
