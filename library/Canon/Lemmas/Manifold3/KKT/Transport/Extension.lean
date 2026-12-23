/-
Global extensions of functions that extend locally to a boundary.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Extensions to a boundary from local extensions

A function on a set `S` in which the interior part `T` is dense extends smoothly from `T` to `S`
as soon as it does so near every point: the extensions agree on overlaps by uniqueness of limits.

## Main result

* `Manifold.exists_extension_of_local`.
-/

open Set Filter
open scoped ContDiff Topology

namespace Manifold

/-- A function that extends smoothly from `T` to `S` near every point of `S`, with `T` dense in
`S`, extends smoothly to all of `S`, and near every point the extension is the given local one. -/
theorem exists_extension_of_local {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {S T : Set P} (hdense : S ⊆ closure T)
    (hTS : T ⊆ S) (f : P → V) {G : P → P → V}
    (h : ∀ q ∈ S, ∀ᶠ x in 𝓝[S] q, x ∈ T → G q x = f x)
    (hG : ∀ q ∈ S, ∃ U, IsOpen U ∧ q ∈ U ∧ ContDiffOn ℝ ∞ (G q) (S ∩ U)) :
    ∃ F : P → V, ContDiffOn ℝ ∞ F S ∧ (∀ q ∈ T, F q = f q) ∧ ∀ q ∈ S, F q = G q q := by
  have key : ∀ q ∈ S, ∃ U, IsOpen U ∧ q ∈ U ∧ ContDiffOn ℝ ∞ (G q) (S ∩ U) ∧
      ∀ x ∈ S ∩ U, x ∈ T → G q x = f x := by
    intro q hq
    obtain ⟨U, hU, hqU, hc⟩ := hG q hq
    obtain ⟨U', hU', hqU', hsub⟩ := mem_nhdsWithin.1 (h q hq)
    exact ⟨U ∩ U', hU.inter hU', ⟨hqU, hqU'⟩, hc.mono fun x hx => ⟨hx.1, hx.2.1⟩,
      fun x hx hxT => hsub ⟨hx.2.2, hx.1⟩ hxT⟩
  choose! U hU hqU hc he using key
  have heq : ∀ q ∈ S, ∀ x ∈ S ∩ U q, G q x = G x x := by
    intro q hq x hx
    have hne : (𝓝[T] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hdense hx.1)
    have l1 : Tendsto (G q) (𝓝[T] x) (𝓝 (G q x)) := by
      refine ((hc q hq).continuousOn x hx).mono_left (le_of_eq_of_le ?_ (nhdsWithin_mono x
        (inter_subset_inter_left (U q) hTS)))
      exact (nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds
        ((hU q hq).mem_nhds hx.2))).symm
    have l2 : Tendsto (G x) (𝓝[T] x) (𝓝 (G x x)) := by
      refine ((hc x hx.1).continuousOn x ⟨hx.1, hqU x hx.1⟩).mono_left (le_of_eq_of_le ?_
        (nhdsWithin_mono x (inter_subset_inter_left (U x) hTS)))
      exact (nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds
        ((hU x hx.1).mem_nhds (hqU x hx.1)))).symm
    refine tendsto_nhds_unique (l1.congr' ?_) l2
    have hev : ∀ᶠ y in 𝓝[T] x, y ∈ T ∧ y ∈ U q ∧ y ∈ U x :=
      Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        (inter_mem ((hU q hq).mem_nhds hx.2) ((hU x hx.1).mem_nhds (hqU x hx.1))))
    filter_upwards [hev] with y hy
    rw [he q hq y ⟨hTS hy.1, hy.2.1⟩ hy.1, he x hx.1 y ⟨hTS hy.1, hy.2.2⟩ hy.1]
  refine ⟨fun x => G x x, fun q hq => ?_,
    fun q hq => he q (hTS hq) q ⟨hTS hq, hqU q (hTS hq)⟩ hq, fun q _ => rfl⟩
  have hmem : S ∩ U q ∈ 𝓝[S] q :=
    inter_mem_nhdsWithin S ((hU q hq).mem_nhds (hqU q hq))
  refine ((hc q hq q ⟨hq, hqU q hq⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq ?_ rfl
  filter_upwards [hmem] with x hx using (heq q hq x hx).symm

end Manifold
