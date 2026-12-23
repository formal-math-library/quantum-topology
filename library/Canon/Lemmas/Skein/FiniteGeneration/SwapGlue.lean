/-
The strip swap in a cut system: the systems of curves which it produces are in general position
and have smaller complexity.
-/
import Canon.Lemmas.Skein.FiniteGeneration.CutAssembly
import Canon.Lemmas.Skein.FiniteGeneration.SwapStrip

/-!
# The strip swap in a cut system

Let `cs` be a cut system of the oriented surface `F` and let `K` be a closed core curve of the
thickened surface `F × ℝ` in general position with respect to `cs`.  The strip swap
(`Skein.StripSwap.IsSwapOf`) is performed in a rectangle of a chart `e` of `F` around a segment
of an edge of `cs`: the rectangle meets the edges only in the axis `t = 0` of the chart, it
contains no end point of an edge, and near it the second coordinate of the plane chart around
the edge is a nonzero multiple of the second coordinate of `e`.  This file shows that the
systems of curves produced by the swap are then in general position with respect to `cs`, with
fewer points over the edges than `K`.

## Main results

* `Skein.CutSystem.IsGood.of_isSwapOf`: a system of curves produced by the strip swap is in
  general position.
* `Skein.CutSystem.complexity_lt_of_isSwapOf`: it has smaller complexity.
* `Skein.CutSystem.IsGood.of_range_eq`: general position, the points over the edges and the
  span of the links depend only on the set of points of a closed curve.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.CutSystem

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [FiniteDimensional ℝ E] [IsManifold I ∞ F] {cs : CutSystem I F} {o : Manifold.Orientation I F}

/-- **The curves of a strip swap are in general position.**  Let the closed curve `K` be in
general position with respect to the cut system, and let the strip swap be performed in a
rectangle of the chart `e` which meets the edges only in the axis of `e`, meets no edge other
than `a`, contains no end point of an edge, and near which the second coordinate of the plane
chart around `a` is `σ` times the second coordinate of `e`, `σ ≠ 0`.  Then every system of
curves produced by the swap is in general position. -/
theorem IsGood.of_isSwapOf {K : ℝ → F × ℝ} (hK : cs.IsGood o (fun _ : Fin 1 => K))
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {d : ℝ} {n : ℕ}
    {c : Fin n → ℝ → F × ℝ} (hc : StripSwap.IsSwapOf (thickenedOrientation o) K e d c)
    (he : e.target = univ) {a : cs.Edge}
    (haxis : cs.graph ∩ StripSwap.rect e d ⊆ e.symm '' {v | v 1 = 0})
    (hother : ∀ a', a' ≠ a → Disjoint (cs.edgeSet a') (StripSwap.rect e d))
    (hends : ∀ a', ∀ x ∈ edgeEnds (cs.ray a'), cs.edge a' (x, 0) ∉ StripSwap.rect e d)
    {σ : ℝ} (hσ : σ ≠ 0) {U : Set F} (hU : IsOpen U) (hrU : StripSwap.rect e d ⊆ U)
    (hcoord : ∀ y ∈ U, (planeCoord (cs.edge a) y).2 = σ * e y 1) : cs.IsGood o c := by
  have hinj : Injective e.symm := fun v w hvw =>
    e.symm.injOn (by simp [he]) (by simp [he]) hvw
  -- a point of the rectangle on the graph lies on the axis
  have hax : ∀ y ∈ StripSwap.rect e d, y ∈ cs.graph →
      ∃ ξ : ℝ, 0 ≤ ξ ∧ ξ ≤ 1 ∧ y = e.symm !₂[ξ, 0] := by
    rintro y hy hg
    obtain ⟨v, hv, rfl⟩ := haxis ⟨hg, hy⟩
    obtain ⟨w, hw, hwv⟩ := hy
    obtain rfl := hinj hwv
    refine ⟨w 0, hw.1, hw.2.1, congrArg e.symm ?_⟩
    ext i
    fin_cases i
    · simp
    · simpa using hv
  refine ⟨hc.core, hc.regular, fun a' i s hs => ?_, fun a' x hx i s hs => ?_, ?_⟩
  · by_cases hr : (c i s).1 ∈ StripSwap.rect e d
    · have haa : a' = a := by
        by_contra hne
        exact disjoint_left.1 (hother a' hne) hs hr
      subst haa
      obtain ⟨ξ, hξ0, hξ1, hξ⟩ := hax _ hr (cs.edgeSet_subset_graph a' hs)
      have h1 := hc.transverse i s ξ hξ0 hξ1 hξ
      have hcont : ContinuousAt (fun r => (c i r).1) s :=
        (continuous_fst.comp (hc.core.1 i).continuous).continuousAt
      have hev : (fun r => (planeCoord (cs.edge a') (c i r).1).2) =ᶠ[𝓝 s]
          fun r => σ * e (c i r).1 1 := by
        filter_upwards [hcont.preimage_mem_nhds (hU.mem_nhds (hrU hr))] with r hr'
        exact hcoord _ hr'
      rw [hev.deriv_eq, deriv_const_mul_field]
      exact mul_ne_zero hσ h1
    · exact hc.transfer (fun y => (planeCoord (cs.edge a') y).2) i s hr fun s' hs' =>
        hK.deriv_ne_zero a' 0 s' (by rw [hs']; exact hs)
  · by_cases hr : (c i s).1 ∈ StripSwap.rect e d
    · exact hends a' x hx (hs ▸ hr)
    · obtain ⟨s', hs'⟩ := hc.shadow i s hr
      exact hK.ne_end a' x hx 0 s' (hs'.trans hs)
  · refine disjoint_left.2 fun y hy hg => ?_
    obtain ⟨ξ, t, rfl, hξ0, hξ1, ht, ht0⟩ := hc.crossing y hy
    have hr : e.symm !₂[ξ, t] ∈ StripSwap.rect e d := ⟨!₂[ξ, t], by simpa using ⟨hξ0, hξ1, ht⟩, rfl⟩
    obtain ⟨ξ', -, -, hξ'⟩ := hax _ hr hg
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) (hinj hξ')
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h2
    exact ht0 (by simpa using h2)

/-- **The curves of a strip swap have smaller complexity.**  If the rectangle of the strip swap
meets the edges of the cut system only in the axis of its chart, and the two strands of `K`
cross the edges there, then every system of curves produced by the swap has fewer points over
the edges than `K`, provided `K` has finitely many. -/
theorem complexity_lt_of_isSwapOf {K : ℝ → F × ℝ}
    (hfin : (cs.hits (fun _ : Fin 1 => K)).Finite)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {d : ℝ} {n : ℕ}
    {c : Fin n → ℝ → F × ℝ} (hc : StripSwap.IsSwapOf (thickenedOrientation o) K e d c)
    (haxis : cs.graph ∩ StripSwap.rect e d ⊆ e.symm '' {v | v 1 = 0})
    (h0 : e.symm !₂[0, 0] ∈ cs.graph) (h1 : e.symm !₂[1, 0] ∈ cs.graph) :
    cs.complexity c < cs.complexity (fun _ : Fin 1 => K) := by
  have hset : cs.hits (fun _ : Fin 1 => K) = {x | (∃ s, K s = x) ∧ x.1 ∈ cs.graph} := by
    ext x
    exact ⟨fun ⟨⟨_, s, hs⟩, hg⟩ => ⟨⟨s, hs⟩, hg⟩, fun ⟨⟨s, hs⟩, hg⟩ => ⟨⟨0, s, hs⟩, hg⟩⟩
  have h := (hc.hits cs.graph haxis h0 h1 (hset ▸ hfin)).2
  rw [complexity, complexity, hset]
  exact h

variable [T2Space F]

/-- **General position depends only on the set of points of a closed curve.**  A closed core
curve with regular shadow without crossings which has the same points as a closed core curve in
general position with respect to the cut system is in general position, with the same points
over the edges and the same span of the classes of the framed links with this core. -/
theorem IsGood.of_range_eq {K : Fin 1 → ℝ → F × ℝ} (hK : cs.IsGood o K) {K' : ℝ → F × ℝ}
    (hc : IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => K'))
    (hreg : IsRegularOver (thickenedOrientation o) Prod.fst (fun _ : Fin 1 => K') univ)
    (hcross : crossingSet Prod.fst (fun _ : Fin 1 => K') = ∅) (hrange : range K' = range (K 0))
    (R : Type*) [CommRing R] (A : Rˣ) :
    cs.IsGood o (fun _ : Fin 1 => K') ∧ cs.hits (fun _ : Fin 1 => K') = cs.hits K ∧
      coreSpan (thickenedOrientation o) R A (fun _ : Fin 1 => K') =
        coreSpan (thickenedOrientation o) R A K := by
  have hpts : ∀ x : F × ℝ, (∃ (_ : Fin 1) (s : ℝ), K' s = x) ↔ ∃ i s, K i s = x := by
    intro x
    constructor
    · rintro ⟨-, s, hs⟩
      obtain ⟨s', hs'⟩ : x ∈ range (K 0) := hrange ▸ ⟨s, hs⟩
      exact ⟨0, s', hs'⟩
    · rintro ⟨i, s, hs⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain ⟨s', hs'⟩ : x ∈ range K' := hrange ▸ ⟨s, hs⟩
      exact ⟨0, s', hs'⟩
  obtain ⟨hg, hh⟩ := hK.of_points hc hreg hcross isOpen_univ (subset_univ _) fun x _ => hpts x
  refine ⟨hg, hh, coreSpan_eq_of_iUnion_range_eq _ R A hc hK.isCoreSystem ?_⟩
  ext x
  simp only [mem_iUnion, mem_range]
  exact hpts x

end Skein.CutSystem
