/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Boundary.Leading

/-!
# Plus normal tangles of normal multicurves, with prescribed heights

A multicurve in normal position on a smooth triangulated surface without boundary gives a plus
normal stated tangle (`Skein.IsPlusNormal`): the vertical bands over the multicurve at the
heights read off a smooth function `g` which separates the points of the multicurve on every
edge.  In `Skein.IsNormalParam.exists_isotopicB_plusLift` the function `g` is chosen by the
proof.  Here it is a parameter, and it can be chosen with a prescribed order of the heights of
the points of the multicurve along every edge: when the surface is cut open along edges, the
ends of the cut tangle on a boundary side then have heights which increase along the side, as
the state exchange relation asks.

## Main statements

* `Skein.exists_contMDiff_forall_eq`: a smooth function with given values at finitely many
  points.
* `Skein.exists_contMDiff_monotone_separating`: a smooth function whose values at the points of
  a finite set increase, in steps larger than `2`, along given coordinates on pairwise disjoint
  subsets.
* `Skein.IsNormalParam.exists_isotopicB_isPlusNormal`,
  `Surface.IdealTriangulation.IsNormalCurve.exists_isotopicB_isPlusNormal`: the plus normal
  tangle of a normal multicurve at the heights of a given separating function.
* `Surface.IdealTriangulation.IsNormalCurve.exists_isotopicB_isPlusNormal_of_injOn`: the plus
  normal tangle of a normal multicurve whose heights increase along every edge, in the order of
  a given coordinate of the edge.
-/

open scoped Manifold ContDiff
open Set Surface Skein

universe u v t

namespace Skein

section Heights

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]

/-- **A smooth function with given values at finitely many points.**  On a Hausdorff smooth
manifold of finite dimension there is a smooth real function which takes given values at the
points of a given finite set. -/
theorem exists_contMDiff_forall_eq [T2Space S] {P : Set S} (hP : P.Finite) (v : S → ℝ) :
    ∃ g : S → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ ∀ p ∈ P, g p = v p := by
  classical
  have hfin : Fintype P := hP.fintype
  obtain ⟨U, hU, hKU, hUd⟩ := KRel.exists_isOpen_pairwise_disjoint
    (K := fun p : P => ({(p : S)} : Set S)) (fun _ => isCompact_singleton)
    (fun p q hpq => disjoint_singleton.2 fun h => hpq (Subtype.ext h))
  choose χ hχ _ _ hχ1 hχ0 using fun p : P =>
    KRel.exists_contMDiff_cutoff_of_isCompact (I := I) (isCompact_singleton (x := (p : S))) (hU p)
      (hKU p)
  refine ⟨fun x => ∑ p : P, v p * χ p x, ?_, fun q hq => ?_⟩
  · exact contMDiff_finsetSum fun p _ => contMDiff_const.mul (hχ p)
  · show (∑ p : P, v p * χ p q) = v q
    rw [Finset.sum_eq_single (⟨q, hq⟩ : P)]
    · rw [hχ1 ⟨q, hq⟩ q rfl, mul_one]
    · intro p _ hpq
      have hq' : q ∉ U p := fun hmem =>
        (Set.disjoint_left.1 (hUd hpq) hmem) (hKU ⟨q, hq⟩ rfl)
      rw [hχ0 p q hq', mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- **A smooth height function which increases along given coordinates.**  Let `P` be a finite
set of points of a Hausdorff smooth manifold of finite dimension, `c e` pairwise disjoint
subsets and `pos e` a real function, for every index `e`.  There is a smooth real function `g`
such that for two points `p`, `q` of `P` in one set `c e` with `pos e p < pos e q` the value
`g q` exceeds `g p` by more than `2`: the value of `g` at a point of `P ∩ c e` is `3` times the
number of the points of `P ∩ c e` before it. -/
theorem exists_contMDiff_monotone_separating [T2Space S] {P : Set S} (hP : P.Finite)
    {ι : Type*} (c : ι → Set S) (hc : ∀ e e', e ≠ e' → Disjoint (c e) (c e'))
    (pos : ι → S → ℝ) :
    ∃ g : S → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧
      ∀ e, ∀ p ∈ P ∩ c e, ∀ q ∈ P ∩ c e, pos e p < pos e q → g p + 2 < g q := by
  classical
  -- the number of the points of `P ∩ c e` before `p`
  let N : ι → S → ℕ := fun e p => {q | q ∈ P ∩ c e ∧ pos e q < pos e p}.ncard
  let v : S → ℝ := fun p => if h : ∃ e, p ∈ c e then 3 * (N h.choose p : ℝ) else 0
  obtain ⟨g, hg, hgv⟩ := exists_contMDiff_forall_eq (I := I) hP v
  refine ⟨g, hg, fun e p hp q hq hpq => ?_⟩
  have hv : ∀ p ∈ c e, v p = 3 * (N e p : ℝ) := by
    intro p hp
    have h : ∃ e, p ∈ c e := ⟨e, hp⟩
    have he : h.choose = e := by
      by_contra hne
      exact Set.disjoint_left.1 (hc _ _ hne) h.choose_spec hp
    simp only [v, dif_pos h, he]
  rw [hgv p hp.1, hgv q hq.1, hv p hp.2, hv q hq.2]
  have hfin : {q' | q' ∈ P ∩ c e ∧ pos e q' < pos e q}.Finite :=
    (hP.inter_of_left (c e)).subset fun _ h => h.1
  have hlt : N e p < N e q := by
    refine Set.ncard_lt_ncard ⟨fun a ha => ⟨ha.1, ha.2.trans hpq⟩, fun hsub => ?_⟩ hfin
    exact lt_irrefl _ (hsub ⟨hp, hpq⟩).2
  have h1 : (N e p : ℝ) + 1 ≤ N e q := by exact_mod_cast hlt
  linarith

end Heights

section Member

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  {lam : IdealTriangulation S F E} {χ : F → ModelTriangle.{u} → S}

/-- **The plus normal tangle of a normal curve system with given heights.**  Let `γ`, `α` be a
normal curve system of a smooth triangulated surface without boundary, with its arcs in the
faces, `K` the stated tangle whose bands are the product of the curves with `[-1, 1]`, and `g`
a smooth function on the surface whose values at two different points of the curves on one edge
differ by more than `2`.  Then `K` is isotopic to a stated tangle `K'` whose points are the
points over the curves at a height which differs from the value of `g` by at most `1`, and `K'`
is plus normal: its type on the edge `e` is the number of the points of the curves on `e`, with
no state `-`. -/
theorem IsNormalParam.exists_isotopicB_isPlusNormal [T2Space S] [BoundarylessManifold (𝓡∂ 2) S]
    (h : lam.IsSmooth (𝓡∂ 2) o)
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ) {n : ℕ} {γ : Fin n → ℝ → S}
    {m : F → ℕ} {α : ∀ f, Fin (m f) → ℝ → ModelTriangle.{u}} (hN : IsNormalParam lam χ γ α)
    {K : StatedSurfaceTangle (𝓡∂ 2) S} (hK : K.1.1 = (⋃ i, range (γ i)) ×ˢ Icc (-1 : ℝ) 1)
    {g : S → ℝ} (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g)
    (hsep : ∀ e, ∀ p ∈ (⋃ i, range (γ i)) ∩ lam.edgeSet e,
      ∀ q ∈ (⋃ i, range (γ i)) ∩ lam.edgeSet e, p ≠ q → 2 < |g p - g q|) :
    ∃ K' : StatedSurfaceTangle (𝓡∂ 2) S, K.IsotopicB K' ∧
      K'.1.1 = {p | p.1 ∈ ⋃ i, range (γ i) ∧ |p.2 - g p.1| ≤ 1} ∧
      IsPlusNormal lam χ K' fun e => (((⋃ i, range (γ i)) ∩ lam.edgeSet e).ncard, 0) := by
  obtain ⟨hpar, hiso⟩ := exists_isotopicB_verticalBand_height hN.contMDiff hN.periodic
    hN.mfderiv_ne hN.eq_imp hK hg
  set K' : StatedSurfaceTangle (𝓡∂ 2) S := StatedTangle.ofParam hpar fun j _ => j.elim0
  have hset : K'.1.1 = bandSet fun i => verticalBand (γ i) (g ∘ γ i) 1 := by
    show bandSystemSet _ _ = _
    simp [bandSystemSet, arcBandSet]
  obtain ⟨K₀, hK₀, hpiece⟩ := hN.exists_plusLift h hχ hg hsep hset
  refine ⟨K', hiso, ?_, ?_, K₀, K₀, m, α, fun f j => g ∘ χ f ∘ α f j, hK₀, fun f => rfl, hpiece,
    hN.arc_sides, ?_, fun f i => ?_, fun _ _ => rfl⟩
  · rw [hset]
    ext p
    exact mem_bandSet_verticalBand_comp
  · exact isJointlyVerticallyTransverse_verticalBand hpar
      (fun i t e hmem => hN.transverse i t e.1 e.2 hmem) fun e => hsep e.1
  · rintro f j t (rfl | rfl)
    · exact (hN.arc_transverse f j).1
    · exact (hN.arc_transverse f j).2
  · have hs := hN.stateSum_eq hχ f (hpiece f) i
    exact ⟨by rw [hs]; simp, by rw [hs]; simp⟩

end Member

end Skein

namespace Surface

namespace IdealTriangulation

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  {lam : IdealTriangulation S F E} {χ : F → ModelTriangle.{u} → S}

/-- **The plus normal tangle of a multicurve in normal position with given heights.**  Let `C`
be a system of curves in normal position with the edge numbers `k` on a smooth triangulated
surface without boundary, `K` the stated tangle whose bands are `C × [-1, 1]`, and `g` a smooth
function on the surface whose values at two different points of `C` on one edge differ by more
than `2`.  Then `K` is isotopic to a stated tangle `K'` whose points are the points over `C` at
a height which differs from the value of `g` by at most `1`, and `K'` is plus normal of the
type `(k, 0)`. -/
theorem IsNormalCurve.exists_isotopicB_isPlusNormal [T2Space S] [BoundarylessManifold (𝓡∂ 2) S]
    (h : lam.IsSmooth (𝓡∂ 2) o)
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ) {C : Set S} {k : E → ℤ}
    (hC : lam.IsNormalCurve C k) {K : StatedSurfaceTangle (𝓡∂ 2) S}
    (hK : K.1.1 = C ×ˢ Icc (-1 : ℝ) 1) {g : S → ℝ} (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g)
    (hsep : ∀ e, ∀ p ∈ C ∩ lam.edgeSet e, ∀ q ∈ C ∩ lam.edgeSet e, p ≠ q → 2 < |g p - g q|) :
    ∃ K' : StatedSurfaceTangle (𝓡∂ 2) S, K.IsotopicB K' ∧
      K'.1.1 = {p | p.1 ∈ C ∧ |p.2 - g p.1| ≤ 1} ∧
      IsPlusNormal lam χ K' fun e => ((k e).toNat, 0) := by
  obtain ⟨n, γ, hN, rfl, hk⟩ := hC
  obtain ⟨m, α, hα⟩ := hN.exists_isNormalParam h hχ fun i =>
    (hN.isEdgeTransverse i).exists_isCutStructure h (hN.contMDiff i) (hN.periodic i)
      (hN.exists_mem_edgeSet i)
  obtain ⟨K', h1, h2, h3⟩ := hα.exists_isotopicB_isPlusNormal h hχ hK hg hsep
  refine ⟨K', h1, h2, ?_⟩
  have hfun : (fun e => ((k e).toNat, 0)) =
      fun e => (((⋃ i, range (γ i)) ∩ lam.edgeSet e).ncard, 0) := by
    funext e
    rw [hk e, Int.toNat_natCast]
  rw [hfun]
  exact h3

/-- **The plus normal tangle of a multicurve in normal position, with heights increasing along
the edges.**  Let `C` be a system of curves in normal position with the edge numbers `k` on a
smooth triangulated surface without boundary, `K` the stated tangle whose bands are
`C × [-1, 1]`, and `pos e` a real function which is injective on the edge `e`, for every edge.
Then there are a smooth function `g` on the surface, which on the points of `C` on every edge
`e` increases by more than `2` from a point to the next one in the order of `pos e`, and a
stated tangle `K'` isotopic to `K`, plus normal of the type `(k, 0)`, whose points are the
points over `C` at a height which differs from the value of `g` by at most `1`. -/
theorem IsNormalCurve.exists_isotopicB_isPlusNormal_of_injOn [T2Space S]
    [BoundarylessManifold (𝓡∂ 2) S] (h : lam.IsSmooth (𝓡∂ 2) o)
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ) {C : Set S} {k : E → ℤ}
    (hC : lam.IsNormalCurve C k) {K : StatedSurfaceTangle (𝓡∂ 2) S}
    (hK : K.1.1 = C ×ˢ Icc (-1 : ℝ) 1) (pos : E → S → ℝ)
    (hpos : ∀ e, InjOn (pos e) (lam.edgeSet e)) :
    ∃ (K' : StatedSurfaceTangle (𝓡∂ 2) S) (g : S → ℝ), K.IsotopicB K' ∧
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g ∧
      K'.1.1 = {p | p.1 ∈ C ∧ |p.2 - g p.1| ≤ 1} ∧
      (∀ e, ∀ p ∈ C ∩ lam.edgeSet e, ∀ q ∈ C ∩ lam.edgeSet e,
        pos e p < pos e q → g p + 2 < g q) ∧
      IsPlusNormal lam χ K' fun e => ((k e).toNat, 0) := by
  have hfin : (C ∩ ⋃ e, lam.edgeSet e).Finite := by
    obtain ⟨n, γ, hN, rfl, -⟩ := id hC
    obtain ⟨m, α, hα⟩ := hN.exists_isNormalParam h hχ fun i =>
      (hN.isEdgeTransverse i).exists_isCutStructure h (hN.contMDiff i) (hN.periodic i)
        (hN.exists_mem_edgeSet i)
    exact hα.finite_inter_edgeSet hχ
  obtain ⟨g, hg, hgo⟩ := exists_contMDiff_monotone_separating (I := 𝓡∂ 2) hfin
    (fun e => lam.edgeSet e) (fun e e' hne => lam.edgeSet_disjoint hne) pos
  have hord : ∀ e, ∀ p ∈ C ∩ lam.edgeSet e, ∀ q ∈ C ∩ lam.edgeSet e,
      pos e p < pos e q → g p + 2 < g q := fun e p hp q hq hpq =>
    hgo e p ⟨⟨hp.1, mem_iUnion.2 ⟨e, hp.2⟩⟩, hp.2⟩ q ⟨⟨hq.1, mem_iUnion.2 ⟨e, hq.2⟩⟩, hq.2⟩ hpq
  have hsep : ∀ e, ∀ p ∈ C ∩ lam.edgeSet e, ∀ q ∈ C ∩ lam.edgeSet e, p ≠ q →
      2 < |g p - g q| := by
    intro e p hp q hq hne
    rcases lt_or_gt_of_ne (fun heq => hne (hpos e hp.2 hq.2 heq)) with hlt | hgt
    · have := hord e p hp q hq hlt
      rw [abs_of_neg (by linarith)]
      linarith
    · have := hord e q hq p hp hgt
      rw [abs_of_pos (by linarith)]
      linarith
  obtain ⟨K', h1, h2, h3⟩ := hC.exists_isotopicB_isPlusNormal h hχ hK hg hsep
  exact ⟨K', g, h1, hg, h2, hord, h3⟩

end IdealTriangulation

end Surface
