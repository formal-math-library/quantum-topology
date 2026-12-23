/-
Framed links as relative framed links without framed points.
-/
import Canon.Lemmas.Skein.Relative.WithoutFramedPoints

/-!
# Closed links as relative links

With no framed points and the whole manifold as region, a family of closed bands parametrises a
relative framed link, every framed link is a relative framed link, and skein triples and unions with
a trivial framed knot are such triples and unions of relative framed links.  These are the
directions needed to transport examples of framed links to relative framed links.

## Main results

* `Skein.IsBandFamily.isRelBandSystem_univ`: a family of closed bands, with no rectangles.
* `Skein.FramedLink.isDirectedRelLink_univ`: a framed link is a relative framed link.
* `Skein.IsSkeinTriple.isRelSkeinTriple_univ`, `Skein.IsTrivialUnion.isRelTrivialUnion_univ`: skein
  triples and unions with a trivial framed knot.
-/

open scoped Manifold ContDiff

open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- An empty family of rectangles sweeps out the empty set. -/
theorem arcSet_elim0 : arcSet (fun j : Fin 0 => j.elim0 : Fin 0 → ℝ × ℝ → W) = ∅ := by
  ext x
  simp only [arcSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨j, -⟩
  exact j.elim0

variable [T2Space W] [IsManifold I ∞ W]

/-- With no framed points and the whole manifold as region, a family of closed bands, with no
rectangles, sweeps out a relative framed link. -/
theorem IsBandFamily.isRelBandSystem_univ {n : ℕ} {b : Fin n → ℝ × ℝ → W} (hb : IsBandFamily I b)
    (ξ : Fin 0 → ℝ → W) : IsRelBandSystem I univ ξ b (fun j : Fin 0 => j.elim0) :=
  isRelBandSystem_fin_zero_iff.2 ⟨hb, fun _ _ _ _ => by simp, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0, fun _ j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun i => i.elim0⟩

/-- With no framed points and the whole manifold as region, a framed link is a relative framed
link, whose bands respect the directions of the framed points. -/
theorem FramedLink.isDirectedRelLink_univ (L : FramedLink I W) (ξ : Fin 0 → ℝ → W) :
    IsDirectedRelLink I univ ξ (L : Set W) := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  refine isDirectedRelLink_fin_zero_iff.2 ⟨n, 0, b, fun j => j.elim0, hb.isRelBandSystem_univ ξ, ?_⟩
  rw [arcSet_elim0, union_empty]
  exact hL

/-- With no framed points and the whole manifold as region, a skein triple of framed links is one of
relative framed links. -/
theorem IsSkeinTriple.isRelSkeinTriple_univ {o : Manifold.Orientation I W}
    {Lp L0 Li : FramedLink I W} (h : IsSkeinTriple o Lp L0 Li) (ξ : Fin 0 → ℝ → W) :
    IsRelSkeinTriple o univ ξ (Lp : Set W) (L0 : Set W) (Li : Set W) := by
  obtain ⟨φ, hφ, ⟨n, b, hb, hL, hover, hunder⟩, h⟩ := h
  refine ⟨(L0.isDirectedRelLink_univ ξ).1, (Li.isDirectedRelLink_univ ξ).1, φ, hφ, by simp,
    ⟨n, 0, b, _, hb.isRelBandSystem_univ ξ, ?_, Or.inl hover, Or.inl hunder⟩, h⟩
  rw [arcSet_elim0, union_empty]
  exact hL

/-- With no framed points and the whole manifold as region, the union of a framed link with a
trivial framed knot is such a union of relative framed links. -/
theorem IsTrivialUnion.isRelTrivialUnion_univ {o : Manifold.Orientation I W}
    {L L' : FramedLink I W} (h : IsTrivialUnion o L L') (ξ : Fin 0 → ℝ → W) :
    IsRelTrivialUnion o univ ξ (L : Set W) (L' : Set W) := by
  obtain ⟨φ, hφ, hd, hL'⟩ := h
  exact ⟨(L.isDirectedRelLink_univ ξ).1, (L'.isDirectedRelLink_univ ξ).1, φ, hφ, by simp, hd, hL'⟩

end Skein
