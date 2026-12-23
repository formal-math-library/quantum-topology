/-
Changes of heights over a surface which move the ends of a boundary tangle.
-/
import Canon.Skein.TangleDiagram
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.TangleStack
import Canon.Lemmas.Skein.Wall.EndHeight

/-!
# Boundary tangles under a change of heights

A smooth function `f` on the thickened surface `S × ℝ` whose derivative in the height is positive
everywhere gives the map `(z, h) ↦ (z, f (z, h))` of the thickened surface, which moves every
point along its vertical line and is increasing on every vertical line.  Such a map is an
injective immersion which keeps the boundary, so it carries the bands of a boundary tangle to
bands.  The ends of the tangle are moved: their images are the ends of a boundary tangle as soon
as the new heights of the ends over one component of the end locus are pairwise distinct.  The
projection to `S` is not changed, so a tangle in diagram position stays in diagram position.

## Main results

* `Skein.IsBandSystem.comp_heightChange`: systems of bands under a change of heights.
* `Skein.IsTangleParam.comp_heightChange`: parametrisations of boundary tangles under a change of
  heights which keeps the heights of the ends over one component of the end locus distinct.
* `Skein.IsDiagramPosition.comp_heightChange`: the same for tangles in diagram position.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {f : S × ℝ → ℝ}

/-- A smooth change of heights `(z, h) ↦ (z, f (z, h))` with positive derivative in the height
carries a system of bands of the thickened surface to a system of bands. -/
theorem IsBandSystem.comp_heightChange (h : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a)
    (hf : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f)
    (hpos : ∀ z t, 0 < deriv (fun s => f (z, s)) t) :
    IsBandSystem (I.prod 𝓘(ℝ, ℝ)) (fun i x => ((c i x).1, f (c i x)))
      fun j x => ((a j x).1, f (a j x)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hΦ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ fun p : S × ℝ => (p.1, f p) :=
    contMDiff_fst.prodMk hf
  have hinj : Function.Injective fun p : S × ℝ => (p.1, f p) :=
    KRel.injective_heightChange (φ := fun x z => f (x, z)) fun x =>
      strictMono_of_deriv_pos (hpos x)
  have hd : ∀ p : S × ℝ, Function.Injective
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (fun p : S × ℝ => (p.1, f p)) p) := fun p =>
    KRel.injective_mfderiv_heightChange (φ := fun x z => f (x, z))
      (hf.mdifferentiableAt (by simp)) (hpos p.1 p.2).ne'
  have hbd : ∀ p : S × ℝ, ((p.1, f p) : S × ℝ) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔
      p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := fun p => by
    rw [KRel.mem_boundary_prod_line_iff, KRel.mem_boundary_prod_line_iff]
  refine ⟨h1.comp_of_injOn hΦ hinj.injOn (fun x _ => hd x) fun x hx => ?_,
    fun j => hΦ.comp_contMDiffOn (h2 j), fun j p hp => ?_,
    fun j j' p hp p' hp' heq => h4 j j' p hp p' hp' (hinj heq),
    fun j p hp => (hbd _).trans (h5 j p hp), ?_⟩
  · obtain ⟨i, s, t, ht, rfl⟩ := hx
    have hint := h1.2.2.2.2 i s t ht
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at hint ⊢
    exact fun hb => hint ((hbd _).1 hb)
  · have hdiff : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
        (fun p : S × ℝ => (p.1, f p)) (a j p) := hΦ.mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp_mfderivWithin p hdiff (((h2 j).mdifferentiableOn (by simp)) p hp)
      (TangleStack.uniqueMDiffOn_bandRect p hp)
    show Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ))
      ((fun p : S × ℝ => (p.1, f p)) ∘ a j) bandRect p)
    rw [hcomp]
    exact (hd _).comp (h3 j p hp)
  · have e1 : bandSet (fun i x => ((c i x).1, f (c i x))) =
        (fun p : S × ℝ => (p.1, f p)) '' bandSet c :=
      TangleStack.bandSet_comp (fun p : S × ℝ => (p.1, f p)) c
    have e2 : arcBandSet (fun j x => ((a j x).1, f (a j x))) =
        (fun p : S × ℝ => (p.1, f p)) '' arcBandSet a :=
      TangleStack.arcBandSet_comp (fun p : S × ℝ => (p.1, f p)) a
    rw [e1, e2]
    exact (disjoint_image_iff hinj).2 h6

/-- A smooth change of heights `(z, h) ↦ (z, f (z, h))` with positive derivative in the height
carries a parametrisation of a boundary tangle to a parametrisation of a boundary tangle,
provided that the new heights of two different boundary points of the bands over one component
of the end locus are different. -/
theorem IsTangleParam.comp_heightChange (h : IsTangleParam I X c a)
    (hf : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f)
    (hpos : ∀ z t, 0 < deriv (fun s => f (z, s)) t)
    (hend : ∀ p ∈ bandSystemSet c a, ∀ q ∈ bandSystemSet c a, p.1 ∈ I.boundary S →
      q.1 ∈ I.boundary S → connectedComponentIn X p.1 = connectedComponentIn X q.1 →
      f p = f q → p = q) :
    IsTangleParam I X (fun i x => ((c i x).1, f (c i x))) fun j x => ((a j x).1, f (a j x)) := by
  obtain ⟨h1, h2, h3, -⟩ := h
  refine ⟨h1.comp_heightChange hf hpos, fun j t ht s hs => h2 j t ht s hs,
    fun j t ht s₁ hs₁ s₂ hs₂ hlt => ?_, ?_⟩
  · have e : ∀ s ∈ Icc (-1 : ℝ) 1, a j (t, s) = ((a j (t, 0)).1, (a j (t, s)).2) := fun s hs =>
      Prod.ext (h2 j t ht s hs).2 rfl
    show f (a j (t, s₁)) < f (a j (t, s₂))
    rw [e s₁ hs₁, e s₂ hs₂]
    exact strictMono_of_deriv_pos (hpos (a j (t, 0)).1) (h3 j t ht hs₁ hs₂ hlt)
  · have e : bandSystemSet (fun i x => ((c i x).1, f (c i x)))
        (fun j x => ((a j x).1, f (a j x))) =
        (fun p : S × ℝ => (p.1, f p)) '' bandSystemSet c a :=
      TangleStack.bandSystemSet_comp (fun p : S × ℝ => (p.1, f p)) c a
    rw [e]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpb hqb hpq hheight
    rw [hend p hp q hq ((KRel.mem_boundary_prod_line_iff (p := (p.1, f p))).1 hpb)
      ((KRel.mem_boundary_prod_line_iff (p := (q.1, f q))).1 hqb) hpq hheight]

/-- A smooth change of heights `(z, h) ↦ (z, f (z, h))` with positive derivative in the height
carries the bands of a boundary tangle in diagram position to the bands of a boundary tangle in
diagram position, provided that the new heights of two different boundary points of the bands
over one component of the end locus are different: the shadows of the bands do not change. -/
theorem IsDiagramPosition.comp_heightChange (h : IsDiagramPosition I X c a)
    (hf : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f)
    (hpos : ∀ z t, 0 < deriv (fun s => f (z, s)) t)
    (hend : ∀ p ∈ bandSystemSet c a, ∀ q ∈ bandSystemSet c a, p.1 ∈ I.boundary S →
      q.1 ∈ I.boundary S → connectedComponentIn X p.1 = connectedComponentIn X q.1 →
      f p = f q → p = q) :
    IsDiagramPosition I X (fun i x => ((c i x).1, f (c i x)))
      fun j x => ((a j x).1, f (a j x)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have es : coreShadow (fun i x => ((c i x).1, f (c i x))) (fun j x => ((a j x).1, f (a j x))) =
      coreShadow c a := by
    funext κ t
    cases κ <;> rfl
  have ev : coreVelocity I (fun i x => ((c i x).1, f (c i x)))
      (fun j x => ((a j x).1, f (a j x))) = coreVelocity I c a := by
    funext κ t
    show mfderivWithin 𝓘(ℝ, ℝ) I (coreShadow (fun i x => ((c i x).1, f (c i x)))
      (fun j x => ((a j x).1, f (a j x))) κ) (Icc 0 1) t (1 : ℝ) = coreVelocity I c a κ t
    rw [es]
    rfl
  refine ⟨h1.comp_heightChange hf hpos hend, h2, h3, ?_, ?_, ?_⟩
  · rw [ev]
    exact h4
  · rw [es]
    exact h5
  · rw [es, ev]
    exact h6

end Skein
