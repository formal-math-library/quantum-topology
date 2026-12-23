/-
The walk of the cocore of the dent past a relative framed link: the values differ by slides.
-/
import Canon.Lemmas.Skein.Relative.Classes
import Canon.Lemmas.Skein.Relative.CocoreSlide.Crossing
import Canon.Lemmas.Skein.Relative.CocoreSlide.Generic
import Canon.Lemmas.Skein.Relative.CocoreSlide.Transport
import Canon.Lemmas.Skein.Relative.RayTransverse
import Canon.Lemmas.Skein.Relative.SlideInverse

/-!
# Two cocores differ by slides

Let `D` be a smooth embedding of the plane in a surface `F`, `Skein.Dent.outer D` the complement
of the open cylinder over the unit disc in the thickened surface and `Skein.Dent.dented D` its
union with the handle.  For a point `w` of the open unit disc the relative skein module of the
complement of the cocore over `D w` in `dented D` is isomorphic to that of `outer D`, by an
isomorphism `e_w` which fixes the classes of the relative framed links of `outer D`
(`Skein.exists_linearEquiv_dent_diff_cocore`).  This file compares the values `e_w [K]` of one
relative framed link `K` for different points `w`, while the cocore walks past the link
(`Skein.Dent.IsCocoreStep`):

* `Skein.Dent.apply_mk_eq_of_isPreconnected`: the value does not change while the cocore moves
  in a connected set of points whose cocores miss the link;
* `Skein.Dent.sub_mem_arcSlideIdeal_of_isCrossingPosition`: it changes by an element of the
  arc-slide ideal of the handle when the cocore crosses one strand in crossing position;
* `Skein.Dent.sub_mem_arcSlideIdeal_of_reflTransGen`: hence along a walk in finitely many steps
  the value changes by an element of the arc-slide ideal;
* `Skein.Dent.sub_mem_arcSlideIdeal_of_linearEquiv`: so the inverses of the inclusions of two
  cocore complements differ by slides, since every link can be put in general position between
  the two cocores (`Skein.Dent.exists_reflTransGen_isCocoreStep`).
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] (o : Manifold.Orientation I W) (N : Set W) {k : ℕ}
  (ξ : Fin k → ℝ → W) (R : Type*) [CommRing R] (A : Rˣ)

/-- Subsets joined by a chain of isotopies of bands have the same class in the relative skein
module. -/
theorem Directed.RelSkeinModule.mk_eq_mk_of_eqvGen {L L' : Set W}
    (h : Relation.EqvGen (Directed.RelBandIsotopic I N ξ) L L') :
    Directed.RelSkeinModule.mk o N ξ R A L = Directed.RelSkeinModule.mk o N ξ R A L' := by
  induction h with
  | rel L L' hs => exact Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o N ξ R A hs
  | refl L => rfl
  | symm L L' _ ih => exact ih.symm
  | trans L L' L'' _ _ ih ih' => exact ih.trans ih'

end General

namespace Dent

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H' F] [T2Space F] [IsManifold J ∞ F]
  (o : Manifold.Orientation (J.prod (𝓡∂ 1)) (F × unitInterval))
  {D : EuclideanSpace ℝ (Fin 2) → F} {k : ℕ} {ξ : Fin k → ℝ → F × unitInterval}
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The lift of a diffeomorphism `H` of the plane which is the identity outside a disc of radius
less than `1` carries chains of isotopies of bands in the complement of the cocore over `D w` to
chains of isotopies of bands in the complement of the cocore over `D (H w)`. -/
theorem eqvGen_planeLift_image (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {H H₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hH : ContDiff ℝ ∞ H)
    (hH₁ : ContDiff ℝ ∞ H₁) (hH₁H : ∀ u, H₁ (H u) = u) (hHH₁ : ∀ u, H (H₁ u) = u) {r : ℝ}
    (hr : r < 1) (hid : ∀ u, r ≤ ‖u‖ → H u = u) (w : EuclideanSpace ℝ (Fin 2))
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      (ξ i t).1 ∈ D '' Metric.sphere 0 1 ∧ ((ξ i t).2 : ℝ) < 5 / 8)
    {K L : Set (F × unitInterval)}
    (h : Relation.EqvGen (Directed.RelBandIsotopic (J.prod (𝓡∂ 1)) (dented D \ cocore D w) ξ) K L) :
    Relation.EqvGen (Directed.RelBandIsotopic (J.prod (𝓡∂ 1)) (dented D \ cocore D (H w)) ξ)
      (planeLift D (fun p => H p.1) '' K) (planeLift D (fun p => H p.1) '' L) := by
  induction h with
  | rel K L hs =>
    exact Relation.EqvGen.rel _ _
      (relBandIsotopic_planeLift_image hJ hD hH hH₁ hH₁H hHH₁ hr hid w hc hs)
  | refl K => exact Relation.EqvGen.refl _
  | symm K L _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans K L M _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- **Cocores over a segment, values.**  If a relative framed link `K` of the dented thickened
surface misses the cocores over all the points of the segment from `w` to `w'` in the open
disc, then maps from the relative skein modules of the complements of the cocores over `D w`
and `D w'` to that of the complement of the open cylinder which fix the classes of the links of
the latter take the same value on the class of `K`. -/
theorem apply_mk_eq_of_segment (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    (hξ : IsFramedPoints (J.prod (𝓡∂ 1)) (outer D) ξ)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      (ξ i t).1 ∈ D '' Metric.sphere 0 1 ∧ ((ξ i t).2 : ℝ) < 5 / 8)
    {w w' : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hw' : w' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) {K : Set (F × unitInterval)}
    (hK : Directed.IsRelLink (J.prod (𝓡∂ 1)) (dented D) ξ K)
    (hmiss : ∀ q ∈ segment ℝ w w', Disjoint K (cocore D q))
    {e : Directed.RelSkeinModule o (dented D \ cocore D w) ξ R A →
      Directed.RelSkeinModule o (outer D) ξ R A}
    (he : ∀ L, Directed.IsRelLink (J.prod (𝓡∂ 1)) (outer D) ξ L →
      e (Directed.RelSkeinModule.mk o (dented D \ cocore D w) ξ R A L) =
        Directed.RelSkeinModule.mk o (outer D) ξ R A L)
    {e' : Directed.RelSkeinModule o (dented D \ cocore D w') ξ R A →
      Directed.RelSkeinModule o (outer D) ξ R A}
    (he' : ∀ L, Directed.IsRelLink (J.prod (𝓡∂ 1)) (outer D) ξ L →
      e' (Directed.RelSkeinModule.mk o (dented D \ cocore D w') ξ R A L) =
        Directed.RelSkeinModule.mk o (outer D) ξ R A L) :
    e (Directed.RelSkeinModule.mk o (dented D \ cocore D w) ξ R A K) =
      e' (Directed.RelSkeinModule.mk o (dented D \ cocore D w') ξ R A K) := by
  obtain ⟨L, hL, h1, h2⟩ := exists_isRelLink_mk_eq_of_segment hJ hD o hw hw' hξ hc R A hK hmiss
  rw [h1, h2, he L hL, he' L hL]

/-- **A free step.**  If a relative framed link `K` of the dented thickened surface misses the
cocores over all the points of a preconnected subset `C` of the open disc, then for two points
`v`, `v'` of `C` maps from the relative skein modules of the complements of the cocores over
`D v` and `D v'` to that of the complement of the open cylinder which fix the classes of the
links of the latter take the same value on the class of `K`. -/
theorem apply_mk_eq_of_isPreconnected (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    (hξ : IsFramedPoints (J.prod (𝓡∂ 1)) (outer D) ξ)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      (ξ i t).1 ∈ D '' Metric.sphere 0 1 ∧ ((ξ i t).2 : ℝ) < 5 / 8)
    {K : Set (F × unitInterval)} (hK : Directed.IsRelLink (J.prod (𝓡∂ 1)) (dented D) ξ K)
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsPreconnected C)
    (hCb : C ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hmiss : ∀ q ∈ C, Disjoint K (cocore D q)) {v v' : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ C)
    (hv' : v' ∈ C)
    {e : Directed.RelSkeinModule o (dented D \ cocore D v) ξ R A →
      Directed.RelSkeinModule o (outer D) ξ R A}
    (he : ∀ L, Directed.IsRelLink (J.prod (𝓡∂ 1)) (outer D) ξ L →
      e (Directed.RelSkeinModule.mk o (dented D \ cocore D v) ξ R A L) =
        Directed.RelSkeinModule.mk o (outer D) ξ R A L)
    {e' : Directed.RelSkeinModule o (dented D \ cocore D v') ξ R A →
      Directed.RelSkeinModule o (outer D) ξ R A}
    (he' : ∀ L, Directed.IsRelLink (J.prod (𝓡∂ 1)) (outer D) ξ L →
      e' (Directed.RelSkeinModule.mk o (dented D \ cocore D v') ξ R A L) =
        Directed.RelSkeinModule.mk o (outer D) ξ R A L) :
    e (Directed.RelSkeinModule.mk o (dented D \ cocore D v) ξ R A K) =
      e' (Directed.RelSkeinModule.mk o (dented D \ cocore D v') ξ R A K) := by
  -- the relation `P x y`: all admissible maps at `x` and at `y` take the same value on `[K]`
  have key := hC.induction₂ (fun x y : EuclideanSpace ℝ (Fin 2) =>
      ∀ (f : Directed.RelSkeinModule o (dented D \ cocore D x) ξ R A →
        Directed.RelSkeinModule o (outer D) ξ R A)
        (f' : Directed.RelSkeinModule o (dented D \ cocore D y) ξ R A →
          Directed.RelSkeinModule o (outer D) ξ R A),
        (∀ L, Directed.IsRelLink (J.prod (𝓡∂ 1)) (outer D) ξ L →
          f (Directed.RelSkeinModule.mk o (dented D \ cocore D x) ξ R A L) =
            Directed.RelSkeinModule.mk o (outer D) ξ R A L) →
        (∀ L, Directed.IsRelLink (J.prod (𝓡∂ 1)) (outer D) ξ L →
          f' (Directed.RelSkeinModule.mk o (dented D \ cocore D y) ξ R A L) =
            Directed.RelSkeinModule.mk o (outer D) ξ R A L) →
        f (Directed.RelSkeinModule.mk o (dented D \ cocore D x) ξ R A K) =
          f' (Directed.RelSkeinModule.mk o (dented D \ cocore D y) ξ R A K))
    (fun x hx => ?_) (fun x y z _ hy _ hxy hyz f f' hf hf' => ?_)
    (fun x y _ _ hxy f f' hf hf' => (hxy f' f hf' hf).symm) hv hv'
  · exact key e e' he he'
  · -- nearby points: the segment between them consists of free points
    have hopen : IsOpen ({q : EuclideanSpace ℝ (Fin 2) | Disjoint K (cocore D q)} ∩
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (isOpen_setOf_disjoint_cocore hD.contMDiff.continuous hK.isCompact_of_isRelLink).inter
        Metric.isOpen_ball
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen x ⟨hmiss x hx, hCb hx⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hε)] with y hy f f' hf hf'
    exact apply_mk_eq_of_segment o R A hJ hD hξ hc (hCb hx) (hball hy).2 hK
      (fun q hq => (hball ((convex_ball x ε).segment_subset (Metric.mem_ball_self hε) hy hq)).1)
      hf hf'
  · -- transitivity, through an isomorphism at the middle point
    obtain ⟨g, hg⟩ := exists_linearEquiv_dent_diff_cocore hJ hD o (hCb hy) hξ hc R A
    exact (hxy f g hf hg).trans (hyz g f' hg hf')

/-- **A crossing step.**  Let a diffeomorphism `H` of the plane, the identity outside a disc of
radius less than `1`, carry the relative framed link `K` of the dented thickened surface to a
link in crossing position and the points `v`, `v'` to the two points beside its strip.  Then
maps from the relative skein modules of the complements of the cocores over `D v` and `D v'` to
that of the complement of the open cylinder which fix the classes of the links of the latter
take on the class of `K` values which differ by an element of the arc-slide ideal of the handle:
by the crossing lemma the carried link is joined, in the complements of the two cocores beside
its strip, to two links of the complement of the open cylinder which differ by a slide, and the
lift of the inverse of `H` carries these isotopies back. -/
theorem sub_mem_arcSlideIdeal_of_isCrossingPosition (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    (hξ : IsFramedPoints (J.prod (𝓡∂ 1)) (outer D) ξ)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      (ξ i t).1 ∈ D '' Metric.sphere 0 1 ∧ ((ξ i t).2 : ℝ) < 5 / 8)
    {n m : ℕ} {b : Fin n → ℝ × ℝ → F × unitInterval} {a : Fin m → ℝ × ℝ → F × unitInterval}
    (hp : IsRelLinkParam (J.prod (𝓡∂ 1)) (dented D) ξ b a)
    {c e₀ : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ} (hρ : 0 < ρ) (he₀ : ‖e₀‖ = 1)
    (hcρ : ‖c‖ + 9 * ρ < 1)
    {H H₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hH : ContDiff ℝ ∞ H)
    (hH₁ : ContDiff ℝ ∞ H₁) (hH₁H : ∀ u, H₁ (H u) = u) (hHH₁ : ∀ u, H (H₁ u) = u) {r : ℝ}
    (hr : r < 1) (hid : ∀ u, r ≤ ‖u‖ → H u = u)
    (hpos : IsCrossingPosition D c e₀ ρ (planeLift D (fun p => H p.1) '' (bandSet b ∪ arcSet a))
      (planeLift D (fun p => H p.1) '' relCoreSet b a))
    {v v' : EuclideanSpace ℝ (Fin 2)} (hv : H v = c + (3 * ρ / 4) • turn e₀)
    (hv' : H v' = c - (3 * ρ / 4) • turn e₀)
    {e : Directed.RelSkeinModule o (dented D \ cocore D v) ξ R A →
      Directed.RelSkeinModule o (outer D) ξ R A}
    (he : ∀ L, Directed.IsRelLink (J.prod (𝓡∂ 1)) (outer D) ξ L →
      e (Directed.RelSkeinModule.mk o (dented D \ cocore D v) ξ R A L) =
        Directed.RelSkeinModule.mk o (outer D) ξ R A L)
    {e' : Directed.RelSkeinModule o (dented D \ cocore D v') ξ R A →
      Directed.RelSkeinModule o (outer D) ξ R A}
    (he' : ∀ L, Directed.IsRelLink (J.prod (𝓡∂ 1)) (outer D) ξ L →
      e' (Directed.RelSkeinModule.mk o (dented D \ cocore D v') ξ R A L) =
        Directed.RelSkeinModule.mk o (outer D) ξ R A L) :
    e (Directed.RelSkeinModule.mk o (dented D \ cocore D v) ξ R A (bandSet b ∪ arcSet a)) -
        e' (Directed.RelSkeinModule.mk o (dented D \ cocore D v') ξ R A (bandSet b ∪ arcSet a)) ∈
      Directed.arcSlideIdeal o (outer D)
        ((D '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)})
        ((D '' Metric.sphere 0 1) ×ˢ {t : unitInterval | (t : ℝ) = 7 / 8}) ξ R A := by
  have hinj : Injective D := hD.isEmbedding.injective
  have hid₁ : ∀ u, r ≤ ‖u‖ → H₁ u = u := fun u hu => by
    have h := hH₁H u
    rwa [hid u hu] at h
  rw [image_bandSet_union_arcSet, ← relCoreSet_comp] at hpos
  obtain ⟨X, Y, hslide, hX, hY⟩ := exists_isArcSlide_of_isCrossingPosition hJ hD o hρ he₀ hcρ
    hξ hc (isRelLinkParam_planeLift hJ hD hH hH₁ hH₁H hHH₁ hr hid hc hp) hpos
  rw [← image_bandSet_union_arcSet] at hX hY
  set K : Set (F × unitInterval) := bandSet b ∪ arcSet a
  -- the link is carried back by the lift of the inverse diffeomorphism
  have hback : planeLift D (fun p => H₁ p.1) '' (planeLift D (fun p => H p.1) '' K) = K := by
    rw [image_image]
    exact (image_congr fun x _ => planeLift_planeLift hinj (fun p => hH₁H p.1) x).trans
      (image_id' K)
  have hXY : Directed.IsRelLink (J.prod (𝓡∂ 1)) (outer D) ξ X ∧
      Directed.IsRelLink (J.prod (𝓡∂ 1)) (outer D) ξ Y := ⟨hslide.2.1, hslide.2.2.1⟩
  have hXv : Relation.EqvGen (Directed.RelBandIsotopic (J.prod (𝓡∂ 1)) (dented D \ cocore D v) ξ)
      K X := by
    have h1 := eqvGen_planeLift_image hJ hD hH₁ hH hHH₁ hH₁H hr hid₁ _ hc hX
    rwa [hback, planeLift_image_eq_self hinj hr hid₁ hXY.1.subset_of_isRelLink, ← hv,
      hH₁H] at h1
  have hYv : Relation.EqvGen (Directed.RelBandIsotopic (J.prod (𝓡∂ 1)) (dented D \ cocore D v') ξ)
      K Y := by
    have h1 := eqvGen_planeLift_image hJ hD hH₁ hH hHH₁ hH₁H hr hid₁ _ hc hY
    rwa [hback, planeLift_image_eq_self hinj hr hid₁ hXY.2.subset_of_isRelLink, ← hv',
      hH₁H] at h1
  rw [Directed.RelSkeinModule.mk_eq_mk_of_eqvGen o _ ξ R A hXv,
    Directed.RelSkeinModule.mk_eq_mk_of_eqvGen o _ ξ R A hYv, he X hXY.1, he' Y hXY.2]
  exact Submodule.subset_span ⟨X, Y, hslide, rfl⟩

/-- **The walk of the cocore.**  If the cocore walks from `v` to `v'` past the relative framed
link `K` of the dented thickened surface in finitely many steps, then maps from the relative
skein modules of the complements of the cocores over `D v` and `D v'` to that of the complement
of the open cylinder which fix the classes of the links of the latter take on the class of `K`
values which differ by an element of the arc-slide ideal of the handle. -/
theorem sub_mem_arcSlideIdeal_of_reflTransGen (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    (hξ : IsFramedPoints (J.prod (𝓡∂ 1)) (outer D) ξ)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      (ξ i t).1 ∈ D '' Metric.sphere 0 1 ∧ ((ξ i t).2 : ℝ) < 5 / 8)
    {n m : ℕ} {b : Fin n → ℝ × ℝ → F × unitInterval} {a : Fin m → ℝ × ℝ → F × unitInterval}
    (hp : IsRelLinkParam (J.prod (𝓡∂ 1)) (dented D) ξ b a)
    {v v' : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hKv : Disjoint (bandSet b ∪ arcSet a) (cocore D v))
    (hwalk : Relation.ReflTransGen (IsCocoreStep D (bandSet b ∪ arcSet a) (relCoreSet b a)) v v')
    {e : Directed.RelSkeinModule o (dented D \ cocore D v) ξ R A →
      Directed.RelSkeinModule o (outer D) ξ R A}
    (he : ∀ L, Directed.IsRelLink (J.prod (𝓡∂ 1)) (outer D) ξ L →
      e (Directed.RelSkeinModule.mk o (dented D \ cocore D v) ξ R A L) =
        Directed.RelSkeinModule.mk o (outer D) ξ R A L)
    {e' : Directed.RelSkeinModule o (dented D \ cocore D v') ξ R A →
      Directed.RelSkeinModule o (outer D) ξ R A}
    (he' : ∀ L, Directed.IsRelLink (J.prod (𝓡∂ 1)) (outer D) ξ L →
      e' (Directed.RelSkeinModule.mk o (dented D \ cocore D v') ξ R A L) =
        Directed.RelSkeinModule.mk o (outer D) ξ R A L) :
    e (Directed.RelSkeinModule.mk o (dented D \ cocore D v) ξ R A (bandSet b ∪ arcSet a)) -
        e' (Directed.RelSkeinModule.mk o (dented D \ cocore D v') ξ R A (bandSet b ∪ arcSet a)) ∈
      Directed.arcSlideIdeal o (outer D)
        ((D '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)})
        ((D '' Metric.sphere 0 1) ×ˢ {t : unitInterval | (t : ℝ) = 7 / 8}) ξ R A := by
  have hK : Directed.IsRelLink (J.prod (𝓡∂ 1)) (dented D) ξ (bandSet b ∪ arcSet a) :=
    ⟨n, m, b, a, hp, rfl⟩
  induction hwalk with
  | refl =>
    rw [apply_mk_eq_of_segment o R A hJ hD hξ hc hv hv hK (fun q hq => by
      rw [segment_same] at hq
      rwa [mem_singleton_iff.1 hq]) he he', sub_self]
    exact zero_mem _
  | @tail u u' _ hstep ih =>
    obtain ⟨g, hg⟩ := exists_linearEquiv_dent_diff_cocore hJ hD o hstep.1 hξ hc R A
    have h1 := ih (e' := g) hg
    have h2 : g (Directed.RelSkeinModule.mk o (dented D \ cocore D u) ξ R A
        (bandSet b ∪ arcSet a)) -
        e' (Directed.RelSkeinModule.mk o (dented D \ cocore D u') ξ R A (bandSet b ∪ arcSet a)) ∈
        Directed.arcSlideIdeal o (outer D)
          ((D '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)})
          ((D '' Metric.sphere 0 1) ×ˢ {t : unitInterval | (t : ℝ) = 7 / 8}) ξ R A := by
      obtain ⟨-, -, hfree | hcr⟩ := hstep
      · obtain ⟨C, hC, huC, hu'C, hCb, hmiss⟩ := hfree
        rw [apply_mk_eq_of_isPreconnected o R A hJ hD hξ hc hK hC hCb hmiss huC hu'C hg he',
          sub_self]
        exact zero_mem _
      · obtain ⟨c, e₀, ρ, H, H₁, hρ, he₀, hcρ, hH, hH₁, hH₁H, hHH₁, ⟨r, hr, hid⟩, hpos, hu,
          hu'⟩ := hcr
        exact sub_mem_arcSlideIdeal_of_isCrossingPosition o R A hJ hD hξ hc hp hρ he₀ hcρ hH hH₁
          hH₁H hHH₁ hr hid hpos hu hu' hg he'
    have h3 := add_mem h1 h2
    rwa [sub_add_sub_cancel] at h3

/-- **The inverses of the inclusions of two cocore complements differ by slides.**  Let `w₁`,
`w₂` be points of the open unit disc.  Two linear equivalences from the relative skein modules
of the complements of the cocores over `D w₁` and `D w₂` in the dented thickened surface to that
of the complement of the open cylinder which fix the classes of the links of the latter take, on
the class of a relative framed link of both cocore complements, values which differ by an
element of the arc-slide ideal of the handle: the link is put in general position between the
two cocores, and the cocore walks past it from `w₁` to `w₂`. -/
theorem sub_mem_arcSlideIdeal_of_linearEquiv (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    (hξ : IsFramedPoints (J.prod (𝓡∂ 1)) (outer D) ξ)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      (ξ i t).1 ∈ D '' Metric.sphere 0 1 ∧ ((ξ i t).2 : ℝ) < 5 / 8)
    {w₁ w₂ : EuclideanSpace ℝ (Fin 2)} (hw₁ : w₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hw₂ : w₂ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (e₁ : Directed.RelSkeinModule o (dented D \ cocore D w₁) ξ R A ≃ₗ[R]
      Directed.RelSkeinModule o (outer D) ξ R A)
    (he₁ : ∀ L, Directed.IsRelLink (J.prod (𝓡∂ 1)) (outer D) ξ L →
      e₁ (Directed.RelSkeinModule.mk o (dented D \ cocore D w₁) ξ R A L) =
        Directed.RelSkeinModule.mk o (outer D) ξ R A L)
    (e₂ : Directed.RelSkeinModule o (dented D \ cocore D w₂) ξ R A ≃ₗ[R]
      Directed.RelSkeinModule o (outer D) ξ R A)
    (he₂ : ∀ L, Directed.IsRelLink (J.prod (𝓡∂ 1)) (outer D) ξ L →
      e₂ (Directed.RelSkeinModule.mk o (dented D \ cocore D w₂) ξ R A L) =
        Directed.RelSkeinModule.mk o (outer D) ξ R A L)
    {K : Set (F × unitInterval)}
    (hK₁ : Directed.IsRelLink (J.prod (𝓡∂ 1)) (dented D \ cocore D w₁) ξ K)
    (hK₂ : Directed.IsRelLink (J.prod (𝓡∂ 1)) (dented D \ cocore D w₂) ξ K) :
    e₁ (Directed.RelSkeinModule.mk o (dented D \ cocore D w₁) ξ R A K) -
        e₂ (Directed.RelSkeinModule.mk o (dented D \ cocore D w₂) ξ R A K) ∈
      Directed.arcSlideIdeal o (outer D)
        ((D '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)})
        ((D '' Metric.sphere 0 1) ×ˢ {t : unitInterval | (t : ℝ) = 7 / 8}) ξ R A := by
  have hcl₁ : IsClosed (cocore D w₁) := CocorePush.isClosed_cocore D w₁
  have hcl₂ : IsClosed (cocore D w₂) := CocorePush.isClosed_cocore D w₂
  have hcl : IsClosed (cocore D w₁ ∪ cocore D w₂) := hcl₁.union hcl₂
  obtain ⟨hKd, hd₁⟩ := (isRelLink_diff_iff hcl₁).1 hK₁
  have hd₂ := ((isRelLink_diff_iff hcl₂).1 hK₂).2
  have hK : Directed.IsRelLink (J.prod (𝓡∂ 1)) (dented D \ (cocore D w₁ ∪ cocore D w₂)) ξ K :=
    (isRelLink_diff_iff hcl).2 ⟨hKd, disjoint_union_right.2 ⟨hd₁, hd₂⟩⟩
  obtain ⟨n, m, b, a, hp', hiso, hwalk⟩ := exists_reflTransGen_isCocoreStep hJ hD hw₁ hw₂ hc hK
  obtain ⟨-, hd'⟩ := (isRelLink_diff_iff hcl).1 ((isRelLink_iff_of_eqvGen hiso).1 hK)
  have h1 : Relation.EqvGen (Directed.RelBandIsotopic (J.prod (𝓡∂ 1)) (dented D \ cocore D w₁) ξ)
      K (bandSet b ∪ arcSet a) :=
    Relation.EqvGen.mono (fun _ _ h => h.diff_mono hcl hcl₁ subset_union_left) _ _ hiso
  have h2 : Relation.EqvGen (Directed.RelBandIsotopic (J.prod (𝓡∂ 1)) (dented D \ cocore D w₂) ξ)
      K (bandSet b ∪ arcSet a) :=
    Relation.EqvGen.mono (fun _ _ h => h.diff_mono hcl hcl₂ subset_union_right) _ _ hiso
  rw [Directed.RelSkeinModule.mk_eq_mk_of_eqvGen o _ ξ R A h1,
    Directed.RelSkeinModule.mk_eq_mk_of_eqvGen o _ ξ R A h2]
  exact sub_mem_arcSlideIdeal_of_reflTransGen o R A hJ hD hξ hc hp' hw₁
    (hd'.mono_right subset_union_left) hwalk he₁ he₂

end Dent

end Skein
