/-
Colourings of drawings on the sphere.
-/
import Canon.Lemmas.PlanarAlgebra.Sphere.Cone
import Canon.Lemmas.PlanarAlgebra.Sphere.Hop
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.PictureRegions
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Colourings of drawings on the sphere

Let a homeomorphism of the sphere identify the drawings of two closed pictures. The outer region of
the second drawing corresponds to some region of the first one. The second picture is isotopic to
the first one after the strands on one side of this region have been led around.

## Main definitions

* `FurtherNotions.PlanarIsotopy.IsSphereColouring`: locally constant functions on the complement of a
  drawing and on the drawing.
* `FurtherNotions.PlanarIsotopy.AreSphereLinked`: two points lie on one strand or in one region.
* `FurtherNotions.PlanarIsotopy.IsSphereMap`: a homeomorphism of the sphere identifies two drawings.
* `FurtherNotions.PlanarIsotopy.IsSphereDiscMap`: the same for drawings with discs.

## Main results

* `FurtherNotions.PlanarIsotopy.IsSphereMap.sphereCarries`: such a homeomorphism carries colourings.
* `FurtherNotions.PlanarIsotopy.IsSphereMap.exists_isoIn`: the second picture is isotopic to the first
  one with some strands led around.
* `FurtherNotions.PlanarIsotopy.IsSphereDiscMap.exists_isSphereMap`: discs may be replaced by vertices.
-/

open Set Metric Filter Topology ShadedPlanar
open scoped OnePoint

noncomputable section

namespace FurtherNotions.PlanarIsotopy

section SphereColouring

variable {ι : Type} {K : Type*} {X : ι → Colour} {v v' : ι → ℂ} {I : Set ι} {S S' : Set ℂ}
  {w w' : List (Slice ι)} {d e : ι → ℕ → K} {c : ℕ → Prop → K} {h : ℂ → K} {g : OnePoint ℂ → K}
  {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ} {p q : OnePoint ℂ} {s t r : ℝ}

/-- The function `g` on the sphere is locally constant on the complement of `S` and on `S`, away
from the vertices of the discs in `I`. It has the value `d i m` at the interval `m` and the value
`e i m` at the marked point `m` of the disc `i`. -/
structure IsSphereColouring (X : ι → Colour) (v : ι → ℂ) (I : Set ι) (S : Set ℂ) (d e : ι → ℕ → K)
    (g : OnePoint ℂ → K) : Prop where
  eventually_eq : ∀ q : OnePoint ℂ, (∀ i ∈ I, ↑(v i) ≠ q) →
    ∀ᶠ q' in 𝓝 q, (q' ∈ OnePoint.some '' S ↔ q ∈ OnePoint.some '' S) → g q' = g q
  below : ∀ i ∈ I, ∀ᶠ u : ℝ in 𝓝[>] 0, g ↑(v i - u * Complex.I) = d i 0
  gap : ∀ i ∈ I, ∀ m < 2 * (X i).2, ∀ᶠ u : ℝ in 𝓝[>] 0,
    g ↑(v i + u * gapDir (2 * (X i).2) m) = d i m
  mark : ∀ i ∈ I, ∀ m < 2 * (X i).2, ∀ᶠ u : ℝ in 𝓝[>] 0,
    g ↑(v i + u * markDir (2 * (X i).2) m) = e i m

/-- The points `p` and `q` of the sphere lie in a connected set without vertices which is part of
the drawing `S` or does not meet it. -/
def AreSphereLinked (v : ι → ℂ) (S : Set ℂ) (p q : OnePoint ℂ) : Prop :=
  ∃ C : Set (OnePoint ℂ), IsPreconnected C ∧
    (C ⊆ OnePoint.some '' S ∨ C ⊆ (OnePoint.some '' S)ᶜ) ∧ (∀ i, ↑(v i) ∉ C) ∧ p ∈ C ∧ q ∈ C

/-- The homeomorphism `Φ` of the sphere identifies two drawings and their vertices. Near the
vertices it keeps the strings and the regions. -/
structure IsSphereMap (v : ι → ℂ) (S : Set ℂ) (v' : ι → ℂ) (S' : Set ℂ)
    (Φ : OnePoint ℂ ≃ₜ OnePoint ℂ) : Prop where
  mem_iff : ∀ q, Φ q ∈ OnePoint.some '' S' ↔ q ∈ OnePoint.some '' S
  vertex : ∀ i, Φ (v i) = v' i
  ray : ∀ i, ∀ c ∈ sphere (0 : ℂ) 1, ∀ᶠ u : ℝ in 𝓝[>] 0,
    AreSphereLinked v' S' (Φ ↑(v i + u * c)) ↑(v' i + u * c)

namespace IsSphereColouring

/-- A colouring of the sphere has the same value at two linked points. -/
theorem eq_of_areSphereLinked (hg : IsSphereColouring X v I S d e g)
    (hpq : AreSphereLinked v S p q) : g p = g q := by
  obtain ⟨C, hC, hCS, hv, hp, hq⟩ := hpq
  let _ : TopologicalSpace K := ⊥
  have _ : DiscreteTopology K := ⟨rfl⟩
  refine hC.constant (f := g) (fun x hx => ?_) hp hq
  refine tendsto_nhds_of_eventually_eq (x := g x) ?_
  filter_upwards [nhdsWithin_le_nhds (hg.eventually_eq x fun i _ h1 => hv i (h1 ▸ hx)),
    self_mem_nhdsWithin] with y h1 hy
  refine h1 ?_
  rcases hCS with hCS | hCS
  · exact iff_of_true (hCS hy) (hCS hx)
  · exact iff_of_false (hCS hy) (hCS hx)

/-- A colouring of the sphere, seen in the plane. -/
theorem isPlaneColouring (hg : IsSphereColouring X v I S d e g) (hS : ∀ᶠ q in cocompact ℂ, q ∉ S) :
    IsPlaneColouring X v I S d e (fun _ _ => g ∞) (g ∘ OnePoint.some) where
  eventually_eq q hq := by
    have h1 := hg.eventually_eq q fun i hi h => hq i hi (OnePoint.coe_injective h)
    rw [OnePoint.nhds_coe_eq, eventually_map] at h1
    simpa only [OnePoint.coe_injective.mem_set_image] using! h1
  below := hg.below
  gap := hg.gap
  mark := hg.mark
  top := by
    have h1 := hg.eventually_eq ∞ fun i _ => OnePoint.coe_ne_infty _
    rw [OnePoint.nhds_infty_eq, eventually_sup, eventually_map, coclosedCompact_eq_cocompact] at h1
    have h2 := h1.1.and hS
    rw [← cobounded_eq_cocompact] at h2
    obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_norm (E := ℂ)).mem_iff.1 h2
    filter_upwards [eventually_ge_atTop R] with y hy a
    have h3 := hR (show R ≤ ‖(⟨a, y⟩ : ℂ)‖ from
      hy.trans ((le_abs_self y).trans (Complex.abs_im_le_norm ⟨a, y⟩)))
    refine h3.1 (iff_of_false ?_ OnePoint.infty_notMem_image_coe)
    rw [OnePoint.coe_injective.mem_set_image]
    exact h3.2

end IsSphereColouring

namespace IsSphereMap

/-- The inverse of a homeomorphism that identifies two drawings carries linked points to linked
points. -/
theorem areSphereLinked_symm (hΦ : IsSphereMap v S v' S' Φ) (hpq : AreSphereLinked v' S' p q) :
    AreSphereLinked v S (Φ.symm p) (Φ.symm q) := by
  obtain ⟨C, h1, h2, h3, h4, h5⟩ := hpq
  refine ⟨Φ.symm '' C, h1.image _ Φ.symm.continuous.continuousOn, h2.imp ?_ ?_, ?_,
    mem_image_of_mem _ h4, mem_image_of_mem _ h5⟩
  · rintro h2 _ ⟨c, hc, rfl⟩
    rw [← hΦ.mem_iff, Φ.apply_symm_apply]
    exact h2 hc
  · rintro h2 _ ⟨c, hc, rfl⟩
    rw [mem_compl_iff, ← hΦ.mem_iff, Φ.apply_symm_apply]
    exact h2 hc
  · rintro i ⟨c, hc, hci⟩
    rw [Φ.symm_apply_eq, hΦ.vertex] at hci
    exact h3 i (hci ▸ hc)

/-- The inverse of a homeomorphism that identifies two drawings identifies them, too. -/
theorem symm (hΦ : IsSphereMap v S v' S' Φ) : IsSphereMap v' S' v S Φ.symm where
  mem_iff q := by rw [← hΦ.mem_iff, Φ.apply_symm_apply]
  vertex i := by rw [Φ.symm_apply_eq, hΦ.vertex]
  ray i c hc := by
    filter_upwards [hΦ.ray i c hc] with u hu
    obtain ⟨C, h1, h2, h3, h4, h5⟩ := hΦ.areSphereLinked_symm hu
    rw [Φ.symm_apply_apply] at h4
    exact ⟨C, h1, h2, h3, h5, h4⟩

/-- Colourings of the sphere are carried along. -/
theorem isSphereColouring (hΦ : IsSphereMap v S v' S' Φ) (hg : IsSphereColouring X v I S d e g) :
    IsSphereColouring X v' I S' d e (g ∘ Φ.symm) := by
  have hray : ∀ i, ∀ u ∈ sphere (0 : ℂ) 1, ∀ᶠ a : ℝ in 𝓝[>] 0,
      (g ∘ Φ.symm) ↑(v' i + a * u) = g ↑(v i + a * u) := fun i u hu =>
    (hΦ.symm.ray i u hu).mono fun a ha => hg.eq_of_areSphereLinked ha
  refine ⟨fun q hq => ?_, fun i hi => ?_, fun i hi m hm => ?_, fun i hi m hm => ?_⟩
  · have h1 := hg.eventually_eq (Φ.symm q) fun i hi h => hq i hi (by
      rw [← hΦ.vertex, h, Φ.apply_symm_apply])
    filter_upwards [(Φ.symm.continuous.tendsto q).eventually h1] with q' h2 h3
    refine h2 ?_
    rwa [← hΦ.mem_iff, ← hΦ.mem_iff, Φ.apply_symm_apply, Φ.apply_symm_apply]
  · filter_upwards [hray i (-Complex.I) (by simp), hg.below i hi] with a h1 h2
    rwa [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg, h2] at h1
  · filter_upwards [hray i (gapDir (2 * (X i).2) m) (mem_sphere_zero_iff_norm.2
      (Complex.norm_exp_ofReal_mul_I _)), hg.gap i hi m hm] with a h1 h2
    rw [h1, h2]
  · filter_upwards [hray i (markDir (2 * (X i).2) m) (mem_sphere_zero_iff_norm.2
      (Complex.norm_exp_ofReal_mul_I _)), hg.mark i hi m hm] with a h1 h2
    rw [h1, h2]

end IsSphereMap

/-- A drawing without ends is bounded. -/
theorem IsDrawing.notMem_of_le (hD : IsDrawing X v s t r ∅ w ∅ S) {q : ℂ}
    (hq : r ≤ |q.re| ∨ q.im ≤ s ∨ t ≤ q.im) : q ∉ S := by
  intro h
  rcases hq with h1 | h1 | h1
  · exact (hD.abs_re_lt q h).not_ge h1
  · exact (hD.below q h1).1 h
  · exact (hD.above q h1).1 h

/-- Far away there is no point of a box. -/
theorem eventually_notMem_box (s t r : ℝ) :
    ∀ᶠ q : ℂ in cocompact ℂ, r ≤ |q.re| ∨ q.im ≤ s ∨ t ≤ q.im := by
  rw [← cobounded_eq_cocompact]
  filter_upwards [(hasBasis_cobounded_norm (E := ℂ)).mem_of_mem (i := |r| + (|s| + |t|)) trivial]
    with q hq
  by_contra! h
  have h1 : |q.im| < |s| + |t| := abs_lt.2
    ⟨by linarith [neg_abs_le s, abs_nonneg t], by linarith [le_abs_self t, abs_nonneg s]⟩
  have h2 : |q.re| < |r| := h.1.trans_le (le_abs_self r)
  exact (hq.trans (Complex.norm_le_abs_re_add_abs_im q)).not_gt (add_lt_add h2 h1)

/-- The vertices of a drawing belong to it. -/
theorem HasEvents.vertex_mem {z : ℕ → ℂ} (hz : HasEvents X v w S z) {i : ι} (hi : i ∈ discs w) :
    v i ∈ S := by
  obtain ⟨k, hk, h1, -⟩ := hz.exists_vertex hi
  rw [h1]
  exact (hz.event k hk).1

/-- Far away from a drawing without ends a colouring of the plane has one value. -/
theorem IsPlaneColouring.eq_top (hD : IsDrawing X v s t r ∅ w ∅ S)
    (hh : IsPlaneColouring X v {i | i ∈ discs w} S d e c h) {q : ℂ}
    (hq : r ≤ |q.re| ∨ q.im ≤ s ∨ t ≤ q.im) : h q = c 0 False := by
  obtain ⟨z, hz⟩ := hD.exists_hasEvents
  have key : ∀ {C : Set ℂ}, Convex ℝ C → (∀ p ∈ C, r ≤ |p.re| ∨ p.im ≤ s ∨ t ≤ p.im) →
      ∀ {p q : ℂ}, p ∈ C → q ∈ C → h p = h q := fun hC hCS _ _ hp hq =>
    hh.eq_of_isPreconnected hC.isPreconnected (Or.inr fun p hp => hD.notMem_of_le (hCS p hp))
      (fun i hi h1 => hD.notMem_of_le (hCS _ h1) (hz.vertex_mem hi)) hp hq
  obtain ⟨y, h1, h2⟩ := (hh.top.and (eventually_ge_atTop t)).exists
  have h3 : ∀ a, h ⟨a, y⟩ = c 0 False := fun a => by
    have h4 : row S y = ∅ := ext fun a => hD.above ⟨a, y⟩ h2
    have h5 : leftCount S ⟨a, y⟩ = 0 := by
      rw [leftCount_eq]
      change (row S y ∩ Iio a).ncard = 0
      rw [h4, empty_inter, ncard_empty]
    rw [h1, h5, eq_false (hD.notMem_of_le (Or.inr (Or.inr h2)))]
  have h4 : ∀ q : ℂ, r ≤ |q.re| → h q = c 0 False := fun q hq => by
    rw [← h3 q.re]
    exact key (C := {p | p.re = q.re}) (convex_hyperplane Complex.reLm.isLinear q.re)
      (fun p hp => Or.inl (hp ▸ hq)) rfl rfl
  rcases hq with hq | hq | hq
  · exact h4 q hq
  · rw [← h4 ⟨r, s⟩ (le_abs_self r)]
    exact key (C := {p | p.im ≤ s}) (convex_halfSpace_le Complex.imLm.isLinear s)
      (fun p hp => Or.inr (Or.inl hp)) hq (le_refl s)
  · rw [← h3 0]
    exact key (C := {p | t ≤ p.im}) (convex_halfSpace_ge Complex.imLm.isLinear t)
      (fun p hp => Or.inr (Or.inr hp)) hq h2

/-- A colouring of the plane for a drawing without ends, seen in the sphere. -/
theorem IsPlaneColouring.isSphereColouring (hD : IsDrawing X v s t r ∅ w ∅ S)
    (hh : IsPlaneColouring X v {i | i ∈ discs w} S d e c h) :
    IsSphereColouring X v {i | i ∈ discs w} S d e fun q => q.elim (c 0 False) h where
  eventually_eq q hq := by
    cases q with
    | infty =>
      rw [OnePoint.nhds_infty_eq, eventually_sup, eventually_map, coclosedCompact_eq_cocompact]
      exact ⟨(eventually_notMem_box s t r).mono fun q hq _ => hh.eq_top hD hq, fun _ => rfl⟩
    | coe q =>
      rw [OnePoint.nhds_coe_eq, eventually_map]
      simpa only [OnePoint.coe_injective.mem_set_image] using!
        hh.eventually_eq q fun i hi h => hq i hi (congrArg _ h)
  below := hh.below
  gap := hh.gap
  mark := hh.mark

/-- The strand (if `P` holds) or the gap (if `P` does not hold) `x` of the first drawing is seen at
a point of the plane which `Φ` carries to a point at which the strand or the gap `x'` of the second
drawing is seen. -/
def sphereMatch (w w' : List (Slice ι)) (S S' : Set ℂ) (z z' : ℕ → ℂ)
    (Φ : OnePoint ℂ ≃ₜ OnePoint ℂ) (P : Prop) (x x' : ℕ × ℕ) : Prop :=
  ∃ q q' : ℂ, Φ q = q' ∧ (q ∈ S ↔ P) ∧ (∀ k < w.length, (z k).im ≠ q.im) ∧
    (∀ k < w'.length, (z' k).im ≠ q'.im) ∧ x = (storey z w.length q.im, leftCount S q) ∧
    x' = (storey z' w'.length q'.im, leftCount S' q')

/-- If the two drawings change places, so do the matched strands and gaps, for the inverse
homeomorphism. -/
theorem IsSphereMap.flip_sphereMatch {z z' : ℕ → ℂ} {P : Prop} (hΦ : IsSphereMap v S v' S' Φ) :
    flip (sphereMatch w w' S S' z z' Φ P) = sphereMatch w' w S' S z' z Φ.symm P := by
  have key : ∀ {v v' : ι → ℂ} {S S' Φ} {w w' : List (Slice ι)} {z z' : ℕ → ℂ},
      IsSphereMap v S v' S' Φ → ∀ {x x'}, sphereMatch w w' S S' z z' Φ P x x' →
        sphereMatch w' w S' S z' z Φ.symm P x' x := by
    rintro v v' S S' Φ w w' z z' hΦ x x' ⟨q, q', h1, h2, h3, h4, h5, h6⟩
    refine ⟨q', q, by rw [Φ.symm_apply_eq, h1], ?_, h4, h3, h6, h5⟩
    rw [← h2, ← OnePoint.coe_injective.mem_set_image, ← h1, hΦ.mem_iff,
      OnePoint.coe_injective.mem_set_image]
  funext x' x
  exact propext ⟨key hΦ, key hΦ.symm⟩

/-- **A homeomorphism of the sphere that identifies two drawings carries colourings.** -/
theorem IsSphereMap.sphereCarries {z z' : ℕ → ℂ} (hΦ : IsSphereMap v S v' S' Φ)
    (hD : IsDrawing X v s t r ∅ w ∅ S) (hz : HasEvents X v w S z)
    (hD' : IsDrawing X v' s t r ∅ w' ∅ S') (hz' : HasEvents X v' w' S' z')
    (hww' : ∀ i, i ∈ discs w ↔ i ∈ discs w') :
    SphereCarries X w w' (sphereMatch w w' S S' z z' Φ True) (sphereMatch w w' S S' z z' Φ False)
    where
  exists_place x' hx' := by
    have hE : {q ∈ S | ∃ k < w.length, (z k).im = q.im}.Finite := by
      refine ((finite_lt_nat w.length).biUnion fun k _ => (hD.finite_level (z k).im).image
        fun a => (⟨a, (z k).im⟩ : ℂ)).subset ?_
      rintro q ⟨hq, k, hk, hkq⟩
      refine mem_biUnion hk ⟨q.re, ?_, Complex.ext rfl hkq⟩
      rw [mem_ofPred_eq, hkq]
      exact hq
    obtain ⟨q', hq', h1, h2, h3, h4⟩ := hD'.exists_place hz' hx'
      ((hE.image fun q : ℂ => Φ q).preimage OnePoint.coe_injective.injOn)
    obtain ⟨q, hq, hqq'⟩ := (hΦ.symm.mem_iff q').2 (mem_image_of_mem _ hq')
    have h5 : Φ q = q' := by rw [hqq', Φ.apply_symm_apply]
    have h6 : ∀ k < w.length, (z k).im ≠ q.im := fun k hk h => h1 ⟨q, ⟨hq, k, hk, h⟩, h5⟩
    exact ⟨_, hD.isPlace hz hq h6, q, q', h5, iff_of_true hq trivial, h6, h2, rfl,
      Prod.ext h3.symm h4.symm⟩
  exists_colouring {K d e F} hF := by
    obtain ⟨h, hh, hhF⟩ := exists_isPlaneColouring hD hz hF.gap hF.strand
    have hg := hΦ.isSphereColouring (hh.isSphereColouring hD)
    have h1 : {i | i ∈ discs w} = {i | i ∈ discs w'} := ext hww'
    rw [h1] at hg
    have hh' := hg.isPlaneColouring ((eventually_notMem_box s t r).mono fun q => hD'.notMem_of_le)
    obtain ⟨F', hG, hT, -, hF'⟩ := hh'.exists_colouring hD' hz'
    have key : ∀ {q q' : ℂ}, Φ q = q' → (∀ k < w.length, (z k).im ≠ q.im) →
        (∀ k < w'.length, (z' k).im ≠ q'.im) →
        rowColour F' z' w'.length S' q' = rowColour F z w.length S q := fun {q q'} h2 h3 h4 => by
      rw [hF' q' h4, ← hhF q h3, Function.comp_apply, Function.comp_apply, ← h2,
        Φ.symm_apply_apply, OnePoint.elim_some]
    have hmem : ∀ {q q' : ℂ}, Φ q = q' → (q' ∈ S' ↔ q ∈ S) := fun {q q'} h2 => by
      rw [← OnePoint.coe_injective.mem_set_image, ← h2, hΦ.mem_iff,
        OnePoint.coe_injective.mem_set_image]
    refine ⟨F', ⟨hG, hT⟩, ?_, ?_⟩
    · rintro _ _ ⟨q, q', h2, h3, h4, h5, rfl, rfl⟩
      have hq : q ∈ S := h3.2 trivial
      have hq' : q' ∈ S' := (hmem h2).2 hq
      have h6 := key h2 h4 h5
      rw [rowColour_eq rfl rfl (iff_of_true hq' trivial),
        rowColour_eq rfl rfl (iff_of_true hq trivial)] at h6
      refine Prod.ext h6 ?_
      have h7 := hD'.sideValues_eq hz' (fun q hq => (hF' q hq).symm) hq' h5
      rw [view, ← h7, view, ← hD.sideValues_eq hz hhF hq h4]
      ext κ
      have h8 : ∀ {S : Set ℂ} {g : OnePoint ℂ → K} {q : ℂ}, κ ∈ sideValues S (g ∘ OnePoint.some) q ↔
          ∃ᶠ p in 𝓝 (q : OnePoint ℂ), p ∉ OnePoint.some '' S ∧ g p = κ := fun {S g q} => by
        rw [OnePoint.nhds_coe_eq, frequently_map]
        simp only [OnePoint.coe_injective.mem_set_image]
        rfl
      rw [h8, ← h2, ← Φ.map_nhds_eq, frequently_map]
      simp only [hΦ.mem_iff, Function.comp_apply, Φ.symm_apply_apply]
      exact h8.symm
    · rintro _ _ ⟨q, q', h2, h3, h4, h5, rfl, rfl⟩
      have hq : q ∉ S := fun h => h3.1 h
      have hq' : q' ∉ S' := (hmem h2).not.2 hq
      have h6 := key h2 h4 h5
      rwa [rowColour_eq rfl rfl (iff_of_false hq' not_false),
        rowColour_eq rfl rfl (iff_of_false hq not_false)] at h6

/-- Some point of the plane goes to a point high up and has none of finitely many heights. -/
theorem exists_apply_coe (Φ : OnePoint ℂ ≃ₜ OnePoint ℂ) (u : ℝ) {E : Set ℝ} (hE : E.Finite) :
    ∃ q q' : ℂ, Φ q = q' ∧ u < q'.im ∧ q.im ∉ E := by
  have hO : IsOpen {q : ℂ | u < q.im} := isOpen_lt continuous_const Complex.continuous_im
  have hU : IsOpen {q : ℂ | Φ q ∈ OnePoint.some '' {q : ℂ | u < q.im}} :=
    (OnePoint.isOpenMap_coe _ hO).preimage (Φ.continuous.comp OnePoint.continuous_coe)
  obtain ⟨q₀, hq₀⟩ : {q : ℂ | Φ q ∈ OnePoint.some '' {q : ℂ | u < q.im}}.Nonempty := by
    have h1 : ∀ a : ℝ, (⟨a, u + 1⟩ : ℂ) ∈ {q : ℂ | u < q.im} := fun a => lt_add_one u
    by_contra h
    have h2 : ∀ a : ℝ, Φ.symm ↑(⟨a, u + 1⟩ : ℂ) = ∞ := fun a => by
      by_contra h2
      obtain ⟨q, hq⟩ := OnePoint.ne_infty_iff_exists.1 h2
      exact h ⟨q, ⟨a, u + 1⟩, h1 a, by rw [hq, Φ.apply_symm_apply]⟩
    have h3 := OnePoint.coe_injective (Φ.symm.injective ((h2 0).trans (h2 1).symm))
    exact zero_ne_one (congrArg Complex.re h3)
  have hc : Tendsto (fun y : ℝ => (⟨q₀.re, y⟩ : ℂ)) (𝓝 q₀.im) (𝓝 q₀) :=
    (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_const.prodMk continuous_id)).tendsto' _ _ rfl
  obtain ⟨y, ⟨q', hq', hqq'⟩, hy⟩ :=
    ((infinite_of_mem_nhds _ (hc (hU.mem_nhds hq₀))).sdiff hE).nonempty
  exact ⟨_, q', hqq'.symm, hq', hy⟩

/-- **Closed pictures whose drawings are identified by a homeomorphism of the sphere.** If a point
`q` goes to a point above the second drawing, the second picture is isotopic to the first one with
the strands on the left of `q` led around. -/
theorem IsSphereMap.exists_isoIn {z : ℕ → ℂ} (hΦ : IsSphereMap v S v' S' Φ)
    (hD : IsDrawing X v s t r ∅ w ∅ S) (hz : HasEvents X v w S z)
    (hD' : IsDrawing X v' s t r ∅ w' ∅ S') (hd : (discs w).Nodup) (hd' : (discs w').Nodup)
    (hww' : ∀ i, i ∈ discs w ↔ i ∈ discs w') {q q' : ℂ} (hq : Φ q = q')
    (hqz : ∀ k < w.length, (z k).im ≠ q.im) (hq' : t ≤ q'.im) :
    ∃ u₁ u₂ a, w = u₁ ++ u₂ ∧ u₁.length = storey z w.length q.im ∧ Runs X 0 u₁ a ∧ Runs X a u₂ 0 ∧
      leftCount S q ≤ a ∧
        IsoIn X 0 0 (turnBy (leftCount S q) u₁ ++ turnBy (leftCount S q) u₂) w' := by
  obtain ⟨z', hz'⟩ := hD'.exists_hasEvents
  have hrow : row S' q'.im = ∅ := ext fun a => hD'.above ⟨a, q'.im⟩ hq'
  have hz2 : ∀ k < w'.length, (z' k).im < q'.im := fun k hk =>
    (not_le.1 fun h => (hD'.above _ h).1 (hz'.event k hk).1).trans_le hq'
  have hqS : q ∉ S := fun h => by
    have h1 := (hΦ.mem_iff _).2 (mem_image_of_mem _ h)
    rw [hq, OnePoint.coe_injective.mem_set_image] at h1
    exact (hrow ▸ (show q'.re ∈ row S' q'.im from h1) : q'.re ∈ (∅ : Set ℝ))
  have hG : sphereMatch w w' S S' z z' Φ False (storey z w.length q.im, leftCount S q)
      (w'.length, 0) := by
    refine ⟨q, q', hq, iff_of_false hqS not_false, hqz, fun k hk => (hz2 k hk).ne, rfl,
      Prod.ext ?_ ?_⟩
    · exact (storey_eq hz'.im_lt le_rfl fun k hk => iff_of_true (hz2 k hk) hk).symm
    · rw [leftCount_eq]
      change 0 = (row S' q'.im ∩ Iio q'.re).ncard
      rw [hrow, empty_inter, ncard_empty]
  have h6 := hΦ.sphereCarries hD hz hD' hz' hww'
  have h7 := hΦ.symm.sphereCarries hD' hz' hD hz fun i => (hww' i).symm
  rw [← hΦ.flip_sphereMatch, ← hΦ.flip_sphereMatch] at h7
  have ha := hD.runs_take hz hqz
  have hw := hD.runs
  have hw' := hD'.runs
  rw [ncard_empty] at ha hw hw'
  set k := storey z w.length q.im
  rw [← List.take_append_drop k w] at hw h6 h7 hd hww'
  obtain ⟨a', ha', hv⟩ := hw.of_append
  obtain rfl := ha.eq ha'
  have hl : (w.take k).length = k := List.length_take_of_le storey_le
  have hj : leftCount S q ≤ (row S q.im).ncard := by
    rw [leftCount_eq]
    exact ncard_le_ncard inter_subset_left (hD.finite_level _)
  refine ⟨w.take k, w.drop k, _, (List.take_append_drop k w).symm, hl, ha, hv, hj,
    isoIn_turnBy_of_sphereCarries ha hv hw' hd hd' hww' h6 h7 hj ?_⟩
  rwa [hl, List.take_append_drop]

end SphereColouring

section DiscMap

variable {ι : Type} {X : ι → Colour} {Y Y' : Colour} {T : Picture X Y} {T' : Picture X Y'}
  {v v' : ι → ℂ} {ρ ρ' : ι → ℝ} {S S' : Set ℂ} {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ} {p q : ℂ}

/-- The homeomorphism `Φ` of the sphere carries a drawing with discs onto another one: the discs,
their marked points and the intervals between these onto the corresponding ones, and the strings
onto the strings. -/
structure IsSphereDiscMap (v : ι → ℂ) (ρ : ι → ℝ) (S : Set ℂ) (v' : ι → ℂ) (ρ' : ι → ℝ)
    (S' : Set ℂ) (Φ : OnePoint ℂ ≃ₜ OnePoint ℂ) : Prop where
  image_disc : ∀ i, Φ '' (OnePoint.some '' closedBall (v i) (ρ i)) =
    OnePoint.some '' closedBall (v' i) (ρ' i)
  mem_iff : ∀ q, (∀ i, q ∉ OnePoint.some '' ball (v i) (ρ i)) →
    (Φ q ∈ OnePoint.some '' S' ↔ q ∈ OnePoint.some '' S)
  mark : ∀ i, ∀ z ∈ sphere (0 : ℂ) 1, v i + ρ i * z ∈ S → Φ ↑(v i + ρ i * z) = ↑(v' i + ρ' i * z)
  gap : ∀ i, ∀ z ∈ sphere (0 : ℂ) 1, v i + ρ i * z ∉ S → Φ ↑(v i + ρ i * z) ∈
    OnePoint.some '' connectedComponentIn (sphere (v' i) (ρ' i) \ S') (v' i + ρ' i * z)

/-- Linked points of the plane are linked in the sphere. -/
theorem AreLinked.areSphereLinked (h : AreLinked v S p q) : AreSphereLinked v S p q := by
  obtain ⟨C, -, h2, h3, h4, h5, h6⟩ := h
  refine ⟨OnePoint.some '' C, h2.image _ OnePoint.continuous_coe.continuousOn,
    h3.imp image_mono fun h3 => ?_, fun i hi => h4 i ?_, mem_image_of_mem _ h5,
    mem_image_of_mem _ h6⟩
  · rintro _ ⟨c, hc, rfl⟩ hcS
    exact h3 hc (OnePoint.coe_injective.mem_set_image.1 hcS)
  · exact OnePoint.coe_injective.mem_set_image.1 hi

/-- **A homeomorphism of the sphere between drawings with discs gives one between the drawings with
vertices.** It is changed only inside the discs. -/
theorem IsSphereDiscMap.exists_isSphereMap (hΦ : IsSphereDiscMap v ρ S v' ρ' S' Φ)
    (h : IsRoundDrawing T v ρ S) (h' : IsRoundDrawing T' v' ρ' S') :
    ∃ Ψ, IsSphereMap v S v' S' Ψ ∧
      ∀ q, (∀ i, q ∉ OnePoint.some '' ball (v i) (ρ i)) → Ψ q = Φ q := by
  have : Finite ι :=
    finite_univ_iff.1 ((List.finite_toSet (discs T.word)).subset fun i _ => T.mem i)
  have h2 : ∀ i, closedBall (v i) (ρ i) ⊆ closedBall (v i) (2 * ρ i) := fun i =>
    closedBall_subset_closedBall (by linarith [h.pos i])
  obtain ⟨Ψ, hΨ, hΨr⟩ := exists_sphere_linear_on_radii h.pos h'.pos
    (fun i j hij => (h.disjoint hij).mono (h2 i) (h2 j)) hΦ.image_disc
  have hcircle : ∀ i, ∀ c ∈ sphere (0 : ℂ) 1, v i + ρ i * c ∈ sphere (v i) (ρ i) := fun i c hc =>
    (IsSameDisc.mem_sphere_iff (h.pos i)).2 hc
  have hcircle' : ∀ i, ∀ c ∈ sphere (0 : ℂ) 1, v' i + ρ' i * c ∈ sphere (v' i) (ρ' i) :=
    fun i c hc => (IsSameDisc.mem_sphere_iff (h'.pos i)).2 hc
  -- the images of the boundary points
  have hx : ∀ i, ∀ c ∈ sphere (0 : ℂ) 1, ∃ x ∈ sphere (v' i) (ρ' i), Φ ↑(v i + ρ i * c) = ↑x := by
    intro i c hc
    have h3 := mem_image_of_mem Φ (mem_image_of_mem OnePoint.some (hcircle i c hc))
    rw [image_some_sphere (h.pos i) (h'.pos i) (hΦ.image_disc i)] at h3
    obtain ⟨x, hx, hx'⟩ := h3
    exact ⟨x, hx, hx'.symm⟩
  have hout : ∀ i, ∀ c ∈ sphere (0 : ℂ) 1, ∀ j, (↑(v i + ρ i * c) : OnePoint ℂ) ∉
      OnePoint.some '' ball (v j) (ρ j) := by
    intro i c hc j h3
    rw [OnePoint.coe_injective.mem_set_image] at h3
    by_cases hij : i = j
    · subst hij
      exact (mem_ball.1 h3).ne (mem_sphere.1 (hcircle i c hc))
    · exact disjoint_left.1 (h.disjoint hij) (h2 i (sphere_subset_closedBall (hcircle i c hc)))
        (h2 j (ball_subset_closedBall h3))
  have hcase : ∀ q : OnePoint ℂ, (∀ i, q ∉ OnePoint.some '' ball (v i) (ρ i)) ∨
      ∃ i, ∃ c ∈ sphere (0 : ℂ) 1, ∃ t ∈ Icc (0 : ℝ) 1, q = ↑(v i + t * (ρ i * c)) := fun q => by
    by_cases hq : ∀ i, q ∉ OnePoint.some '' ball (v i) (ρ i)
    · exact Or.inl hq
    · push Not at hq
      obtain ⟨i, p, hp, rfl⟩ := hq
      obtain ⟨c, hc, t, ht, rfl⟩ := exists_eq_radius (h.pos i) (ball_subset_closedBall hp)
      exact Or.inr ⟨i, c, hc, t, ht, rfl⟩
  refine ⟨Ψ, ⟨fun q => ?_, fun i => ?_, fun i c hc => ?_⟩, hΨ⟩
  · rcases hcase q with hq | ⟨i, c, hc, t, ht, rfl⟩
    · rw [hΨ q hq]
      exact hΦ.mem_iff q hq
    · obtain ⟨x, hx1, hx2⟩ := hx i c hc
      have h3 := hΦ.mem_iff _ (hout i c hc)
      rw [hx2, OnePoint.coe_injective.mem_set_image, OnePoint.coe_injective.mem_set_image] at h3
      rw [hΨr i c hc t ht, hx2, OnePoint.elim_some, id, OnePoint.coe_injective.mem_set_image,
        OnePoint.coe_injective.mem_set_image]
      rcases ht.1.eq_or_lt with rfl | ht0
      · have h4 : v i ∈ S := (h.mem_iff i _ (mem_closedBall_self (by linarith [h.pos i]))).2
          (Or.inl (sub_self _))
        have h5 : v' i ∈ S' := (h'.mem_iff i _ (mem_closedBall_self (by linarith [h'.pos i]))).2
          (Or.inl (sub_self _))
        simpa using iff_of_true h5 h4
      · rw [h'.radius_mem_iff i (sphere_subset_closedBall hx1) ⟨ht0, ht.2⟩, h3,
          ← h.radius_mem_iff i (sphere_subset_closedBall (hcircle i c hc)) ⟨ht0, ht.2⟩,
          add_sub_cancel_left]
  · have h3 := hΨr i 1 (by simp) 0 (left_mem_Icc.2 zero_le_one)
    simpa using h3
  · -- the boundary points in the direction `c` lie on one string or in one interval
    obtain ⟨D, hD, hD', hDS, x, h3, hx, h4⟩ : ∃ D ⊆ sphere (v' i) (ρ' i), IsPreconnected D ∧
        (D ⊆ S' ∨ D ⊆ S'ᶜ) ∧ ∃ x ∈ D, Φ ↑(v i + ρ i * c) = ↑x ∧ v' i + ρ' i * c ∈ D := by
      by_cases hcS : v i + ρ i * c ∈ S
      · have h5 := hΦ.mark i c hc hcS
        have h6 := (hΦ.mem_iff _ (hout i c hc)).2 (mem_image_of_mem _ hcS)
        rw [h5, OnePoint.coe_injective.mem_set_image] at h6
        exact ⟨{v' i + ρ' i * c}, singleton_subset_iff.2 (hcircle' i c hc),
          isPreconnected_singleton, Or.inl (singleton_subset_iff.2 h6), _, rfl, h5, rfl⟩
      · obtain ⟨x, h5, hx⟩ := hΦ.gap i c hc hcS
        have h6 := connectedComponentIn_subset (sphere (v' i) (ρ' i) \ S') (v' i + ρ' i * c)
        exact ⟨_, h6.trans sdiff_subset, isPreconnected_connectedComponentIn,
          Or.inr fun x hx => (h6 hx).2, x, h5, hx.symm,
          mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h5⟩)⟩
    filter_upwards [Ioc_mem_nhdsGT (h.pos i), Ioc_mem_nhdsGT (h'.pos i)] with u hu hu'
    have h5 : u / ρ i ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hu.1 (h.pos i), (div_le_one (h.pos i)).2 hu.2⟩
    have h5' : u / ρ' i ∈ Ioc (0 : ℝ) 1 :=
      ⟨div_pos hu.1 (h'.pos i), (div_le_one (h'.pos i)).2 hu'.2⟩
    have h6 := h'.areLinked i hD hD' hDS h3 h4 h5 h5'
    have h0 : (ρ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h.pos i).ne'
    have h0' : (ρ' i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h'.pos i).ne'
    have h7 : (↑(u / ρ i) : ℂ) * (ρ i * c) = u * c := by
      rw [Complex.ofReal_div, ← mul_assoc, div_mul_cancel₀ _ h0]
    have h7' : (↑(u / ρ' i) : ℂ) * (ρ' i * c) = u * c := by
      rw [Complex.ofReal_div, ← mul_assoc, div_mul_cancel₀ _ h0']
    have h8 := hΨr i c hc _ (Ioc_subset_Icc_self h5)
    rw [h7, hx, OnePoint.elim_some, id] at h8
    rw [add_sub_cancel_left, h7'] at h6
    rw [h8]
    exact h6.areSphereLinked

end DiscMap

end FurtherNotions.PlanarIsotopy
