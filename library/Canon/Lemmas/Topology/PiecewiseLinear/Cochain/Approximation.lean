/-
Simplicial approximations of continuous maps of polyhedra.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.Relative
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.Convex.Topology

/-!
# Simplicial approximations

An approximation of a map sends each simplex into every face that contains the image of one of
its inner points.  Approximations compose, two approximations of one map are contiguous, and a
complex with small faces has one.

## Main definitions and results

* `SimplicialCochain.IsApproximation`: approximations.
* `SimplicialCochain.IsApproximation.comp`: composites.
* `SimplicialCochain.exists_isApproximation`: existence on complexes with small faces.
-/

noncomputable section

open Finset Geometry Geometry.SimplicialComplex

namespace SimplicialCochain

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] [AddCommGroup F]
  [Module ℝ F] [DecidableEq F] {K : SimplicialComplex ℝ E} {K' : SimplicialComplex ℝ F}

/-- The point is a combination of all the points of `a` with positive weights. -/
def IsInnerPoint (a : Finset E) (x : E) : Prop :=
  ∃ w : E → ℝ, (∀ v ∈ a, 0 < w v) ∧ ∑ v ∈ a, w v = 1 ∧ ∑ v ∈ a, w v • v = x

omit [DecidableEq E] in
theorem IsInnerPoint.mem_convexHull {a : Finset E} {x : E} (h : IsInnerPoint a x) :
    x ∈ convexHull ℝ (a : Set E) := by
  obtain ⟨w, hw, h1, rfl⟩ := h
  exact Finset.mem_convexHull'.2 ⟨w, fun v hv => (hw v hv).le, h1, rfl⟩

omit [DecidableEq E] in
/-- A nonempty set has an inner point. -/
theorem exists_isInnerPoint {a : Finset E} (ha : a.Nonempty) : ∃ x, IsInnerPoint a x :=
  ⟨_, fun _ => (a.card : ℝ)⁻¹, fun _ _ => by
    have := ha.card_pos
    positivity, by simp [ha.card_pos.ne'], rfl⟩

/-- A face with an inner point in another one is part of it. -/
theorem IsInnerPoint.subset {a b : Finset E} {x : E} (h : IsInnerPoint a x) (ha : a ∈ K.faces)
    (hb : b ∈ K.faces) (hx : x ∈ convexHull ℝ (b : Set E)) : a ⊆ b := by
  obtain ⟨w, hw, h1, hwx⟩ := h
  intro v hv
  by_contra hvb
  have hxc : x ∈ convexHull ℝ ((a ∩ b : Finset E) : Set E) := by
    rw [coe_inter]
    exact K.inter_subset_convexHull ha hb ⟨IsInnerPoint.mem_convexHull ⟨w, hw, h1, hwx⟩, hx⟩
  obtain ⟨u, -, hu1, hux⟩ := Finset.mem_convexHull'.1 hxc
  let u' : E → ℝ := fun z => if z ∈ b then u z else 0
  have e1 : ∑ z ∈ a, u' z = 1 := by
    rw [← hu1, ← filter_mem_eq_inter, sum_filter]
  have e2 : ∑ z ∈ a, u' z • z = x := by
    rw [← hux, ← filter_mem_eq_inter, sum_filter]
    exact sum_congr rfl fun z _ => by simp only [u', ite_smul, zero_smul]
  have heq := affineIndependent_iff.1 (K.indep ha) univ (fun z : a => w z - u' z)
    (by rw [← attach_eq_univ, sum_attach a fun z => w z - u' z, sum_sub_distrib, h1, e1, sub_self])
    (by
      rw [← attach_eq_univ, sum_attach a fun z => (w z - u' z) • z]
      simp only [sub_smul, sum_sub_distrib, hwx, e2, sub_self])
    ⟨v, hv⟩ (mem_univ _)
  simp only [u', hvb, if_false, sub_zero] at heq
  exact (hw v hv).ne' heq

omit [DecidableEq E] in
/-- Each point of the space is an inner point of a face. -/
theorem exists_face_isInnerPoint {x : E} (hx : x ∈ K.space) :
    ∃ a ∈ K.faces, IsInnerPoint a x := by
  classical
  obtain ⟨b, hb, hxb⟩ := SimplicialComplex.mem_space_iff.1 hx
  obtain ⟨w, hw, h1, hwx⟩ := Finset.mem_convexHull'.1 hxb
  have hsum : ∑ v ∈ b.filter (w · ≠ 0), w v = 1 := by rw [sum_filter_ne_zero, h1]
  refine ⟨b.filter (w · ≠ 0), K.down_closed hb (filter_subset _ _) ?_, w, fun v hv => ?_, hsum, ?_⟩
  · exact nonempty_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  · exact (hw v (mem_filter.1 hv).1).lt_of_ne' (mem_filter.1 hv).2
  · rw [← hwx]
    exact sum_filter_of_ne fun v _ h hv => h (by rw [hv, zero_smul])

variable (K K') in
/-- The vertex map `f` approximates `h`: it sends a face into every face that contains the image
of one of its inner points, and `h` carries the space into the space. -/
def IsApproximation (h : E → F) (f : E → F) : Prop :=
  Set.MapsTo h K.space K'.space ∧
    ∀ a ∈ K.faces, ∀ x, IsInnerPoint a x → ∀ b ∈ K'.faces,
      h x ∈ convexHull ℝ (b : Set F) → a.image f ⊆ b

namespace IsApproximation

variable {h : E → F} {f g : E → F}

omit [DecidableEq E] in
/-- Approximations are simplicial. -/
theorem image_mem_faces (hf : IsApproximation K K' h f) {a : Finset E} (ha : a ∈ K.faces) :
    a.image f ∈ K'.faces := by
  obtain ⟨x, hx⟩ := exists_isInnerPoint (K.nonempty_of_mem_faces ha)
  obtain ⟨b, hb, hxb⟩ := SimplicialComplex.mem_space_iff.1
    (hf.1 (K.convexHull_subset_space ha hx.mem_convexHull))
  exact K'.down_closed hb (hf.2 a ha x hx b hb hxb) ((K.nonempty_of_mem_faces ha).image f)

omit [DecidableEq E] in
/-- Two approximations of one map are contiguous. -/
theorem image_union_mem_faces (hf : IsApproximation K K' h f) (hg : IsApproximation K K' h g)
    {a : Finset E} (ha : a ∈ K.faces) : a.image f ∪ a.image g ∈ K'.faces := by
  obtain ⟨x, hx⟩ := exists_isInnerPoint (K.nonempty_of_mem_faces ha)
  obtain ⟨b, hb, hxb⟩ := SimplicialComplex.mem_space_iff.1
    (hf.1 (K.convexHull_subset_space ha hx.mem_convexHull))
  exact K'.down_closed hb (union_subset (hf.2 a ha x hx b hb hxb) (hg.2 a ha x hx b hb hxb))
    (((K.nonempty_of_mem_faces ha).image f).mono subset_union_left)

omit [DecidableEq E] in
/-- An approximation restricts to subcomplexes whose spaces `h` matches. -/
theorem restrict (hf : IsApproximation K K' h f) {L : SimplicialComplex ℝ E}
    {L' : SimplicialComplex ℝ F} (hL : L.faces ⊆ K.faces) (hL' : L'.faces ⊆ K'.faces)
    (hh : Set.MapsTo h L.space L'.space) : IsApproximation L L' h f :=
  ⟨hh, fun a ha x hx b hb => hf.2 a (hL ha) x hx b (hL' hb)⟩

omit [DecidableEq E] in
/-- Approximations compose. -/
theorem comp {G : Type*} [AddCommGroup G] [Module ℝ G] [DecidableEq G]
    {K'' : SimplicialComplex ℝ G} {h' : F → G} {f' : F → G}
    (hf' : IsApproximation K' K'' h' f') (hf : IsApproximation K K' h f) :
    IsApproximation K K'' (h' ∘ h) (f' ∘ f) := by
  refine ⟨hf'.1.comp hf.1, fun a ha x hx b hb hxb => ?_⟩
  obtain ⟨c, hc, hxc⟩ := exists_face_isInnerPoint (hf.1 (K.convexHull_subset_space ha hx.mem_convexHull))
  rw [← image_image]
  exact (image_subset_image (hf.2 a ha x hx c hc hxc.mem_convexHull)).trans
    (hf'.2 c hc _ hxc b hb hxb)

omit [DecidableEq E] in
/-- The composite approximates any map that agrees with the composite on the space. -/
theorem congr {h₂ : E → F} (hf : IsApproximation K K' h f) (he : Set.EqOn h h₂ K.space) :
    IsApproximation K K' h₂ f :=
  ⟨fun x hx => he hx ▸ hf.1 hx, fun a ha x hx b hb hxb => hf.2 a ha x hx b hb
    (by rwa [he (K.convexHull_subset_space ha hx.mem_convexHull)])⟩

variable (K) in
omit [AddCommGroup F] [Module ℝ F] [DecidableEq F] in
/-- The identity approximates itself. -/
theorem refl : IsApproximation K K id id :=
  ⟨fun _ hx => hx, fun a ha x hx b hb hxb => by
    rw [image_id]
    exact hx.subset ha hb hxb⟩

end IsApproximation

/-- On a refinement a vertex map that sends each vertex into the faces containing it approximates
the identity. -/
theorem isApproximation_of_refines {M M' : SimplicialComplex ℝ E}
    (href : ∀ a ∈ M.faces, ∃ s ∈ M'.faces, convexHull ℝ (a : Set E) ⊆ convexHull ℝ (s : Set E))
    {f : E → E}
    (hf : ∀ v ∈ M.vertices, ∀ b ∈ M'.faces, v ∈ convexHull ℝ (b : Set E) → f v ∈ b) :
    IsApproximation M M' id f := by
  refine ⟨fun x hx => ?_, fun a ha x hx b hb hxb => image_subset_iff.2 fun v hv => ?_⟩
  · obtain ⟨a, ha, hxa⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨s, hs, has⟩ := href a ha
    exact M'.convexHull_subset_space hs (has hxa)
  obtain ⟨s, hs, has⟩ := href a ha
  obtain ⟨l, hl, hl1, hlx⟩ := hx
  have hex : ∀ v, ∃ w : E → ℝ, v ∈ a →
      (∀ u ∈ s, 0 ≤ w u) ∧ ∑ u ∈ s, w u = 1 ∧ ∑ u ∈ s, w u • u = v := fun v => by
    by_cases h : v ∈ a
    · exact (Finset.mem_convexHull'.1 (has (subset_convexHull ℝ _ h))).imp fun w hw _ => hw
    · exact ⟨0, fun h' => absurd h' h⟩
  choose w hw using hex
  let W : E → ℝ := fun u => ∑ v ∈ a, l v * w v u
  have hW0 : ∀ u ∈ s, 0 ≤ W u := fun u hu =>
    sum_nonneg fun v hv => mul_nonneg (hl v hv).le ((hw v hv).1 u hu)
  have hW1 : ∑ u ∈ s.filter (W · ≠ 0), W u = 1 := by
    rw [sum_filter_ne_zero, sum_comm, ← hl1]
    exact sum_congr rfl fun v hv => by rw [← mul_sum, (hw v hv).2.1, mul_one]
  have hWx : ∑ u ∈ s.filter (W · ≠ 0), W u • u = x := by
    rw [sum_filter_of_ne (p := (W · ≠ 0)) fun u _ h hu => h (by rw [hu, zero_smul])]
    simp only [W, sum_smul]
    rw [sum_comm, ← hlx]
    exact sum_congr rfl fun v hv => by
      rw [← (hw v hv).2.2, smul_sum]
      exact sum_congr rfl fun u _ => by rw [mul_smul, (hw v hv).2.2]
  have hne : (s.filter (W · ≠ 0)).Nonempty := nonempty_of_sum_ne_zero (hW1.trans_ne one_ne_zero)
  have hinner : IsInnerPoint (s.filter (W · ≠ 0)) x := ⟨W, fun u hu =>
    (hW0 u (mem_filter.1 hu).1).lt_of_ne' (mem_filter.1 hu).2, hW1, hWx⟩
  have hsub := hinner.subset (M'.down_closed hs (filter_subset _ _) hne) hb hxb
  refine hsub (hf v (M.down_closed ha (singleton_subset_iff.2 hv) (singleton_nonempty v)) _
    (M'.down_closed hs (filter_subset _ _) hne) (Finset.mem_convexHull'.2 ⟨w v, ?_, ?_, ?_⟩))
  · exact fun u hu => (hw v hv).1 u (mem_filter.1 hu).1
  all_goals
    have hz : ∀ u ∈ s, W u = 0 → w v u = 0 := fun u hu h0 => by
      have := (sum_eq_zero_iff_of_nonneg fun v hv => mul_nonneg (hl v hv).le
        ((hw v hv).1 u hu)).1 h0 v hv
      exact (mul_eq_zero.1 this).resolve_left (hl v hv).ne'
  · exact (sum_filter_of_ne (p := (W · ≠ 0)) fun u hu h h0 => h (hz u hu h0)).trans (hw v hv).2.1
  · exact (sum_filter_of_ne (p := (W · ≠ 0)) fun u hu h h0 =>
      h (by rw [hz u hu h0, zero_smul])).trans (hw v hv).2.2

end SimplicialCochain

namespace SimplicialCochain

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F] {K' : SimplicialComplex ℝ F}

omit [DecidableEq E] in
/-- A continuous map of a compact set into a finite complex has an approximation on every complex
in the set with small faces. -/
theorem exists_isApproximation (hK' : K'.faces.Finite) {D : Set E} (hD : IsCompact D)
    {h : E → F} (hc : ContinuousOn h D) (hh : Set.MapsTo h D K'.space) :
    ∃ δ > 0, ∀ K : SimplicialComplex ℝ E, K.space ⊆ D →
      (∀ a ∈ K.faces, ∀ u ∈ a, ∀ v ∈ a, dist u v < δ) →
      ∃ f, IsApproximation K K' h f := by
  classical
  let C : F → Set F := fun v =>
    ⋃ b ∈ {b ∈ K'.faces | v ∉ b}, convexHull ℝ (b : Set F)
  have hC : ∀ v, IsClosed (C v) := fun v =>
    Set.Finite.isClosed_biUnion (hK'.subset fun _ hb => hb.1) fun b _ =>
      b.finite_toSet.isClosed_convexHull ℝ
  have hopen := fun v : F => continuousOn_iff'.1 hc (C v)ᶜ (hC v).isOpen_compl
  choose U hU hUeq using hopen
  obtain ⟨δ, hδ, hcov⟩ := lebesgue_number_lemma_of_metric hD hU fun x hx => by
    obtain ⟨a, ha, hxa⟩ := exists_face_isInnerPoint (hh hx)
    obtain ⟨v, hv⟩ := K'.nonempty_of_mem_faces ha
    refine Set.mem_iUnion.2 ⟨v, ((hUeq v).subset ⟨fun hxC => ?_, hx⟩).1⟩
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.1 hxC
    exact hb.2 (hxa.subset ha hb.1 hxb hv)
  choose! f hf using hcov
  refine ⟨δ, hδ, fun K hKD hsmall => ⟨f, fun x hx => hh (hKD hx),
    fun a ha x hx b hb hxb => image_subset_iff.2 fun v hv => ?_⟩⟩
  have hvD : v ∈ D := hKD (K.convexHull_subset_space ha (subset_convexHull ℝ _ hv))
  have hball : x ∈ Metric.ball v δ :=
    (convex_ball v δ).convexHull_subset_iff.2
      (fun u hu => Metric.mem_ball.2 (hsmall a ha u hu v hv)) hx.mem_convexHull
  have hxD : x ∈ D := hKD (K.convexHull_subset_space ha hx.mem_convexHull)
  have := ((hUeq (f v)).superset ⟨hf v hvD hball, hxD⟩).1
  by_contra hvb
  exact this (Set.mem_iUnion₂.2 ⟨b, ⟨hb, hvb⟩, hxb⟩)

end SimplicialCochain
