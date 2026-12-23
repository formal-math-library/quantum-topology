/-
Examples of smooth relative multicurves: arcs of the closed half-plane that are graphs over the
boundary line.
-/
import Canon.Lemmas.Surface.SmoothRelMulticurve
import Canon.Lemmas.Surface.SmoothMulticurveExamples
import Canon.Lemmas.Surface.HalfPlaneArcs

/-!
# Smooth relative multicurves: arcs of the half-plane

Examples for the notions of `Canon.Surface.SmoothRelMulticurve` on the closed half-plane
`EuclideanHalfSpace 2`, whose points are `(x₀, x₁)` with `0 ≤ x₀` and whose boundary is the line
`x₀ = 0`.  The arcs are graphs `x₀ = f x₁` over segments of the boundary line; the geometry is in
`Canon.Lemmas.Surface.HalfPlaneArcs`, stated without the notions, and this file names them.

## Main results

* `Surface.HalfPlaneArcs.isSmoothRelMulticurve_graphOn`: the graph over `[a, b]` of a smooth
  function that is positive inside the segment and vanishes to first order at its two ends is a
  smooth relative multicurve with end points `(0, a)` and `(0, b)`.
* `Surface.HalfPlaneArcs.deriv_ne_zero_of_isSmoothRelMulticurve`: a smooth relative multicurve
  that lies on the graph of a function meets the boundary only where the function vanishes to
  first order.
* `Surface.HalfPlaneArcs.isSmoothRelMulticurve_arch`, `isSmoothRelMulticurve_arch_union`: an
  arch, and two disjoint arches, are smooth relative multicurves.
* `Surface.HalfPlaneArcs.smoothIsotopicRelBoundary_shear_image`: the shears of the half-plane
  along its boundary carry every subset to a subset that is smoothly isotopic to it relative to
  the boundary.
* `Surface.HalfPlaneArcs.smoothIsotopic_arch_slide`,
  `Surface.HalfPlaneArcs.not_smoothIsotopicRelBoundary_of_bpt`: translated arches are smoothly
  isotopic, but not relative to the boundary.
* `Surface.HalfPlaneArcs.not_smoothIsotopicRelBoundary_pairings`: the two ways of joining four
  boundary points by two disjoint arches are not smoothly isotopic relative to the boundary.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Surface

namespace HalfPlaneArcs

open Skein Skein.SurfaceDiagram

attribute [local instance] PuncturedPlane.t2Space_halfSpace

/-! ### Graphs -/

section Graph

variable {f : ℝ → ℝ} {a b : ℝ}

/-- **Graphs over a segment of the boundary line.**  Let `f` be a smooth function that is
positive inside the segment `[a, b]`, vanishes at `a` and at `b`, and has nonzero derivative
there.  Then the graph `x₀ = f x₁` over `[a, b]` is a smooth relative multicurve of the
half-plane, with one arc, whose end points are `(0, a)` and `(0, b)`. -/
theorem isSmoothRelMulticurve_graphOn (hf : ContDiff ℝ ∞ f) (hab : a < b)
    (hpos : ∀ x ∈ Ioo a b, 0 < f x) (ha : f a = 0) (hb : f b = 0) (hda : deriv f a ≠ 0)
    (hdb : deriv f b ≠ 0) : IsSmoothRelMulticurve {bpt a, bpt b} (graphOn f a b) := by
  have h0 := nonneg_of_pos hpos ha hb
  refine ⟨0, 1, Fin.elim0, fun _ => graphCurve f a b, fun i => i.elim0,
    fun _ => graphCurve_spec hf hab hpos ha hb hda hdb,
    fun i => i.elim0, fun i j hij => absurd (Subsingleton.elim i j) hij, fun i => i.elim0,
    ?_, ?_⟩
  · rw [iUnion_of_empty, empty_union, iUnion_const, graphCurve_image hab h0]
  · ext x
    simp only [mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, exists_const,
      graphCurve_zero ha, graphCurve_one hb, eq_comm]

/-- **Transversality on a graph.**  If a smooth relative multicurve of the half-plane lies on
the graph `x₀ = f x₁` of a function, then at each of its boundary points `(0, u)` the derivative
of `f` does not vanish: a curve that touches the boundary is not a smooth relative
multicurve. -/
theorem deriv_ne_zero_of_isSmoothRelMulticurve {P C : Set (EuclideanHalfSpace 2)}
    (h : IsSmoothRelMulticurve P C) {u : ℝ} (hf : DifferentiableAt ℝ f u)
    (hC : ∀ x ∈ C, x.1 0 = f (x.1 1)) (hu : bpt u ∈ C) : deriv f u ≠ 0 := by
  obtain ⟨n, m, c, γ, hc, hγ, -, -, -, rfl, -⟩ := h
  rcases hu with hu | hu
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hu
    exact absurd (bpt_mem_boundary u)
      ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
        ((hc i).1.isInteriorPoint hi))
  · obtain ⟨j, t, ht, htu⟩ := mem_iUnion.1 hu
    obtain ⟨hsm, -, -, hbd, htr⟩ := hγ j
    have hb : γ j t ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := htu ▸ bpt_mem_boundary u
    have he : t ∈ ({0, 1} : Set ℝ) := (hbd t ht).1 hb
    have hv := fun h => htr t he ((mem_boundaryTangentSpace_iff hb _).2 h)
    have hd := hsm.mdifferentiableOn (by simp) t ht
    have h0 := hasDerivWithinAt_val_apply hd 0
    have h1 := hasDerivWithinAt_val_apply hd 1
    have hu1 : (γ j t).val 1 = u := by rw [htu]; rfl
    have hf' : HasDerivAt f (deriv f u) ((γ j t).val 1) := hu1 ▸ hf.hasDerivAt
    have h2 := hf'.comp_hasDerivWithinAt t h1
    have hmemC : ∀ s ∈ Icc (0 : ℝ) 1, γ j s ∈ (⋃ i, c i) ∪ ⋃ j, γ j '' Icc 0 1 := fun s hs =>
      Or.inr (mem_iUnion.2 ⟨j, s, hs, rfl⟩)
    have h3 : HasDerivWithinAt (fun s => (γ j s).val 0)
        (deriv f u * (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ j) (Icc 0 1) t (1 : ℝ) :
          EuclideanSpace ℝ (Fin 2)).ofLp 1) (Icc 0 1) t :=
      h2.congr (fun s hs => hC _ (hmemC s hs)) (hC _ (hmemC t ht))
    have h4 := (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ h0 h3
    intro hzero
    rw [hzero, zero_mul] at h4
    exact hv h4

/-- The shears of the half-plane along its boundary carry the graph `x₀ = f x₁` over `[a, b]`
onto the sheared graph `x₀ = f (x₁ - c x₀)`, which is smoothly isotopic to it relative to the
boundary. -/
theorem smoothIsotopicRelBoundary_graphOn_shear (f : ℝ → ℝ) (a b c : ℝ) :
    SmoothIsotopicRelBoundary (graphOn f a b)
      {x | x.1 1 - c * x.1 0 ∈ Icc a b ∧ x.1 0 = f (x.1 1 - c * x.1 0)} :=
  ⟨shear c, fun _ => rfl, shear_zero c, fun t _ hp => shear_apply_of_mem_boundary c t hp,
    shear_one_image_graphOn f a b c⟩

end Graph

/-- The shears of the half-plane along its boundary carry every subset to a subset that is
smoothly isotopic to it relative to the boundary. -/
theorem smoothIsotopicRelBoundary_shear_image (c : ℝ) (C : Set (EuclideanHalfSpace 2)) :
    SmoothIsotopicRelBoundary C ((fun p => (shear c (1, p)).2) '' C) :=
  ⟨shear c, fun _ => rfl, shear_zero c, fun t _ hp => shear_apply_of_mem_boundary c t hp, rfl⟩

/-- Subsets that are smoothly isotopic relative to the boundary contain the same boundary
points `(0, u)`. -/
theorem not_smoothIsotopicRelBoundary_of_bpt {C D : Set (EuclideanHalfSpace 2)} {u : ℝ}
    (hC : bpt u ∈ C) (hD : bpt u ∉ D) : ¬ SmoothIsotopicRelBoundary C D := fun h => by
  have hmem : bpt u ∈ C ∩ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := ⟨hC, bpt_mem_boundary u⟩
  rw [h.inter_boundary_eq] at hmem
  exact hD hmem.1

/-! ### Arches -/

section Arch

variable {a b h : ℝ}

/-- An arch is a smooth relative multicurve of the half-plane, with one arc, whose end points
are the two ends of the arch. -/
theorem isSmoothRelMulticurve_arch (hab : a < b) (hh : 0 < h) :
    IsSmoothRelMulticurve {bpt a, bpt b} (arch a b h) :=
  isSmoothRelMulticurve_graphOn (contDiff_arch a b h) hab (arch_pos hh) (by simp) (by simp)
    (deriv_arch_left_ne_zero hab hh) (deriv_arch_right_ne_zero hab hh)

/-- Two disjoint arches are a smooth relative multicurve of the half-plane, with two arcs. -/
theorem isSmoothRelMulticurve_arch_union {a' b' h' : ℝ} (hab : a < b) (hh : 0 < h)
    (hab' : a' < b') (hh' : 0 < h') (hdis : Disjoint (arch a b h) (arch a' b' h')) :
    IsSmoothRelMulticurve {bpt a, bpt b, bpt a', bpt b'} (arch a b h ∪ arch a' b' h') := by
  have key := (isSmoothRelMulticurve_arch hab hh).union (isSmoothRelMulticurve_arch hab' hh') hdis
  have e : ({bpt a, bpt b} ∪ {bpt a', bpt b'} : Set (EuclideanHalfSpace 2)) =
      {bpt a, bpt b, bpt a', bpt b'} := by
    ext x
    simp only [mem_union, mem_insert_iff, mem_singleton_iff]
    tauto
  rwa [e] at key

/-- The translations of the half-plane along its boundary carry arches to arches: the arches
over `[a, b]` and over `[a + d, b + d]` are smoothly isotopic. -/
theorem smoothIsotopic_arch_slide (a b h d : ℝ) :
    SmoothIsotopic (arch a b h) (arch (a + d) (b + d) h) :=
  ⟨slide !₂[0, d] (by simp), fun _ => rfl, slide_zero d, slide_one_image_arch a b h d⟩

/-- An arch over `[a, b]` is not smoothly isotopic relative to the boundary to an arch over a
segment that does not contain `a`. -/
theorem not_smoothIsotopicRelBoundary_arch {a' b' h' : ℝ} (hab : a ≤ b) (ha : a ∉ Icc a' b') :
    ¬ SmoothIsotopicRelBoundary (arch a b h) (arch a' b' h') :=
  not_smoothIsotopicRelBoundary_of_bpt (bpt_left_mem_arch hab) (bpt_notMem_arch ha)

end Arch

/-- The end points of an arch, as a smooth relative multicurve, are its two ends and no other
set of points. -/
theorem isSmoothRelMulticurve_arch_iff {a b h : ℝ} (hab : a < b) (hh : 0 < h)
    {P : Set (EuclideanHalfSpace 2)} :
    IsSmoothRelMulticurve P (arch a b h) ↔ P = {bpt a, bpt b} := by
  constructor
  · intro hP
    rw [← hP.inter_boundary_eq, arch_inter_boundary hab.le hh.ne']
  · rintro rfl
    exact isSmoothRelMulticurve_arch hab hh

/-- The sheared arch `x₀ = h (x₁ - c x₀ - a) (b - x₁ + c x₀)` is smoothly isotopic to the arch
over `[a, b]` relative to the boundary. -/
theorem smoothIsotopicRelBoundary_arch_shear (a b h c : ℝ) :
    SmoothIsotopicRelBoundary (arch a b h)
      {x | x.1 1 - c * x.1 0 ∈ Icc a b ∧
        x.1 0 = h * ((x.1 1 - c * x.1 0 - a) * (b - (x.1 1 - c * x.1 0)))} :=
  smoothIsotopicRelBoundary_graphOn_shear _ a b c

/-- The sheared arch is another subset of the half-plane than the arch, when `c ≠ 0`, `0 < h`
and `a < b`: the top of the arch is not on it. -/
theorem sheared_arch_ne {a b h c : ℝ} (hc : c ≠ 0) (hab : a < b) (hh : 0 < h) :
    {x : EuclideanHalfSpace 2 | x.1 1 - c * x.1 0 ∈ Icc a b ∧
        x.1 0 = h * ((x.1 1 - c * x.1 0 - a) * (b - (x.1 1 - c * x.1 0)))} ≠ arch a b h := by
  intro e
  have hnn : (0 : ℝ) ≤ (!₂[h * ((b - a) / 2) ^ 2, (a + b) / 2] : EuclideanSpace ℝ (Fin 2)) 0 := by
    show 0 ≤ h * ((b - a) / 2) ^ 2
    positivity
  have hmem : (⟨!₂[h * ((b - a) / 2) ^ 2, (a + b) / 2], hnn⟩ : EuclideanHalfSpace 2) ∈
      arch a b h := top_mem_arch hab.le rfl rfl
  rw [← e] at hmem
  exact top_notMem_sheared_arch hc hab hh rfl rfl hmem

/-! ### Curves that are not smooth relative multicurves -/

/-- The graph `x₀ = (x₁ (1 - x₁))²` over `[0, 1]`, an arc that touches the boundary at its two
ends, is not a smooth relative multicurve, whatever the end points. -/
theorem not_isSmoothRelMulticurve_tangent (P : Set (EuclideanHalfSpace 2)) :
    ¬ IsSmoothRelMulticurve P (graphOn (fun x => (x * (1 - x)) ^ 2) 0 1) := fun h => by
  refine deriv_ne_zero_of_isSmoothRelMulticurve h (u := 0)
    (hasDerivAt_tangent 0).differentiableAt (fun x hx => hx.2)
    (bpt_mem_graphOn_iff.2 ⟨⟨le_rfl, zero_le_one⟩, by simp⟩) ?_
  rw [(hasDerivAt_tangent 0).deriv]
  simp

/-- The graph `x₀ = x₁² (1 - x₁²)` over `[-1, 1]`, an arc from `(0, -1)` to `(0, 1)` that
touches the boundary at `(0, 0)` on the way, is not a smooth relative multicurve, whatever the
end points. -/
theorem not_isSmoothRelMulticurve_doubleArch (P : Set (EuclideanHalfSpace 2)) :
    ¬ IsSmoothRelMulticurve P (graphOn (fun x => x ^ 2 * (1 - x ^ 2)) (-1) 1) := fun h => by
  refine deriv_ne_zero_of_isSmoothRelMulticurve h (u := 0)
    (hasDerivAt_doubleArch 0).differentiableAt (fun x hx => hx.2)
    (bpt_mem_graphOn_iff.2 ⟨⟨by norm_num, zero_le_one⟩, by simp⟩) ?_
  rw [(hasDerivAt_doubleArch 0).deriv]
  simp

/-- The graph `x₀ = x₁ (2 - x₁)` over `[0, 1]`, an arc that starts at the boundary point `(0, 0)`
and stops at the interior point `(1, 1)`, is not a smooth relative multicurve, whatever the end
points. -/
theorem not_isSmoothRelMulticurve_halfArch (P : Set (EuclideanHalfSpace 2)) :
    ¬ IsSmoothRelMulticurve P (graphOn (fun x => x * (2 - x)) 0 1) := by
  refine not_isSmoothRelMulticurve_of_not_even ?_
  have e : {u : ℝ | u ∈ Icc (0 : ℝ) 1 ∧ u * (2 - u) = 0} = {0} := by
    ext u
    constructor
    · rintro ⟨hu, h0⟩
      rcases mul_eq_zero.1 h0 with h1 | h1
      · exact h1
      · exact absurd hu.2 (by linarith)
    · rintro rfl
      exact ⟨⟨le_rfl, zero_le_one⟩, by simp⟩
  rw [graphOn_inter_boundary, e, image_singleton, ncard_singleton]
  decide

/-- The teardrop, an arc that leaves the boundary point `(0, 0)` and comes back to it, is not a
smooth relative multicurve, whatever the end points. -/
theorem not_isSmoothRelMulticurve_teardrop (P : Set (EuclideanHalfSpace 2)) :
    ¬ IsSmoothRelMulticurve P teardrop := by
  refine not_isSmoothRelMulticurve_of_not_even ?_
  rw [teardrop_inter_boundary, ncard_singleton]
  decide

/-- Two arches with a common end, over `[-1, 0]` and over `[0, 1]`, are not a smooth relative
multicurve, whatever the end points: they meet the boundary in three points. -/
theorem not_isSmoothRelMulticurve_vee (P : Set (EuclideanHalfSpace 2)) :
    ¬ IsSmoothRelMulticurve P (arch (-1) 0 1 ∪ arch 0 1 1) := by
  refine not_isSmoothRelMulticurve_of_not_even ?_
  have e : (arch (-1) 0 1 ∪ arch 0 1 1) ∩ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) =
      bpt '' {-1, 0, 1} := by
    rw [union_inter_distrib_right, arch_inter_boundary (by norm_num) one_ne_zero,
      arch_inter_boundary zero_le_one one_ne_zero]
    ext x
    simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_image, exists_eq_or_imp,
      exists_eq_left]
    constructor
    · rintro ((rfl | rfl) | (rfl | rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inr rfl)
  have h3 : ({-1, 0, 1} : Set ℝ).ncard = 3 := by
    rw [ncard_insert_of_notMem (by norm_num), ncard_pair (by norm_num)]
  rw [e, ncard_image_of_injective _ bpt_injective, h3]
  decide

/-! ### Four boundary points joined in two ways -/

/-- The two arches over `[0, 1]` and `[2, 3]` are a smooth relative multicurve whose end points
are the four points `(0, 0)`, `(0, 1)`, `(0, 2)`, `(0, 3)`. -/
theorem isSmoothRelMulticurve_pairing_apart :
    IsSmoothRelMulticurve {bpt 0, bpt 1, bpt 2, bpt 3} (arch 0 1 1 ∪ arch 2 3 1) :=
  isSmoothRelMulticurve_arch_union (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (disjoint_arch_of_lt (by norm_num))

/-- The two nested arches over `[0, 3]` and `[1, 2]` are a smooth relative multicurve with the
same four end points `(0, 0)`, `(0, 1)`, `(0, 2)`, `(0, 3)`. -/
theorem isSmoothRelMulticurve_pairing_nested :
    IsSmoothRelMulticurve {bpt 0, bpt 1, bpt 2, bpt 3} (arch 0 3 1 ∪ arch 1 2 1) := by
  have key := isSmoothRelMulticurve_arch_union (a := 0) (b := 3) (h := 1) (a' := 1) (b' := 2)
    (h' := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) disjoint_arch_nested
  have e : ({bpt 0, bpt 3, bpt 1, bpt 2} : Set (EuclideanHalfSpace 2)) =
      {bpt 0, bpt 1, bpt 2, bpt 3} := by
    ext x
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  rwa [e] at key

/-- The two ways of joining the four boundary points `(0, 0)`, `(0, 1)`, `(0, 2)`, `(0, 3)` by
two disjoint arches are not smoothly isotopic relative to the boundary: an isotopy that fixes
the boundary would carry the arch from `(0, 0)` to `(0, 1)` onto a connected set that joins
these two points inside the two nested arches, but they lie on different arches there. -/
theorem not_smoothIsotopicRelBoundary_pairings :
    ¬ SmoothIsotopicRelBoundary (arch 0 1 1 ∪ arch 2 3 1) (arch 0 3 1 ∪ arch 1 2 1) := by
  intro h
  obtain ⟨φ, hφ, him⟩ := h.exists_diffeomorph
  have hS : IsPreconnected (φ '' arch 0 1 1) :=
    (isPreconnected_arch (by norm_num) (by norm_num)).image _ φ.continuous.continuousOn
  have hsub : φ '' arch 0 1 1 ⊆ arch 0 3 1 ∪ arch 1 2 1 :=
    (image_mono subset_union_left).trans him.subset
  have h0 : bpt 0 ∈ φ '' arch 0 1 1 :=
    ⟨bpt 0, bpt_left_mem_arch (by norm_num), hφ _ (bpt_mem_boundary 0)⟩
  have h1 : bpt 1 ∈ φ '' arch 0 1 1 :=
    ⟨bpt 1, bpt_right_mem_arch (by norm_num), hφ _ (bpt_mem_boundary 1)⟩
  obtain ⟨x, -, hx1, hx2⟩ := isPreconnected_closed_iff.1 hS _ _ (isClosed_arch 0 3 1)
    (isClosed_arch 1 2 1) hsub ⟨bpt 0, h0, bpt_left_mem_arch (by norm_num)⟩
    ⟨bpt 1, h1, bpt_left_mem_arch (by norm_num)⟩
  exact disjoint_left.1 disjoint_arch_nested hx1 hx2

/-! ### Closed curves -/

/-- A round circle of the half-plane is not a smooth relative multicurve, whatever the end
points: it misses the boundary, and it bounds a smooth disc. -/
theorem not_isSmoothRelMulticurve_circle (a : ℝ) (P : Set (EuclideanHalfSpace 2)) :
    ¬ IsSmoothRelMulticurve P (Circle.circle a) := fun h => by
  have hP : P = ∅ := by
    rw [← h.inter_boundary_eq, eq_empty_iff_forall_notMem]
    rintro x ⟨hx, hxb⟩
    have h1 := Circle.one_le_of_mem_circle hx
    rw [(Manifold.mem_boundary_euclideanHalfSpace_iff x).1 hxb] at h1
    linarith
  subst hP
  exact not_isSmoothMulticurve_circle a (isSmoothRelMulticurve_empty_iff.1 h)

end HalfPlaneArcs

end Surface
