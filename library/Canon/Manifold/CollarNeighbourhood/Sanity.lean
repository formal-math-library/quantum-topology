/-
Tests for collar neighbourhoods.
-/
import Canon.Manifold.CollarNeighbourhood
import Canon.Lemmas.Manifold.CollarNeighbourhood
import Canon.Lemmas.Manifold.IccCollar
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for `Manifold.IsCollarNeighbourhood`

General properties.  The face lies in its collar neighbourhood and is the image of the end at
zero of the collar; the collar map is injective, a topological embedding, and smooth along each
segment `[0, ε] × {x}`; the inclusion of the face is smooth, and the collar neighbourhood
retracts smoothly onto the face; there is a smooth collar coordinate on the neighbourhood, whose
zero set is the face; the collar neighbourhood of a compact face is compact.

Examples.  Each end point of the interval `[0, 1]` has the whole interval as a collar
neighbourhood, and no other point of the interval has a collar neighbourhood.  The zero section of the half-open cylinder `[0, ∞) × S¹` has the identity
collar, and so has the zero section `{0} × [0, 1]` of the strip `[0, ∞) × [0, 1]`, a face of a
manifold with corners.

Non-examples.  The point `0` of the real line, which is not on a boundary, has no collar
neighbourhood at all.  In the interval `[0, 1]`, the map `t ↦ 1 - t` is a collar of the wrong
end, and `t ↦ t²` is a smooth homeomorphism that fixes `0` but has no smooth inverse.
-/

namespace Manifold

open scoped Manifold ContDiff Topology
open Set

section General

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Set M} [ChartedSpace H' F] [IsManifold J ∞ F] {ε : ℝ} [Fact (0 < ε)]
  {N : Set M} {φ : Icc (0 : ℝ) ε × F → M}

/-- Property. The face lies in its collar neighbourhood. -/
theorem IsCollarNeighbourhood.subset (h : IsCollarNeighbourhood I J F ε N φ) : F ⊆ N :=
  subset_of_mem_nhdsSet h.mem_nhdsSet

/-- Property. The collar map is injective. -/
theorem IsCollarNeighbourhood.injective (h : IsCollarNeighbourhood I J F ε N φ) :
    Function.Injective φ := by
  intro p q hpq
  obtain ⟨ψ, -, hψ⟩ := h.exists_inverse ⟨p.2⟩
  rw [← hψ p, ← hψ q, hpq]

/-- Property. The face is the image of the end at zero of the collar. -/
theorem IsCollarNeighbourhood.image_zero (h : IsCollarNeighbourhood I J F ε N φ) :
    φ '' {p | (p.1 : ℝ) = 0} = F := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp' : φ (p.1, p.2) = p.2 := h.apply_zero p.1 p.2 hp
    rw [show φ p = p.2 from hp']
    exact p.2.2
  · intro hy
    exact ⟨(⟨0, left_mem_Icc.2 (Fact.out : (0 : ℝ) < ε).le⟩, ⟨y, hy⟩), rfl,
      h.apply_zero _ _ rfl⟩

/-- Property. The collar neighbourhood of a compact face is compact. -/
theorem IsCollarNeighbourhood.isCompact [CompactSpace F]
    (h : IsCollarNeighbourhood I J F ε N φ) : IsCompact N := by
  rw [← h.range_eq]
  exact isCompact_range h.contMDiff.continuous

/-- Property. The collar map is smooth along the segment `[0, ε] × {x}` through each point `x`
of the face. -/
theorem IsCollarNeighbourhood.contMDiff_curve (h : IsCollarNeighbourhood I J F ε N φ) (x : F) :
    ContMDiff (𝓡∂ 1) I ∞ fun t : Icc (0 : ℝ) ε => φ (t, x) :=
  h.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)

/-- Property. The inclusion of the face, with its own manifold structure, is smooth. -/
theorem IsCollarNeighbourhood.contMDiff_subtypeVal (h : IsCollarNeighbourhood I J F ε N φ) :
    ContMDiff J I ∞ (Subtype.val : F → M) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) ε := left_mem_Icc.2 (Fact.out : (0 : ℝ) < ε).le
  have hc : ContMDiff J I ∞ fun x : F => φ (⟨0, h0⟩, x) :=
    h.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  exact hc.congr fun x => (h.apply_zero _ x rfl).symm

/-- Property. The collar neighbourhood retracts smoothly onto the face: there is a map to the
face that is smooth on the neighbourhood and fixes the points of the face. -/
theorem IsCollarNeighbourhood.exists_contMDiffOn_retraction [Nonempty F]
    (h : IsCollarNeighbourhood I J F ε N φ) :
    ∃ r : M → F, ContMDiffOn I J ∞ r N ∧ ∀ x : F, r x = x := by
  obtain ⟨ψ, hψ, hinv⟩ := h.exists_inverse inferInstance
  refine ⟨fun y => (ψ y).2, contMDiff_snd.comp_contMDiffOn hψ, fun x => ?_⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) ε := left_mem_Icc.2 (Fact.out : (0 : ℝ) < ε).le
  have hx : φ (⟨0, h0⟩, x) = x := h.apply_zero _ x rfl
  show (ψ (x : M)).2 = x
  rw [← hx, hinv]

/-- Property. There is a collar coordinate: a real function that is smooth on the collar
neighbourhood, reads off the first coordinate of the collar, and vanishes on the neighbourhood
exactly at the points of the face. -/
theorem IsCollarNeighbourhood.exists_contMDiffOn_coordinate
    (h : IsCollarNeighbourhood I J F ε N φ) :
    ∃ τ : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ τ N ∧ (∀ p, τ (φ p) = p.1) ∧ N ∩ τ ⁻¹' {0} = F := by
  rcases isEmpty_or_nonempty F with hF | hF
  · have hN : N = ∅ := by
      rw [← h.range_eq]
      exact range_eq_empty_iff.2 ⟨fun p => hF.false p.2⟩
    refine ⟨fun _ => 0, contMDiffOn_const, fun p => (hF.false p.2).elim, ?_⟩
    rw [hN, empty_inter]
    exact (isEmpty_coe_sort.1 hF).symm
  · obtain ⟨ψ, hψ, hinv⟩ := h.exists_inverse hF
    refine ⟨fun y => ((ψ y).1 : ℝ),
      (contMDiff_subtypeVal_Icc.comp contMDiff_fst).comp_contMDiffOn hψ,
      fun p => congrArg (fun q : Icc (0 : ℝ) ε × F => (q.1 : ℝ)) (hinv p), ?_⟩
    ext y
    constructor
    · rintro ⟨hy, hy0⟩
      rw [← h.range_eq] at hy
      obtain ⟨p, rfl⟩ := hy
      have hp : (p.1 : ℝ) = 0 := by
        have h1 : ((ψ (φ p)).1 : ℝ) = 0 := hy0
        rwa [hinv] at h1
      have hp' : φ (p.1, p.2) = p.2 := h.apply_zero p.1 p.2 hp
      rw [show φ p = p.2 from hp']
      exact p.2.2
    · intro hy
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) ε := left_mem_Icc.2 (Fact.out : (0 : ℝ) < ε).le
      have hx : φ (⟨0, h0⟩, ⟨y, hy⟩) = y := h.apply_zero _ _ rfl
      refine ⟨h.subset hy, ?_⟩
      show ((ψ y).1 : ℝ) = 0
      rw [← hx, hinv]

/-- Property. The collar map is a topological embedding. -/
theorem IsCollarNeighbourhood.isEmbedding (h : IsCollarNeighbourhood I J F ε N φ) :
    Topology.IsEmbedding φ := by
  rcases isEmpty_or_nonempty F with hF | hF
  · have : IsEmpty (Icc (0 : ℝ) ε × F) := ⟨fun p => hF.false p.2⟩
    exact Topology.IsEmbedding.of_subsingleton φ
  · obtain ⟨ψ, hψ, hinv⟩ := h.exists_inverse hF
    have hmem : ∀ p, φ p ∈ N := fun p => h.range_eq ▸ mem_range_self p
    have hemb : Topology.IsEmbedding fun p => (⟨φ p, hmem p⟩ : N) :=
      Function.LeftInverse.isEmbedding (f := N.domRestrict ψ) (fun p => hinv p)
        (continuousOn_iff_continuous_domRestrict.1 hψ.continuousOn)
        (h.contMDiff.continuous.subtype_mk _)
    exact Topology.IsEmbedding.subtypeVal.comp hemb

end General

section Examples

/-- Example. In the interval `[0, 1]` the end point `0`, a manifold of dimension zero, has the
whole interval as a collar neighbourhood of width `1`, with the collar map `(t, 0) ↦ t`. -/
theorem isCollarNeighbourhood_unitInterval_zero :
    letI : ChartedSpace (Fin 0 → ℝ) ({0} : Set (Icc (0 : ℝ) 1)) := singletonChartedSpace 0
    haveI : IsManifold 𝓘(ℝ, Fin 0 → ℝ) ∞ ({0} : Set (Icc (0 : ℝ) 1)) := isManifold_singleton 0
    IsCollarNeighbourhood (𝓡∂ 1) 𝓘(ℝ, Fin 0 → ℝ) ({0} : Set (Icc (0 : ℝ) 1)) 1 univ
      Prod.fst := by
  let _ : ChartedSpace (Fin 0 → ℝ) ({0} : Set (Icc (0 : ℝ) 1)) := singletonChartedSpace 0
  have : IsManifold 𝓘(ℝ, Fin 0 → ℝ) ∞ ({0} : Set (Icc (0 : ℝ) 1)) := isManifold_singleton 0
  refine ⟨contMDiff_fst, range_eq_univ.2 fun s => ⟨(s, ⟨0, rfl⟩), rfl⟩,
    fun _ => ⟨fun s => (s, ⟨0, rfl⟩), (contMDiff_id.prodMk contMDiff_const).contMDiffOn,
      fun p => Prod.ext rfl (Subsingleton.elim _ _)⟩, Filter.univ_mem, fun t x ht => ?_⟩
  have hx : (x : Icc (0 : ℝ) 1) = 0 := x.2
  rw [hx]
  exact Subtype.ext ht

/-- Example. In the interval `[0, 1]` the end point `1` has the whole interval as a collar
neighbourhood of width `1`, with the collar map `(t, 1) ↦ 1 - t`. -/
theorem isCollarNeighbourhood_unitInterval_one :
    letI : ChartedSpace (Fin 0 → ℝ) ({1} : Set (Icc (0 : ℝ) 1)) := singletonChartedSpace 1
    haveI : IsManifold 𝓘(ℝ, Fin 0 → ℝ) ∞ ({1} : Set (Icc (0 : ℝ) 1)) := isManifold_singleton 1
    IsCollarNeighbourhood (𝓡∂ 1) 𝓘(ℝ, Fin 0 → ℝ) ({1} : Set (Icc (0 : ℝ) 1)) 1 univ
      (fun q => projIcc (0 : ℝ) 1 zero_le_one (1 - (q.1 : ℝ))) := by
  let _ : ChartedSpace (Fin 0 → ℝ) ({1} : Set (Icc (0 : ℝ) 1)) := singletonChartedSpace 1
  have : IsManifold 𝓘(ℝ, Fin 0 → ℝ) ∞ ({1} : Set (Icc (0 : ℝ) 1)) := isManifold_singleton 1
  have hg : ContDiff ℝ ∞ fun t : ℝ => 1 - t := by fun_prop
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hσ := contMDiff_projIcc_comp_val hg hmem
  have hval : ∀ s : Icc (0 : ℝ) 1,
      (projIcc (0 : ℝ) 1 zero_le_one
        (1 - (projIcc (0 : ℝ) 1 zero_le_one (1 - (s : ℝ)) : ℝ)) : ℝ) = s := fun s => by
    rw [projIcc_of_mem _ (hmem s s.2), sub_sub_cancel, projIcc_val]
  refine ⟨hσ.comp contMDiff_fst,
    range_eq_univ.2 fun s => ⟨(projIcc (0 : ℝ) 1 zero_le_one (1 - (s : ℝ)), ⟨1, rfl⟩),
      Subtype.ext (hval s)⟩,
    fun _ => ⟨fun s => (projIcc (0 : ℝ) 1 zero_le_one (1 - (s : ℝ)), ⟨1, rfl⟩),
      (hσ.prodMk contMDiff_const).contMDiffOn,
      fun p => Prod.ext (Subtype.ext (hval p.1)) (Subsingleton.elim _ _)⟩,
    Filter.univ_mem, fun t x ht => ?_⟩
  have hx : (x : Icc (0 : ℝ) 1) = 1 := x.2
  rw [hx]
  refine Subtype.ext ?_
  show (projIcc (0 : ℝ) 1 zero_le_one (1 - (t : ℝ)) : ℝ) = ((1 : Icc (0 : ℝ) 1) : ℝ)
  rw [ht, sub_zero, projIcc_right]
  rfl

/-- Example. The identity collar of the zero section `{0} × S¹` of the half-open cylinder
`[0, ∞) × S¹`: the points `(s, z)` with `s ≤ 1`, with the map `(t, (0, z)) ↦ (t, z)`. -/
theorem isCollarNeighbourhood_zeroSection_circle :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (zeroSection Circle) :=
      (zeroSectionHomeomorph Circle).chartedSpacePullback
    haveI : IsManifold (𝓡 1) ∞ (zeroSection Circle) :=
      (zeroSectionHomeomorph Circle).isManifold_pullback (𝓡 1) ∞
    IsCollarNeighbourhood ((𝓡∂ 1).prod (𝓡 1)) (𝓡 1) (zeroSection Circle) 1
      {p : EuclideanHalfSpace 1 × Circle | halfLineCoord p.1 ≤ 1}
      (fun q : Icc (0 : ℝ) 1 × zeroSection Circle => (halfLineMk q.1, q.2.1.2)) :=
  isCollarNeighbourhood_zeroSection (𝓡 1) Circle

/-- Example. A face of a manifold with corners: the identity collar of the zero section
`{0} × [0, 1]` of the strip `[0, ∞) × [0, 1]`. -/
theorem isCollarNeighbourhood_zeroSection_unitInterval :
    letI : ChartedSpace (EuclideanHalfSpace 1) (zeroSection (Icc (0 : ℝ) 1)) :=
      (zeroSectionHomeomorph (Icc (0 : ℝ) 1)).chartedSpacePullback
    haveI : IsManifold (𝓡∂ 1) ∞ (zeroSection (Icc (0 : ℝ) 1)) :=
      (zeroSectionHomeomorph (Icc (0 : ℝ) 1)).isManifold_pullback (𝓡∂ 1) ∞
    IsCollarNeighbourhood ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 1) (zeroSection (Icc (0 : ℝ) 1)) 1
      {p : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1 | halfLineCoord p.1 ≤ 1}
      (fun q : Icc (0 : ℝ) 1 × zeroSection (Icc (0 : ℝ) 1) => (halfLineMk q.1, q.2.1.2)) :=
  isCollarNeighbourhood_zeroSection (𝓡∂ 1) (Icc (0 : ℝ) 1)

end Examples

section NonExamples

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']

/-- Non-example. The point `0` of the real line, which is not on a boundary, has no collar
neighbourhood, whatever the manifold structure on the one-point face, the width, the
neighbourhood and the map: the image of an injective path that starts at `0` lies on one side of
`0`. -/
theorem not_isCollarNeighbourhood_real (J : ModelWithCorners ℝ E' H')
    [ChartedSpace H' ({0} : Set ℝ)] [IsManifold J ∞ ({0} : Set ℝ)] (ε : ℝ) [Fact (0 < ε)]
    (N : Set ℝ) (φ : Icc (0 : ℝ) ε × ({0} : Set ℝ) → ℝ) :
    ¬ IsCollarNeighbourhood 𝓘(ℝ) J ({0} : Set ℝ) ε N φ := by
  intro h
  have hε : (0 : ℝ) ≤ ε := (Fact.out : (0 : ℝ) < ε).le
  have hc : Continuous fun t : Icc (0 : ℝ) ε => φ (t, ⟨0, rfl⟩) :=
    h.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  have hi : Function.Injective fun t : Icc (0 : ℝ) ε => φ (t, ⟨0, rfl⟩) := fun s t hst =>
    congrArg Prod.fst (h.injective hst)
  have hrange : range (fun t : Icc (0 : ℝ) ε => φ (t, ⟨0, rfl⟩)) = N := by
    rw [← h.range_eq]
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p.1, congrArg φ (Prod.ext rfl (Subsingleton.elim _ _))⟩
  have h0 : φ (⟨0, left_mem_Icc.2 hε⟩, ⟨0, rfl⟩) = 0 := h.apply_zero _ _ rfl
  have hn := range_notMem_nhds_of_injective hε hc hi
  rw [hrange, h0] at hn
  have hmem : N ∈ 𝓝ˢ ({0} : Set ℝ) := h.mem_nhdsSet
  rw [nhdsSet_singleton] at hmem
  exact hn hmem

/-- Property. The face is on the boundary: a point of the interval `[0, 1]` that has a collar
neighbourhood, whatever the manifold structure on the one-point face, the width, the
neighbourhood and the map, is one of the two end points. -/
theorem eq_zero_or_eq_one_of_isCollarNeighbourhood (a : Icc (0 : ℝ) 1)
    (J : ModelWithCorners ℝ E' H') [ChartedSpace H' ({a} : Set (Icc (0 : ℝ) 1))]
    [IsManifold J ∞ ({a} : Set (Icc (0 : ℝ) 1))] (ε : ℝ) [Fact (0 < ε)]
    (N : Set (Icc (0 : ℝ) 1)) (φ : Icc (0 : ℝ) ε × ({a} : Set (Icc (0 : ℝ) 1)) → Icc (0 : ℝ) 1)
    (h : IsCollarNeighbourhood (𝓡∂ 1) J ({a} : Set (Icc (0 : ℝ) 1)) ε N φ) :
    (a : ℝ) = 0 ∨ (a : ℝ) = 1 := by
  by_contra hne
  rw [not_or] at hne
  have ha0 : (0 : ℝ) < a := lt_of_le_of_ne a.2.1 (Ne.symm hne.1)
  have ha1 : (a : ℝ) < 1 := lt_of_le_of_ne a.2.2 hne.2
  have hε : (0 : ℝ) ≤ ε := (Fact.out : (0 : ℝ) < ε).le
  have hc : Continuous fun t : Icc (0 : ℝ) ε => (φ (t, ⟨a, rfl⟩) : ℝ) :=
    continuous_subtype_val.comp
      (h.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))
  have hi : Function.Injective fun t : Icc (0 : ℝ) ε => (φ (t, ⟨a, rfl⟩) : ℝ) := fun s t hst =>
    congrArg Prod.fst (h.injective (Subtype.ext hst))
  have hrange : range (fun t : Icc (0 : ℝ) ε => (φ (t, ⟨a, rfl⟩) : ℝ)) = Subtype.val '' N := by
    rw [← h.range_eq]
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨p.1, congrArg (fun q => (φ q : ℝ)) (Prod.ext rfl (Subsingleton.elim _ _))⟩
  have h0 : (φ (⟨0, left_mem_Icc.2 hε⟩, ⟨a, rfl⟩) : ℝ) = a :=
    congrArg Subtype.val (h.apply_zero _ _ rfl)
  have hn := range_notMem_nhds_of_injective hε hc hi
  rw [hrange, h0] at hn
  have hmem : N ∈ 𝓝ˢ ({a} : Set (Icc (0 : ℝ) 1)) := h.mem_nhdsSet
  rw [nhdsSet_singleton] at hmem
  refine hn ?_
  rw [← map_nhds_subtype_coe_eq_nhds a.2 (Icc_mem_nhds ha0 ha1)]
  exact Filter.image_mem_map hmem

/-- Non-example. In the interval `[0, 1]` the map `(t, 0) ↦ 1 - t`, a collar of the end point
`1`, is not a collar of the end point `0`. -/
theorem not_isCollarNeighbourhood_symm (J : ModelWithCorners ℝ E' H')
    [ChartedSpace H' ({0} : Set (Icc (0 : ℝ) 1))] [IsManifold J ∞ ({0} : Set (Icc (0 : ℝ) 1))]
    (N : Set (Icc (0 : ℝ) 1)) :
    ¬ IsCollarNeighbourhood (𝓡∂ 1) J ({0} : Set (Icc (0 : ℝ) 1)) 1 N
      (fun q => projIcc (0 : ℝ) 1 zero_le_one (1 - (q.1 : ℝ))) := by
  intro h
  have h1 : projIcc (0 : ℝ) 1 zero_le_one (1 - ((0 : Icc (0 : ℝ) 1) : ℝ)) =
      ((⟨0, rfl⟩ : ({0} : Set (Icc (0 : ℝ) 1))) : Icc (0 : ℝ) 1) := h.apply_zero 0 ⟨0, rfl⟩ rfl
  have h2 := congrArg (Subtype.val : Icc (0 : ℝ) 1 → ℝ) h1
  simp at h2

/-- Non-example. In the interval `[0, 1]` the map `(t, 0) ↦ t²` is a smooth homeomorphism onto
the interval that fixes `0`, but it is not a collar of `0`: its inverse, the square root, is not
smooth at `0`. -/
theorem not_isCollarNeighbourhood_sq (J : ModelWithCorners ℝ E' H')
    [ChartedSpace H' ({0} : Set (Icc (0 : ℝ) 1))] [IsManifold J ∞ ({0} : Set (Icc (0 : ℝ) 1))]
    (N : Set (Icc (0 : ℝ) 1)) :
    ¬ IsCollarNeighbourhood (𝓡∂ 1) J ({0} : Set (Icc (0 : ℝ) 1)) 1 N
      (fun q => projIcc (0 : ℝ) 1 zero_le_one ((q.1 : ℝ) ^ 2)) := by
  intro h
  obtain ⟨ψ, hψ, hinv⟩ := h.exists_inverse ⟨⟨0, rfl⟩⟩
  have hN : N = univ := by
    rw [← h.range_eq]
    refine range_eq_univ.2 fun s => ?_
    have hs0 : 0 ≤ Real.sqrt (s : ℝ) := Real.sqrt_nonneg _
    have hs1 : Real.sqrt (s : ℝ) ≤ 1 := Real.sqrt_le_one.2 s.2.2
    refine ⟨(⟨Real.sqrt (s : ℝ), hs0, hs1⟩, ⟨0, rfl⟩), Subtype.ext ?_⟩
    show (projIcc (0 : ℝ) 1 zero_le_one (Real.sqrt (s : ℝ) ^ 2) : ℝ) = s
    rw [Real.sq_sqrt s.2.1, projIcc_val]
  rw [hN, contMDiffOn_univ] at hψ
  have hg := contDiffOn_val_comp_projIcc (contMDiff_fst.comp hψ)
  refine not_differentiableWithinAt_of_comp_sq
    (g := fun s => ((ψ (projIcc (0 : ℝ) 1 zero_le_one s)).1 : ℝ)) (fun t ht => ?_)
    (hg.differentiableOn (by simp) 0 ⟨le_rfl, zero_le_one⟩)
  exact congrArg (fun p => (p.1 : ℝ)) (hinv (⟨t, ht⟩, ⟨0, rfl⟩))

end NonExamples

end Manifold
