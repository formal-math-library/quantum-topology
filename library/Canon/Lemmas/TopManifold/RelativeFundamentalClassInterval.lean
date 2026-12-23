/-
The unit interval modulo its end points and the half-space modulo its boundary, in singular
homology.
-/
import Canon.Lemmas.TopManifold.RelativeFundamentalClass
import Canon.Lemmas.SingularHomology.CellAttachment
import Canon.Lemmas.SingularHomology.ConsistentFamily
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.Basic

/-!
# Classes of the interval modulo its end points and of the half-space modulo its boundary

The unit interval `I` is a compact manifold of dimension one whose boundary `∂I` consists of the
two end points.  The complement of an interior point `x` retracts by deformation onto `∂I`, so
the restriction `H_k(I, ∂I; R) → H_k(I | x; R)` is bijective, and `H_1(I, ∂I; R)` is free of rank
one.  Hence the generators of `H_1(I, ∂I; R)` and the `R`-orientations of the interior of `I`
correspond to each other by restriction to the interior points.

The closed half-space `Hⁿ` is not compact, and `H_k(Hⁿ, ∂Hⁿ; R) = 0`.

## Main results

* `AlgebraicTopology.relativeHomology.isIso_map_id_unitInterval`,
  `TopManifold.bijective_map_id_unitInterval`: the restriction to an interior point.
* `AlgebraicTopology.relativeHomology.exists_bijective_smul_unitInterval`: `H_1(I, ∂I; R)` is free
  of rank one.
* `TopManifold.exists_rOrientation_unitInterval_of_span_eq_top`,
  `TopManifold.exists_class_unitInterval`: from generators to orientations and back.
* `TopManifold.map_id_empty_unitInterval_eq_zero`: absolute classes of the interval restrict to
  zero.
* `TopManifold.isZero_relativeHomology_halfSpace_boundary`: the half-space modulo its boundary.
* `TopManifold.exists_chart_compl_boundary`: charts of the complement of a closed boundary.
* `TopManifold.LocalOrientation.bijective_smul_val`, `TopManifold.LocalOrientation.val_ne_zero`,
  `TopManifold.LocalOrientation.neg_val_ne`: local orientations at a chart point.
-/

open CategoryTheory Limits Set

universe v

namespace AlgebraicTopology

/-- The inclusion of the two end points of the unit interval into the complement of a point
other than the end points is a homotopy equivalence. -/
theorem exists_homotopyEquiv_endpoints_compl_singleton {x : unitInterval} (hx0 : x ≠ 0)
    (hx1 : x ≠ 1) :
    ∃ e : ContinuousMap.HomotopyEquiv ↥({0, 1} : Set unitInterval) ↥({x}ᶜ : Set unitInterval),
      ∀ y, (e y : unitInterval) = y := by
  have h0x : (0 : ℝ) < x := lt_of_le_of_ne x.2.1 fun h => hx0 (Subtype.ext h.symm)
  have hx1' : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 fun h => hx1 (Subtype.ext h)
  have hincl : ∀ y : ↥({0, 1} : Set unitInterval),
      (y : unitInterval) ∈ ({x}ᶜ : Set unitInterval) := by
    intro y
    rcases y.2 with h | h
    · rw [h]
      exact fun h' => hx0 (mem_singleton_iff.1 h').symm
    · rw [mem_singleton_iff.1 h]
      exact fun h' => hx1 (mem_singleton_iff.1 h').symm
  let incl : C(↥({0, 1} : Set unitInterval), ↥({x}ᶜ : Set unitInterval)) :=
    ⟨fun y => ⟨y.1, hincl y⟩, continuous_subtype_val.subtype_mk hincl⟩
  have hclopen : IsClopen {y : ↥({x}ᶜ : Set unitInterval) | ((y : unitInterval) : ℝ) < x} := by
    constructor
    · have h : {y : ↥({x}ᶜ : Set unitInterval) | ((y : unitInterval) : ℝ) < x} =
          {y : ↥({x}ᶜ : Set unitInterval) | ((y : unitInterval) : ℝ) ≤ x} := by
        ext y
        exact ⟨fun h => le_of_lt (α := ℝ) h,
          fun h => lt_of_le_of_ne (α := ℝ) h fun h' => y.2 (Subtype.ext h')⟩
      rw [h]
      exact isClosed_le (continuous_subtype_val.comp continuous_subtype_val) continuous_const
    · exact isOpen_lt (continuous_subtype_val.comp continuous_subtype_val) continuous_const
  classical
  let r : C(↥({x}ᶜ : Set unitInterval), ↥({0, 1} : Set unitInterval)) :=
    ⟨fun y => if ((y : unitInterval) : ℝ) < x then ⟨0, Or.inl rfl⟩ else ⟨1, Or.inr rfl⟩,
      Continuous.if (by rw [hclopen.frontier_eq]; exact fun a ha => ha.elim) continuous_const
        continuous_const⟩
  have hr0 : ∀ y : ↥({x}ᶜ : Set unitInterval), ((y : unitInterval) : ℝ) < x →
      (((r y : ↥({0, 1} : Set unitInterval)) : unitInterval) : ℝ) = 0 := by
    intro y hy
    change (((if ((y : unitInterval) : ℝ) < x then (⟨0, Or.inl rfl⟩ : ↥({0, 1} : Set unitInterval))
      else ⟨1, Or.inr rfl⟩ : ↥({0, 1} : Set unitInterval)) : unitInterval) : ℝ) = 0
    rw [if_pos hy]
    rfl
  have hr1 : ∀ y : ↥({x}ᶜ : Set unitInterval), ¬ ((y : unitInterval) : ℝ) < x →
      (((r y : ↥({0, 1} : Set unitInterval)) : unitInterval) : ℝ) = 1 := by
    intro y hy
    change (((if ((y : unitInterval) : ℝ) < x then (⟨0, Or.inl rfl⟩ : ↥({0, 1} : Set unitInterval))
      else ⟨1, Or.inr rfl⟩ : ↥({0, 1} : Set unitInterval)) : unitInterval) : ℝ) = 1
    rw [if_neg hy]
    rfl
  have hmem : ∀ (s : unitInterval) (y : ↥({x}ᶜ : Set unitInterval)),
      (1 - (s : ℝ)) * (((r y : ↥({0, 1} : Set unitInterval)) : unitInterval) : ℝ) +
        (s : ℝ) * ((y : unitInterval) : ℝ) ∈ Icc (0 : ℝ) 1 := by
    intro s y
    have hs0 := s.2.1
    have hs1 := s.2.2
    have hy0 := y.1.2.1
    have hy1 := y.1.2.2
    by_cases hy : ((y : unitInterval) : ℝ) < x
    · rw [hr0 y hy]
      constructor <;> nlinarith
    · rw [hr1 y hy]
      constructor <;> nlinarith
  have hne : ∀ (s : unitInterval) (y : ↥({x}ᶜ : Set unitInterval)),
      (⟨_, hmem s y⟩ : unitInterval) ∈ ({x}ᶜ : Set unitInterval) := by
    intro s y hxy
    have hval : (1 - (s : ℝ)) * (((r y : ↥({0, 1} : Set unitInterval)) : unitInterval) : ℝ) +
        (s : ℝ) * ((y : unitInterval) : ℝ) = x := congrArg Subtype.val (mem_singleton_iff.1 hxy)
    have hs0 := s.2.1
    have hs1 := s.2.2
    have hy0 := y.1.2.1
    have hy1 := y.1.2.2
    by_cases hy : ((y : unitInterval) : ℝ) < x
    · rw [hr0 y hy] at hval
      nlinarith
    · rw [hr1 y hy] at hval
      have hy' : (x : ℝ) < ((y : unitInterval) : ℝ) :=
        lt_of_le_of_ne (not_lt.1 hy) fun h' => y.2 (Subtype.ext h'.symm)
      nlinarith
  refine ⟨{ toFun := incl, invFun := r, left_inv := ?_, right_inv := ?_ }, fun y => rfl⟩
  · have h : r.comp incl = ContinuousMap.id _ := by
      ext y
      rcases y.2 with h | h
      · have hy : (((incl y : ↥({x}ᶜ : Set unitInterval)) : unitInterval) : ℝ) < x := by
          change ((y : unitInterval) : ℝ) < x
          rw [h]
          exact h0x
        refine (hr0 (incl y) hy).trans ?_
        change (0 : ℝ) = ((y : unitInterval) : ℝ)
        rw [h]
        rfl
      · have hy : ¬ (((incl y : ↥({x}ᶜ : Set unitInterval)) : unitInterval) : ℝ) < x := by
          change ¬ ((y : unitInterval) : ℝ) < x
          rw [mem_singleton_iff.1 h]
          exact not_lt.2 hx1'.le
        refine (hr1 (incl y) hy).trans ?_
        change (1 : ℝ) = ((y : unitInterval) : ℝ)
        rw [mem_singleton_iff.1 h]
        rfl
    rw [h]
  · refine ⟨{ toFun := fun p => ⟨⟨_, hmem p.1 p.2⟩, hne p.1 p.2⟩
              continuous_toFun := ?_
              map_zero_left := fun y => ?_
              map_one_left := fun y => ?_ }⟩
    · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      have h1 : Continuous fun p : unitInterval × ↥({x}ᶜ : Set unitInterval) =>
          (((r p.2 : ↥({0, 1} : Set unitInterval)) : unitInterval) : ℝ) :=
        continuous_subtype_val.comp (continuous_subtype_val.comp (r.continuous.comp continuous_snd))
      have h2 : Continuous fun p : unitInterval × ↥({x}ᶜ : Set unitInterval) => (p.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      have h3 : Continuous fun p : unitInterval × ↥({x}ᶜ : Set unitInterval) =>
          ((p.2 : unitInterval) : ℝ) :=
        continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
      exact ((continuous_const.sub h2).mul h1).add (h2.mul h3)
    · apply Subtype.ext
      apply Subtype.ext
      change (1 - ((0 : unitInterval) : ℝ)) * _ + ((0 : unitInterval) : ℝ) * _ = _
      simp
      rfl
    · apply Subtype.ext
      apply Subtype.ext
      change (1 - ((1 : unitInterval) : ℝ)) * _ + ((1 : unitInterval) : ℝ) * _ = _
      simp

variable (R : Type v) [CommRing R]

/-- For a point `x` of the unit interval other than the end points, the inclusion of pairs
induces isomorphisms `H_k(I, {0, 1}; R) → H_k(I | x; R)`: the complement of `x` retracts by
deformation onto the end points. -/
theorem relativeHomology.isIso_map_id_unitInterval {B : Set unitInterval} (hB : B = {0, 1})
    {x : unitInterval} (hm : MapsTo (ContinuousMap.id unitInterval) B ({x}ᶜ : Set unitInterval))
    (k : ℕ) :
    IsIso (relativeHomology.map R (ContinuousMap.id unitInterval) (subset_univ B)
      (subset_univ ({x}ᶜ : Set unitInterval)) (mapsTo_univ _ _) hm k) := by
  subst hB
  obtain ⟨e, he⟩ := exists_homotopyEquiv_endpoints_compl_singleton (x := x)
    (fun h => hm (Or.inl rfl : (0 : unitInterval) ∈ ({0, 1} : Set unitInterval)) h.symm)
    (fun h => hm (Or.inr rfl : (1 : unitInterval) ∈ ({0, 1} : Set unitInterval)) h.symm)
  exact relativeHomology.isIso_map_of_quasiIso R _ _ _ _ _
    (quasiIso_singularChainMap_of_homotopyEquiv R _ (Homeomorph.refl _).toHomotopyEquiv
      (fun _ => rfl))
    (quasiIso_singularChainMap_restrictPair_of_homeomorph R e (Homeomorph.refl _)
      (Homeomorph.refl _) he hm) k

/-- The relative homology `H_1(I, {0, 1}; R)` of the unit interval modulo its end points is free
of rank one. -/
theorem relativeHomology.exists_bijective_smul_unitInterval {B : Set unitInterval}
    (hB : B = {0, 1}) :
    ∃ z : relativeHomology R (univ : Set unitInterval) B (subset_univ _) 1,
      Function.Bijective fun r : R => r • z := by
  let σ : C(stdSimplex ℝ (Fin 2), unitInterval) :=
    ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩
  have hσ : Topology.IsEmbedding σ := stdSimplexHomeomorphUnitInterval.isEmbedding
  have hA : (univ : Set unitInterval) = range σ :=
    stdSimplexHomeomorphUnitInterval.surjective.range_eq.symm
  have hB' : B = σ '' {t | ∃ i, t i = 0} := by
    subst hB
    ext y
    constructor
    · rintro (rfl | rfl)
      · exact ⟨⟨_, single_mem_stdSimplex ℝ 0⟩, ⟨1, by simp⟩, rfl⟩
      · exact ⟨⟨_, single_mem_stdSimplex ℝ 1⟩, ⟨0, by simp⟩, rfl⟩
    · rintro ⟨t, ⟨i, hi⟩, rfl⟩
      have hsum : t 0 + t 1 = 1 := by
        have := t.2.2
        rwa [Fin.sum_univ_two] at this
      fin_cases i
      · right
        apply Subtype.ext
        change t 1 = 1
        have h0 : t 0 = 0 := hi
        linarith
      · left
        apply Subtype.ext
        change t 1 = 0
        exact hi
  exact ⟨_, (relativeHomology.simplex' R 1 σ hσ hA hB' (subset_univ _)).2⟩

end AlgebraicTopology

namespace TopManifold

open AlgebraicTopology

section Chart

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]

/-- A point off the boundary which lies in the domain of a chart with values in the half-space
has a chart with values in `ℝⁿ` in the complement of the boundary, when the boundary is
closed. -/
theorem exists_chart_compl_boundary (hB : IsClosed (boundary n M)) (x : ↥(boundary n M)ᶜ)
    (hx : ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace n), (x : M) ∈ Φ.source) :
    ∃ e : OpenPartialHomeomorph ↥(boundary n M)ᶜ (EuclideanSpace ℝ (Fin n)), x ∈ e.source := by
  obtain ⟨Φ, hΦ⟩ := hx
  rcases exists_chart_of_mem_source Φ hΦ with ⟨Ψ, hΨ⟩ | ⟨Ψ, hΨ, h0⟩
  · refine ⟨Ψ.subtypeRestr (s := ⟨(boundary n M)ᶜ, hB.isOpen_compl⟩) ⟨x⟩, ?_⟩
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact hΨ
  · exact (x.2 ⟨Ψ, hΨ, h0⟩).elim

end Chart

section Generator

variable {R : Type v} [CommRing R] {n : ℕ} {M : Type} [TopologicalSpace M] [T1Space M]
  (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) {x : M}

include e

/-- A local orientation at a point of a chart domain is a free generator of the local homology
module. -/
theorem LocalOrientation.bijective_smul_val (hx : x ∈ e.source) (μ : LocalOrientation R n M x) :
    Function.Bijective fun r : R => r • μ.val := by
  obtain ⟨μ₀, hμ₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source R e hx
    finrank_euclideanSpace_fin
  exact (span_singleton_eq_top_iff_bijective_smul hμ₀ μ.val).1 μ.span_eq_top

/-- Over a nontrivial ring, a local orientation at a point of a chart domain is not the zero
class. -/
theorem LocalOrientation.val_ne_zero [Nontrivial R] (hx : x ∈ e.source)
    (μ : LocalOrientation R n M x) : μ.val ≠ 0 := by
  intro h0
  refine zero_ne_one ((LocalOrientation.bijective_smul_val e hx μ).1 ?_)
  simp only [h0, smul_zero]

/-- With integer coefficients, a local orientation at a point of a chart domain differs from its
negative. -/
theorem LocalOrientation.neg_val_ne (hx : x ∈ e.source) (μ : LocalOrientation ℤ n M x) :
    -μ.val ≠ μ.val := by
  intro h
  have h2 : (-1 : ℤ) = 1 := (LocalOrientation.bijective_smul_val e hx μ).1
    (((int_smul_eq_zsmul _ _ _).trans (neg_one_zsmul _)).trans
      (h.trans ((int_smul_eq_zsmul _ _ _).trans (one_zsmul _)).symm))
  omega

end Generator

section Interval

/-- The boundary of the unit interval is closed. -/
theorem isClosed_boundary_unitInterval : IsClosed (boundary 1 unitInterval) := by
  rw [boundary_unitInterval]
  exact (Set.toFinite _).isClosed

/-- The interior of the unit interval is connected. -/
theorem preconnectedSpace_compl_boundary_unitInterval :
    PreconnectedSpace ↥(boundary 1 unitInterval)ᶜ := by
  refine isPreconnected_iff_preconnectedSpace.1 ?_
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have h : Subtype.val '' (boundary 1 unitInterval)ᶜ = Ioo (0 : ℝ) 1 := by
    rw [boundary_unitInterval]
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨lt_of_le_of_ne t.2.1 fun h => ht (Or.inl (Subtype.ext h.symm)),
        lt_of_le_of_ne t.2.2 fun h => ht (Or.inr (Subtype.ext h))⟩
    · intro hy
      refine ⟨⟨y, hy.1.le, hy.2.le⟩, ?_, rfl⟩
      rintro (h | h)
      · exact hy.1.ne' (congrArg Subtype.val h)
      · exact hy.2.ne (congrArg Subtype.val h)
  rw [h]
  exact isPreconnected_Ioo

/-- The midpoint of the unit interval is an interior point. -/
theorem half_mem_compl_boundary_unitInterval :
    (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ∈ (boundary 1 unitInterval)ᶜ := by
  rw [boundary_unitInterval]
  rintro (h | h)
  · have h' := congrArg Subtype.val h
    norm_num at h'
  · have h' := congrArg Subtype.val (mem_singleton_iff.1 h)
    norm_num at h'

/-- Every point of the interior of the unit interval has a chart with values in `ℝ¹`. -/
theorem exists_chart_compl_boundary_unitInterval (x : ↥(boundary 1 unitInterval)ᶜ) :
    ∃ e : OpenPartialHomeomorph ↥(boundary 1 unitInterval)ᶜ (EuclideanSpace ℝ (Fin 1)),
      x ∈ e.source :=
  exists_chart_compl_boundary isClosed_boundary_unitInterval x
    (isTopologicalManifold_unitInterval.exists_halfSpace_chart x.1)

variable (R : Type v) [CommRing R]

/-- The restriction `H_k(I, ∂I; R) → H_k(I | x; R)` is bijective for every point `x` of the
interior of the unit interval. -/
theorem bijective_map_id_unitInterval (x : ↥(boundary 1 unitInterval)ᶜ) (k : ℕ) :
    Function.Bijective (relativeHomology.map R (ContinuousMap.id unitInterval)
      (subset_univ (boundary 1 unitInterval))
      (subset_univ ({(x : unitInterval)}ᶜ : Set unitInterval)) (mapsTo_univ _ _)
      (mapsTo_id_compl_singleton_val x) k).hom := by
  have := relativeHomology.isIso_map_id_unitInterval R boundary_unitInterval
    (mapsTo_id_compl_singleton_val x) k
  exact ConcreteCategory.bijective_of_isIso _

/-- Every generator of `H_1(I, ∂I; R)` restricts to the generators of an `R`-orientation of the
interior of the unit interval. -/
theorem exists_rOrientation_unitInterval_of_span_eq_top
    (z : relativeHomology R (univ : Set unitInterval) (boundary 1 unitInterval)
      (subset_univ _) 1) (hz : Submodule.span R {z} = ⊤) :
    ∃ μ : ROrientation R 1 ↥(boundary 1 unitInterval)ᶜ, ∀ x : ↥(boundary 1 unitInterval)ᶜ,
      (relativeHomology.map R
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(boundary 1 unitInterval)ᶜ, unitInterval))
        (subset_univ ({x}ᶜ : Set ↥(boundary 1 unitInterval)ᶜ))
        (subset_univ ({(x : unitInterval)}ᶜ : Set unitInterval)) (mapsTo_univ _ _)
        (mapsTo_val_compl_singleton x) 1).hom (μ.toFun x).val =
      (relativeHomology.map R (ContinuousMap.id unitInterval)
        (subset_univ (boundary 1 unitInterval))
        (subset_univ ({(x : unitInterval)}ᶜ : Set unitInterval)) (mapsTo_univ _ _)
        (mapsTo_id_compl_singleton_val x) 1).hom z :=
  exists_rOrientation_of_span_map_eq_top isClosed_boundary_unitInterval z fun x =>
    LinearMap.span_singleton_apply_eq_top _ (bijective_map_id_unitInterval R x 1).2 hz

/-- **The class of an orientation of the interval.**  For every `R`-orientation `μ` of the
interior of the unit interval there is a generator of `H_1(I, ∂I; R)` which restricts to `μ_x`
at every interior point `x`. -/
theorem exists_class_unitInterval (μ : ROrientation R 1 ↥(boundary 1 unitInterval)ᶜ) :
    ∃ z : relativeHomology R (univ : Set unitInterval) (boundary 1 unitInterval)
        (subset_univ _) 1,
      Submodule.span R {z} = ⊤ ∧ ∀ x : ↥(boundary 1 unitInterval)ᶜ,
        (relativeHomology.map R (ContinuousMap.id unitInterval)
          (subset_univ (boundary 1 unitInterval))
          (subset_univ ({(x : unitInterval)}ᶜ : Set unitInterval)) (mapsTo_univ _ _)
          (mapsTo_id_compl_singleton_val x) 1).hom z =
        (relativeHomology.map R
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(boundary 1 unitInterval)ᶜ, unitInterval))
          (subset_univ ({x}ᶜ : Set ↥(boundary 1 unitInterval)ᶜ))
          (subset_univ ({(x : unitInterval)}ᶜ : Set unitInterval)) (mapsTo_univ _ _)
          (mapsTo_val_compl_singleton x) 1).hom (μ.toFun x).val := by
  have hc := fun x : ↥(boundary 1 unitInterval)ᶜ =>
    relativeHomology.bijective_map_val_compl_singleton R isClosed_boundary_unitInterval x
      isClosed_singleton 1
  have hmem := half_mem_compl_boundary_unitInterval
  obtain ⟨z, hz⟩ := (bijective_map_id_unitInterval R ⟨_, hmem⟩ 1).2
    ((relativeHomology.map R
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(boundary 1 unitInterval)ᶜ, unitInterval))
      (subset_univ ({⟨_, hmem⟩}ᶜ : Set ↥(boundary 1 unitInterval)ᶜ))
      (subset_univ ({(⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)}ᶜ : Set unitInterval))
      (mapsTo_univ _ _) (mapsTo_val_compl_singleton ⟨_, hmem⟩) 1).hom (μ.toFun ⟨_, hmem⟩).val)
  have hspan : Submodule.span R {z} = ⊤ :=
    LinearMap.span_singleton_eq_top_of_apply _ (bijective_map_id_unitInterval R ⟨_, hmem⟩ 1).1
      (by
        rw [hz]
        exact LinearMap.span_singleton_apply_eq_top _ (hc ⟨_, hmem⟩).2
          (μ.toFun ⟨_, hmem⟩).span_eq_top)
  obtain ⟨μ', hμ'⟩ := exists_rOrientation_unitInterval_of_span_eq_top R z hspan
  have h0 : (μ'.toFun ⟨_, hmem⟩).val = (μ.toFun ⟨_, hmem⟩).val :=
    (hc ⟨_, hmem⟩).1 ((hμ' ⟨_, hmem⟩).trans hz)
  have hlc : ∀ ν : ROrientation R 1 ↥(boundary 1 unitInterval)ᶜ,
      IsLocallyConsistent R 1 fun x => (ν.toFun x).val := fun ν x => by
    obtain ⟨U, hU, hxU, w, -, hw⟩ := ν.locally_consistent x
    exact ⟨U, hU, hxU, w, hw⟩
  have hall : ∀ x, (μ'.toFun x).val = (μ.toFun x).val := by
    have := preconnectedSpace_compl_boundary_unitInterval
    exact fun x => (hlc μ').eq_of_eq exists_chart_compl_boundary_unitInterval (hlc μ) h0 x
  refine ⟨z, hspan, fun x => ?_⟩
  rw [← hall x]
  exact (hμ' x).symm

/-- No class of the absolute homology `H_1(I; R)` of the unit interval has a non-zero
restriction to an interior point: the restriction factors through `H_1(I, {0}; R) = 0`. -/
theorem map_id_empty_unitInterval_eq_zero (x : ↥(boundary 1 unitInterval)ᶜ)
    (hm : MapsTo (ContinuousMap.id unitInterval) (∅ : Set unitInterval)
      ({(x : unitInterval)}ᶜ : Set unitInterval))
    (z : relativeHomology R (univ : Set unitInterval) ∅ (subset_univ _) 1) :
    (relativeHomology.map R (ContinuousMap.id unitInterval) (subset_univ ∅)
      (subset_univ ({(x : unitInterval)}ᶜ : Set unitInterval)) (mapsTo_univ _ _) hm 1).hom z =
      0 := by
  have hx0 : (0 : unitInterval) ∉ ({(x : unitInterval)} : Set unitInterval) := fun h =>
    x.2 ((Set.ext_iff.1 boundary_unitInterval (x : unitInterval)).2
      (Or.inl (mem_singleton_iff.1 h).symm))
  have hm₁ : MapsTo (ContinuousMap.id unitInterval) (∅ : Set unitInterval)
      ({0} : Set unitInterval) := mapsTo_empty _ _
  have hm₂ : MapsTo (ContinuousMap.id unitInterval) ({0} : Set unitInterval)
      ({(x : unitInterval)}ᶜ : Set unitInterval) := fun y hy => by
    rw [mem_singleton_iff.1 hy]
    exact hx0
  have e := congrArg (fun φ => φ.hom z) (relativeHomology.map_id_comp_map_id R
    (subset_univ (∅ : Set unitInterval)) (subset_univ ({0} : Set unitInterval))
    (subset_univ ({(x : unitInterval)}ᶜ : Set unitInterval)) (mapsTo_univ _ _) hm₁
    (mapsTo_univ _ _) hm₂ (mapsTo_univ _ _) hm 1)
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  have : ContractibleSpace ↥(univ : Set unitInterval) :=
    (Homeomorph.Set.univ _).contractibleSpace
  have hzero := relativeHomology.isZero_of_contractibleSpace R
    (subset_univ ({0} : Set unitInterval)) 1
  have hsub := ModuleCat.isZero_iff_subsingleton.1 hzero
  have h0 : (relativeHomology.map R (ContinuousMap.id unitInterval)
      (subset_univ (∅ : Set unitInterval)) (subset_univ ({0} : Set unitInterval))
      (mapsTo_univ _ _) hm₁ 1).hom z = 0 := Subsingleton.elim _ _
  exact e.symm.trans ((congrArg _ h0).trans
    (map_zero (relativeHomology.map R (ContinuousMap.id unitInterval)
      (subset_univ ({0} : Set unitInterval))
      (subset_univ ({(x : unitInterval)}ᶜ : Set unitInterval)) (mapsTo_univ _ _) hm₂ 1).hom))

end Interval

section HalfSpace

variable (R : Type v) [CommRing R] {n : ℕ} [NeZero n]

/-- The boundary hyperplane of the closed half-space is closed. -/
theorem isClosed_boundary_halfSpace : IsClosed (boundary n (EuclideanHalfSpace n)) := by
  rw [boundary_halfSpace]
  exact isClosed_eq ((EuclideanSpace.proj (0 : Fin n)).continuous.comp continuous_subtype_val)
    continuous_const

/-- The point `(1, 0, …, 0)` of the closed half-space lies off the boundary hyperplane. -/
theorem single_mem_compl_boundary_halfSpace :
    (⟨EuclideanSpace.single 0 1, by simp⟩ : EuclideanHalfSpace n) ∈
      (boundary n (EuclideanHalfSpace n))ᶜ := by
  rw [boundary_halfSpace]
  intro h
  have h' : (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) 0 = 0 := h
  simp at h'

/-- The relative homology `H_k(Hⁿ, ∂Hⁿ; R)` of the closed half-space modulo its boundary
hyperplane vanishes in every degree: both spaces are contractible. -/
theorem isZero_relativeHomology_halfSpace_boundary (k : ℕ) :
    IsZero (relativeHomology R (univ : Set (EuclideanHalfSpace n))
      (boundary n (EuclideanHalfSpace n)) (subset_univ _) k) := by
  have : ContractibleSpace (EuclideanHalfSpace n) :=
    (EuclideanHalfSpace.convex (n := n)).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace ↥(univ : Set (EuclideanHalfSpace n)) :=
    (Homeomorph.Set.univ _).contractibleSpace
  have : ContractibleSpace ↥(boundary n (EuclideanHalfSpace n)) := by
    rw [boundary_halfSpace]
    have hconv : Convex ℝ {y : EuclideanSpace ℝ (Fin n) | y 0 = 0} := by
      intro a ha b hb s t _ _ _
      change (s • a + t • b) 0 = 0
      simp [show a 0 = 0 from ha, show b 0 = 0 from hb]
    have : ContractibleSpace ↥{y : EuclideanSpace ℝ (Fin n) | y 0 = 0} :=
      hconv.contractibleSpace ⟨0, by simp⟩
    exact Homeomorph.contractibleSpace (Y := ↥{y : EuclideanSpace ℝ (Fin n) | y 0 = 0})
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, le_of_eq y.2.symm⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact relativeHomology.isZero_of_contractibleSpace R _ k

end HalfSpace

end TopManifold
