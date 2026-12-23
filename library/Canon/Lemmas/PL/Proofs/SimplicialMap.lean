/-
Piecewise-linear maps in charts and on subdivisions.
-/
import Canon.Lemmas.SimplicialComplex.BasisRealization
import Canon.Lemmas.SimplicialComplex.PiecewiseAffine
import Canon.Lemmas.Topology.PiecewiseLinear.MapToComplex
import Canon.PL.Map.Witnesses.HalfSpace

/-!
# Piecewise-linear maps between finite complexes

A map between the polyhedra of finite simplicial complexes is piecewise linear by the charts of the
ambient space exactly when it is linear on the simplices of a subdivision, each of which goes into a
simplex.

## Main results

* `PL.isPLMap_iff_isPiecewiseLinear`: the two notions agree.
-/

open Geometry Set
open scoped Manifold Topology

namespace PL

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Piecewise-linear maps between finite complexes** are the maps that are simplexwise linear on
a subdivision. -/
theorem isPLMap_iff_isPiecewiseLinear {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    (hK : K.faces.Finite) (hL : L.faces.Finite) {f : K.space → L.space} :
    IsPLMap 𝓘(ℝ, F) (fun x => (f x : F)) ↔ K.IsPiecewiseLinear L f := by
  classical
  rw [SimplicialComplex.isPiecewiseLinear_iff_isPLMap hK hL, isPLMap_model_iff]
  constructor
  · rintro ⟨hc, h⟩
    have : CompactSpace K.space :=
      isCompact_iff_compactSpace.1 (SimplicialComplex.isCompact_space_of_finite_faces hK)
    choose u hu A hA using h
    obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover u hu
    let φ := (Module.finBasis ℝ F).equivFun
    have hφ : Continuous φ := φ.toLinearMap.continuous_of_finiteDimensional
    let g : E → Fin (Module.finrank ℝ F) → ℝ := fun x =>
      if h : x ∈ K.space then φ (f ⟨x, h⟩) else 0
    have hg : ∀ x : K.space, g x = φ (f x) := fun x => dif_pos x.2
    obtain ⟨-, T, hT, hTK, h⟩ := SimplicialComplex.isPLMap_of_forall_exists_mem hK (f := g)
      (A := (t.biUnion A).image fun a => φ.toLinearMap.toAffineMap.comp a)
      (continuousOn_iff_continuous_domRestrict.2 ((hφ.comp hc).congr fun x => (hg x).symm))
      fun x hx => by
        obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht.ge (mem_univ (⟨x, hx⟩ : K.space)))
        obtain ⟨a, ha, hax⟩ := hA y _ hxy
        exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨y, hy, ha⟩),
          (hg ⟨x, hx⟩).trans (congrArg φ hax)⟩
    refine ⟨hK, T, hT, hTK, fun s hs => ?_⟩
    obtain ⟨a, ha⟩ := h s hs
    exact ⟨φ.symm.toLinearMap.toAffineMap.comp a, fun x hx =>
      (φ.symm_apply_apply (f x : F)).symm.trans (congrArg φ.symm ((hg x).symm.trans (ha x hx)))⟩
  · rintro ⟨-, T, hT, hTK, h⟩
    choose! a ha using h
    have hmem : ∀ x : K.space, ∃ s ∈ T.faces, (x : E) ∈ convexHull ℝ (s : Set E) := fun x =>
      SimplicialComplex.mem_space_iff.1 (hTK.ge x.2)
    refine ⟨?_, fun p => ⟨univ, Filter.univ_mem, hT.toFinset.image a, fun x _ => ?_⟩⟩
    · have := hT.to_subtype
      refine (locallyFinite_of_finite fun s : T.faces =>
        {x : K.space | (x : E) ∈ convexHull ℝ ((s : Finset E) : Set E)}).continuous
        (eq_univ_of_forall fun x => ?_) (fun s => ?_) fun s => ?_
      · obtain ⟨s, hs, hx⟩ := hmem x
        exact mem_iUnion.2 ⟨⟨s, hs⟩, hx⟩
      · exact ((s : Finset E).finite_toSet.isCompact_convexHull ℝ).isClosed.preimage
          continuous_subtype_val
      · exact ((a s).continuous_of_finiteDimensional.comp continuous_subtype_val).continuousOn.congr
          fun x hx => ha s s.2 x hx
    · obtain ⟨s, hs, hx⟩ := hmem x
      exact ⟨a s, Finset.mem_image_of_mem a (hT.mem_toFinset.2 hs), ha s hs x hx⟩

end PL
