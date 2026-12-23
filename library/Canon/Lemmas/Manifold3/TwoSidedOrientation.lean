/-
A surface with a product neighbourhood in an orientable 3-manifold is orientable.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.ProductLineDescent
import Canon.Lemmas.TopManifold.SubmanifoldBoundary
import Canon.Manifold3.TwoSided
import Canon.TopManifold.Orientation
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Two-sided surfaces in orientable 3-manifolds

Let `S` be a two-sided proper surface in a subset `X` of an oriented 3-manifold `M`.  By
invariance of domain the product of the interior of `S` with an open interval is open in the
interior of `M`, so it carries the orientation, and the interior of `S` inherits one.

## Main results

* `TopManifold.exists_isLocallyConsistent_of_injective_prod_real`: a surface whose product with
  the line maps continuously and injectively into an oriented 3-manifold.
* `Manifold3.exists_isLocallyConsistent_interior_of_isTwoSided`: two-sided surfaces.
-/

open Set Metric Topology AlgebraicTopology

noncomputable section

namespace TopManifold

/-- A surface without boundary points whose product with the line maps continuously and injectively
into an oriented 3-manifold has a locally consistent family of generators. -/
theorem exists_isLocallyConsistent_of_injective_prod_real {F M : Type} [TopologicalSpace F]
    [T2Space F] [TopologicalSpace M] (hM : IsTopologicalManifold 3 M) (o : Orientation 3 M)
    (hchart : ∀ x : F, ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)), x ∈ e.source)
    {g : F × ℝ → M} (hg : Continuous g) (hinj : Function.Injective g) :
    ∃ ν : ∀ x : F, homologyAlong ℤ ({x} : Set F) 2,
      (∀ x, Submodule.span ℤ {ν x} = ⊤) ∧ IsLocallyConsistent ℤ 2 ν := by
  have := hM.t2Space
  have hN : ∀ p : F × ℝ, ∃ φ : OpenPartialHomeomorph (F × ℝ)
      (EuclideanSpace ℝ (Fin 2) × ℝ), p ∈ φ.source := fun p => by
    obtain ⟨e, he⟩ := hchart p.1
    exact ⟨e.prod (OpenPartialHomeomorph.refl ℝ), by simp [he]⟩
  have hopen : IsOpenMap g := Brouwer.isOpenMap_of_continuous_of_injective
    (E := EuclideanSpace ℝ (Fin 2) × ℝ) (F := EuclideanSpace ℝ (Fin 3)) (by simp)
    continuous_subtype_val Subtype.val_injective hN hM.exists_halfSpace_chart hg hinj
  have hge : IsOpenEmbedding g := .of_continuous_injective_isOpenMap hg hinj hopen
  let L : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hint : ∀ p, g p ∈ manifoldInterior 3 M := fun p => by
    intro _
    obtain ⟨φ, hφ⟩ := hN p
    rw [mem_boundary_iff_of_isOpenEmbedding hge]
    exact notMem_boundary_of_mem_source (φ.transHomeomorph L.toHomeomorph) (by simpa using hφ)
  let g' : F × ℝ → ↥(manifoldInterior 3 M) := fun p => ⟨g p, hint p⟩
  have hg' : IsOpenEmbedding g' := .of_continuous_injective_isOpenMap (hg.subtype_mk _)
    (fun p q h => hinj (congrArg Subtype.val h)) fun U hU => by
      have e : g' '' U = Subtype.val ⁻¹' (g '' U) := by
        ext z
        exact ⟨fun ⟨p, hp, h⟩ => ⟨p, hp, congrArg Subtype.val h⟩,
          fun ⟨p, hp, h⟩ => ⟨p, hp, Subtype.ext h⟩⟩
      rw [e]
      exact (hopen U hU).preimage continuous_subtype_val
  have hcons : IsLocallyConsistent ℤ 3 fun x => (o.toFun x).val := fun x => by
    obtain ⟨e, hx, het, r, hr, μB, -, hμB⟩ := o.locally_consistent x
    exact ⟨e.symm '' ball (e x) r,
      e.isOpen_image_symm_of_subset_target isOpen_ball (het ▸ subset_univ _),
      ⟨e x, mem_ball_self hr, e.left_inv hx⟩, μB, hμB⟩
  choose c hc using fun x : ↥(manifoldInterior 3 M) =>
    (⟨(o.locally_consistent x).choose, (o.locally_consistent x).choose_spec.1⟩ :
      ∃ c : OpenPartialHomeomorph ↥(manifoldInterior 3 M) (EuclideanSpace ℝ (Fin 3)), x ∈ c.source)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ↥(manifoldInterior 3 M) :=
    { atlas := range c
      chartAt := c
      mem_chart_source := hc
      chart_mem_atlas := fun x => mem_range_self x }
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) ↥(manifoldInterior 3 M)
  obtain ⟨μ, hμ⟩ := homologyAlong.exists_map_eq g' hg' fun x => (o.toFun x).val
  refine exists_isLocallyConsistent_of_prod_real hchart (fun p => ?_)
    (hcons.of_map_eq g' hg' hμ)
  obtain ⟨e, he⟩ : ∃ e : OpenPartialHomeomorph ↥(manifoldInterior 3 M)
      (EuclideanSpace ℝ (Fin 3)), g' p ∈ e.source := ⟨c (g' p), hc (g' p)⟩
  obtain ⟨g₀, hg₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ e he
    finrank_euclideanSpace_fin
  have h := (span_singleton_eq_top_iff_bijective_smul hg₀ _).1 (o.toFun (g' p)).span_eq_top
  rw [← hμ p, homologyAlong.bijective_smul_map_iff g' hg' p] at h
  exact (span_singleton_eq_top_iff_bijective_smul h _).2 h

end TopManifold

namespace Manifold3

open TopManifold

/-- The interior of a two-sided proper surface of a subspace of an orientable 3-manifold has
charts and a locally consistent family of generators of its local homology. -/
theorem exists_isLocallyConsistent_interior_of_isTwoSided {X M : Type} [TopologicalSpace X] [TopologicalSpace M]
    (hM : IsTopologicalManifold 3 M) (o : Nonempty (Orientation 3 M)) {ι : X → M}
    (hι : IsEmbedding ι) {S : Set X} (hS : IsProperSubmanifold 3 2 S) (h2 : IsTwoSided S) :
    (∀ x : ↥(manifoldInterior 2 S),
      ∃ e : OpenPartialHomeomorph ↥(manifoldInterior 2 S) (EuclideanSpace ℝ (Fin 2)),
        x ∈ e.source) ∧
      ∃ ν : ∀ x : ↥(manifoldInterior 2 S), homologyAlong ℤ ({x} : Set _) 2,
        (∀ x, Submodule.span ℤ {ν x} = ⊤) ∧ IsLocallyConsistent ℤ 2 ν := by
  obtain ⟨o⟩ := o
  have := hM.t2Space
  have : T2Space X := hι.t2Space
  obtain ⟨b, hb, -, -, -⟩ := h2
  have hmem : ∀ x ∈ manifoldInterior 2 S,
      ∃ Ψ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), x ∈ Ψ.source := fun x hx => by
    rcases hS.2.2 x.1 x.2 with h | h
    · exact h.exists_chart_subtype hS.1 x.2
    · exact absurd (h.exists_chart_subtype hS.1 x.2) hx
  have hopen : IsOpen (manifoldInterior 2 S) := isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨Ψ, hΨ⟩ := hmem x hx
    exact Filter.mem_of_superset (Ψ.open_source.mem_nhds hΨ) fun y hy _ =>
      notMem_boundary_of_mem_source Ψ hy
  have hchart : ∀ x : ↥(manifoldInterior 2 S),
      ∃ e : OpenPartialHomeomorph ↥(manifoldInterior 2 S) (EuclideanSpace ℝ (Fin 2)),
        x ∈ e.source := fun x => by
    obtain ⟨Ψ, hΨ⟩ := hmem x.1 x.2
    refine ⟨Ψ.subtypeRestr (s := ⟨manifoldInterior 2 S, hopen⟩) ⟨x⟩, ?_⟩
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact hΨ
  let φ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  let g : ↥(manifoldInterior 2 S) × ℝ → M := fun p =>
    ι (b (p.1.1, inclusion Ioo_subset_Icc_self (φ p.2)))
  have hg : Continuous g := hι.continuous.comp (hb.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_inclusion Ioo_subset_Icc_self).comp (φ.continuous.comp continuous_snd))))
  have hinj : Function.Injective g := fun p q h => by
    have h' := Prod.ext_iff.1 (hb.injective (hι.injective h))
    exact Prod.ext (Subtype.ext h'.1)
      (φ.injective (inclusion_injective Ioo_subset_Icc_self h'.2))
  exact ⟨hchart, exists_isLocallyConsistent_of_injective_prod_real hM o hchart hg hinj⟩

end Manifold3
