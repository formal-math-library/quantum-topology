/-
Simplicial chains and orientations of the standard realisation of an abstract complex.
-/
import Canon.Lemmas.SimplicialComplex.ChainOrderIso
import Canon.Lemmas.SimplicialComplex.CycleOrientation
import Canon.Lemmas.SimplicialComplex.OnFinsuppVertexOrder

/-!
# Chains and orientations of the standard realisation of an abstract complex

Let `P` be an abstract simplicial complex on a totally ordered type `ι`, and let `K` be its
standard realisation `Geometry.SimplicialComplex.onFinsupp` in `ι →₀ ℝ`, whose vertices are the
basis vectors.  The vertices of `K` are ordered by their indices
(`Geometry.SimplicialComplex.onFinsuppVertexOrder`).  Then the simplices, the
simplicial chains and the orientations of `K` are those of `P`:

* `Geometry.SimplicialComplex.onFinsuppSimplexEquiv`: the `n`-simplices of `P` correspond to the
  `n`-simplices of `K`.
* `Geometry.SimplicialComplex.d_mapDomain_onFinsuppSimplexEquiv`: this correspondence commutes
  with the differentials of the simplicial chain complexes.
* `Geometry.SimplicialComplex.onFinsuppCycleOrientationEquiv`: for finite `ι`, the orientations
  of `K` in dimension `n` correspond to the simplicial `n`-cycles of `P` with coefficients `±1`.
-/

universe u

open AlgebraicTopology CategoryTheory

namespace Geometry.SimplicialComplex

variable {ι : Type u} [DecidableEq ι] [LinearOrder ι] (P : AbstractSimplicialComplex ι)

attribute [local instance] onFinsuppVertexOrder

omit [LinearOrder ι] in
/-- A finite set of indices is a simplex of `P` exactly when the corresponding set of vertices
is a simplex of the standard realisation. -/
theorem mem_iff_map_onFinsuppVertexEquiv_mem (s : Finset ι) :
    s ∈ P ↔ s.map (onFinsuppVertexEquiv P).toEmbedding ∈
      (onFinsupp (𝕜 := ℝ) P.toPreAbstractSimplicialComplex).abstractComplex := by
  have key : (s.map (onFinsuppVertexEquiv P).toEmbedding).map
      (Function.Embedding.subtype _) = s.image fun i => Finsupp.single i (1 : ℝ) := by
    rw [Finset.map_map, Finset.map_eq_image]
    exact Finset.image_congr fun i _ => rfl
  rw [mem_abstractComplex_iff, key]
  exact (image_single_mem_faces_onFinsupp P.toPreAbstractSimplicialComplex s).symm

/-- A finite set of indices is a simplex of `P` exactly when the corresponding set of vertices
is a simplex of the standard realisation. -/
theorem mem_iff_map_onFinsuppVertexOrderIso_mem (s : Finset ι) :
    s ∈ P ↔ s.map (onFinsuppVertexOrderIso P).toEquiv.toEmbedding ∈
      (onFinsupp (𝕜 := ℝ) P.toPreAbstractSimplicialComplex).abstractComplex :=
  mem_iff_map_onFinsuppVertexEquiv_mem P s

/-- The `n`-simplices of `P` correspond to the `n`-simplices of its standard realisation. -/
noncomputable def onFinsuppSimplexEquiv (n : ℕ) :
    P.Simplex n ≃
      (onFinsupp (𝕜 := ℝ) P.toPreAbstractSimplicialComplex).abstractComplex.Simplex n :=
  AbstractSimplicialComplex.Simplex.orderIsoEquiv (onFinsuppVertexOrderIso P)
    (mem_iff_map_onFinsuppVertexOrderIso_mem P) n

/-- The chains of `P` and of its standard realisation correspond, compatibly with the
differentials. -/
theorem d_mapDomain_onFinsuppSimplexEquiv (n j : ℕ) (c : P.Simplex n →₀ ℤ) :
    (((onFinsupp (𝕜 := ℝ) P.toPreAbstractSimplicialComplex).abstractComplex.simplicialChainComplex
        ℤ).d n j).hom (Finsupp.mapDomain (onFinsuppSimplexEquiv P n) c) =
      Finsupp.mapDomain (onFinsuppSimplexEquiv P j) (((P.simplicialChainComplex ℤ).d n j).hom c) :=
  AbstractSimplicialComplex.d_mapDomain_orderIsoEquiv _ _ ℤ n j c

/-- For a finite index type, the orientations in dimension `n` of the standard realisation of
`P` correspond to the simplicial `n`-cycles of `P` with integer coefficients in which every
`n`-simplex has a unit coefficient. -/
noncomputable def onFinsuppCycleOrientationEquiv [Finite ι] (n : ℕ) :
    (onFinsupp (𝕜 := ℝ) P.toPreAbstractSimplicialComplex).CycleOrientation n ≃
      {c : P.Simplex n →₀ ℤ // (∀ s, IsUnit (c s)) ∧
        ((P.simplicialChainComplex ℤ).d n (n - 1)).hom c = 0} :=
  (CycleOrientation.chainEquiv (finite_faces_onFinsupp _)).trans
    (Equiv.subtypeEquiv (Finsupp.domCongr (onFinsuppSimplexEquiv P n)).toEquiv (fun c => by
      change ((∀ s, IsUnit (c s)) ∧ ((P.simplicialChainComplex ℤ).d n (n - 1)).hom c = 0) ↔
        ((∀ t, IsUnit (Finsupp.equivMapDomain (onFinsuppSimplexEquiv P n) c t)) ∧
          (((onFinsupp (𝕜 := ℝ)
            P.toPreAbstractSimplicialComplex).abstractComplex.simplicialChainComplex ℤ).d n
              (n - 1)).hom (Finsupp.equivMapDomain (onFinsuppSimplexEquiv P n) c) = 0)
      refine and_congr ⟨fun hc t => hc _, fun hc s => ?_⟩ ?_
      · have := hc (onFinsuppSimplexEquiv P n s)
        rwa [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply] at this
      · rw [Finsupp.equivMapDomain_eq_mapDomain]
        refine Iff.trans ?_ (Eq.congr_left (d_mapDomain_onFinsuppSimplexEquiv P n (n - 1) c).symm)
        exact ⟨fun h0 => by rw [h0]; exact Finsupp.mapDomain_zero,
          fun h0 => Finsupp.mapDomain_injective (onFinsuppSimplexEquiv P (n - 1)).injective
            (h0.trans Finsupp.mapDomain_zero.symm)⟩)).symm

/-- The coefficient, in the cycle of `P` that corresponds to an orientation of the standard
realisation, of a simplex of `P` is the sign of the corresponding simplex. -/
theorem onFinsuppCycleOrientationEquiv_apply [Finite ι] (n : ℕ)
    (o : (onFinsupp (𝕜 := ℝ) P.toPreAbstractSimplicialComplex).CycleOrientation n)
    (s : P.Simplex n) :
    (onFinsuppCycleOrientationEquiv P n o).1 s = o.sign (onFinsuppSimplexEquiv P n s) := by
  change Finsupp.equivMapDomain (onFinsuppSimplexEquiv P n).symm
    ((onFinsupp (𝕜 := ℝ) P.toPreAbstractSimplicialComplex).signedSum n o.sign) s = _
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_symm, o.signedSum_sign_apply]

end Geometry.SimplicialComplex
