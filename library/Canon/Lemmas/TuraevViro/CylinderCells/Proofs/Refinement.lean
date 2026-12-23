/-
A triangulation of a surface that refines both ends of a triangulated cylinder.
-/
import Canon.Lemmas.Triangulation.Proofs.LinearSubdivision
import Canon.Lemmas.TuraevViro.CylinderCells.Proofs.Prism

/-!
# A common refinement of the ends of a triangulated cylinder

The two ends of a triangulated cylinder `S × [0, 1]` have different triangulations in general.  A
triangulation of `S` refines both of them.

## Main results

* `TuraevViro.IsCylinderTriangulation.exists_refinement`
-/

open Set
open scoped Manifold

namespace TuraevViro.IsCylinderTriangulation

open BordismPresentation.StringNet

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F D' V' E' F' : Type} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Δ : CellDecomposition σ M base}
  {Δ' : CellDecomposition σ M' base'} {W : CombinatorialCobordism M M'}
  {T : TriangulationB (S × Icc (0 : ℝ) 1)}
  {v : (Σ p, W.manifold.Dart p) → Fin 4 → Fin T.numVertices}

/-- **A piecewise linear triangulation `Q` of the surface refines both ends** of the triangulation
`T` of the cylinder: at the heights `0` and `1` the barycentric coordinates in `T` are linear in
those in `Q`, and the inside of a simplex of `Q` lies in the inside of one simplex of `T`. -/
theorem exists_refinement (h : IsCylinderTriangulation Δ Δ' W T v) :
    ∃ Q : TriangulationB S, PL.IsPLMap 𝓘(ℝ, ℂ) Q.toHomeomorph ∧
      ∀ i : Icc (0 : ℝ) 1, i = 0 ∨ i = 1 → ∃ p : Fin Q.numVertices → Fin T.numVertices → ℝ,
        ∀ x : Q.complex.stdRealization,
          (T.toHomeomorph.symm (Q.toHomeomorph x, i) : Fin T.numVertices → ℝ) =
              ∑ j, x.1 j • p j ∧
            ∀ w, (T.toHomeomorph.symm (Q.toHomeomorph x, i) : Fin T.numVertices → ℝ) w ≠ 0 ↔
              ∃ j, x.1 j ≠ 0 ∧ p j w ≠ 0 := by
  obtain ⟨Q₀, ι, g, hP, -, hQ₀, hg⟩ := h.exists_prism
  let top : (Fin Q₀.numVertices → ℝ) →ₗ[ℝ] Fin (Q₀.numVertices + Q₀.numVertices) → ℝ :=
    Function.ExtendByZero.linearMap ℝ (Fin.natAdd Q₀.numVertices)
  have htop (x : Q₀.complex.stdRealization) : ∃ hx : top x.1 ∈ Q₀.prismComplex.stdRealization,
      Q₀.prismTriangulation.toHomeomorph ⟨top x, hx⟩ = (Q₀.toHomeomorph x, 1) := by
    obtain ⟨z, hz⟩ := HQFT.StateSum.exists_extend_mem_stdRealization (T := Q₀)
      (T' := Q₀.prismTriangulation) (ι := Fin.natAdd Q₀.numVertices) (Fin.natAdd_injective _ _)
      (fun s hs => by
        have := Q₀.map_natAdd_mem_prismFaces hs
        rwa [Finset.map_eq_image] at this) x
    change z.1 = top x.1 at hz
    have hz' (i) : top x.1 (Fin.natAdd Q₀.numVertices i) = x.1 i :=
      (Fin.natAdd_injective _ _).extend_apply _ _ _
    have hz'' (i) : top x.1 (Fin.castAdd Q₀.numVertices i) = 0 :=
      Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => TriangulationB.castAdd_ne_natAdd i j hj.symm
    refine ⟨hz ▸ z.2, Prod.ext (congrArg Q₀.toHomeomorph (Subtype.ext (funext fun i => ?_)))
      (Subtype.ext ?_)⟩
    · exact (congrArg₂ (· + ·) (hz'' i) (hz' i)).trans (zero_add _)
    · exact (Finset.sum_congr rfl fun i _ => hz' i).trans
        (Q₀.complex.realization_subset_stdSimplex x.2).2
  have hf : Canon.IsPiecewiseAffineOn (g.toFun ∘ top) Q₀.complex.stdRealization :=
    g.isPiecewiseAffineOn.comp (Canon.isPiecewiseAffineOn_continuousAffineMap
      top.toContinuousLinearMap.toContinuousAffineMap _) fun x hx => (htop ⟨x, hx⟩).choose
  obtain ⟨Q, p, hp⟩ := Q₀.exists_subdivision_linear hf
  have hQ (x : Q.complex.stdRealization) : ∃ hx : ∑ j, x.1 j • p j ∈ Q₀.complex.stdRealization,
      Q₀.toHomeomorph ⟨_, hx⟩ = Q.toHomeomorph x :=
    ⟨(hp x).1 ▸ Subtype.property _, (congrArg Q₀.toHomeomorph (Subtype.ext (hp x).1.symm)).trans
      (Q₀.toHomeomorph.apply_symm_apply _)⟩
  refine ⟨Q, ?_, ?_⟩
  · have := PL.isPLMap_comp_affine (P' := Q.complex.stdRealization) hP
      (Fintype.linearCombination ℝ p).toAffineMap (LinearMap.continuous_of_finiteDimensional _)
      fun x hx => (hQ ⟨x, hx⟩).choose
    convert this using 1
    exact funext fun x => (hQ x).choose_spec.symm
  suffices lin : ∀ i : Icc (0 : ℝ) 1, i = 0 ∨ i = 1 →
      ∃ q : Fin Q.numVertices → Fin T.numVertices → ℝ, ∀ x : Q.complex.stdRealization,
        (T.toHomeomorph.symm (Q.toHomeomorph x, i) : Fin T.numVertices → ℝ) = ∑ j, x.1 j • q j by
    refine fun i hi => (lin i hi).imp fun q hq x => ⟨hq x, fun w => ?_⟩
    have hq₀ (j) : 0 ≤ q j w := by
      have := (T.complex.realization_subset_stdSimplex
        (T.toHomeomorph.symm (Q.toHomeomorph (Q.complex.vertex j), i)).2).1 w
      rw [hq, AbstractSimplicialComplex.coe_vertex] at this
      simpa only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] using this
    have := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) fun j _ =>
      mul_nonneg ((Q.complex.realization_subset_stdSimplex x.2).1 j) (hq₀ j)
    rw [hq, Finset.sum_apply, ne_eq]
    exact (not_congr this).trans (by simp)
  rintro i (rfl | rfl)
  · refine ⟨fun j => Function.ExtendByZero.linearMap ℝ ι (p j), fun x => ?_⟩
    obtain ⟨hx, hx'⟩ := hQ x
    obtain ⟨hz, hz'⟩ := hQ₀ ⟨_, hx⟩
    rw [← hx', ← hz', Homeomorph.symm_apply_apply]
    change Function.ExtendByZero.linearMap ℝ ι (∑ j, x.1 j • p j) = _
    simp only [map_sum, map_smul]
  · refine ⟨fun j => g.toFun (top (p j)), fun x => ?_⟩
    obtain ⟨hx, hx'⟩ := hQ x
    obtain ⟨hz, hz'⟩ := htop ⟨_, hx⟩
    rw [← hx', show T.toHomeomorph.symm (Q₀.toHomeomorph ⟨_, hx⟩, 1) = ⟨g.toFun _, _⟩ from
      T.toHomeomorph.symm_apply_eq.2 ((hg ⟨_, hz⟩).trans hz').symm]
    exact (hp x).2

end TuraevViro.IsCylinderTriangulation
