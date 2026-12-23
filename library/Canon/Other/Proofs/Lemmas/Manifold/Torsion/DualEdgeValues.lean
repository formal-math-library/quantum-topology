import Canon.Other.Proofs.Lemmas.Manifold.Link.CoresLinkingCocycle
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.DualEdgeSurface
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SimplicialFundamentalCycle

/-!
# Linking values on the halves of the dual edges

The affine simplex of a cell of simplicial cells takes barycentres to barycentres. When the
complement of a full subcomplex is carried by a surgery from the complement of the link, minus a
linking value between the barycentres of a tetrahedron and a facet of it is minus the carried
linking cocycle on the half dual edge between them, changed by the potential.

## Main results

* `Canon.IsSimplicialCells.neg_linkingValue_facet_eq`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon.IsSimplicialCells

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] {V : Type}
  [Fintype V] [LinearOrder V] {q : X → V → ℝ} {face : ∀ n, Cell X n → Finset V}
  (hs : IsSimplicialCells q face)
include hs

/-- The coordinate at a vertex of a cell of a point of its affine simplex. -/
theorem simplexOf_apply_vertex {n : ℕ} (a : Cell X n) (x : stdSimplex ℝ (Fin (n + 1)))
    (j : Fin (n + 1)) :
    q (hs.simplexOf a x) ((face n a).orderEmbOfFin (hs.card_face n a) j) = x j := by
  rw [hs.simplexOf_apply, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    Finset.sum_eq_single j (fun i hi hij => absurd
      (((face n a).orderEmbOfFin _).injective (Finset.mem_filter.1 hi).2) hij) fun h => by
      simp at h]

/-- The affine simplex of a cell takes the barycentre to the barycentre. -/
theorem simplexOf_barycenter {n : ℕ} (a : Cell X n) :
    q (hs.simplexOf a stdSimplex.barycenter) = simplexBarycentre (face n a) := by
  funext v
  by_cases hv : v ∈ face n a
  · obtain ⟨j, rfl⟩ : v ∈ range ((face n a).orderEmbOfFin (hs.card_face n a)) := by
      rw [Finset.range_orderEmbOfFin]
      exact hv
    rw [hs.simplexOf_apply_vertex]
    show (stdSimplex.barycenter : stdSimplex ℝ (Fin (n + 1))).val j = _
    simp [simplexBarycentre, hv, hs.card_face]
  · rw [hs.simplexOf_apply, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
      Finset.sum_eq_zero fun j hj => by
        rw [← (Finset.mem_filter.1 hj).2] at hv
        exact absurd (Finset.orderEmbOfFin_mem (face n a) (hs.card_face n a) j) hv]
    simp [simplexBarycentre, hv]

/-- The affine simplex of a cell takes the barycentre of a facet to that of the facet's cell. -/
theorem simplexOf_faceCentre {n : ℕ} (a : Cell X (n + 1)) (k : Fin (n + 2)) :
    q (hs.simplexOf a (facetBarycentre k)) = simplexBarycentre (face n (hs.facet a k)) := by
  rw [← hs.simplexOf_barycenter, ← hs.face_simplexOf]
  refine congrArg (fun x => q (hs.simplexOf a x)) ?_
  exact (map_eq_affineSimplex k.succAbove stdSimplex.barycenter).symm

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
  {o : ManifoldOrientation (𝓡 3) X} {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → X}
  {σ : Fin L.numComponents → ℝ × ℂ → X} {C : Finset V}

/-- Minus a linking value between the barycentres of a tetrahedron and a facet off a subcomplex is
minus the carried linking cocycle on the half dual edge, changed by the potential. -/
theorem neg_linkingValue_facet_eq (g : L.IsSurgeryGluing o τ ψ σ) (h : X ≃ₜ X)
    (e : ↥(L.sphereImage)ᶜ ≃ₜ ↥(q ⁻¹' closedSimplex C)ᶜ) (he : ∀ p, (e p : X) = h (ψ p.1))
    {i : Fin L.numComponents} {f : SingularSimplex X 1 → ℤ}
    (hf : ∀ s, f ((subtypeInclusion (tubeCores σ)ᶜ).comp s) = g.coresLinkingCocycle i s)
    (t : Cell X 3) (k : Fin 4) (hF : ¬face 2 (hs.facet t k) ⊆ C)
    {x y : ↥(q ⁻¹' closedSimplex C)ᶜ} (hx : q x = simplexBarycentre (face 2 (hs.facet t k)))
    (hy : q y = simplexBarycentre (face 3 t))
    {W : ↥(q ⁻¹' closedSimplex C)ᶜ → ↥(q ⁻¹' closedSimplex C)ᶜ → Fin L.numComponents → ℤ}
    {θ : ↥(q ⁻¹' closedSimplex C)ᶜ → Fin L.numComponents → ℤ}
    (hW : ∀ (z w : ↥(q ⁻¹' closedSimplex C)ᶜ) (γ : Path z w),
      (∀ l, q (γ l) ∈ closedSimplex (face 3 t)) → W z w i =
        -L.linkingCocycle i (Hurewicz.pathSimplex (γ.map e.symm.continuous)) + θ w i - θ z i) :
    -W y x i = -f (centreEdge ((h.symm : C(X, X)).comp (hs.simplexOf t)) k) +
      (-θ x i - -θ y i) := by
  let seg : C(stdSimplex ℝ (Fin 2), X) :=
    (hs.simplexOf t).comp (affineSimplex ![facetBarycentre k, stdSimplex.barycenter])
  have hcl : ∀ s, q (seg s) ∈ closedSimplex (face 3 t) := fun s =>
    (hs.image_closedCell t).subset (mem_image_of_mem q (hs.range_simplexOf_subset t ⟨_, rfl⟩))
  have hoff : ∀ s, seg s ∉ q ⁻¹' closedSimplex C := fun s hsC => by
    obtain ⟨v, hv, hvC⟩ := Finset.not_subset.1 hF
    obtain ⟨j, hj⟩ : v ∈ range ((face 2 (hs.facet t k)).orderEmbOfFin (hs.card_face 2 _)) := by
      rw [Finset.range_orderEmbOfFin]
      exact hv
    rw [hs.orderEmbOfFin_facet, Function.comp_apply] at hj
    have h0 := hsC.2 v hvC
    have hb : ∀ (z : stdSimplex ℝ (Fin 4)) {T : Finset V},
        q (hs.simplexOf t z) = simplexBarycentre T → v ∈ T → 0 < z (k.succAbove j) :=
      fun z T hz hvT => by
      rw [← hs.simplexOf_apply_vertex t z, hj, hz]
      simpa [simplexBarycentre, hvT] using Finset.card_pos.2 ⟨v, hvT⟩
    have hA := hb _ (hs.simplexOf_faceCentre t k) hv
    have hB := hb _ (hs.simplexOf_barycenter t)
      (Finset.mem_of_subset ((hs.face_facet t k).le.trans (Finset.erase_subset _ _)) hv)
    rw [← hj, show seg s = hs.simplexOf t (affineSimplex ![facetBarycentre k,
        stdSimplex.barycenter] s)
      from rfl, hs.simplexOf_apply_vertex] at h0
    have h1 : s 0 + s 1 = 1 := (Fin.sum_univ_two _).symm.trans s.2.2
    simp only [coe_affineSimplex, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
    erw [Fin.sum_univ_two] at h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    rcases (s.2.1 0).eq_or_lt with e0 | e0
    · have : s 1 = 1 := by linarith [show s 0 = (0 : ℝ) from e0.symm]
      rw [show s 0 = (0 : ℝ) from e0.symm, this] at h0
      linarith
    · have h2 : (0 : ℝ) ≤ s 1 := s.2.1 1
      nlinarith [mul_pos (show (0 : ℝ) < s 0 from e0) hA, mul_nonneg h2 hB.le]
  let seg' : C(stdSimplex ℝ (Fin 2), ↥(q ⁻¹' closedSimplex C)ᶜ) :=
    ⟨fun s => ⟨seg s, hoff s⟩, seg.continuous.subtype_mk _⟩
  have hend : ∀ l, seg (simplexVertex l) =
      hs.simplexOf t (![facetBarycentre k, stdSimplex.barycenter] l) := fun l =>
    congrArg (hs.simplexOf t) (affineSimplex_vertex _ l)
  let γ : Path x y :=
    { toContinuousMap := seg'.comp (stdSimplexHomeomorphUnitInterval.symm : C(unitInterval, _))
      source' := Subtype.ext (hs.injective (by
        show q (seg (stdSimplexHomeomorphUnitInterval.symm 0)) = _
        rw [show stdSimplexHomeomorphUnitInterval.symm 0 = simplexVertex (0 : Fin 2) from
          stdSimplexHomeomorphUnitInterval.symm_apply_eq.2
            (Subtype.ext (by simp [simplexVertex])), hend, hx]
        exact hs.simplexOf_faceCentre t k))
      target' := Subtype.ext (hs.injective (by
        show q (seg (stdSimplexHomeomorphUnitInterval.symm 1)) = _
        rw [show stdSimplexHomeomorphUnitInterval.symm 1 = simplexVertex (1 : Fin 2) from
          stdSimplexHomeomorphUnitInterval.symm_apply_eq.2
            (Subtype.ext (by simp [simplexVertex])), hend, hy]
        exact hs.simplexOf_barycenter t)) }
  have hγ : Hurewicz.pathSimplex γ = seg' := ContinuousMap.ext fun s => by
    show seg' (stdSimplexHomeomorphUnitInterval.symm ⟨s 1, _⟩) = _
    exact congrArg seg' (stdSimplexHomeomorphUnitInterval.symm_apply_eq.2 (Subtype.ext rfl))
  have hlink : f (centreEdge ((h.symm : C(X, X)).comp (hs.simplexOf t)) k) =
      L.linkingCocycle i (Hurewicz.pathSimplex (γ.map e.symm.continuous)) := by
    let z : SingularSimplex ↥(tubeCores σ)ᶜ 1 :=
      (g.exteriorHomeomorph : C(↥(L.sphereImage)ᶜ, ↥(tubeCores σ)ᶜ)).comp
        (Hurewicz.pathSimplex (γ.map e.symm.continuous))
    have hz : centreEdge ((h.symm : C(X, X)).comp (hs.simplexOf t)) k =
        (subtypeInclusion (tubeCores σ)ᶜ).comp z := ContinuousMap.ext fun s => by
      show h.symm (seg s) = (g.exteriorHomeomorph (e.symm (Hurewicz.pathSimplex γ s)) : X)
      rw [g.coe_exteriorHomeomorph, hγ, Homeomorph.symm_apply_eq, ← he, e.apply_symm_apply]
      rfl
    rw [hz, hf]
    refine congrArg (L.linkingCocycle i) (ContinuousMap.ext fun s => ?_)
    exact g.exteriorHomeomorph.symm_apply_apply _
  have hrev := hW y x γ.symm fun l => hcl _
  rw [← Path.map_symm, L.linkingCocycle_symm] at hrev
  rw [hrev, hlink]
  ring

end Canon.IsSimplicialCells

end
