import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KernelCocycle
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreEdgeSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.EdgeDirection
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.EdgePotential
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SimplicialFundamentalCycle

/-!
# The surfaces bounded by the cores of a surgery

A homeomorphism carries the new cores of a surgery onto full subcomplexes of simplicial cells that
hold no triangle. The linking cocycle of a component, read on the halves of the dual edges pulled
back to the surgery, weights the triangles. This surface has boundary only on the cores, where it
runs the linking numbers times, and for a vector in the kernel of the linking matrix the
combination of the surfaces is the cap product of a cocycle with the fundamental cycle, up to a
boundary.

## Main results

* `Canon.IsSimplicialCells.sum_cellIncidence_mul`
* `Canon.IsSimplicialCells.edgeCoefficient_linking_eq_zero`
* `Canon.IsSimplicialCells.edgeCoefficient_linking_core`
* `Canon.IsSimplicialCells.exists_sum_linking_eq_capOne`
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff Matrix

namespace Canon

open SolidTorus (coverManifoldOrientation)

/-- A positive point of the barycentre of a face, seen in the simplex. -/
theorem centreEdge_pos {n : ℕ} (k : Fin (n + 2)) (s : ClosedSimplex 1) (i : Fin (n + 1)) :
    0 < affineSimplex ![facetBarycentre k, stdSimplex.barycenter] s (k.succAbove i) := by
  have hb : ∀ {r : ℕ} (l : Fin (r + 1)), (0 : ℝ) < (stdSimplex.barycenter : ClosedSimplex r) l :=
    simplexBarycenter_pos
  have hf : 0 < facetBarycentre k (k.succAbove i) := by
    show 0 < affineSimplex (simplexVertex ∘ k.succAbove) stdSimplex.barycenter (k.succAbove i)
    rw [affineSimplex_apply, Finset.sum_eq_single i]
    · simpa [simplexVertex] using hb i
    · intro j _ hj
      simp [simplexVertex, hj.symm]
    · simp
  rw [affineSimplex_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases (s.2.1 0).eq_or_lt with h0 | h0
  · have h0' : s 0 = 0 := h0.symm
    have h1 : s 1 = 1 := by
      linarith [(Fin.sum_univ_two _).symm.trans (stdSimplex.sum_eq_one s)]
    rw [h0', h1]
    simpa using hb _
  · exact add_pos_of_pos_of_nonneg (mul_pos h0 hf) (mul_nonneg (s.2.1 1) (hb _).le)

namespace IsSimplicialCells

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  {V : Type} [Fintype V] [LinearOrder V] {q : X → V → ℝ} {face : ∀ n, Cell X n → Finset V}

/-- The boundary of weighted triangles, in the oriented cells. -/
theorem sum_cellIncidence_mul [RelCWComplex.Finite (univ : Set X)] [Fintype (Cell X 2)]
    [DecidableEq (Cell X 1)] (hs : IsSimplicialCells q face) {m : ∀ n, Cell X n → ℤˣ}
    (hm : ∀ n (a : Cell X (n + 1)) (b : Cell X n), cellIncidence a b =
      (m n b : ℤ) * (m (n + 1) a : ℤ) * simplexIncidence (face n b) (face (n + 1) a))
    (S : Cell X 2 → ℤ) (e : Cell X 1) :
    ∑ F, cellIncidence F e * (S F * m 2 F) = m 1 e * edgeCoefficient hs.facet S e := by
  rw [edgeCoefficient, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F _ => ?_
  have hI : simplexIncidence (face 1 e) (face 2 F) =
      ∑ j : Fin 3, if hs.facet F j = e then (-1) ^ (j : ℕ) else 0 := by
    rw [simplexIncidence_eq_sum (hs.card_face 2 F)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hs.face_facet]
    refine if_congr ⟨fun hj => ?_, fun hj => hj ▸ rfl⟩ rfl rfl
    exact eq_of_heq (Sigma.mk.inj_iff.1
      (hs.face_injective (a₁ := ⟨1, hs.facet F j⟩) (a₂ := ⟨1, e⟩) hj)).2
  rw [hm, hI, show ∀ a b c d : ℤ, a * b * c * (d * b) = b * b * (a * (d * c)) from
    fun _ _ _ _ => by ring, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

variable {M : Type} [TopologicalSpace M] [T2Space M] [CWComplex (univ : Set M)]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {q : M → V → ℝ} {face : ∀ n, Cell M n → Finset V} (hs : IsSimplicialCells q face)
  {o : ManifoldOrientation (𝓡 3) M} {L : SpatialFramedLink}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} (g : L.toLink.IsSurgeryGluing o τ ψ σ) (h : M ≃ₜ M)
  {Q : Fin L.numComponents → Finset V}

omit [T2Space M] [CWComplex (univ : Set M)] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [LinearOrder V] in
/-- A point with a positive coordinate off each set of vertices comes from off the cores. -/
theorem symm_notMem_tubeCores
    (hQ : ∀ i, h '' range (fun t => σ i (t, 0)) = q ⁻¹' closedSimplex (Q i)) {p : M}
    (hp : ∀ i, ∃ x ∉ Q i, 0 < q p x) : h.symm p ∉ tubeCores σ := fun hmem => by
  obtain ⟨i, t, ht⟩ := mem_iUnion.1 hmem
  obtain ⟨x, hx, hpx⟩ := hp i
  have hin : p ∈ q ⁻¹' closedSimplex (Q i) := by
    rw [← hQ]
    exact ⟨σ i (t, 0), ⟨t, rfl⟩, by rw [show σ i (t, 0) = h.symm p from ht, h.apply_symm_apply]⟩
  exact hpx.ne' (hin.2 x hx)

variable (hQ : ∀ i, h '' range (fun t => σ i (t, 0)) = q ⁻¹' closedSimplex (Q i))
  [Fintype (Cell M 2)] [Fintype (Cell M 3)] [DecidableEq (Cell M 2)] [DecidableEq (Cell M 1)]
  {n : Cell M 3 → ℤ}
  (hcyc : ∀ F, ∑ t, ∑ k : Fin 4, (if hs.facet t k = F then (-1) ^ (k : ℕ) * n t else 0) = 0)

include hs hQ hcyc

/-- At an edge in no core the surface has no boundary. -/
theorem edgeCoefficient_linking_eq_zero {e : Cell M 1} (he : ∀ i, ¬ face 1 e ⊆ Q i)
    {b : Fin L.numComponents} {f : SingularSimplex M 1 → ℤ}
    (hf : ∀ s, f ((subtypeInclusion (tubeCores σ)ᶜ).comp s) = g.coresLinkingCocycle b s) :
    edgeCoefficient hs.facet (faceCoefficient n hs.facet fun t k =>
      f (centreEdge ((h.symm : C(M, M)).comp (hs.simplexOf t)) k)) e = 0 := by
  obtain ⟨u, hu, huP, -⟩ := hs.exists_edgePosition e
  refine edgeCoefficient_eq_zero_of_notMem (φ := hs.facet) (φ' := hs.facet)
    (σ := fun t => (h.symm : C(M, M)).comp (hs.simplexOf t))
    (ρ := fun F => (h.symm : C(M, M)).comp (hs.simplexOf F)) ?_ hcyc
    (fun t => hs.sum_facet_facet_eq_zero t e) hu (K := tubeCores σ)
    (fun w hw => g.evalChain_boundary_eq_zero hf hw) ?_
  · intro t k
    exact congrArg (ContinuousMap.comp (h.symm : C(M, M))) (hs.face_simplexOf t k)
  · intro t k j z hj hz
    refine symm_notMem_tubeCores h hQ fun i => ?_
    obtain ⟨x, hx, hxQ⟩ := Finset.not_subset.1 (he i)
    obtain ⟨l, rfl⟩ : x ∈ range ((face 1 e).orderEmbOfFin (hs.card_face 1 e)) := by
      rwa [Finset.range_orderEmbOfFin]
    refine ⟨_, hxQ, ?_⟩
    rw [← (hs.facet_facet_eq_iff t k j e).1 hj, comp_apply,
      hu t k j hj, hs.simplexOf_apply, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    exact (hz l).trans_le (Finset.single_le_sum (f := fun i => z i) (fun i _ => z.2.1 i) (by simp))

variable (hQ₂ : ∀ i (F : Cell M 2), ¬ face 2 F ⊆ Q i)
include hQ₂

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [DecidableEq (Cell M 1)]
  [Fintype (Cell M 2)] hcyc [Fintype (Cell M 3)]
  [DecidableEq (Cell M 2)] in
/-- A point of a tetrahedron positive on a triangle comes from off the cores. -/
theorem symm_simplexOf_notMem {t : Cell M 3} {k : Fin 4} {z : ClosedSimplex 3}
    (hz : ∀ i, 0 < z (k.succAbove i)) : h.symm (hs.simplexOf t z) ∉ tubeCores σ :=
  symm_notMem_tubeCores h hQ fun i => hs.exists_pos_of_facet_not_subset (hQ₂ i _) hz

/-- At an edge in a new core of a positive tube the surface runs back the linking number times,
with the sign of the direction of the edge along the core. -/
theorem edgeCoefficient_linking_core (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    {a b : Fin L.numComponents}
    (hp : ∀ p, PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) (τ a) p)
    (hfund : IsFundamentalCycle o (∑ t, n t •
      SingularSimplex.toChain ((h.symm : C(M, M)).comp (hs.simplexOf t))))
    {f : SingularSimplex M 1 → ℤ}
    (hf : ∀ s, f ((subtypeInclusion (tubeCores σ)ᶜ).comp s) = g.coresLinkingCocycle b s)
    {e : Cell M 1} (θ : C(ClosedSimplex 1, ℝ)) (hθ : Injective θ)
    (hθe : ∀ P, h (σ a (θ P, 0)) = hs.simplexOf e P) :
    edgeCoefficient hs.facet (faceCoefficient n hs.facet fun t k =>
      f (centreEdge ((h.symm : C(M, M)).comp (hs.simplexOf t)) k)) e =
      -((if θ (simplexVertex 0) < θ (simplexVertex 1) then 1 else -1) * L.linkingMatrix a b) := by
  obtain ⟨u, hu, huP, hute⟩ := hs.exists_edgePosition e
  refine g.edgeCoefficient_core hτ (a := a) (φ := hs.facet) (φ' := hs.facet)
    (s := fun t => (h.symm : C(M, M)).comp (hs.simplexOf t))
    (ρ := fun F => (h.symm : C(M, M)).comp (hs.simplexOf F)) hp
    (fun t k => congrArg (ContinuousMap.comp (h.symm : C(M, M))) (hs.face_simplexOf t k)) hcyc
    (fun t => hs.sum_facet_facet_eq_zero t e) hu hfund ?_ hf θ hθ ?_
    (te := stdSimplex.barycenter) simplexBarycenter_pos ?_
  · intro t k j z _ hz
    exact hs.symm_simplexOf_notMem h hQ hQ₂ hz
  · intro t k j P hj
    show h.symm _ = _
    rw [huP t k j P hj, ← hθe, h.symm_apply_apply]
  · intro t z hz
    refine hute _ simplexBarycenter_pos t z ?_
    rw [← hθe, ← hz]
    exact (h.apply_symm_apply _).symm

omit [DecidableEq (Cell M 1)] in
/-- For a vector in the kernel the combination of the surfaces is the cap product of the cocycle
it gives, carried along, with the cycle, up to a boundary. -/
theorem exists_sum_linking_eq_capOne
    {f : Fin L.numComponents → SingularSimplex M 1 → ℤ}
    (hf : ∀ b s, f b ((subtypeInclusion (tubeCores σ)ᶜ).comp s) = g.coresLinkingCocycle b s)
    {x : Fin L.numComponents → ℤ} {fK : SingularSimplex M 1 → ℤ} {P : ↥(tubeCores σ)ᶜ → ℤ}
    (hfK : ∀ w, evalChain fK (singularBoundary M 1 w) = 0)
    (hK : ∀ s, fK ((subtypeInclusion (tubeCores σ)ᶜ).comp s) =
      ∑ b, x b * g.coresLinkingCocycle b s + (P (s (simplexVertex 1)) - P (s (simplexVertex 0)))) :
    ∃ w, ∑ F, (∑ b, x b * faceCoefficient n hs.facet (fun t k =>
        f b (centreEdge ((h.symm : C(M, M)).comp (hs.simplexOf t)) k)) F) •
          (hs.simplexOf F).toChain =
      capOne (fun s => fK ((h.symm : C(M, M)).comp s)) 2 (∑ t, n t • (hs.simplexOf t).toChain) +
        singularBoundary M 2 w := by
  classical
  let P' : M → ℤ := fun p => if hp : h.symm p ∈ (tubeCores σ)ᶜ then P ⟨_, hp⟩ else 0
  have hcoc : ∀ w, evalChain (fun s => fK ((h.symm : C(M, M)).comp s))
      (singularBoundary M 1 w) = 0 := fun w => by
    have key : evalChain (fun s => fK ((h.symm : C(M, M)).comp s)) =
        (evalChain fK).comp (pushChain (h.symm : C(M, M)) 1) :=
      singularChains_addHom_ext fun s => by simp [evalChain_toChain, pushChain_toChain]
    rw [key, AddMonoidHom.comp_apply, pushChain_singularBoundary, hfK]
  obtain ⟨w, hw⟩ := sum_faceCoefficient_eq_capOne (φ := hs.facet) hcoc hs.face_simplexOf hcyc
    (fun t => -P' (hs.simplexOf t stdSimplex.barycenter))
    (fun F => -P' (hs.simplexOf F stdSimplex.barycenter))
  refine ⟨w, Eq.trans (Finset.sum_congr rfl fun F _ => ?_) hw⟩
  rw [← faceCoefficient_sum]
  refine congrArg (fun a => faceCoefficient n hs.facet a F • (hs.simplexOf F).toChain)
    (funext fun t => funext fun k => ?_)
  set c := centreEdge ((h.symm : C(M, M)).comp (hs.simplexOf t)) k with hc
  have hmem : ∀ s, c s ∈ (tubeCores σ)ᶜ := fun s =>
    hs.symm_simplexOf_notMem h hQ hQ₂ (centreEdge_pos k s)
  let c' : SingularSimplex ↥(tubeCores σ)ᶜ 1 := ⟨fun s => ⟨c s, hmem s⟩,
    c.continuous.subtype_mk hmem⟩
  have e : c = (subtypeInclusion (tubeCores σ)ᶜ).comp c' := rfl
  have hP : ∀ (s : ClosedSimplex 1) (p : M), c s = h.symm p → P (c' s) = P' p := fun s p hsp => by
    show P _ = dite _ _ _
    rw [dif_pos (hsp ▸ hmem s : h.symm p ∈ (tubeCores σ)ᶜ)]
    exact congrArg P (Subtype.ext hsp)
  have h1 : P (c' (simplexVertex 1)) = P' (hs.simplexOf t stdSimplex.barycenter) := hP _ _ (by
    show h.symm (hs.simplexOf t (affineSimplex _ (simplexVertex 1))) = _
    rw [affineSimplex_vertex]
    rfl)
  have h0 : P (c' (simplexVertex 0)) =
      P' (hs.simplexOf (hs.facet t k) stdSimplex.barycenter) := hP _ _ (by
    show h.symm (hs.simplexOf t (affineSimplex _ (simplexVertex 0))) = _
    rw [affineSimplex_vertex, ← hs.face_simplexOf t k]
    show h.symm (hs.simplexOf t (facetBarycentre k)) =
      h.symm (hs.simplexOf t (stdSimplex.map k.succAbove stdSimplex.barycenter))
    rw [map_eq_affineSimplex]
    rfl)
  have h2 := hK c'
  rw [← e, h1, h0] at h2
  show ∑ b, x b * f b c = fK c + _ - _
  rw [h2, Finset.sum_congr rfl fun b _ => show x b * f b c = x b * g.coresLinkingCocycle b c' by
    rw [e, hf]]
  ring

end IsSimplicialCells

end Canon

end
