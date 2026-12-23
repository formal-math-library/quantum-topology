import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CellularComplexExists
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Spider
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Subdivision.OpenCellLifts
import Canon.Other.Proofs.Manifold.Torsion.SubdivisionEuler

/-!
# Lifted cells of a subdivision

A spider of a complex extended by segments in the old cells is a spider of the subdivided Euler
structure, and the new cells lifted through the ends of its arcs lie in the old lifted cells that
carry them.
-/

noncomputable section

open Metric Set Topology

namespace Canon.CellularSubdivision

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)] (X' : CellularSubdivision X) {x : X}

/-- A point of the space, as a point of a subdivision. -/
def point (x : X) : X'.Space :=
  x

/-- A maximal abelian covering of a complex, as one of a subdivision. -/
def cover (P : MaximalAbelianCover X x) : MaximalAbelianCover X'.Space (X'.point x) :=
  P

/-- The segment in an old cell from its centre to the centre of a new cell in it. -/
def centerSegment (b : Σ n, Cell X'.Space n) :
    Path (cellCenter (X'.carrier b).1 (X'.carrier b).2) (X'.center b) :=
  cellSegment (a := X'.carrier b) (cellCenter_mem_openCell _) (X'.center_mem_carrier b)

/-- A spider followed by the segments to the centres of the new cells. -/
def refineSpider (s : EulerSpider X x) : EulerSpider X'.Space (X'.point x) where
  arc b := ((s.arc (X'.carrier b)).trans (Path.Homotopic.Quotient.mk (X'.centerSegment b)) :
    Path.Homotopic.Quotient x (X'.center b))
  sum_neg_one_pow := by
    have := Fintype.ofFinite (Σ n, Cell X n)
    have := Fintype.ofFinite (Σ n, Cell X'.Space n)
    have h := s.sum_neg_one_pow
    simp only [finsum_eq_sum_of_fintype] at h ⊢
    simpa [h] using X'.sum_cellSign_smul_carrier fun _ => (1 : ℤ)

/-- The refined spider gives the subdivided Euler structure. -/
theorem eulerStructure_refineSpider (s : EulerSpider X x) :
    (X'.refineSpider s).eulerStructure = X'.eulerEquiv s.eulerStructure := by
  have := Fintype.ofFinite (Σ n, Cell X n)
  have := Fintype.ofFinite (Σ n, Cell X'.Space n)
  refine EulerStructure.eq_of_quotient_eq_zero (EulerChain.homologyClassHom_injective ?_)
  show EulerChain.homologyClassHom
    (EulerChain.quotient (X'.refineSpider s).toEulerChain (s.toEulerChain.subdivide X')) = _
  rw [EulerChain.homologyClassHom_quotient, map_zero]
  erw [EulerSpider.chainClass_toEulerChain]
  refine ((congrArg₂ (· + ·) rfl (finsum_eq_zero_of_forall_eq_zero fun b => (congrArg _
    (EulerChain.pathClass_cellSegment_self (cellCenter_mem_openCell b))).trans
      (zsmul_zero _))).trans (add_zero _)).trans ?_
  show (∑ᶠ b : Σ n, Cell X'.Space n, cellSign b • Hurewicz.quotientClass
      ((s.arc (X'.carrier b)).trans (Path.Homotopic.Quotient.mk (X'.centerSegment b)))) -
    EulerChain.chainClass (s.toEulerChain.chain + ∑ᶠ b : Σ n, Cell X'.Space n,
      cellSign b • Hurewicz.chain (Hurewicz.pathSimplex
        (EulerChain.carrierSegment X' s.toEulerChain b))) = 0
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_add, map_sum,
    EulerSpider.chainClass_toEulerChain, finsum_eq_sum_of_fintype]
  simp only [map_zsmul, EulerChain.chainClass_pathSimplex, Hurewicz.quotientClass_trans, zsmul_add,
    Finset.sum_add_distrib]
  rw [← X'.sum_cellSign_smul_carrier fun a => Hurewicz.quotientClass (s.arc a), sub_eq_zero]
  rfl

variable {P : MaximalAbelianCover X x}

/-- The range of the lift of an old cell in a cellular complex. -/
def liftRange (K : CellularChainComplex P) (a : Σ n, Cell X n) : Set P.Total :=
  range (K.lift a.1 ((K.order a.1).symm a.2)).map

/-- The new cells lifted through the ends of the refined arcs make a complex, whose lifted cells
lie in the old ones. -/
theorem exists_refinedComplex (K : CellularChainComplex P) (s : EulerSpider X x)
    (x₀ : P.proj ⁻¹' {x})
    (hc : ∀ i j, (K.lift i j).center
      = P.isQuotientCoveringMap.isCoveringMap.monodromy (s.arc ⟨i, K.order i j⟩) x₀) :
    ∃ K' : CellularChainComplex (X'.cover P),
      (∀ i j, (K'.lift i j).center = (X'.cover P).isQuotientCoveringMap.isCoveringMap.monodromy
        ((X'.refineSpider s).arc ⟨i, K'.order i j⟩) x₀) ∧
      ∀ i j, range (K'.lift i j).map ⊆ liftRange (X := X)
        (P := P) K (X'.carrier ⟨i, K'.order i j⟩) := by
  obtain ⟨K', hK'⟩ := CellularChainComplex.exists_center_eq (X'.cover P) fun i b =>
    (X'.cover P).isQuotientCoveringMap.isCoveringMap.monodromy
      ((X'.refineSpider s).arc ⟨i, b⟩) x₀
  refine ⟨K', hK', fun i j => ?_⟩
  generalize hb : (⟨i, K'.order i j⟩ : Σ n, Cell X'.Space n) = b
  generalize ha : X'.carrier b = a
  obtain ⟨n, a⟩ := a
  obtain ⟨k, rfl⟩ := (K.order n).surjective a
  have hk : (K.order n).symm (K.order n k) = k := Equiv.symm_apply_apply _ _
  show _ ⊆ range (K.lift n ((K.order n).symm (K.order n k))).map
  rw [hk]
  refine (K.lift n k).mem_range_of_proj_mem (K'.lift i j).map (fun v hv => ?_) ?_
  · have h := X'.openCell_subset ⟨i, K'.order i j⟩ (a := cellMap i (K'.order i j) v)
      ⟨v, mem_ball_zero_iff.2 hv, rfl⟩
    rw [hb, ha] at h
    exact Eq.mpr (congrArg (· ∈ _) ((K'.lift i j).proj_map v)) h
  · subst hb
    show (K'.lift i j).center ∈ _
    rw [hK']
    have key : ∀ (c : Σ m, Cell X m) (hcar : c = ⟨n, K.order n k⟩) (q : X)
        (hq : q ∈ RelCWComplex.openCell c.1 c.2),
        (P.isQuotientCoveringMap.isCoveringMap.monodromy ((s.arc c).trans
          (Path.Homotopic.Quotient.mk (cellSegment (cellCenter_mem_openCell c) hq))) x₀ :
            P.Total) ∈ range (K.lift n k).map := by
      rintro _ rfl q hq
      erw [P.isQuotientCoveringMap.isCoveringMap.monodromy_trans_apply]
      have he : ((P.isQuotientCoveringMap.isCoveringMap.monodromy
          (s.arc ⟨n, K.order n k⟩) x₀) : P.Total) ∈ range (K.lift n k).map :=
        ⟨_, hc n k⟩
      rw [(K.lift n k).monodromy_cellSegment (cellCenter_mem_openCell ⟨n, K.order n k⟩) hq he]
      exact ⟨_, rfl⟩
    exact key _ ha _ (X'.center_mem_carrier _)

end Canon.CellularSubdivision
