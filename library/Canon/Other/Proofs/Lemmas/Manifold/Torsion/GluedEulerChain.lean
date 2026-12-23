import Canon.Other.Proofs.Lemmas.Manifold.Torsion.GluedSpider

/-!
# The Euler chain of a spider glued along edges

Let a spider be glued along edges, each at its own tail. Then the arcs of the tails cancel against
those of the edges: the signed arcs of the other cells form a chain bounded by their centres, and
that chain less the halves of the edges at the tails is an Euler chain of the structure of the
spider.

## Main results

* `Canon.EulerSpider.sum_cellSign_eq_zero_of_tails`
* `Canon.EulerSpider.exists_eulerChain_of_isGlued`
-/

noncomputable section

open Set Topology Function

namespace Canon.EulerSpider

variable {X : Type} [TopologicalSpace X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)] {x : X} {ι : Type*} [Fintype ι]
  {edge : ι → Cell X 1} {tail : ι → Cell X 0} {p : (Σ n, Cell X n) → Prop} [Fintype (Subtype p)]

omit [RelCWComplex.Finite (univ : Set X)] in
/-- A sum over the cells, when all cells out of `p` are tails and edges in pairs. -/
theorem sum_eq_sum_subtype_add [Fintype (Σ n, Cell X n)] (he : Injective edge)
    (htail : Injective tail) (hp : ∀ a, ¬ p a ↔ ∃ j, a = ⟨0, tail j⟩ ∨ a = ⟨1, edge j⟩)
    {G : Type*} [AddCommGroup G] (f : (Σ n, Cell X n) → G) :
    ∑ a, f a = (∑ a : Subtype p, f a.1) + ∑ j, (f ⟨0, tail j⟩ + f ⟨1, edge j⟩) := by
  classical
  let g : ι ⊕ ι → Σ n, Cell X n := Sum.elim (fun j => ⟨0, tail j⟩) fun j => ⟨1, edge j⟩
  have hg : Injective g := Injective.sumElim (sigma_mk_injective.comp htail)
    (sigma_mk_injective.comp he) fun i j h => Nat.zero_ne_one (congrArg Sigma.fst h)
  rw [← Finset.sum_subtype (Finset.univ.filter p) (by simp) f,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ p f, add_right_inj,
    Finset.sum_add_distrib]
  refine Eq.trans ?_ (Fintype.sum_sum_type fun j => f (g j))
  have : Finset.univ.filter (fun a => ¬ p a) = Finset.univ.image g := by
    ext a
    simp [g, hp, Sum.exists, eq_comm, exists_or]
  rw [this, Finset.sum_image hg.injOn]

/-- The cells that are neither tails nor edges count to zero with their signs. -/
theorem sum_cellSign_eq_zero_of_tails (s : EulerSpider X x) (he : Injective edge)
    (htail : Injective tail)
    (hp : ∀ a, ¬ p a ↔ ∃ j, a = ⟨0, tail j⟩ ∨ a = ⟨1, edge j⟩) :
    ∑ a : Subtype p, cellSign a.1 = 0 := by
  have := Fintype.ofFinite (Σ n, Cell X n)
  have h := s.sum_neg_one_pow
  rw [finsum_eq_sum_of_fintype, sum_eq_sum_subtype_add he htail hp] at h
  simpa [cellSign] using h

/-- Along a spider glued at the tails, the chain of the arcs of the other cells less the halves of
the edges at the tails is an Euler chain of its structure at the centres, and the chain of the
arcs is bounded by the signed centres of these cells. -/
theorem exists_eulerChain_of_isGlued (s : EulerSpider X x) (he : Injective edge)
    (htail : Injective tail) (u : ι → ℤˣ)
    (hg : ∀ j, ∃ h : cellMap 1 (edge j) (cubeEnd (u j)) = cellCenter 0 (tail j), s.IsGlued h)
    (hp : ∀ a, ¬ p a ↔ ∃ j, a = ⟨0, tail j⟩ ∨ a = ⟨1, edge j⟩)
    (q : ∀ a : Subtype p, Path x (cellCenter a.1.1 a.1.2))
    (hq : ∀ a, Path.Homotopic.Quotient.mk (q a) = s.arc a.1) :
    singularBoundary X 0
        (∑ a : Subtype p, cellSign a.1 • Hurewicz.chain (Hurewicz.pathSimplex (q a))) =
      ∑ a : Subtype p, cellSign a.1 • Hurewicz.pointChain (cellCenter a.1.1 a.1.2) ∧
    ∃ E₀ : EulerChain X, EulerStructure.mk E₀ = s.eulerStructure ∧
      (∀ a, E₀.point a = cellCenter a.1 a.2) ∧
      E₀.chain + ∑ j, Hurewicz.chain (Hurewicz.pathSimplex (halfEdge (edge j) (u j))) =
        ∑ a : Subtype p, cellSign a.1 • Hurewicz.chain (Hurewicz.pathSimplex (q a)) := by
  have := Fintype.ofFinite (Σ n, Cell X n)
  set ξ : singularChains X 1 :=
    ∑ a : Subtype p, cellSign a.1 • Hurewicz.chain (Hurewicz.pathSimplex (q a))
  have hξ : singularBoundary X 0 ξ =
      ∑ a : Subtype p, cellSign a.1 • Hurewicz.pointChain (cellCenter a.1.1 a.1.2) := by
    simp only [ξ, map_sum, map_zsmul, EulerChain.singularBoundary_pathSimplex, zsmul_sub,
      Finset.sum_sub_distrib]
    rw [sub_eq_self]
    exact (map_sum (zmultiplesHom _ (Hurewicz.pointChain x)) _ _).symm.trans
      ((congrArg _ (s.sum_cellSign_eq_zero_of_tails he htail hp)).trans (map_zero _))
  choose ht hgl using hg
  let E₀ : EulerChain X :=
    { chain := ξ - ∑ j, Hurewicz.chain (Hurewicz.pathSimplex (halfEdge (edge j) (u j)))
      point := fun a => cellCenter a.1 a.2
      point_mem := cellCenter_mem_openCell
      boundary_eq := by
        rw [finsum_eq_sum_of_fintype, sum_eq_sum_subtype_add he htail hp, map_sub, hξ, map_sum]
        simp only [EulerChain.singularBoundary_pathSimplex, ht, cellSign, pow_zero, pow_one,
          one_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          neg_one_zsmul, Finset.sum_neg_distrib]
        abel }
  refine ⟨hξ, E₀, Quotient.sound ?_, fun a => rfl, sub_add_cancel _ _⟩
  show EulerChain.quotient E₀ s.toEulerChain = 0
  refine EulerChain.homologyClassHom_injective ?_
  rw [EulerChain.homologyClassHom_quotient, chainClass_toEulerChain, map_zero,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have hz : ∀ a : Σ n, Cell X n, cellSign a • Hurewicz.pathClass
      (cellSegment (E₀.point_mem a) (s.toEulerChain.point_mem a)) = 0 := fun a =>
    (congrArg _ (EulerChain.pathClass_cellSegment_self (cellCenter_mem_openCell a))).trans
      (zsmul_zero _)
  rw [Finset.sum_eq_zero fun a _ => hz a, add_zero, sub_eq_zero,
    sum_eq_sum_subtype_add he htail hp]
  simp only [E₀, ξ, map_sub, map_sum, map_zsmul, EulerChain.chainClass_pathSimplex]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => ?_) (Finset.sum_congr rfl fun j _ => ?_)
  · rw [← hq a]
    rfl
  · have hj : Hurewicz.quotientClass (s.arc ⟨1, edge j⟩) =
        Hurewicz.quotientClass (s.arc ⟨0, tail j⟩) +
          Hurewicz.pathClass (halfEdge (edge j) (u j)) := by
      rw [hgl j, Hurewicz.quotientClass_trans]
      rfl
    simp [cellSign, hj]

end Canon.EulerSpider

end
