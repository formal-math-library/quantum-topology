import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ChangeOfBases
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.DifferentialUniqueness

/-!
# Complexes with the same lifted cells

Two cellular complexes of one covering whose lifts have the same centres differ by a permutation
and signs of the cells, and so do their differentials.
-/

noncomputable section

namespace Canon

open AlgebraicTopology CategoryTheory Topology Metric

variable {X : Type} [TopologicalSpace X] [CWComplex (Set.univ : Set X)] {x : X}
  {P : MaximalAbelianCover X x} {n : ℕ}

theorem CellLift.eq_of_center_eq {a : Cell X n} {L L' : CellLift P n a}
    (h : L.center = L'.center) : L = L' := by
  have : PreconnectedSpace (closedBall (0 : Fin n → ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  have hmap := P.isQuotientCoveringMap.isCoveringMap.eq_of_comp_eq L.map.continuous
    L'.map.continuous (funext fun v => (L.proj_map v).trans (L'.proj_map v).symm) _ h
  obtain ⟨m, hm⟩ := L
  obtain ⟨m', hm'⟩ := L'
  obtain rfl : m = m' := DFunLike.coe_injective hmap
  rfl

theorem CellLift.simplex_eq_and_cellChain_eq {a b : Cell X n} (hab : a = b) {L : CellLift P n a}
    {L' : CellLift P n b} (h : L.center = L'.center) :
    L.simplex = L'.simplex ∧ P.cellChain L = P.cellChain L' := by
  subst hab
  obtain rfl := eq_of_center_eq h
  exact ⟨rfl, rfl⟩

variable [T2Space X]

namespace CellularChainComplex

variable (K K' : CellularChainComplex P)

/-- The bijection of indices that matches the cells of two cellular complexes. -/
def indexEquiv (i : ℕ) : Fin (K.complex.rank i) ≃ Fin (K'.complex.rank i) :=
  (K.order i).trans (K'.order i).symm

/-- The signs that match the orientations of the cells of two cellular complexes. -/
def indexSign (i : ℕ) (k : Fin (K.complex.rank i)) : ℤˣ :=
  K'.orientation i (K.indexEquiv K' i k) * K.orientation i k

theorem order_indexEquiv (i : ℕ) (k : Fin (K.complex.rank i)) :
    K'.order i (K.indexEquiv K' i k) = K.order i k :=
  Equiv.apply_symm_apply _ _

theorem indexSign_mul_orientation (i : ℕ) (k : Fin (K.complex.rank i)) :
    K.indexSign K' i k * K'.orientation i (K.indexEquiv K' i k) = K.orientation i k := by
  rw [indexSign, mul_comm, ← mul_assoc, Int.units_mul_self, one_mul]

/-- Complexes with lifts of the same centres have differentials that differ by the permutation and
the signs of their cells. -/
theorem differential_indexEquiv [RelCWComplex.Finite (Set.univ : Set X)]
    (h : ∀ i k, (K'.lift i (K.indexEquiv K' i k)).center = (K.lift i k).center) (i : ℕ)
    (k : Fin (K.complex.rank i)) (j : Fin (K.complex.rank (i + 1))) :
    K'.complex.differential i (K.indexEquiv K' i k) (K.indexEquiv K' (i + 1) j)
      = ((K.indexSign K' i k * K.indexSign K' (i + 1) j : ℤˣ) : ℤ) •
          K.complex.differential i k j := by
  classical
  obtain ⟨w, hw, hK⟩ := K.differential_spec i j
  obtain ⟨w', hw', hK'⟩ := K'.differential_spec i (K.indexEquiv K' (i + 1) j)
  have hL := fun i k => CellLift.simplex_eq_and_cellChain_eq (K.order_indexEquiv K' i k) (h i k)
  let c : Fin (K.complex.rank i) → MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) :=
    fun k => (K'.orientation i (K.indexEquiv K' i k) : ℤ) •
        K'.complex.differential i (K.indexEquiv K' i k) (K.indexEquiv K' (i + 1) j)
      - ((K.indexSign K' (i + 1) j : ℤ) * K.orientation i k) • K.complex.differential i k j
  have hcc : ∀ k, P.cellChain (K.lift i k) (c k)
      = (K'.orientation i (K.indexEquiv K' i k) : ℤ) •
          P.cellChain (K.lift i k)
            (K'.complex.differential i (K.indexEquiv K' i k) (K.indexEquiv K' (i + 1) j))
        - ((K.indexSign K' (i + 1) j : ℤ) * K.orientation i k) •
          P.cellChain (K.lift i k) (K.complex.differential i k j) := fun k => by
    rw [MaximalAbelianCover.cellChain_sub]
    congr 1 <;> exact map_zsmul (MaximalAbelianCover.cellChainHom P (K.lift i k)) _ _
  have hc : c = 0 := by
    refine MaximalAbelianCover.eq_zero_of_sum_cellChain P (K.order i).injective (K.lift i) c
      (w := (K.indexSign K' (i + 1) j : ℤ) • w - w')
      (sub_mem (zsmul_mem hw _) hw') ?_
    convert sub_mem (zsmul_mem hK (K.indexSign K' (i + 1) j : ℤ)) hK' using 1
    rw [(hL (i + 1) j).1, ← (K.indexEquiv K' i).sum_comp (fun l =>
      (K'.orientation i l : ℤ) • P.cellChain (K'.lift i l)
        (K'.complex.differential i l (K.indexEquiv K' (i + 1) j)))]
    simp only [hcc, (hL i _).2, Finset.sum_sub_distrib, mul_smul, map_sub,
      map_zsmul, zsmul_sub]
    have ho : (K.indexSign K' (i + 1) j : ℤ) * K.orientation (i + 1) j
        = K'.orientation (i + 1) (K.indexEquiv K' (i + 1) j) := by
      rw [indexSign, ← Units.val_mul, mul_assoc, Int.units_mul_self, mul_one]
    rw [← ho, mul_smul]
    have hsum : ∀ (a : ℤ) (g : Fin (K.complex.rank i) → (singularChainsOver ℤ P.Total).X i),
        a • ∑ k, g k = ∑ k, a • g k := fun a g => map_sum (zsmulAddGroupHom a) g _
    rw [hsum]
    abel
  have hk := congrFun hc k
  simp only [c, Pi.zero_apply, sub_eq_zero] at hk
  have := congrArg ((K'.orientation i (K.indexEquiv K' i k) : ℤ) • ·) hk
  simp only [smul_smul, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    one_smul] at this
  rw [this]
  congr 2
  apply Units.ext
  simp only [indexSign, Units.val_mul]
  ring

/-- A real chain and its image under the permutation and signs are the same singular chain. -/
theorem realChain_monomialEquiv (i : ℕ) (v : Fin (K.complex.rank i) → ℝ) :
    K'.realChain i (BasedChainComplex.monomialEquiv (C := K.realComplex) (D := K'.realComplex)
      (K.indexEquiv K') (K.indexSign K') i v) = K.realChain i v := by
  simp only [realChain]
  refine ((K.indexEquiv K' i).sum_comp _).symm.trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [order_indexEquiv]
  erw [BasedChainComplex.monomialEquiv_apply]
  erw [Equiv.symm_apply_apply]
  rw [← K.indexSign_mul_orientation K' i k, Units.val_mul]
  push_cast
  congr 1
  ring

theorem represents_monomialEquiv_iff (i : ℕ) (v : Fin (K.complex.rank i) → ℝ)
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℝ) i).obj (ModuleCat.of ℝ ℝ)).obj
      (TopCat.of X)) :
    K'.Represents i (BasedChainComplex.monomialEquiv (C := K.realComplex) (D := K'.realComplex)
      (K.indexEquiv K') (K.indexSign K') i v) c ↔ K.Represents i v c := by
  simp only [Represents]
  rw [realChain_monomialEquiv]

end CellularChainComplex

end Canon

end
