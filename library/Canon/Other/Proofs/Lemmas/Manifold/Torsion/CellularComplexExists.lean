import Canon.Other.Proofs.Lemmas.Manifold.Torsion.DifferentialUniqueness
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.CellularChains

/-!
# Existence of the cellular complex of a maximal abelian covering

For any choice of points over the centres of the cells of a finite CW complex, the cells lifted
through these points carry a cellular chain complex: the boundary of a lifted cell is a
combination of translated lifted cells of one dimension less, and two successive differentials
compose to zero because these combinations are unique.
-/

noncomputable section

namespace Canon

open Topology Metric Set

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] {x : X}
  (P : MaximalAbelianCover X x) {n : ℕ}

namespace MaximalAbelianCover

omit [T2Space X] in
/-- A cell lifts through every point over its centre. -/
theorem exists_cellLift_center {a : Cell X n} (e : P.proj ⁻¹' {cellCenter n a}) :
    ∃ L : CellLift P n a, L.center = e := by
  obtain ⟨⟨a', L, hL⟩, h, hc⟩ :=
    exists_cellMapLift_center P.isQuotientCoveringMap.isCoveringMap a e.2
  dsimp only at h
  subst h
  exact ⟨⟨L, hL⟩, hc⟩

omit [T2Space X] [CWComplex (univ : Set X)] in
/-- A chain lying in a subset is supported in it. -/
theorem mem_chainsSupportedIn_of_mem_chainsWithin {A : Set P.Total}
    {c : singularChains P.Total n} (hc : c ∈ chainsWithin A n) :
    c ∈ chainsSupportedIn ℤ n A :=
  chainsOf_le (H := (chainsSupportedIn ℤ n A).toAddSubgroup)
    (fun _ hσ ↦ SingularChainsOver.simplexChain_mem hσ) hc

/-- The chain of a combination of lifted cells, as an additive map of the coefficients. -/
def sumCellChainHom {r : ℕ} {e : Fin r → Cell X n} (L : ∀ k, CellLift P n (e k)) :
    (Fin r → MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))) →+
      (singularChainsOver ℤ P.Total).X n where
  toFun c := ∑ k, P.cellChain (L k) (c k)
  map_zero' := Finset.sum_eq_zero fun k _ ↦ cellChain_zero P (L k)
  map_add' c d := by simp only [Pi.add_apply, cellChain_add, Finset.sum_add_distrib]

/-- A chain over the skeleton with boundary over the skeleton below is a combination of translates
of given lifted cells, up to a boundary and a chain over the skeleton below. -/
theorem exists_sub_sum_cellChain_mem [RelCWComplex.Finite (univ : Set X)] {r : ℕ}
    {e : Fin r → Cell X n} (he : Function.Surjective e) (L : ∀ k, CellLift P n (e k))
    {z : (singularChainsOver ℤ P.Total).X n}
    (hz : toIntChain z ∈ chainsWithin (P.skeletonPreimage (n + 1)) n)
    (hd : (singularChainComplex P.Total).d n (n - 1) (toIntChain z) ∈
      chainsWithin (P.skeletonPreimage n) (n - 1)) :
    ∃ c : Fin r → MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)),
      ∃ w ∈ chainsSupportedIn ℤ (n + 1) (P.skeletonPreimage (n + 1)),
        z - ∑ k, P.cellChain (L k) (c k) - ((singularChainsOver ℤ P.Total).d (n + 1) n).hom w ∈
          chainsSupportedIn ℤ n (P.skeletonPreimage n) := by
  classical
  have hp := P.isQuotientCoveringMap.isCoveringMap
  obtain ⟨s, m, w, hw, h⟩ := exists_sub_sum_cellMapLift_mem hp hz hd
  have hmem : (∑ q ∈ s, m q • simplexChain ℤ (q.2.1.comp (simplexToCube n))) ∈
      (sumCellChainHom P L).range := by
    refine sum_mem fun q _ ↦ zsmul_mem ?_ _
    obtain ⟨a, M, hM⟩ := q
    obtain ⟨k, rfl⟩ := he a
    obtain ⟨g, hg⟩ := P.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1
      ((hM ⟨0, mem_closedBall_self zero_le_one⟩).trans ((L k).proj_map _).symm)
    have hMg : M = (translateLift P g (L k)).map := congrArg Subtype.val
      (eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_cellMapLift_eq hp (q := ⟨e k, M, hM⟩)
        (q' := ⟨e k, _, (translateLift P g (L k)).proj_map⟩)
        (v' := ⟨0, mem_closedBall_self zero_le_one⟩) (by simp) hg.symm).1).2)
    refine ⟨Pi.single k (MonoidAlgebra.single g 1), ?_⟩
    simp only [sumCellChainHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single k (fun l _ hl ↦ by rw [Pi.single_eq_of_ne hl, cellChain_zero])
      (by simp), Pi.single_eq_same, cellChain_single, one_zsmul, hMg]
    rfl
  obtain ⟨c, hc⟩ := hmem
  refine ⟨c, w, mem_chainsSupportedIn_of_mem_chainsWithin P hw, ?_⟩
  rw [show ∑ k, P.cellChain (L k) (c k) = _ from hc]
  exact mem_chainsSupportedIn_of_mem_chainsWithin P h

/-- The boundary of a lifted cell is a combination of translates of given lifted cells of one
dimension less, up to a boundary and a chain over the skeleton below. -/
theorem exists_d_cellLift_sub_sum_cellChain_mem [RelCWComplex.Finite (univ : Set X)] {r : ℕ}
    {e : Fin r → Cell X n} (he : Function.Surjective e) (L : ∀ k, CellLift P n (e k))
    {b : Cell X (n + 1)} (M : CellLift P (n + 1) b) :
    ∃ c : Fin r → MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)),
      ∃ w ∈ chainsSupportedIn ℤ (n + 1) (P.skeletonPreimage (n + 1)),
        ((singularChainsOver ℤ P.Total).d (n + 1) n).hom (simplexChain ℤ M.simplex)
            - ∑ k, P.cellChain (L k) (c k) - ((singularChainsOver ℤ P.Total).d (n + 1) n).hom w ∈
          chainsSupportedIn ℤ n (P.skeletonPreimage n) := by
  have hmem : singularBoundary P.Total n (SingularSimplex.toChain M.simplex) ∈
      chainsWithin (P.skeletonPreimage (n + 1)) n := by
    let q : CellMapLift P.proj (n + 1) := ⟨b, M.map, M.proj_map⟩
    have e : SingularSimplex.toChain M.simplex = pushChain (subtypeInclusion _) (n + 1)
        (SingularSimplex.toChain ((liftedClosedBall q).comp (simplexToCube (n + 1)))) := by
      rw [pushChain_toChain]
      rfl
    rw [e, ← pushChain_singularBoundary]
    exact pushChain_mem_chainsWithin _ (fun _ hy ↦ hy) (d_toChain_liftedClosedBall_mem q)
  refine exists_sub_sum_cellChain_mem P he L
    (z := ((singularChainsOver ℤ P.Total).d (n + 1) n).hom (simplexChain ℤ M.simplex)) hmem ?_
  cases n with
  | zero => simp
  | succ n =>
    show singularBoundary P.Total n
      (singularBoundary P.Total (n + 1) (SingularSimplex.toChain M.simplex)) ∈ _
    rw [singularBoundary_boundary]
    exact zero_mem _

/-- If the boundary of a lifted cell is given by some coefficients, that of its chain for an
element of the group ring is given by their multiples. -/
theorem exists_d_cellChain_sub_sum_mem {r : ℕ} {e : Fin r → Cell X n}
    (L : ∀ k, CellLift P n (e k)) {b : Cell X (n + 1)} (M : CellLift P (n + 1) b)
    {c : Fin r → MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))}
    (h : ∃ w ∈ chainsSupportedIn ℤ (n + 1) (P.skeletonPreimage (n + 1)),
      ((singularChainsOver ℤ P.Total).d (n + 1) n).hom (simplexChain ℤ M.simplex)
          - ∑ k, P.cellChain (L k) (c k) - ((singularChainsOver ℤ P.Total).d (n + 1) n).hom w ∈
        chainsSupportedIn ℤ n (P.skeletonPreimage n))
    (a : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))) :
    ∃ w ∈ chainsSupportedIn ℤ (n + 1) (P.skeletonPreimage (n + 1)),
      ((singularChainsOver ℤ P.Total).d (n + 1) n).hom (P.cellChain M a)
          - ∑ k, P.cellChain (L k) (a * c k) - ((singularChainsOver ℤ P.Total).d (n + 1) n).hom w ∈
        chainsSupportedIn ℤ n (P.skeletonPreimage n) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero =>
    exact ⟨0, zero_mem _, by simp [cellChain_zero]⟩
  | add a a' ha ha' =>
    obtain ⟨w, hw, ha⟩ := ha
    obtain ⟨w', hw', ha'⟩ := ha'
    refine ⟨w + w', add_mem hw hw', ?_⟩
    convert add_mem ha ha' using 1
    simp only [cellChain_add, add_mul, map_add, Finset.sum_add_distrib]
    abel
  | single g m =>
    obtain ⟨w, hw, h⟩ := h
    refine ⟨m • ((SingularChainsOver.map ℤ (deckMap P g)).f (n + 1)).hom w,
      zsmul_mem (map_deckMap_mem P g hw) m, ?_⟩
    have hd : ∀ u, ((SingularChainsOver.map ℤ (deckMap P g)).f n).hom
        (((singularChainsOver ℤ P.Total).d (n + 1) n).hom u)
        = ((singularChainsOver ℤ P.Total).d (n + 1) n).hom
          (((SingularChainsOver.map ℤ (deckMap P g)).f (n + 1)).hom u) := fun u ↦
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        ((SingularChainsOver.map ℤ (deckMap P g)).comm (n + 1) n)) u).symm
    have h' := zsmul_mem (map_deckMap_mem P g h) m
    simp only [map_sub, map_sum, map_deckMap_cellChain, hd,
      SingularChainsOver.map_simplexChain] at h'
    have hk : ∀ k, P.cellChain (L k) (MonoidAlgebra.single g m * c k) =
        m • P.cellChain (L k) (MonoidAlgebra.of ℤ _ g * c k) := fun k ↦ by
      rw [MonoidAlgebra.of_apply, show MonoidAlgebra.single g m = m • MonoidAlgebra.single g 1 by
        simp, smul_mul_assoc]
      exact map_zsmul (cellChainHom P (L k)) m _
    simp only [cellChain_single, map_zsmul, hk]
    refine Eq.mp (congrArg (· ∈ chainsSupportedIn ℤ n (P.skeletonPreimage n)) ?_) h'
    rw [zsmul_sub, zsmul_sub,
      show ∀ f : Fin r → (singularChainsOver ℤ P.Total).X n, m • ∑ k, f k = ∑ k, m • f k from
      fun f ↦ map_sum (zsmulAddGroupHom m) f _]
    rfl

end MaximalAbelianCover

open MaximalAbelianCover

/-- Every family of points over the centres of the cells is that of the lifted cells of a cellular
chain complex in which every cell has the orientation of the cube. -/
theorem CellularChainComplex.exists_orientation_eq_one_center_eq
    [RelCWComplex.Finite (univ : Set X)]
    (c : ∀ (i : ℕ) (a : Cell X i), P.proj ⁻¹' {cellCenter i a}) :
    ∃ K : CellularChainComplex P, (∀ i j, K.orientation i j = 1) ∧
      ∀ i j, (K.lift i j).center = c i (K.order i j) := by
  have : ∀ i, Finite (Cell X i) := finite_cell
  choose L hL using fun i k ↦ P.exists_cellLift_center
    (c i ((Finite.equivFin (Cell X i)).symm k))
  choose D w hw hD using fun i j ↦ P.exists_d_cellLift_sub_sum_cellChain_mem
    (Finite.equivFin (Cell X i)).symm.surjective (L i) (L (i + 1) j)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set X))
      (D := (∅ : Set X)))
  refine ⟨{
    complex :=
      { length := N
        rank := fun i ↦ Nat.card (Cell X i)
        rank_eq_zero := fun i hi ↦ have := hN i hi.le; Nat.card_of_isEmpty
        differential := fun i ↦ Matrix.of fun k j ↦ D i j k
        differential_mul := fun i ↦ ?_ }
    order := fun i ↦ (Finite.equivFin (Cell X i)).symm
    orientation := fun _ _ ↦ 1
    lift := L
    differential_spec := fun i j ↦ ⟨w i j, hw i j, by simpa using hD i j⟩ }, fun _ _ ↦ rfl, hL⟩
  refine Matrix.ext fun k j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
  choose W hW hDW using fun l ↦ P.exists_d_cellChain_sub_sum_mem (L i) (L (i + 1) l)
    ⟨w i l, hw i l, hD i l⟩ (D (i + 1) j l)
  let r := ((singularChainsOver ℤ P.Total).d (i + 2) (i + 1)).hom
        (simplexChain ℤ (L (i + 2) j).simplex)
      - ∑ l, P.cellChain (L (i + 1) l) (D (i + 1) j l)
      - ((singularChainsOver ℤ P.Total).d (i + 2) (i + 1)).hom (w (i + 1) j)
  have hdd : ∀ u, ((singularChainsOver ℤ P.Total).d (i + 1) i).hom
      (((singularChainsOver ℤ P.Total).d (i + 2) (i + 1)).hom u) = 0 := fun u ↦
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((singularChainsOver ℤ P.Total).d_comp_d (i + 2) (i + 1) i)) u
  refine (Finset.sum_congr rfl fun l _ ↦ mul_comm _ _).trans
    (congrFun (eq_zero_of_sum_cellChain P (Finite.equivFin (Cell X i)).symm.injective (L i)
      (fun k ↦ ∑ l, D (i + 1) j l * D i l k) (w := -(r + ∑ l, W l))
      (neg_mem (add_mem (hD (i + 1) j) (sum_mem fun l _ ↦ hW l))) ?_) k)
  have hsum : ∀ k, P.cellChain (L i k) (∑ l, D (i + 1) j l * D i l k) =
      ∑ l, P.cellChain (L i k) (D (i + 1) j l * D i l k) := fun k ↦
    map_sum (cellChainHom P (L i k)) _ _
  have hr : ((singularChainsOver ℤ P.Total).d (i + 1) i).hom r =
      -∑ l, ((singularChainsOver ℤ P.Total).d (i + 1) i).hom
        (P.cellChain (L (i + 1) l) (D (i + 1) j l)) := by
    simp only [r, map_sub, map_sum, hdd, sub_zero, zero_sub]
  have h := neg_mem (sum_mem fun l (_ : l ∈ Finset.univ) ↦ hDW l)
  simp only [Finset.sum_sub_distrib] at h
  rw [Finset.sum_comm] at h
  convert h using 1
  simp only [hsum, map_neg, map_add, map_sum, hr]
  abel

/-- Every family of points over the centres of the cells is that of the lifted cells of a cellular
chain complex. -/
theorem CellularChainComplex.exists_center_eq [RelCWComplex.Finite (univ : Set X)]
    (c : ∀ (i : ℕ) (a : Cell X i), P.proj ⁻¹' {cellCenter i a}) :
    ∃ K : CellularChainComplex P, ∀ i j, (K.lift i j).center = c i (K.order i j) :=
  (exists_orientation_eq_one_center_eq P c).imp fun _ h ↦ h.2

end Canon

end
