import Canon.Other.Proofs.Lemmas.Manifold.Torsion.HomologyClass
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.SkeletonHomology
import Canon.Other.Proofs.Manifold.Torsion.Turaev

/-!
# The correspondence of cellular and singular homology classes

The correspondence is linear, and on a finite complex a cellular class corresponds to at most one
singular class: the projected boundary of a lifted cell gives the real cellular boundary, and
cycles of degree `i` in the cells of dimension less than `i` bound.
-/

noncomputable section

namespace Canon

open AlgebraicTopology CategoryTheory Topology

variable {X : Type} [TopologicalSpace X] {x : X}

namespace MaximalAbelianCover

variable (P : MaximalAbelianCover X x) {n : ℕ}

/-- The projection of an integral chain of the covering, read as a real chain. -/
def realPushChain (n : ℕ) :
    (singularChainsOver ℤ P.Total).X n →+ (singularChainsOver ℝ X).X n :=
  (coeffChain ℝ n).comp
    (pushChain ⟨P.proj, P.isQuotientCoveringMap.isCoveringMap.continuous⟩ n)

theorem realPushChain_simplexChain (σ : C(stdSimplex ℝ (Fin (n + 1)), P.Total)) :
    P.realPushChain n (simplexChain ℤ σ) = simplexChain ℝ
      ((⟨P.proj, P.isQuotientCoveringMap.isCoveringMap.continuous⟩ : C(P.Total, X)).comp σ) := by
  show coeffChain ℝ n (pushChain _ n (SingularSimplex.toChain σ)) = _
  rw [pushChain_toChain, coeffChain, evalChain_toChain]

theorem d_realPushChain (c : (singularChainsOver ℤ P.Total).X (n + 1)) :
    ((singularChainsOver ℝ X).d (n + 1) n).hom (P.realPushChain (n + 1) c) =
      P.realPushChain n (((singularChainsOver ℤ P.Total).d (n + 1) n).hom c) :=
  (d_coeffChain ℝ _).trans (congrArg (coeffChain ℝ n) (pushChain_singularBoundary _ c).symm)

variable [T2Space X] [CWComplex (Set.univ : Set X)]

theorem realPushChain_mem {k : ℕ} {c : (singularChainsOver ℤ P.Total).X n}
    (hc : c ∈ chainsSupportedIn ℤ n (P.skeletonPreimage k)) :
    P.realPushChain n c ∈
      chainsSupportedIn ℝ n (RelCWComplex.skeletonLT (Set.univ : Set X) (k : ℕ) : Set X) := by
  induction hc using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨σ, hσ, rfl⟩ := hy
    rw [realPushChain_simplexChain]
    exact SingularChainsOver.simplexChain_mem (by rintro _ ⟨t, rfl⟩; exact hσ ⟨t, rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha =>
    convert zsmul_mem ha r using 1
    exact (congrArg _ (int_smul_eq_zsmul _ r a)).trans (map_zsmul (P.realPushChain n) r a)

omit [T2Space X] in
theorem realPushChain_cellChain {a : Cell X n} (L : CellLift P n a)
    (c : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))) :
    P.realPushChain n (P.cellChain L c) =
      MonoidAlgebra.lift ℤ ℝ (Abelianization (FundamentalGroup X x)) 1 c •
        simplexChain ℝ ((cellMap n a).comp (simplexToCube n)) := by
  rw [cellChain, map_finsuppSum, MonoidAlgebra.lift_apply, Finsupp.sum, Finsupp.sum,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [map_zsmul, realPushChain_simplexChain, MonoidHom.one_apply, zsmul_one, Int.cast_smul_eq_zsmul]
  congr 2
  ext t
  exact (P.isQuotientCoveringMap.map_smul h).trans (L.proj_map _)

end MaximalAbelianCover

namespace CellularChainComplex

variable [T2Space X] [CWComplex (Set.univ : Set X)] {P : MaximalAbelianCover X x}
  (K : CellularChainComplex P) {i : ℕ}

theorem realChain_add (v v' : Fin (K.complex.rank i) → ℝ) :
    K.realChain i (v + v') = K.realChain i v + K.realChain i v' := by
  simp [realChain, add_mul, add_smul, Finset.sum_add_distrib]

theorem realChain_smul (r : ℝ) (v : Fin (K.complex.rank i) → ℝ) :
    K.realChain i (r • v) = r • K.realChain i v := by
  simp [realChain, mul_assoc, smul_smul, Finset.smul_sum]

theorem Represents.zero (i : ℕ) : K.Represents i 0 0 :=
  ⟨0, map_zero _, by rw [map_zero]; exact zero_mem _, 0, zero_mem _, by
    rw [map_zero, map_zero, ← zero_smul ℝ (0 : Fin (K.complex.rank i) → ℝ), realChain_smul,
      zero_smul, sub_zero, sub_zero]
    exact zero_mem _⟩

variable {K}

theorem Represents.add {v v' : Fin (K.complex.rank i) → ℝ}
    {c c' : ((singularHomologyFunctor (ModuleCat.{0} ℝ) i).obj (ModuleCat.of ℝ ℝ)).obj
      (TopCat.of X)} (h : K.Represents i v c) (h' : K.Represents i v' c') :
    K.Represents i (v + v') (c + c') := by
  obtain ⟨z, rfl, hz, w, hw, hd⟩ := h
  obtain ⟨z', rfl, hz', w', hw', hd'⟩ := h'
  refine ⟨z + z', map_add _ _ _, by rw [map_add]; exact add_mem hz hz', w + w', add_mem hw hw', ?_⟩
  rw [map_add, map_add, realChain_add]
  convert add_mem hd hd' using 1
  abel

theorem Represents.smul (r : ℝ) {v : Fin (K.complex.rank i) → ℝ}
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℝ) i).obj (ModuleCat.of ℝ ℝ)).obj
      (TopCat.of X)} (h : K.Represents i v c) : K.Represents i (r • v) (r • c) := by
  obtain ⟨z, rfl, hz, w, hw, hd⟩ := h
  refine ⟨r • z, map_smul _ _ _, by rw [map_smul]; exact Submodule.smul_mem _ r hz, r • w,
    Submodule.smul_mem _ r hw, ?_⟩
  rw [map_smul, map_smul, realChain_smul, ← smul_sub, ← smul_sub]
  exact Submodule.smul_mem _ r hd

variable (K) in
/-- The real cellular boundary is the singular boundary, up to boundaries in the skeleton and
chains of lower cells. -/
theorem exists_d_realChain_sub_mem (u : Fin (K.complex.rank (i + 1)) → ℝ) :
    ∃ w ∈ chainsSupportedIn ℝ (i + 1)
        (RelCWComplex.skeletonLT (Set.univ : Set X) (i + 1 : ℕ) : Set X),
      ((singularChainsOver ℝ X).d (i + 1) i).hom (K.realChain (i + 1) u)
          - K.realChain i (K.realComplex.d i u)
          - ((singularChainsOver ℝ X).d (i + 1) i).hom w
        ∈ chainsSupportedIn ℝ i (RelCWComplex.skeletonLT (Set.univ : Set X) (i : ℕ) : Set X) := by
  choose w hw hd using K.differential_spec i
  refine ⟨∑ j, u j • P.realPushChain (i + 1) (w j),
    sum_mem fun j _ => Submodule.smul_mem _ _ (P.realPushChain_mem (hw j)), ?_⟩
  convert sum_mem (t := Finset.univ) fun j _ => Submodule.smul_mem
    (chainsSupportedIn ℝ i (RelCWComplex.skeletonLT (Set.univ : Set X) (i : ℕ) : Set X)) (u j)
    (P.realPushChain_mem (hd j)) using 1
  have hcell : ∀ j, P.realPushChain (i + 1) (simplexChain ℤ (K.lift (i + 1) j).simplex) =
      simplexChain ℝ ((cellMap (i + 1) (K.order (i + 1) j)).comp (simplexToCube (i + 1))) :=
    fun j => by
      rw [MaximalAbelianCover.realPushChain_simplexChain]
      congr 1
      ext t
      exact (K.lift (i + 1) j).proj_map _
  simp only [map_sub, map_zsmul, map_sum, map_smul, ← P.d_realPushChain, hcell, smul_sub,
    Finset.sum_sub_distrib, Finset.smul_sum, MaximalAbelianCover.realPushChain_cellChain,
    realChain, ← Int.cast_smul_eq_zsmul ℝ, smul_smul]
  congr 2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [show K.realComplex.d i u k = ∑ j, MonoidAlgebra.lift ℤ ℝ
      (Abelianization (FundamentalGroup X x)) 1 (K.complex.differential i k j) * u j from rfl,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

variable [RelCWComplex.Finite (Set.univ : Set X)]

/-- A singular class corresponding to a cellular boundary vanishes. -/
theorem Represents.eq_zero_of_boundary {u : Fin (K.complex.rank (i + 1)) → ℝ}
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℝ) i).obj (ModuleCat.of ℝ ℝ)).obj
      (TopCat.of X)} (h : K.Represents i (K.realComplex.d i u) c) : c = 0 := by
  obtain ⟨z, rfl, -, w, -, hd⟩ := h
  obtain ⟨w', -, hd'⟩ := K.exists_d_realChain_sub_mem u
  let s := K.realChain (i + 1) u + w - w'
  have hmem : ((singularChainsOver ℝ X).iCycles i).hom z
      - ((singularChainsOver ℝ X).d (i + 1) i).hom s
        ∈ chainsSupportedIn ℝ i (RelCWComplex.skeletonLT (Set.univ : Set X) (i : ℕ) : Set X) := by
    convert sub_mem hd hd' using 1
    rw [map_sub, map_add]
    abel
  obtain ⟨v, -, hv⟩ := exists_d_eq_of_mem_skeletonLT le_rfl hmem (by
    rw [map_sub, ChainHomology.d_iCycles, zero_sub, neg_eq_zero]
    exact ConcreteCategory.congr_hom ((singularChainsOver ℝ X).d_comp_d (i + 1) i (i - 1)) s)
  refine (ChainHomology.homologyπ_eq_zero_iff _ i z).2 ⟨s + v, ?_⟩
  rw [map_add, hv, add_sub_cancel]

/-- On a finite complex the singular class corresponding to a cellular class is unique. -/
theorem Represents.eq_of_homologyMk_eq {z z' : K.realComplex.cycles i}
    (h : K.realComplex.homologyMk i z = K.realComplex.homologyMk i z')
    {c c' : ((singularHomologyFunctor (ModuleCat.{0} ℝ) i).obj (ModuleCat.of ℝ ℝ)).obj
      (TopCat.of X)}
    (hc : K.Represents i (z : K.realComplex.Chains i) c)
    (hc' : K.Represents i (z' : K.realComplex.Chains i) c') : c = c' := by
  obtain ⟨u, hu⟩ := (Submodule.Quotient.eq _).1 h
  have hrep := hc.add (hc'.smul (-1))
  have e : K.realComplex.d i u =
      (z : K.realComplex.Chains i) + (-1 : ℝ) • (z' : K.realComplex.Chains i) := by
    rw [hu]
    simp [sub_eq_add_neg]
  have h0 := ((congrArg (K.Represents i · (c + (-1 : ℝ) • c')) e).mpr hrep).eq_zero_of_boundary
  simpa [← sub_eq_add_neg, sub_eq_zero] using h0

end CellularChainComplex

end Canon

end
