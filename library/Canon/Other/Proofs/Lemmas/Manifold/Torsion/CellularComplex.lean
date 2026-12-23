import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SingularChains

/-!
# Lifts of cells and their chains

Translates and uniqueness of lifts of cells, additivity of the chain of a lifted cell in the
element of the group ring, and the comparison of the chain notions with the integral ones.
-/

noncomputable section

namespace Canon

open Topology

theorem range_cellMap_subset {X : Type} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] {n : ℕ} (a : Cell X n) :
    Set.range (cellMap n a) ⊆
      (RelCWComplex.skeletonLT (Set.univ : Set X) (n + 1 : ℕ) : Set X) := by
  rintro _ ⟨v, rfl⟩
  exact RelCWComplex.closedCell_subset_skeletonLT n a ⟨v.1, v.2, rfl⟩

/-- The radial parametrisation takes the boundary of the simplex to the boundary of the cube. -/
theorem norm_simplexToCube_of_eq_zero {n : ℕ} (t : stdSimplex ℝ (Fin (n + 1))) {i : Fin (n + 1)}
    (h : t.1 i = 0) : ‖(simplexToCube n t : Fin n → ℝ)‖ = 1 := by
  have hg : simplexGauge n t = 1 := by
    refine le_antisymm (simplexGauge_le_one n t) ?_
    have := Finset.le_sup' (fun i : Fin (n + 1) => 1 - ((n : ℝ) + 1) * t.1 i) (Finset.mem_univ i)
    simp only [h, mul_zero, sub_zero] at this
    exact this
  have hne : simplexOffset n t ≠ 0 := fun h0 => by
    rw [simplexGauge_eq_zero h0] at hg
    exact zero_ne_one hg
  change ‖(simplexGauge n t / ‖simplexOffset n t‖) • simplexOffset n t‖ = 1
  rw [norm_smul, hg, norm_div, norm_one, norm_norm,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne)]

namespace MaximalAbelianCover

variable {X : Type} [TopologicalSpace X] [CWComplex (Set.univ : Set X)] {x : X}
  (P : MaximalAbelianCover X x) {n : ℕ} {a : Cell X n} (L : CellLift P n a)

omit [CWComplex (Set.univ : Set X)] in
theorem continuous_smul (h : Abelianization (FundamentalGroup X x)) :
    Continuous fun e : P.Total => h • e :=
  P.isQuotientCoveringMap.toContinuousConstSMul.continuous_const_smul h

theorem cellChain_zero : P.cellChain L 0 = 0 := Finsupp.sum_zero_index

theorem cellChain_add (c d : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))) :
    P.cellChain L (c + d) = P.cellChain L c + P.cellChain L d := by
  rw [cellChain, cellChain, cellChain, MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => zero_zsmul _) fun _ _ _ => add_zsmul _ _ _

/-- The chain of a lifted cell, as an additive map of the group ring. -/
def cellChainHom :
    MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+
      (singularChainsOver ℤ P.Total).X n where
  toFun := P.cellChain L
  map_zero' := cellChain_zero P L
  map_add' := cellChain_add P L

theorem cellChain_sub (c d : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))) :
    P.cellChain L (c - d) = P.cellChain L c - P.cellChain L d :=
  map_sub (cellChainHom P L) c d

theorem cellChain_single (h : Abelianization (FundamentalGroup X x)) (m : ℤ) :
    P.cellChain L (MonoidAlgebra.single h m) =
      m • simplexChain ℤ ((⟨fun e => h • e, continuous_smul P h⟩ :
        C(P.Total, P.Total)).comp L.simplex) := by
  rw [cellChain, MonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_zsmul _)]

theorem cellChain_one :
    P.cellChain L 1 = simplexChain ℤ L.simplex := by
  rw [MonoidAlgebra.one_def, cellChain_single, one_smul]
  congr 1
  ext t
  exact one_smul _ _

omit [CWComplex (Set.univ : Set X)] in
/-- Two paths to one point move a point of the fibre to points that differ by the class of the
loop they form. -/
theorem monodromy_eq_monodromy_smul {y : X} (γ' γ : Path.Homotopic.Quotient x y)
    (e : P.proj ⁻¹' {x}) :
    P.isQuotientCoveringMap.isCoveringMap.monodromy γ' e
      = P.isQuotientCoveringMap.isCoveringMap.monodromy γ
        ⟨Abelianization.of (FundamentalGroup.fromPath (γ'.trans γ.symm)) • (e : P.Total),
          (P.isQuotientCoveringMap.map_smul _).trans e.2⟩ := by
  refine Eq.trans ?_ (congrArg (P.isQuotientCoveringMap.isCoveringMap.monodromy γ)
    (Subtype.ext (P.monodromy_eq (FundamentalGroup.fromPath (γ'.trans γ.symm)) e)))
  refine Eq.trans ?_ (P.isQuotientCoveringMap.isCoveringMap.monodromy_trans_apply _ _ _)
  congr 1
  change γ' = (γ'.trans γ.symm).trans γ
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

omit [CWComplex (Set.univ : Set X)] in
theorem smul_injective (e : P.Total) :
    Function.Injective fun h : Abelianization (FundamentalGroup X x) => h • e :=
  fun g g' hgg' =>
    have := P.isQuotientCoveringMap.isCancelSMul
    IsCancelSMul.right_cancel g g' e hgg'

end MaximalAbelianCover

end Canon

end
