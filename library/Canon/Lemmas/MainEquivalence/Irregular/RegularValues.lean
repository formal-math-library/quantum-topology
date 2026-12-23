import Canon.Lemmas.MainEquivalence.Covectors.Isomorphisms
import Canon.Lemmas.MainEquivalence.Regular.DifferentialExpansion
import Canon.Lemmas.MainEquivalence.Torsors.OppositeBase

/-!
# Covectors with a regular nilpotent value

## Main results

* `SatakeTheory.MainEquivalence.IsNilpotentAt.isRegularAt`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry
  DerivedGeometry.ClassicalPrestack HopfAlgebra LanglandsStatement MonoidalCategory Opposite
  TensorProduct
open scoped LaurentSeries PowerSeries

/-- Constant loops act on simple poles through the residue. -/
theorem HopfAlgebra.tangentAdjoint_pole {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing A] [Algebra k A] (g : Points k H A) (v : tangentSpace k H A) :
    tangentAdjoint (ArcGroup.toLoopGroup k H A (pointsMap k H (IsScalarTower.toAlgHom k A A⟦X⟧) g))
      (pole v) = pole (tangentAdjoint g v) := by
  rw [pole, pole, map_smul, tangentMap_tangentAdjoint, integral, integral,
    tangentMap_tangentAdjoint]
  rfl

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hG : HopfAlgebra.IsReductive k H) {ι Λ Y : Type u} [Fintype ι] [AddCommGroup Λ]
  [AddCommGroup Y] [Module.Finite ℤ Λ] {D : CellDatum k H ι Λ Y} {b b' : D.P.Base} {L : Type u}
  [Field L] [Algebra k L]
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k L)))}
  {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k L, T⟩ : BunPoint X (hopfGroup k H))}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t} {n : ℕ} {V : WeightRep D.torus n}
  (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ V.c p.1 p.2) = ⊤)

include hG hV in
/-- The tangent vector of a nilpotent value is nilpotent. -/
theorem IsNilpotentAt.isNilpotent (h : IsNilpotentAt ht ξ) {r : DiscFrame ht ⟨.of k L, T⟩}
    {v : tangentSpace k H L}
    (hv : ∀ u, loopForm r ξ (pole u) = Matrix.trace (V.tangentMat v * V.tangentMat u)) :
    IsNilpotent (V.tangentMat v) := by
  obtain ⟨s, hs⟩ := exists_coadjointValue_eq (T := L)
    { toFun := fun w ↦ Matrix.trace (V.tangentMat v *
        V.tangentMat (tangentBaseChange (Algebra.ofId k L) (toTangent w)))
      map_add' := fun w w' ↦ by simp [tangentBaseChange_add, mul_add]
      map_smul' := fun a w ↦ by
        rw [map_smul, tangentBaseChange_smul, map_smul, Matrix.mul_smul, Matrix.trace_smul]
        exact (Algebra.smul_def a _).symm }
  have hs (w) := DFunLike.congr_fun hs w
  exact (hG.isNilpotentCoadjoint_iff_isNilpotent (D := D) hV hs).1
    (h (𝟙 _) ξ ξ.isMap_id r s fun w ↦ (hs w).trans (hv _).symm)

include hG in
/-- **Regular nilpotent values**: a covector is regular at a point if its value there is nilpotent
and passes the test for regular vectors. -/
theorem IsNilpotentAt.isRegularAt [Module.Free ℤ Λ] [D.P.IsReduced]
    {F₀ : RootDecomposition D.torus D.P} (hF : D.root = F₀.rootCurve)
    (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i) (hb : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
    (h : IsNilpotentAt ht ξ) (T' : RegularityTest D b)
    {r : DiscFrame ht ⟨.of k L, T⟩} {v : tangentSpace k H L}
    (hv : ∀ u, loopForm r ξ (pole u) =
      Matrix.trace (T'.rep.tangentMat v * T'.rep.tangentMat u))
    (hm : T'.rep.tangentMat v ^ T'.exponent ≠ 0) : IsRegularAt D b' ht ξ := by
  classical
  let := D.P.indexNeg
  obtain ⟨g, a, ha, ha', hg⟩ := hG.exists_tangentAdjoint_eq_of_pow_ne_zero hF T' hb
    (h.isNilpotent hG T'.adjoin_eq_top hv) hm
  obtain ⟨κ, hκ, hκ'⟩ := hG.exists_trace_eq_sum (D := D) T'.adjoin_eq_top
  let r' := r.act (pointsMap k H (IsScalarTower.toAlgHom k L L⟦X⟧) g⁻¹)
  have key (c : Λ →+ L) (u : ι → L) : loopForm r' ξ (pole (bigCellTangent D.isRootHom (c, u))) =
      ∑ i, algebraMap k L (κ i) * a (-i) * u i := by
    refine (loopForm_act _ _ _ _).trans ?_
    rw [tangentAdjoint_pole, hv, T'.rep.trace_tangentMat_mul_tangentAdjoint, inv_inv, hg]
    exact hκ' a u c
  refine ⟨r', fun u hu ↦ ?_, fun j hj ↦ ?_⟩
  · obtain ⟨c, u, rfl⟩ := D.exists_bigCellTangent_eq u
    rw [D.bigCellTangent_mem_borelTangent_iff] at hu
    refine (key c u).trans (Finset.sum_eq_zero fun i _ ↦ ?_)
    by_cases hi : b.IsPos i
    · rw [hu i (by rwa [hb', not_not]), mul_zero]
    · rw [ha _ ((RootPairing.Base.IsPos.neg_iff_not b i).2 hi), mul_zero, zero_mul]
  · have hj' : (D.isRootHom j).rootTangent L =
        bigCellTangent D.isRootHom ((0 : Λ →+ L), Pi.single j 1) := by
      simp [bigCellTangent_apply, Pi.single_apply]
    rw [hj', key, Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi]) (by simp), Pi.single_eq_same,
      mul_one]
    exact (mul_ne_zero ((map_ne_zero _).2 (hκ j)) (ha' _ ((b.height_reflectionPerm_self j).trans
      ((RootPairing.Base.height_eq_neg hb' j).symm.trans hj)))).isUnit

end SatakeTheory.MainEquivalence

end
