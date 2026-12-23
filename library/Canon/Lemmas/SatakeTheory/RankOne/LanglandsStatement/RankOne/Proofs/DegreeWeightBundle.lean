import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.AbelJacobiDegree
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.PiecewiseBundle

/-!
# The bundle of the degree

For a line bundle `N` on a prestack `S` there is a multiplicative line bundle on `S × Pic_dR` that
is `N ^ d` on the part of degree `d`; along an Abel–Jacobi map it is the pullback of `N`.  It is
the part of a Poincaré bundle that is paired with the automorphisms of local systems.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13.

## Main results

* `LanglandsStatement.RankOne.exists_degreeWeightBundle`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry InfinityCat
  ClassicalLanglands MonoidalCategory

namespace SatakeTheory.RankOne.LanglandsStatement.RankOne

open SatakeTheory.RankOne _root_.LanglandsStatement
open _root_.DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {S : Prestack k}

/-- **The bundle of the degree**: for a line bundle `N` on `S` there is a multiplicative line
bundle on `S × Pic_dR` that is the pullback of `N` along every Abel–Jacobi map. -/
theorem exists_degreeWeightBundle
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m) {N : (QCoh S : SSet.{u + 1}) _⦋0⦌} (hN : IsLineBundle S N) :
    ∃ P, IsLineBundle _ P ∧ IsMultiplicativeBundle m P ∧
      ∀ a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory,
        HasPointValues a →
          Nonempty (hoObj ((underlyingPullback (prod.map (𝟙 S)
              (ClassicalPrestack.deRhamMap a : schemeDeRham X ⟶ _))).app (op ⦋0⦌) P) ≅
            hoObj ((underlyingPullback (prod.fst S (schemeDeRham X))).app (op ⦋0⦌) N)) := by
  obtain ⟨g, hg, hpow⟩ := hN.exists_sheafClass_zpow
  obtain ⟨P, hP, hPm, hPp⟩ := exists_multiplicativeBundle_of_pieces hm
    (c := fun d => pullbackClass (prod.fst S (degreePiece X d).deRham) (Units.val (g ^ d)))
    (fun d => (show IsLineClass (Units.val (g ^ d)) from hpow d).pullback _) fun de => by
      rw [pullbackClass_pullbackClass, pullbackClass_pullbackClass, pullbackClass_pullbackClass,
        prod_map_id_fst, prod_map_id_fst, prod_map_id_fst, ← map_mul, ← Units.val_mul, zpow_add]
  refine ⟨P, hP, hPm, fun a ha => sheafClass_eq_iff.1
    (((pullbackClass_sheafClass _ _).symm.trans ?_).trans (pullbackClass_sheafClass _ _))⟩
  refine (pullbackClass_of_hasDegree _ a ha.hasFibreDegree_one).trans ?_
  rw [hPp, pullbackClass_pullbackClass, prod_map_id_fst, zpow_one, hg]
  rfl

end SatakeTheory.RankOne.LanglandsStatement.RankOne

end
