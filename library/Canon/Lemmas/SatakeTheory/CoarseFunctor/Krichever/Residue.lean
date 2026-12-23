/-
The residue theorem on the punctured curve.
-/
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Order
import Canon.Lemmas.ClassicalLanglands.CurveField.Residue.Theorem
import Canon.Lemmas.ClassicalLanglands.FormalDiscAtPoint.Laurent
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ExpansionResidue

/-!
# Residues of functions on the punctured curve

On a smooth projective connected curve over an algebraically closed field of characteristic zero
the expansions at a rational point of the functions regular away from it are isotropic for the
residue pairing `(a, b) ↦ res (a db)` of Laurent series.

## Main results

* `SatakeTheory.CoarseFunctor.isExpansion_laurentExpansion`: the expansion at a rational point is the
  one in powers of a uniformiser at its place.
* `SatakeTheory.CoarseFunctor.coeff_laurentExpansion_mul_derivative`: the residue theorem.
-/

universe u

open AlgebraicGeometry AlgebraicSet CategoryTheory ClassicalLanglands CurveField
  KaehlerDifferential

namespace SatakeTheory.CoarseFunctor

section Place

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [AlgebraicGeometry.IsIntegral X.left]

/-- A section is regular at the places of its closed points. -/
theorem germToFunctionField_mem_ring {U : X.left.Opens} [Nonempty U]
    {q : closedPoints X.left} (hq : (q : X.left) ∈ U) (a : Γ(X.left, U)) :
    letI := functionFieldAlgebra X.hom
    X.left.germToFunctionField U a ∈ (CurveBridge.toPlace X.hom q).ring :=
  ⟨X.left.presheaf.germ U q hq a, TopCat.Presheaf.germ_stalkSpecializes_apply X.left.presheaf hq
    (genericPoint_specializes (q : X.left)) a⟩

variable {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  [IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage x))]
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)

/-- The expansion at a rational point is the one in powers of a uniformiser at its place. -/
theorem isExpansion_laurentExpansion :
    letI := functionFieldAlgebra X.hom
    letI P := CurveBridge.toPlace X.hom ⟨ratPointImage x, isClosed_singleton_ratPointImage x⟩
    ord P (algebraMap _ X.left.functionField t) = 1 ∧
      (∀ c, ht.laurentExpansion (algebraMap k X.left.functionField c) = HahnSeries.C c) ∧
      (∀ f ∈ P.ring, ∀ n : ℤ, n < 0 → (ht.laurentExpansion f).coeff n = 0) ∧
      ht.laurentExpansion (algebraMap _ _ t) = HahnSeries.single 1 1 := by
  let _ := functionFieldAlgebra X.hom
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have heπ : ht.laurentExpansion (algebraMap _ _ t) = HahnSeries.single 1 1 :=
    (ht.laurentExpansion_algebraMap t).trans ht.laurentExpansionStalk_self
  have h0 : algebraMap _ X.left.functionField t ≠ 0 := fun h => by
    rw [h, map_zero] at heπ
    exact HahnSeries.single_ne_zero one_ne_zero heπ.symm
  refine ⟨(CurveBridge.ord_toPlace X.hom _ _).symm.trans ((ht.order_laurentExpansion h0).symm.trans
    (by rw [heπ, HahnSeries.order_single one_ne_zero])), fun c => ?_, ?_, heπ⟩
  · have h : algebraMap k X.left.functionField c =
        algebraMap _ X.left.functionField (constantsToStalk X (ratPointImage x) c) :=
      (TopCat.Presheaf.germ_stalkSpecializes_apply X.left.presheaf (U := ⊤) trivial
        (genericPoint_specializes (ratPointImage x)) _).symm
    have hc : ht.expansion (constantsToStalk X (ratPointImage x) c) = PowerSeries.C c :=
      congrArg (fun φ : CommRingCat.of k ⟶ CommRingCat.of (PowerSeries k) => φ c)
        ht.constantsToStalk_comp_expansion
    rw [h]
    refine (ht.laurentExpansion_algebraMap _).trans ?_
    rw [IsUniformizerAt.laurentExpansionStalk, RingHom.comp_apply, hc, HahnSeries.ofPowerSeries_C]
  · rintro _ ⟨f, rfl⟩ n hn
    refine (congrArg (HahnSeries.coeff · n) (ht.laurentExpansion_algebraMap f)).trans ?_
    exact (PowerSeries.coeff_coe _ _).trans (if_pos hn)

end Place

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [AlgebraicGeometry.IsIntegral X.left]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  [IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage x))]
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)

include ht

/-- **The residue theorem on the punctured curve**: for functions `a` and `b` regular away from the
point, the form `a db` has residue zero in its expansion at the point. -/
theorem coeff_laurentExpansion_mul_derivative {U : X.left.Opens} [Nonempty U]
    (hU : ∀ y, y ≠ ratPointImage x → y ∈ U) (a b : Γ(X.left, U)) :
    (ht.laurentExpansion (X.left.germToFunctionField U a) *
      LaurentSeries.derivative k
        (ht.laurentExpansion (X.left.germToFunctionField U b))).coeff (-1) = 0 := by
  let _ := functionFieldAlgebra X.hom
  have := CurveBridge.isCurveField X.hom
  let P := CurveBridge.toPlace X.hom ⟨ratPointImage x, isClosed_singleton_ratPointImage x⟩
  obtain ⟨hπ, he, hreg, heπ⟩ := isExpansion_laurentExpansion ht
  rw [← placeResidue_smul_D_eq_coeff P hπ ht.laurentExpansion he hreg heπ,
    ← finsum_placeResidue_eq_zero (X.left.germToFunctionField U a •
      D k X.left.functionField (X.left.germToFunctionField U b))]
  refine (finsum_eq_single (fun Q => placeResidue Q _) P fun Q hQ => ?_).symm
  obtain ⟨q, rfl⟩ := CurveBridge.toPlace_surjective X.hom Q
  have hq : (q : X.left) ∈ U := hU _ fun h => hQ (congrArg _ (Subtype.ext h))
  rw [placeResidue_smul_D, residue_regular_eq_zero (germToFunctionField_mem_ring hq a)
    (germToFunctionField_mem_ring hq b)]

end SatakeTheory.CoarseFunctor
