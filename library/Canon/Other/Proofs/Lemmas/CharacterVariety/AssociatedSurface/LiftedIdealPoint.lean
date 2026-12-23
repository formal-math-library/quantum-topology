import Canon.Other.Proofs.Lemmas.CharacterVariety.AssociatedSurface.LiftExistence
import Canon.Other.Proofs.Lemmas.CharacterVariety.ReducedCoordinateRing
import Canon.Other.Proofs.Lemmas.CharacterVariety.ZeroDimensional

/-!
# An ideal point of representations with a trace pole lifts one of characters

The image in the character variety of a curve of representations on which some trace has a pole
is a curve, and the ideal point lies over an ideal point of it.
-/

open scoped MatrixGroups

namespace Canon.CharacterVariety

universe u

variable {G : Type u} [Group G]

/-- The coordinate ring of the characters of a finitely generated group is of finite type. -/
theorem finiteType_coordinateRing_of_fg [Group.FG G] :
    Algebra.FiniteType ℂ (coordinateRing G) := by
  have := finiteType_characterRing (G := G)
  exact Algebra.FiniteType.of_surjective
    ((Subalgebra.equivOfEq _ _ range_characterValues).toAlgHom.comp
      (characterValues (G := G)).rangeRestrict)
    ((Subalgebra.equivOfEq _ _ range_characterValues).surjective.comp
      (AlgHom.rangeRestrict_surjective _))

/-- An ideal point of a curve of representations of a finitely generated group at which some trace
has a pole is a lift of an ideal point of a curve of characters. -/
theorem exists_isLift_of_trace_notMem [Group.FG G] {Q : Ideal (representationRing G)} [Q.IsPrime]
    {y : ValuationSubring Q.ResidueField} (hy : IsIdealPoint Q y) {g : G}
    (hg : (tautologicalRepresentation Q g).1.trace ∉ y) :
    ∃ (P : Ideal (coordinateRing G)) (_ : P.IsPrime) (x : ValuationSubring P.ResidueField),
      IsLift P x Q y := by
  let φ := characterPolynomialMap G
  let ψ := representationPolynomialMap G
  have hφ : Function.Surjective φ := (AlgHom.range_eq_top _).mp characterPolynomialMap_range
  have hker : RingHom.ker φ ≤ Q.comap ψ := fun p hp => by
    obtain ⟨n, hn⟩ := isNilpotent_of_forall_evalRepresentation_eq_zero (f := ψ p) fun ρ => by
      rw [← characterPolynomialMap_evalRepresentation, RingHom.mem_ker.mp hp]
      rfl
    refine Ideal.mem_comap.mpr (Ideal.IsPrime.mem_of_pow_mem (I := Q) inferInstance n ?_)
    exact (show ψ p ^ n = 0 from hn) ▸ zero_mem Q
  have hK : (Q.comap ψ).IsPrime := inferInstance
  have hP : ((Q.comap ψ).map φ).IsPrime := Ideal.map_isPrime_of_surjective hφ hker
  set P := (Q.comap ψ).map φ
  have hPQ : P.comap φ = Q.comap ψ := by
    rw [Ideal.comap_map_of_surjective' φ hφ, sup_eq_left.mpr hker]
  obtain ⟨i, hi⟩ := exists_residueField_algHom hφ ψ hPQ
  let x : ValuationSubring P.ResidueField := y.comap (i : P.ResidueField →+* Q.ResidueField)
  have hmem : ∀ z, z ∈ x ↔ i z ∈ y := fun _ => Iff.rfl
  have htr : i (algebraMap _ P.ResidueField (φ (MvPolynomial.X g))) ∉ y := by
    rw [hi]
    intro h
    refine hg ?_
    rw [show (tautologicalRepresentation Q g).1.trace =
        algebraMap _ Q.ResidueField (traceElement G g : representationRing G) from
      (AddMonoidHom.map_trace
        (algebraMap (representationRing G) Q.ResidueField).toAddMonoidHom _).symm]
    simpa [ψ, representationPolynomialMap] using h
  have hC : ∀ c : ℂ, algebraMap ℂ P.ResidueField c ∈ x := fun c => by
    rw [hmem, i.commutes]
    exact hy.algebraMap_mem c
  have hft : Algebra.FiniteType ℂ (coordinateRing G ⧸ P) :=
    have := finiteType_coordinateRing_of_fg (G := G)
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ P) Ideal.Quotient.mk_surjective
  have hdim : ringKrullDim (coordinateRing G ⧸ P) = 1 := by
    refine ringKrullDim_eq_one_of_transcendental ?_
      (a := Ideal.Quotient.mk P (φ (MvPolynomial.X g))) fun halg => htr ?_
    · refine (trdeg_le_of_injective (i.comp (IsScalarTower.toAlgHom ℂ (coordinateRing G ⧸ P)
        P.ResidueField)) ?_).trans (trdeg_residueField_le_one hy.isCurve)
      exact i.toRingHom.injective.comp (IsFractionRing.injective _ _)
    · have hint : IsIntegral ℂ (Ideal.Quotient.mk P (φ (MvPolynomial.X g))) :=
        halg.isIntegral
      have h2 : IsIntegral ℂ (i (algebraMap _ P.ResidueField (φ (MvPolynomial.X g)))) := by
        have := (hint.map (IsScalarTower.toAlgHom ℂ (coordinateRing G ⧸ P) P.ResidueField)).map i
        exact this
      obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one ℂ _
        (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible h2))
      rw [← hc]
      exact hy.algebraMap_mem c
  refine ⟨P, hP, x, ⟨⟨⟨hP, hft, hdim⟩, hC, fun htop => ?_⟩, φ (MvPolynomial.X g), htr⟩, hy, hPQ,
    fun f h _ => ?_⟩
  · exact htr ((hmem _).mp (htop ▸ trivial))
  · rw [hmem, map_div₀]
    show i _ / i _ ∈ y ↔ _
    rw [hi, hi]

end Canon.CharacterVariety
