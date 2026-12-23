import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.ChartCover
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.NilpotentVector
import Canon.Lemmas.SatakeTheory.VacuumChart.ReductionRows

/-!
# Tangent vectors with constant values

Tangent vectors of a reductive group with values in the functions on the intersection of two charts
of a curve, with parameters, are combinations of constant ones, of weights for a maximal torus.

## Main definition

* `SatakeTheory.MainEquivalence.constTangent`: tangent vectors with constant values.

## Main results

* `SatakeTheory.MainEquivalence.overlap_tangent_induction`
* `SatakeTheory.MainEquivalence.mem_borelLie_of_opposite`: the weights that are not positive roots lie
  in the opposite Borel subgroup.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra SatakeTheory.CoarseFunctor TensorProduct
open ClassicalLanglands.Picard (TwoChartCover)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- A tangent vector of the group over the constants, as one with values in an algebra. -/
def constTangent (R : Type u) [CommRing R] [Algebra k R] (ξ : PointDerivation k H) :
    tangentSpace k H R :=
  tangentBaseChange (Algebra.ofId k R) (pointTangent k H ξ)

section

variable {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- Constant tangent vectors are natural. -/
theorem tangentBaseChange_constTangent (φ : R →ₐ[k] S) (ξ : PointDerivation k H) :
    tangentBaseChange φ (constTangent R ξ) = constTangent S ξ := by
  rw [constTangent, tangentBaseChange_comp, Subsingleton.elim (φ.comp _) (Algebra.ofId k S)]
  rfl

/-- Constant tangent vectors are additive. -/
theorem constTangent_add (ξ η : PointDerivation k H) :
    constTangent R (ξ + η) = constTangent R ξ + constTangent R η := by
  rw [constTangent, map_add, tangentBaseChange_add]
  rfl

end

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P Q : BorelTorus k H Λ}

/-- Tangent vectors over the functions on the intersection of two charts, with parameters, are
combinations of constant tangent vectors of weights with functions without parameters. -/
theorem overlap_tangent_induction (P : BorelTorus k H Λ) (hH : IsReductive k H)
    {X : Over (Spec (CommRingCat.of k))} {D : TwoChartCover X.hom} {R : CommAlgCat.{u} k}
    (φ : .of k k ⟶ R) {p : tangentSpace k H (overlapAlg D R) → Prop}
    (hadd : ∀ v w, p v → p w → p (v + w))
    (h : ∀ (r : R) (a : overlapAlg D (.of k k)) (β : Λ), ∀ ξ ∈ P.weightSpace β,
      p ((overlapConst D R).hom r • (overlapMap D φ).hom a • constTangent _ ξ))
    (v : tangentSpace k H (overlapAlg D R)) : p v := by
  obtain ⟨ι, _, C, -⟩ := P.exists_cellDatum hH
  have key (x : overlapAlg D R) (β : Λ) (ξ) (hξ : ξ ∈ P.weightSpace β) :
      p (x • constTangent _ ξ) := by
    induction x using TensorProduct.induction_on with
    | zero => simpa using h 0 0 β ξ hξ
    | add x y hx hy => rw [add_smul]; exact hadd _ _ hx hy
    | tmul a r =>
      have e : (a ⊗ₜ[k] r : overlapAlg D R) =
          (overlapConst D R).hom r * (overlapMap D φ).hom (a ⊗ₜ[k] (1 : k)) := by
        change _ = (1 ⊗ₜ[k] r) * (a ⊗ₜ[k] φ.hom 1)
        rw [map_one, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      rw [e, mul_smul]
      exact h r _ β ξ hξ
  have hv : v ∈ Submodule.span (overlapAlg D R) (Set.range fun v : tangentSpace k H k ↦
      tangentBaseChange (Algebra.ofId k (overlapAlg D R)) v) :=
    (C.span_tangentBaseChange _).ge trivial
  induction hv using Submodule.closure_induction with
  | zero => simpa using key 0 0 0 (zero_mem _)
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul_mem x w hw =>
    obtain ⟨w, rfl⟩ := hw
    obtain ⟨ξ, rfl⟩ := (pointTangent k H).surjective w
    obtain ⟨f, hf, rfl⟩ := exists_finsupp_torusWeight P.torus ξ
    refine Finset.sum_induction (fun χ => f χ) (fun ξ => p (x • constTangent _ ξ))
      (fun ξ η h h' => ?_) ?_ fun χ _ => key x χ _ (P.mem_weightSpace_iff_forall_lie.2 (hf χ))
    · rw [constTangent_add, smul_add]
      exact hadd _ _ h h'
    · exact key x 0 0 (zero_mem _)

/-- The vectors of the weights that are not positive roots lie in the opposite Borel subgroup. -/
theorem mem_borelLie_of_opposite (hH : IsReductive k H) (hQ : Q.torus = P.torus)
    (hQ' : ∀ β, β ∈ Q.positiveRoots ↔ -β ∈ P.positiveRoots) {β : Λ} (hβ : β ∉ P.positiveRoots)
    {ξ : PointDerivation k H} (hξ : ξ ∈ P.weightSpace β) : ξ ∈ Q.borelLie := by
  have hw := P.mem_weightSpace_iff_forall_lie.1 hξ
  rw [← hQ] at hw
  by_cases h0 : ξ = 0
  · rw [h0]
    exact zero_mem _
  refine weightSpace_le_borelLie hH ?_ (mem_weightSpace_adjointComodule_iff.2 hw)
  obtain ⟨ι, _, R, F, b, hb, -⟩ := Q.exists_rootDecomposition hH
  refine (F.eigen_cases h0 hw).imp And.left fun ⟨i, hi, _⟩ => ?_
  let := R.indexNeg
  have hpos := F.positiveRoots_eq hb
  refine by_contra fun h => hβ ?_
  rw [← neg_neg β, ← hQ', hpos]
  refine ⟨-i, (RootPairing.Base.IsPos.neg_iff_not b i).2 fun hi' => h (hpos ▸ ⟨i, hi', hi⟩), ?_⟩
  rw [← hi]
  exact (R.root_reflectionPerm i i).trans (R.reflection_apply_self i)

end SatakeTheory.MainEquivalence

end
