/-
The centre of the quantum character variety of the torus.
-/
import Canon.Lemmas.StatementNotions.GenusOne.ClosedOrbits
import Canon.Lemmas.StatementNotions.GenusOne.ClosedPairs
import Canon.Lemmas.StatementNotions.GenusOne.DominantPairs
import Canon.Lemmas.StatementNotions.GenusOne.PairTorsion
import Canon.Lemmas.StatementNotions.GenusOne.Proofs.CentralFibre
import Canon.Lemmas.StatementNotions.GenusOne.Proofs.GenericFraction

/-!
# The centre of the quantum character variety of the torus

At a root of unity, the centre of the quantised character variety of the torus is the ring of
functions on the classical character variety.  A central element is a fraction of functions whose
denominator is invertible at the general pair of commuting elements.  An invariant modulo the moment
ideal that such a denominator kills has to vanish: otherwise its annihilator would vanish at a closed
orbit, while near a closed orbit there is no torsion.

## Main results

* `StatementNotions.GenusOne.eq_zero_of_mul_mem_momentIdeal`: no generic function kills an invariant.
* `StatementNotions.GenusOne.center_le_range`: the centre consists of functions.
-/

open AffineGroup ChainFactorization ChainFactorization.ClassicalCharacterVariety QuantumGroup
open FurtherNotions.QuantumGroup.ReductiveDatum ShortProofs ShortProofs.GoodLocus
open StatementNotions.QuantumReduction
open HopfAlgebra hiding Points

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}
  {Fr : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] moduliAlgebra D 1}
  {FrS : CoordinateRing (ClassicalFunctions G) 1 →ₐ[ℂ] quantumCharacterVariety D 1}

/-- **No torsion**: an invariant modulo the moment ideal that is killed by a generic function is
zero. -/
theorem eq_zero_of_mul_mem_momentIdeal [DecidableEq I] (hGq : SatisfiesRootOfUnityAssumption G q)
    (hD : IsFactorisableBraiding D) (hFr : IsFrobeniusMap D 1 Fr)
    {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (hφ₀ : IsWeightTorus G φ₀)
    (F : RootDecomposition φ₀ (rootDatum G)) {Δ : ClassicalFunctions G} (hΔ : IsDiscriminant φ₀ Δ)
    {f : FramedRing (ClassicalFunctions G) 1} (hf : IsGeneric Δ f)
    {r : quantumCharacterVariety D 1} {x : moduliAlgebra D 1} (hr : Submodule.Quotient.mk x = r.1)
    (hx : Fr f * x ∈ momentIdeal D 1) : r = 0 := by
  have hq := hGq.isFrobeniusOrder
  have hb := hD.bicharacter_nsmul_left hGq.isFrobeniusOrder
  have hZ := SmallHopf.range_le_center hb hFr
  have := finiteType_classicalFunctions G
  have := isDomain_classicalFunctions G
  have : Algebra.FiniteType ℂ (RepRing (ClassicalFunctions G) 1) := finiteType_repRing
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  have hP : (repComodule (ClassicalFunctions G) 1).IsAlgebraCoaction := isAlgebraCoaction_repComodule
  let J : Ideal (RepRing (ClassicalFunctions G) 1) :=
    { carrier := {a | repAction hb hFr hZ a r.1 = 0}
      add_mem' := fun {a b} ha hb' => by
        rw [Set.mem_ofPred_eq, map_add, LinearMap.add_apply, ha, hb', add_zero]
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        rw [Set.mem_ofPred_eq, smul_eq_mul, map_mul, Module.End.mul_apply, ha, map_zero] }
  have hJ (a : FramedRing (ClassicalFunctions G) 1) :
      RepRing.mk _ 1 a ∈ J ↔ Fr a * x ∈ momentIdeal D 1 := by
    refine Iff.trans ?_ (Submodule.Quotient.mk_eq_zero _)
    exact (congrArg (Fr a • ·) hr).congr_left.symm
  have hJg (g : Points ℂ (ClassicalFunctions G) ℂ) (a) (ha : a ∈ J) : hP.point g.hom a ∈ J := by
    have h1 := sum_repAction_reynolds hb hFr hZ hq (μ := g.hom.toLinearMap) (map_one g.hom)
      (t := {()}) (m := fun _ => r.1) (c := fun _ => a) (fun _ _ => r.2) (by
        rw [Finset.sum_singleton, show repAction hb hFr hZ a r.1 = 0 from ha]
        exact zero_mem _)
    rw [Finset.sum_singleton, Finset.sum_singleton] at h1
    exact h1.trans ha
  by_contra hr0
  obtain ⟨χ, hχ, hχJ⟩ := exists_isClosedOrbit hP hJg fun h => hr0 <| Subtype.ext <| by
    have h1 : repAction hb hFr hZ 1 r.1 = 0 := (Ideal.eq_top_iff_one _).1 h
    rwa [map_one] at h1
  obtain ⟨ρ, rfl⟩ := exists_eval_eq χ
  have hG := isReductive_classicalFunctions G
  have hcomm : Commute (ρ.1 (.inl 0)) (ρ.1 (.inr 0)) := by
    simpa [commutatorProduct, commutatorElement_eq_one_iff_commute] using ρ.2
  obtain ⟨g, τ, v, μ, hτ, hv, hvt, hμ⟩ := exists_conj_dominant F hG hcomm
    (isSemisimple_of_isClosedOrbit hG hχ _) (isSemisimple_of_isClosedOrbit hG hχ _)
  have hg : ρ.eval.comp (hP.point g⁻¹.hom) =
      (ClassicalCharacterVariety.Representation.conj g ρ).eval := by
    rw [eval_comp_point, inv_inv]
  obtain ⟨s, hs, hsx⟩ := exists_mul_mem_momentIdeal hGq hD hFr hφ₀ hΔ
    (ρ := ClassicalCharacterVariety.Representation.conj g ρ) hτ hv hvt hμ hf hx
  exact hs (hg ▸ hχJ _ (hJg _ _ ((hJ s).2 hsx)))

/-- **The centre of the quantised character variety** of the torus consists of the values of the
quantum Frobenius. -/
theorem center_le_range (hGq : SatisfiesRootOfUnityAssumption G q) (hD : IsFactorisableBraiding D)
    (hFrS : IsReducedFrobeniusMap D 1 FrS) :
    Subalgebra.center ℂ (quantumCharacterVariety D 1) ≤ FrS.range := by
  classical
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  obtain ⟨φ₀, hφ₀, ⟨F⟩⟩ := exists_classicalRootDecomposition G
  obtain ⟨Δ, hΔ⟩ := exists_isDiscriminant F
  intro z hz
  obtain ⟨Fr, hFr, hS⟩ := hFrS
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ z.1
  obtain ⟨f, hf, c, hf0, h⟩ := exists_mul_eq_of_forall_minimalPrimes hGq hD hFr hS F hΔ.mem
    (fun τ => (hΔ.apply_ne_zero_iff τ).1) hΔ.exists_conj hx fun p hp hΔp =>
      exists_mul_sub_mem_momentIdeal hGq hD hFr hS hφ₀ F hΔ hz hx hp hΔp
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (z - FrS c).1
  refine ⟨c, (sub_eq_zero.1 (eq_zero_of_mul_mem_momentIdeal hGq hD hFr hφ₀ F hΔ hf0 ha
    ?_)).symm⟩
  have h1 : FrS ⟨_, hf⟩ * (z - FrS c) = 0 := by rw [mul_sub, h, sub_self]
  refine (Submodule.Quotient.mk_eq_zero _).1 ?_
  refine Eq.trans ?_ (congrArg Subtype.val h1)
  refine Eq.trans ?_ (congrArg (quantumCharacterVariety.mulRight (z - FrS c)) (hS f hf)).symm
  exact congrArg (Fr f • ·) ha

end StatementNotions.GenusOne
