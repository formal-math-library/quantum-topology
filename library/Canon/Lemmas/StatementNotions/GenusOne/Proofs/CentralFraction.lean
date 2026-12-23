/-
Fractions of functions in the quantised character variety of the torus.
-/
import Canon.Lemmas.StatementNotions.CentreHigher.Proofs.Centre
import Canon.Lemmas.StatementNotions.GenusOne.NormalCharacterVariety

/-!
# Fractions in the quantised character variety of the torus

At a root of unity the quantised character variety of the torus is finite over the functions on the
character variety.  So an element whose product with a function `f` is a function `b` is integral
over them, and `b` is divisible by `f`, since the character variety is normal.

## Main results

* `StatementNotions.GenusOne.exists_frobenius_mul_eq`
-/

open ChainFactorization ClassicalCharacterVariety Polynomial QuantumGroup ShortProofs
open ShortProofs.GoodLocus StatementNotions.CommutingPairs

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}
  {FrS : CoordinateRing (ClassicalFunctions G) 1 →ₐ[ℂ] quantumCharacterVariety D 1}

/-- **An element that is a fraction of functions** on the character variety of the torus agrees with
a function where the denominator does not vanish. -/
theorem exists_frobenius_mul_eq (hGq : SatisfiesRootOfUnityAssumption G q)
    (hD : IsFactorisableBraiding D) (hFrS : IsReducedFrobeniusMap D 1 FrS)
    {z : quantumCharacterVariety D 1} {f b : CoordinateRing (ClassicalFunctions G) 1}
    (h : FrS f * z = FrS b) : ∃ c, FrS f * z = FrS f * FrS c := by
  classical
  have hb := hD.bicharacter_nsmul_left hGq.isFrobeniusOrder
  have hc := CentreHigher.mul_comm_of_isReducedFrobeniusMap hb hFrS
  have hinj := FrobeniusKernel.injective_of_isReducedFrobeniusMap hGq hb 1 hFrS
  have := finiteType_classicalFunctions G
  have := isDomain_classicalFunctions G
  let _ := FrS.toRingHom.toAlgebra' hc
  have : Module.Finite (CoordinateRing (ClassicalFunctions G) 1) (quantumCharacterVariety D 1) :=
    QuantumReduction.moduleFinite_quantumCharacterVariety hGq.isFrobeniusOrder hb hc hFrS
  obtain ⟨p, hp, hpz⟩ := IsIntegral.of_finite (CoordinateRing (ClassicalFunctions G) 1) z
  have h1 : (p.scaleRoots f).eval b = 0 := by
    refine hinj (Eq.trans ?_ (map_zero FrS).symm)
    have h2 := scaleRoots_eval₂_mul_of_commute FrS.toRingHom z f (hc _ z) (p := p) fun a b => hc a _
    rw [show eval₂ FrS.toRingHom z p = 0 from hpz, mul_zero] at h2
    exact (eval₂_at_apply FrS.toRingHom _).symm.trans
      ((congrArg (fun x => eval₂ FrS.toRingHom x _) h.symm).trans h2)
  have hG : HopfAlgebra.IsReductive ℂ (ClassicalFunctions G) :=
    SatakeCategory.isReductive_of_isActSemisimple
      (SurfaceRelations.isActSemisimple_of_hasStableComplements
        (hasStableComplements_classicalFunctions G))
  obtain ⟨φ₀, -, ⟨T⟩⟩ := exists_triangularFrame G
  have : Finite G.cartan.roots := G.isFiniteType.finite_roots
  obtain ⟨F⟩ := T.nonempty_rootDecomposition
  obtain ⟨μ, hμ⟩ := exists_isNormalizedIntegral_classicalFunctions G
  let v := (CoordinateRing (ClassicalFunctions G) 1).val.toRingHom
  obtain ⟨c, hc, hfc⟩ := exists_mul_eq_of_eval_scaleRoots F hG hμ f.2 b.2 (hp.map v) (by
    nontriviality RepRing (ClassicalFunctions G) 1
    have h2 : v f = f.1 := rfl
    rw [← h2, ← map_scaleRoots _ _ _ (by rw [hp.leadingCoeff, map_one]; exact one_ne_zero),
      eval_map]
    exact (eval₂_at_apply v _).trans ((congrArg v h1).trans (map_zero v)))
  exact ⟨⟨c, hc⟩, by rw [h, ← map_mul, ← Subtype.ext (a1 := f * ⟨c, hc⟩) (a2 := b) hfc]⟩

end StatementNotions.GenusOne

end
