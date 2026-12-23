/-
The class functions of a loop family on the pull-backs of classical representations.
-/
import Canon.Lemmas.StatementNotions.GenusOne.ClassFunctionTorus
import Canon.Lemmas.StatementNotions.GenusOne.ClassicalCharacters
import Canon.Lemmas.StatementNotions.GenusOne.CoveringWeights
import Canon.Lemmas.StatementNotions.SurfaceRelations.ReductiveGroup

/-!
# Classical traces of a loop family

Lemmas only.  The quantum traces of a loop family are functions `c f` of the invariant functions `f`
on the torus.  On the pull-backs by the quantum Frobenius they are traces, so the functions
`x ↦ f (l x)` go to the class functions of the classical group.

## Main result

* `StatementNotions.GenusOne.classTrace_powerInvariants`: the class functions `f (l x)`.
-/

open ChainFactorization QuantumGroup SatakeCategory StatementNotions.SmallHopf TensorProduct
open ChainFactorization.IsFrobeniusMap (pullFree)
open FurtherNotions.QuantumGroup.ReductiveDatum ShortProofs.GoodLocus

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)]
  {B : Type*} [Ring B] [Algebra ℂ B] {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B}

/-- **The class functions `f (l x)` of a loop family** are those of the classical group: on the
pull-backs by the quantum Frobenius the quantum traces are traces. -/
theorem classTrace_powerInvariants {μ : Λ →+ ℤ}
    {c : torusInvariants ℂ (Subgroup.closure (Set.range (rootDatum G).reflection)) →ₗ[ℂ] B}
    (hc : ∀ V, c ⟨repCharacter V, repCharacter_mem_torusInvariants V⟩ =
      entriesOf (X V) (quantumTrace μ V)) {j : ClassicalFunctions G →ₗ[ℂ] B}
    (hj : ∀ (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V],
      entriesOf (X (pullFree hq.1 V)) (LinearMap.trace ℂ V.V) = j (characterFunction V))
    {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (hφ₀ : IsWeightTorus G φ₀)
    {δ : ClassicalFunctions G} (hδ : δ ∈ classFunctions ℂ (ClassicalFunctions G))
    {f : torusInvariants ℂ (Subgroup.closure (Set.range (rootDatum G).reflection))}
    (hf : f.1 = φ₀ δ) : c (powerInvariants _ (orderOf q) f) = j δ := by
  have := finiteType_classicalFunctions G
  have := isDomain_classicalFunctions G
  have : Fintype G.cartan.roots := G.isFiniteType.finite_roots.fintype
  obtain ⟨F⟩ := hφ₀.nonempty_rootDecomposition
  obtain ⟨T, -, -⟩ := F.exists_triangularFrame (base G) (fun i => F.rootVec i)
    (fun i l => F.lie_torus l i) fun i => F.rootVec_ne_zero i
  have hss := StatementNotions.SurfaceRelations.isActSemisimple_of_hasStableComplements
    (hasStableComplements_classicalFunctions G)
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (hφ₀.mem_span_characterFunction hq.1 (mem_torusInvariants_iff.1 f.2))
  let ch (V : {V : ClassicalRep G ℂ // Module.Finite ℂ V.V}) : ClassicalFunctions G :=
    have := V.2
    characterFunction V.1
  let pb (V : {V : ClassicalRep G ℂ // Module.Finite ℂ V.V}) : FreeLusztigRep G ℂ q :=
    have := V.2
    pullFree hq.1 V.1
  have h1 : δ = a.sum fun V r => r • ch V := by
    refine sub_eq_zero.1 (eq_zero_of_mem_classFunctions T hss (sub_mem hδ (sum_mem fun V _ =>
      Subalgebra.smul_mem _ (have := V.2; characterFunction_mem_classFunctions V.1) _)) ?_)
    rw [map_sub, ← hf, ← ha, sub_eq_zero, map_finsuppSum]
    simp only [map_smul]
    rfl
  have h2 : powerInvariants _ (orderOf q) f = a.sum fun V r =>
      r • ⟨repCharacter (pb V), repCharacter_mem_torusInvariants _⟩ := by
    refine Subtype.ext ?_
    change torusPower ℂ Λ (orderOf q) f.1 = _
    rw [← ha, Finsupp.sum, Finsupp.sum, map_sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun V _ => ?_
    have := V.2
    rw [map_smul, hφ₀.torusPower_characterFunction hq.1]
    rfl
  rw [h1, h2, map_finsuppSum, map_finsuppSum]
  refine Finset.sum_congr rfl fun V _ => ?_
  have := V.2
  have h3 : rep (pullFree hq.1 V.1) (K G q (-μ)) = 1 := LinearMap.ext fun v =>
    ReductiveDatum.IsQuantumFrobenius.pullback_K_apply V.1.ρ (G.restrictedFrobenius q) (-μ) v
  have h4 : SmallHopf.quantumTrace μ (pullFree hq.1 V.1) = LinearMap.trace ℂ V.1.V := by
    rw [SmallHopf.quantumTrace, h3]
    exact LinearMap.ext fun f => congrArg _ (one_mul f)
  refine (map_smul c _ _).trans ((congrArg _ ?_).trans (map_smul j _ _).symm)
  exact (hc _).trans ((congrArg _ h4).trans (hj V.1))

end StatementNotions.GenusOne

end
