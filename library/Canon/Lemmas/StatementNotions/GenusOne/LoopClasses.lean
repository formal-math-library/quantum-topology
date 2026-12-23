/-
The class functions of a loop in the quantised character variety.
-/
import Canon.Lemmas.Hopf.BialgHomAntipode
import Canon.Lemmas.SatakeCategory.DualGroup.TorusAutomorphism
import Canon.Lemmas.StatementNotions.GenusOne.ClassicalTraces
import Canon.Lemmas.StatementNotions.GenusOne.InvariantTraces
import Canon.Lemmas.StatementNotions.GenusOne.RightMultiplication
import Canon.Lemmas.StatementNotions.SmallHopf.AntipodeSquare

/-!
# Class functions of loops in the quantised character variety

The quantum traces of the matrices of a loop are invariant.  So the functions on the torus that the
Weyl group fixes map to the quantised character variety, and on the functions `f (l x)`, for `l` the
order of `q`, this is the quantum Frobenius on the class functions of the loop.

## Main results

* `StatementNotions.GenusOne.invertInvariants`: the inversion of the torus on the invariants.
* `StatementNotions.GenusOne.exists_classFunctions_loop`: the class functions of a loop.
-/

open ChainFactorization QuantumGroup StatementNotions.SmallHopf TensorProduct
open ChainFactorization.IsFrobeniusMap (pullFree)
open AffineGroup ClassicalCharacterVariety FurtherNotions.QuantumGroup.ReductiveDatum
open FurtherTheory.CharacterVariety SatakeCategory
open HopfAlgebra (antipode antipodeAlgHom)

noncomputable section

namespace StatementNotions.GenusOne

section Inversion

variable {k : Type*} [Field k]

/-- Class functions are stable under the inversion. -/
theorem antipode_mem_classFunctions {H : Type*} [CommRing H] [HopfAlgebra k H] {δ : H}
    (hδ : δ ∈ classFunctions k H) : antipode k δ ∈ classFunctions k H :=
  mem_classFunctions.2 fun g => (Hopf.bialgHom_antipode (HopfAlgebra.pointConjugationHom g) δ).trans
    (congrArg _ (mem_classFunctions.1 hδ g))

variable {Λ : Type*} [AddCommGroup Λ] (W : Subgroup (Λ ≃ₗ[ℤ] Λ))

/-- The inversion of the torus on the invariants. -/
def invertInvariants : torusInvariants k W →ₐ[k] torusInvariants k W :=
  ((antipodeAlgHom k (AddMonoidAlgebra k Λ)).comp (torusInvariants k W).val).codRestrict _
    fun f w hw => by
      have h : (AddMonoidAlgebra.domCongr k k w.toAddEquiv).toAlgHom.comp
          (antipodeAlgHom k (AddMonoidAlgebra k Λ)) =
            (antipodeAlgHom k (AddMonoidAlgebra k Λ)).comp
              (AddMonoidAlgebra.domCongr k k w.toAddEquiv).toAlgHom :=
        AddMonoidAlgebra.algHom_ext (fun x => by simp) (Subsingleton.elim _ _)
      exact (DFunLike.congr_fun h f.1).trans (congrArg (antipodeAlgHom k _) (f.2 w hw))

theorem invertInvariants_powerInvariants (l : ℕ) (f : torusInvariants k W) :
    invertInvariants W (powerInvariants W l f) = powerInvariants W l (invertInvariants W f) := by
  have h : (antipodeAlgHom k (AddMonoidAlgebra k Λ)).comp (torusPower k Λ l) =
      (torusPower k Λ l).comp (antipodeAlgHom k (AddMonoidAlgebra k Λ)) :=
    AddMonoidAlgebra.algHom_ext (fun x => by simp [torusPower_single]) (Subsingleton.elim _ _)
  exact Subtype.ext (DFunLike.congr_fun h f.1)

end Inversion

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}
  {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}

/-- **The class functions of a loop** in the quantised character variety. -/
theorem exists_classFunctions_loop (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    (hFr : IsFrobeniusMap D g Fr)
    {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} (hφ₀ : IsWeightTorus G φ₀)
    (s : Loops g) :
    ∃ c : torusInvariants ℂ (Subgroup.closure (Set.range (rootDatum G).reflection)) →ₐ[ℂ]
        quantumCharacterVariety D g,
      ∀ δ ∈ classFunctions ℂ (ClassicalFunctions G), ∀ f, f.1 = φ₀ δ →
        (c (powerInvariants _ (orderOf q) f)).1 =
          Submodule.Quotient.mk (Fr ((universalPoint (ClassicalFunctions G) g s).hom δ)) := by
  obtain ⟨hq, -⟩ := id hFr
  have : Fact (G.IsFrobeniusOrder q) := ⟨hq⟩
  have key {l : SurfaceLoop g} (hl : l ∈ ModuliGenerators.positiveLoops g)
      {y : Points ℂ (ClassicalFunctions G) (FramedRing (ClassicalFunctions G) g)}
      (hy : ∀ (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V],
        Algebra.TensorProduct.map (AlgHom.id ℂ _) Fr (pointMatrix V y) =
          loopMatrix D g l (pullFree hq V)) :
      ∃ c : torusInvariants ℂ (Subgroup.closure (Set.range (rootDatum G).reflection)) →ₐ[ℂ]
          quantumCharacterVariety D g,
        ∀ δ ∈ classFunctions ℂ (ClassicalFunctions G), ∀ f, f.1 = φ₀ δ →
          (c (powerInvariants _ (orderOf q) f)).1 = Submodule.Quotient.mk (Fr (y.hom δ)) := by
    obtain ⟨c, hc⟩ := exists_classTrace hD SmallHopf.antipode_antipode
      (isLoopFamily_loopMatrix (D := D) hl)
    refine ⟨invariantClass c fun f h => act_classTrace l (c := c.toLinearMap) hc h f,
      fun δ hδ f hf => congrArg Submodule.Quotient.mk (classTrace_powerInvariants
        (c := c.toLinearMap) (j := (Fr.comp y.hom).toLinearMap) hc (fun V _ => ?_) hφ₀ hδ hf)⟩
    have h : entriesOf (Algebra.TensorProduct.map (AlgHom.id ℂ _) Fr (pointMatrix V y))
        (LinearMap.trace ℂ V.V) = Fr (y.hom (characterFunction V)) := by
      rw [entriesOf_map, entriesOf_pointMatrix_trace]
    exact (congrArg (entriesOf · (LinearMap.trace ℂ V.V)) (hy V).symm).trans h
  rcases s with n | n
  · exact key ⟨n, .inr rfl⟩ fun V _ =>
      IsFrobeniusMap.map_pointMatrix_universalPoint hq V hFr (.inl n)
  · obtain ⟨c, hc⟩ := key ⟨n, .inl rfl⟩ fun V _ =>
      IsFrobeniusMap.map_pointMatrix_universalPoint_inv hq V hFr (.inr n)
    refine ⟨c.comp (invertInvariants _), fun δ hδ f hf => ?_⟩
    rw [AlgHom.comp_apply, invertInvariants_powerInvariants,
      hc _ (antipode_mem_classFunctions hδ) _ ((congrArg _ hf).trans
        (Hopf.bialgHom_antipode φ₀ δ).symm), ← Points.inv_hom_apply, inv_inv]

end StatementNotions.GenusOne

end
