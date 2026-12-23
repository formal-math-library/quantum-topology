import Canon.Other.Proofs.CharacterVariety.KnotAPolynomial
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.DegreeBound
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.PeripheralTrace
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Recurrence.LinearFactor
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TwoBridgeAJ.Conclusion

/-!
# The recurrence polynomial at `t = -1` of a knot with an irreducible A-polynomial

The peripheral elements act on the eigenvalue germs by the eigenvalues, so the trace on the
localised skein module that these germs give takes the parallels on the shell to
`(-1) ^ k (ℓ ^ k + ℓ ^ (-k))` and `-(ℓ ^ k M + ℓ ^ (-k) M⁻¹)`. If as many classes as the degree of
the A-polynomial span that module and the A-polynomial without `L - 1` is irreducible, the
recurrence polynomial is the A-polynomial at `t = -1` up to a factor in `M`.

## Main results

* `Canon.Knot.mEssentiallyEqual_reduceAtNegOne_of_span`
-/

noncomputable section

open Polynomial LaurentPolynomial Canon.KnotPolynomial Canon.CharacterVariety Canon.QuantumTorus
open Canon.Skein Canon.Skein.Torus
open scoped Manifold MatrixGroups

namespace Canon.Knot

open Skein.SpaceBracket (evalAt)

/-- For a knot whose localised skein module is spanned by as many elements as the degree of the
A-polynomial, with an A-polynomial that is irreducible over `ℤ` without `L - 1`, a recurrence
polynomial of degree at least two, unless the A-polynomial is linear, is the A-polynomial at
`t = -1` up to a factor in `M`. -/
theorem mEssentiallyEqual_reduceAtNegOne_of_span {K : Knot} {D : LinkDiagram}
    (hD : D.Represents K.1) {A : ℂ[X][X]} (hA : IsReducedKnotAPolynomial K.1.sphereImage A)
    (g : Fin ((Polynomial.X - 1) * A).natDegree → K.LocalizedSkeinModule)
    (hg : Submodule.span LocalizedMeridianRing (Set.range g) = ⊤)
    (hirr : ∃ B : ℤ[X][X], Irreducible B ∧
      B.map (Polynomial.mapRingHom (Int.castRingHom ℂ)) = A)
    {α : (ℤ[T;T⁻¹])[X][X]} (hα : IsRecurrencePolynomial laurentComplexification variableSquare
      (fun n => laurentComplexification (D.coloredJones n)) α)
    (hdeg : A.natDegree ≠ 0 → 2 ≤ α.natDegree) :
    MEssentiallyEqual (reduceAtNegOne α) ((Polynomial.X - 1) * A) := by
  obtain ⟨τ', hτ', ho', hS', hK', hA'⟩ := hA
  obtain ⟨τ, hτ, hi, ho, hrange, hlink, hval⟩ := KnotPolynomial.exists_colouredTube tUnit K.2
  have : Subsingleton (Fin K.1.numComponents) := Fin.subsingleton_iff_le_one.2 K.2.le
  let i₀ : Fin K.1.numComponents := ⟨0, Nat.one_pos.trans_eq K.2.symm⟩
  have hcore : Set.range (fun z : Circle => τ (z, 0)) = K.1.image := by
    rw [hrange i₀]
    exact subset_antisymm (Set.subset_iUnion (fun i => Set.range (K.1.curve i)) i₀)
      (Set.iUnion_subset fun i => by rw [Subsingleton.elim i i₀])
  obtain ⟨ρ, hρ, hρ'⟩ :=
    exists_eigenvalueGermRepresentation hτ'.meridianClass hτ'.longitudeClass
  obtain ⟨ψ, hψ, hψv⟩ :=
    exists_peripheralTrace hτ hi ho hcore hlink hτ' ho' hS' hK' ρ hρ
  have hkj : ∀ (k : ℕ) (j : ℕ),
      ψ (skeinClass (shellSkein hτ hi ho hcore tUnit (threaded tUnit (k : ℤ) (j : ℤ)))) =
        (((-1) ^ ((k : ℤ) + j + k * j) : (EigenvalueGerm hτ'.meridianClass hτ'.longitudeClass)ˣ) :
            EigenvalueGerm hτ'.meridianClass hτ'.longitudeClass) *
          (((longitudeGerm hτ'.meridianClass hτ'.longitudeClass : _ˣ) : EigenvalueGerm
              hτ'.meridianClass hτ'.longitudeClass) ^ k *
              algebraMap (RatFunc ℂ) _ (RatFunc.X ^ j) +
            (((longitudeGerm hτ'.meridianClass hτ'.longitudeClass)⁻¹ : (EigenvalueGerm
                hτ'.meridianClass hτ'.longitudeClass)ˣ) :
                EigenvalueGerm hτ'.meridianClass hτ'.longitudeClass) ^ k *
              algebraMap (RatFunc ℂ) _ (RatFunc.X⁻¹ ^ j)) := fun k j => by
    rw [hψv, zpow_natCast, zpow_natCast, slTrace, hρ']
  have hJ : (fun n => laurentComplexification (D.coloredJones n)) =
      KnotPolynomial.collarPairing (SpaceBracket.spaceBracket tUnit ∘ₗ
        SkeinModule.map _ tUnit (hτ.comp SolidTorus.contMDiff_tube)
          (hi.comp SolidTorus.tube_injective)
          (KnotPolynomial.isOrientationPreserving_comp_tube hτ ho)) 1 := funext fun n => by
    rw [← evalAt_tUnit]
    exact (collarPairing_one_tube hτ hi ho tUnit (hval D hD) n).symm
  refine mEssentiallyEqual_of_span_localizedModule hA'
    (fun L U h n => sphereExteriorPairing_meridian hτ hi ho hcore tUnit h n)
    (KnotPolynomial.isPeripheralPairing_collarPairing _)
    (sphereExteriorPairing_shellSkein hτ hi ho hcore tUnit) hψ (fun k => ?_) (fun k => ?_) rfl g hg
    hirr (hJ ▸ hα) (eval_one_reduceAtNegOne hD hα) hdeg
  · refine (hkj k 0).trans ?_
    simp
  · refine (hkj k 1).trans ?_
    rw [Odd.neg_one_zpow ⟨k, by push_cast; ring⟩]
    simp

end Canon.Knot

end
