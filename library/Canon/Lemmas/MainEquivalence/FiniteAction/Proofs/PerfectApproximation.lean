import Canon.Lemmas.LanglandsSpectral.LS.Proofs.ParabolicClause
import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.CoherentApproximation
import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.PoleIdeal

/-!
# Truncating coherent sheaves on the stack of local systems by compact ones

Every coherent sheaf on the stack of local systems of a reductive group on a curve has a map from a
compact object with cone below a given degree: local systems are a closed substack of a smooth
perfect stack, and their ideal is connective and has a dual.

## Main results

* `SatakeTheory.MainEquivalence.exists_triangle_of_mem_supportedCoherent`
-/

universe u

open CategoryTheory Pretriangulated Triangulated Simplicial Opposite SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack ClassicalLanglands LanglandsStatement LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open AlgebraicGeometry (Spec IsSmoothProjectiveCurve)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- **Compact sheaves approximate coherent sheaves** on the stack of local systems of a reductive
group. -/
theorem exists_triangle_of_mem_supportedCoherent {k H : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (hG : HopfAlgebra.IsReductive k H) {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η)
    {T : TStructure (StableHomotopy (isStableCategory_qcoh (localSystems X BG)))}
    (hT : ∀ E, T.le 0 E ↔ E.as.as ∈ connectiveSheaves (localSystems X BG))
    {M : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (hM : M.as.as ∈ (supportedCoherent (localSystems X BG) ⊤).obj (op ⦋0⦌))
    (a : ℤ) :
    ∃ (P N : StableHomotopy (isStableCategory_qcoh (localSystems X BG))) (p : P ⟶ M) (q : M ⟶ N)
      (δ : N ⟶ P⟦(1 : ℤ)⟧), Triangle.mk p q δ ∈ distTriang _ ∧ factorsFiniteSums.{u} _ P ∧
        T.le a N := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have : Algebra.Smooth k H := hG.1
  obtain ⟨P, -, ι, u, h, hY, hs, hi, Q, ⟨G, adj, q, δ, hQ⟩, hc, Q', ⟨_⟩⟩ :=
    exists_poleModel_isUnitFibre (X := X) hη hG hm
  obtain ⟨-, v, hv⟩ := isQuasiSmoothStack_and_atlas_localSystems X hG BG η hη
  exact exists_triangle_of_isCoherent (isPerfectArtinStack_localSystems hG hη) hv hY hs hi adj hQ
    (Q' := Q') hc ((hoToColours hm _).asEquivalence.counitIso.app Q) hT hM a

end SatakeTheory.MainEquivalence

end
