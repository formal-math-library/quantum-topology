import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.ConeClosed
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.AnnihilatedImages
import Canon.Lemmas.LanglandsSpectral.LS.Proofs.ParabolicClause
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.VectorsOfRepresentations
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.ContinuedSupport
import Canon.Lemmas.MainEquivalence.SingularSupport.ClosedFunctionals
import Canon.Lemmas.MainEquivalence.SingularSupport.Proofs.ResidueCriterion

/-!
# Coherent sheaves on which the universal derivation acts

A coherent sheaf on the local systems of a reductive group has nilpotent singular support if it has
an operator that continues the universal derivation of representations at a point of the curve, and
its tensor products with the representations at this point have no endomorphisms of high degree.

## Main result

* `SatakeTheory.MainEquivalence.mem_supportedCoherent_of_continuesDerivation`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial AlgebraicGeometry DerivedGeometry InfinityCat
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne
  HopfAlgebra
open SSet (hoObj Quasicategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] preadditiveColours hasShiftColours

/-- **The singular support is nilpotent** for coherent sheaves on which the universal derivation
acts at a point of the curve. -/
theorem mem_supportedCoherent_of_continuesDerivation {k : Type u} [Field k] [CharZero k]
    [IsAlgClosed k] [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η)
    {G : (TrivialTorsors.sections k H : SSet.{u + 1}) ⟶ (QCohTensor BG : SSet.{u + 1})}
    (hG : IsRealisation η G)
    {w : NaturalDerivation (𝟭 (FDComod.{u, u} k H)) (coadjointComodule k H)} (hw : w.IsUniversal)
    {z : point k ⟶ tuplesDeRham X PUnit.{u + 1}} {F : sheafColours (tuplesDeRham X PUnit.{u + 1})}
    {ℓ : sheafColours (point k)} {τ : 𝟙_ _ ⟶ F} {χ : F ⟶ (constantColour _).obj ℓ}
    (hℓ : Nonempty (ℓ ≅ (toColours _).obj ((hoObj (structureSheaf (point k)) :
      StableHomotopy (isStableCategory_qcoh (point k)))⟦(2 : ℤ)⟧)))
    (hz : IsPointClass z τ χ)
    {γ : (ColourProduct.pointValues X hG.sheaves).obj (coadjointComodule k H) ⟶
      (colourPullback (forgetTuple X BG PUnit)).obj (pointCoefficients z ℓ
        ((ColourProduct.pointValues X hG.sheaves).obj (coadjointComodule k H)))}
    (hγ : IsPointGysin z τ χ γ) {x : (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
    (hx : x ∈ (supportedCoherent (localSystems X BG) ⊤).obj _)
    {b : (CoarseFunctor.toColours hm (localSystems X BG)).obj (hoObj x) ⟶
      _ ⊗ pointCoefficients z ℓ
        ((ColourProduct.pointValues X hG.sheaves).obj (coadjointComodule k H))}
    (hb : ContinuesDerivation hG.sheaves w γ b)
    (hb' : ∀ U {N : ColoursQCoh hm (localSystems X BG)} (_ : N ≅ (pullbackColourMap hm
      (pointSection _ z)).obj ((ColourProduct.pointValues X hG.sheaves).obj U) ⊗
        (CoarseFunctor.toColours hm (localSystems X BG)).obj (hoObj x)),
      ∃ n : ℤ, ∀ i, n < i → ∀ f : N ⟶ N⟦i⟧, f = 0) :
    x ∈ (supportedCoherent (localSystems X BG) (nilpotentSupport X H η)).obj _ := by
  have : Algebra.Smooth k H := hH.1
  have hY := (isQuasiSmoothStack_and_atlas_localSystems X hH BG η hη).1
  refine mem_supportedCoherent_of_residueSupport hY (isClosed_nilpotentSupport X hH hη) hx
    fun y hy M hM hMc Q hQ => ?_
  have hf := finiteType_zeroHomology_smoothPoints hY.2.1 y
  have : Algebra.FiniteType k (CommDGAlgCat.zeroHomology
      (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ y.1)).1) := hf
  obtain ⟨θ, hθ⟩ := exists_functionalPoint_eq_of_isMaximal (hY.isQuasiSmoothAlgebra y) hQ.1
  let K : CommAlgCat.{u} k := CommAlgCat.of k k
  have hKf : IsField K := Field.toIsField k
  have hKd : IsDomain K := hKf.isDomain
  have hK : Function.Bijective (algebraMap k K) := Function.bijective_id
  obtain ⟨Λ, rfl⟩ := hθ (K := K) (AlgHom.id k k)
  obtain ⟨σ, h, hh⟩ := exists_point_of_eval (K := K) y.1 ((AlgHom.id k k).comp θ)
  have hσ : (localSystems X BG).proj.app _ σ = constantVertex K := hh.1
  refine functionalPoint_mem_nilpotentSupport_of_continuesDerivation (hm := hm) hη hG hℓ hz hγ hb
    hb' hK hσ ?_ hH hw rfl hKf y (hY.isQuasiSmoothAlgebra y) hy hh hM hMc Λ hQ
  rw [← additiveColours_eq (hm := hm)]
  exact hasVectorsFrom_representations hH hη hG.isRepresentationClass_sheaves _
    (HomInitial.isStronglyInitial_identity σ) hKf ((proj_identityPoint _ σ).trans hσ)
    (pointSlice.leftFibrations_points _ σ) _

end SatakeTheory.MainEquivalence

end
