import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.UnitPoints
import Canon.Lemmas.MainEquivalence.HighestParts.LinearGroup
import Canon.Lemmas.MainEquivalence.LeviDatum.RestrictedWeights
import Canon.Lemmas.MainEquivalence.LeviDatum.StandardStack
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.TwistedRestrictions

/-!
# The edges of maximal parabolic subgroups

A left adjoint of a Langlands functor is bijective on the maps from the structure sheaf to the edges
of a maximal parabolic subgroup of the dual group: there are no such maps, and none between the
images.

## Main results

* `SatakeTheory.MainEquivalence.hasEdges_of_isDominant`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsTheory LanglandsSpectral ClassicalLanglands
  HopfAlgebra _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff)
  {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {l : Module.Dual ℤ Λ →+ ℤ} {π : Hd →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A}
  {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} (hD : IsLeviDatum Pd.torus l π ι ρ ζ)
  {BM : Prestack k} {ηM : classifyingPoints k B ⟶ BM.obj} (hηM : IsClassifyingStack k B ηM)
  (D : ParabolicStack π ι ρ η ηM) (x : point k ⟶ schemeDeRham X)

include hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' adj hD hηM

/-- **The edges of a maximal standard parabolic subgroup** of the dual group: a left adjoint of a
Langlands functor is bijective on the maps from the structure sheaf to them. -/
theorem hasEdges_of_isDominant {α : Module.Dual ℤ Λ} (hα : α ∈ Pd.toBorelTorus.simpleRoots)
    (h₀ : 0 < l α) (h : ∀ β ∈ Pd.toBorelTorus.simpleRoots, β ≠ α → l β = 0) :
    D.HasEdges X x ζ (unitBijective e) := by
  have := isDomain_of_connectedSpace k Hd
  obtain ⟨ι', ρ', η', hD', hη', h₁, h₂, h₃⟩ := hD.exists_standard D
  let D' : ParabolicStack _ ι' ρ' η ηM :=
    ⟨D.stack, η', hη', D.toWhole, h₁, D.ofLevi, h₂, D.toLevi, h₃⟩
  have hl : Pd.toBorelTorus.IsDominant l :=
    BorelTorus.isDominant_of_forall_simpleRoots hGd _ fun β hβ => by
      by_cases hβα : β = α
      · exact hβα ▸ h₀.le
      · exact (h β hβ hβα).ge
  have hl₀ : ∃ α ∈ Pd.toBorelTorus.roots, l α ≠ 0 :=
    ⟨α, BorelTorus.positiveRoots_subset _ (BorelTorus.simpleRoots_subset _ hα), h₀.ne'⟩
  obtain ⟨μ, hμ, -, -, hlμ⟩ := exists_isDominantWeight_of_isDominant hGd Pd.toBorelTorus hl
  obtain ⟨a, g, ha, haμ, hm⟩ :=
    exists_isCellFunction_of_isDominantWeight hGd Pd.toBorelTorus hl hμ hlμ
  intro d E hE hd R b
  obtain ⟨𝒬, _, h𝒬⟩ :=
    exists_isLocalizing_directImage hGd hD hη hηM D b (isCocomplete_halfTwisted L) hc adj
  obtain ⟨_, -⟩ := exists_isLocalizing_unitBijective hGd hη hc adj
  refine Functor.homBijectiveFrom_of_eq_zero
    (directImage_eq_zero_of_isWeightColour hGd hD hηM D b hE hd) ?_
  obtain ⟨j, V, w, v, N, hV, hw, hN⟩ := hE
  let r : reducedSystems x D.ofLevi ⟶ localSystems X D.stack := fibreProduct.fst _ _
  have hE' := hN.pullback (D.toLeviSystems X x)
  rw [show D.toLeviSystems X x = r ≫ localSystemsMap X D.toLevi from rfl,
    prodMap_comp_universalMap, isColour_comp_iff] at hE'
  exact (h𝒬 _).1 <| hE'.prop_of_isCellFunction hη' ha hm (W := -1) (by omega)
    (fun i => hD'.hasWeightsLE_restrictRep (hV i).2.1)
    (fun i => isRepresentationClass_restrictRep h₃ (hV i).2.2) 𝒬
    fun w' V' b' v' E' hw' hV' hv' hE' => (h𝒬 _).2 <| eq_zero_of_twistedReps hθ hθω hG hGd hdual hη
      hL hS hcoeff hc hc' adj x hηM hD' D' hl hl₀ ha haμ hlμ (by omega) hV' hv' hE' b

end SatakeTheory.MainEquivalence
