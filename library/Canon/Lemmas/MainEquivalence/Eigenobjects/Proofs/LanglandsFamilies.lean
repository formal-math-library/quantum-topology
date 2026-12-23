import Canon.Lemmas.LanglandsTheory.DetRatio.Exists
import Canon.Lemmas.MainEquivalence.Action.Proofs.KernelFunctors
import Canon.Lemmas.MainEquivalence.Eigenobjects.Proofs.AffineFamilies

/-!
# Values of left adjoints at families of local systems

The left adjoint of a Langlands functor takes a family of local systems over an affine scheme to a
half-twisted crystal that does not vary along the curve.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main result

* `SatakeTheory.MainEquivalence.hasNoCodirection_of_family`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement ClassicalLanglands LanglandsTheory LanglandsSpectral InfinityCat
  SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}

/-- **The value at a family of local systems** over an affine scheme does not vary along the
curve. -/
theorem hasNoCodirection_of_family (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
    (hS : IsSatakeMap P Pd η S) (hc : SSet.PreservesSmallColimits.{u} c)
    (hc' : HasLanglandsLaws η S coeff c)
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)} (adj : e ⊣ StableHomotopy.map _ _ c)
    {T : Prestack k} {x : T.points _⦋0⦌} (hx : IsStronglyInitial x)
    {σ : T ⟶ localSystems X BG} {Q : StableHomotopy (isStableCategory_qcoh T) ⥤
      StableHomotopy (isStableCategory_qcoh (localSystems X BG))} (adjQ : hoPull σ ⊣ Q)
    {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A]
    {β : A →ₐ[k] End ((ofHalfTwisted L).obj (e.obj (Q.obj (CoarseFunctor.unitObject T))))}
    (hβ : ∀ f : End (CoarseFunctor.unitObject T),
      ∃ a, β a = (ofHalfTwisted L).map (e.map (Q.map f))) : HasNoCodirection η S β := by
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨χ, hχ⟩ := exists_isDetRatio.{u, u + 1} hG hL
  have hX := leftFibrations_chains (X := X) hG
  obtain ⟨c₁, e₁, adj₁, hc₁, he⟩ := exists_labelledAdjoint hG hGd hη hL hS hc hc' adj
    (hX.2 L χ hχ) 0
  obtain ⟨b, hb⟩ := exists_isColourValue hS.1 (hX.2 L χ hχ) (L := L) hX.1
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ) 0
  obtain ⟨z, hz⟩ := exists_isStronglyInitial_dgPoints_of_point (isEquivalence_toAnimated (k := k))
    ⟨x, hx⟩
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwistedProd L _) (hD := isStableCategory_qcoh _)
    hc₁.preservesSmallColimits
  let P₁ : StableHomotopy (isStableCategory_qcoh (prod (localSystems X BG)
    (tuplesDeRham X (RanTuples.Labels.{u} 0)))) ⥤ _ := e₁
  have : P₁.Additive := adj₁.left_adjoint_additive
  obtain ⟨Q₁, _, hQ⟩ := exists_isLabelledPair_pushforward (P₁ := P₁) he
    (isPerfectArtinStack_localSystems hGd hη) hz adjQ
  exact ⟨χ, hχ, hS.1, hX.2 L χ hχ, b, hb, hasNoCodirectionFor_of_isLabelledPair hG hη (hS := hS) hQ
    hz hb (Iso.refl _) fun f => (hβ f).imp fun a ha => ha.trans (by simp)⟩

end SatakeTheory.MainEquivalence

end
