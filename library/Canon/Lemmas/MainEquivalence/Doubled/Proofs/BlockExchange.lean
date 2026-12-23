import Canon.Lemmas.DerivedGeometry.SchemeStacks.Existence
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.FunctorExists
import Canon.Lemmas.MainEquivalence.Doubled.BlockConjugation
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.BlockStacks
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.ExchangedMaps
import Canon.Lemmas.MainEquivalence.Groups.MaximalLevi
import Canon.Lemmas.MainEquivalence.LeviDatum.Conjugation
import Canon.Lemmas.MainEquivalence.LeviDatum.Dominant
import Canon.Lemmas.MainEquivalence.LeviDatum.Opposite
import Canon.Lemmas.MainEquivalence.Parabolic.Proofs.ConjugateStack
import Canon.Lemmas.MainEquivalence.Parabolic.StandardDatum
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.MaximalEdges
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WeightedValues

/-!
# The exchange of values for a doubled Levi subgroup

Let a doubled group `M` of `G` be the Levi subgroup of two blocks in a larger group `G₂`.  The
values of the Langlands functor of `G₂` at the inverse images along the two maps from the dual group
of `M` to that of `G` agree.

## Main results

* `SatakeTheory.MainEquivalence.eq_zero_of_isWeightColour`: there are no values at the colours of
  weights other than zero of a maximal Levi subgroup.
* `SatakeTheory.MainEquivalence.exists_blockExchange`: the exchange of the values.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsTheory LanglandsSpectral ClassicalLanglands HopfAlgebra
  SatakeTheory.Parabolic PositiveGradedBialgebra SatakeTheory.CoarseFunctor _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

section Levi

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  (hG : IsReductive k H) {P : Pinning k H Λ} (hGd : IsReductive k Hd)
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
  {Y : StackLine (bunStack X (hopfGroup k H))} (hY : IsDetLine Y)
  {coeff : (LanglandsStatement.halfTwisted Y : SSet.{u + 1}) ⟶ QCoh (point k)}
  (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff)
  {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {l : Module.Dual ℤ Λ →+ ℤ} {π : Hd →ₐc[k] A} {κ : A →ₐc[k] B} {ρ : B →ₐc[k] A}
  {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} (hD : IsLeviDatum Pd.torus l π κ ρ ζ)
  {α : Module.Dual ℤ Λ} (hα : α ∈ Pd.toBorelTorus.simpleRoots) (h₀ : 0 < l α)
  (h : ∀ β ∈ Pd.toBorelTorus.simpleRoots, β ≠ α → l β = 0)

include hθ hθω hG hGd hdual hY hcoeff hD hα h₀ h

/-- **No values at colours of weights other than zero**, for a maximal Levi subgroup. -/
theorem eq_zero_of_isWeightColour {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
    (hη : IsClassifyingStack k Hd η)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    {c : (LanglandsStatement.halfTwisted Y : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted Y)}
    (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted Y)
      (isStableCategory_qcoh (localSystems X BG)) c)
    {BM : Prestack k} {ηM : classifyingPoints k B ⟶ BM.obj} (hηM : IsClassifyingStack k B ηM)
    (D : ParabolicStack π κ ρ η ηM) {R : _}
    (a : inverseImage (localSystemsMap X (D.ofLevi ≫ D.toWhole)) ⊣ R) {d : ℤ} (hd : d ≠ 0) {E : _}
    (hE : IsWeightColour X ηM ζ d E) (i : ℤ)
    (f : e.obj (unitObject (localSystems X BG)) ⟶ (e.obj (R.obj E))⟦i⟧) : f = 0 := by
  obtain ⟨z⟩ := Tori.nonempty_curvePoint (X := X)
  let x : point k ⟶ schemeDeRham X := BasePoint.baseSection k ≫ ClassicalPrestack.deRhamMap
    (ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map z))
  obtain ⟨A', _, _, π', ι', ρ', ζ', hD', hι⟩ := hD.exists_neg
  obtain ⟨D'⟩ := nonempty_parabolicStack (π := π') (ι := ι') (ρ := ρ') hη hηM
  obtain ⟨g, s, hg, hs, hl⟩ := exists_isDominant_comp hGd Pd.toBorelTorus (-l)
  obtain ⟨α', hα', h₀', h'⟩ := exists_simpleRoot hGd hα h₀ h hs hl
  have hE' : D'.HasEdges X x ζ' (unitBijective e) :=
    hasEdges_of_isDominant hθ hθω hG hGd hdual hη hY hS hcoeff hc hc' adj
      (hD'.comp_pointConjugationHom hg) hηM (D'.conjugate g) x hα' h₀' h'
  exact eq_zero_of_weights hGd hη hηM hD D x hD' hι D' hc adj
    (hasEdges_of_isDominant hθ hθω hG hGd hdual hη hY hS hcoeff hc hc' adj hD hηM D x hα h₀ h) hE'
    (fun 𝒬 _ h𝒬 => h𝒬 _ ⟨d, hd, hE⟩) a f

/-- **No values at colours of weights other than zero**, for a model of the stacks. -/
theorem eq_zero_of_isWeightColour_map {L : Over (animatedAlgebras k) ⥤ Prestack k}
    {η : 𝟭 _ ⟶ L ⋙ ObjectProperty.ι _} (hη : ∀ A, IsUniversalMapTo IsDerivedStack (η.app A))
    {S : representationFamily X (stackOf L Hd) ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus (η.app (classifyingPoints k Hd)) S)
    {c : (LanglandsStatement.halfTwisted Y : SSet.{u + 1}) ⟶ QCoh (localSystems X (stackOf L Hd))}
    (hc : SSet.PreservesSmallColimits.{u} c)
    (hc' : HasLanglandsLaws (η.app (classifyingPoints k Hd)) S coeff c)
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X (stackOf L Hd))) ⥤
      StableHomotopy (isStableCategory_halfTwisted Y)}
    (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted Y)
      (isStableCategory_qcoh (localSystems X (stackOf L Hd))) c)
    {ι : Hd →ₐc[k] B} (hι : κ.comp π = ι) {R : _} (a : inverseImage (systemMap X L ι) ⊣ R) {d : ℤ}
    (hd : d ≠ 0) {E : _} (hE : IsWeightColour X (η.app (classifyingPoints k B)) ζ d E) (i : ℤ)
    (f : e.obj (unitObject _) ⟶ (e.obj (R.obj E))⟦i⟧) : f = 0 := by
  let Q : ParabolicStack π κ ρ (η.app (classifyingPoints k Hd)) (η.app (classifyingPoints k B)) :=
    { stack := stackOf L A
      toStack := η.app _
      isClassifyingStack := hη _
      toWhole := L.map (classifyingPointsMap π)
      isInduced_toWhole := isInducedClassifyingMap_map η π
      ofLevi := L.map (classifyingPointsMap κ)
      isInduced_ofLevi := isInducedClassifyingMap_map η κ
      toLevi := L.map (classifyingPointsMap ρ)
      isInduced_toLevi := isInducedClassifyingMap_map η ρ }
  have hQ : localSystemsMap X (Q.ofLevi ≫ Q.toWhole) = systemMap X L ι :=
    congrArg (localSystemsMap X) ((L.map_comp _ _).symm.trans
      (congrArg L.map ((classifyingPointsMap_comp π κ).trans (congrArg classifyingPointsMap hι))))
  exact eq_zero_of_isWeightColour hθ hθω hG hGd hdual hY hcoeff hD hα h₀ h (hη _) hS hc hc' adj
    (hη _) Q (hQ ▸ a) hd hE i f

end Levi

/-- The inclusion of a standard Levi subgroup through its parabolic subgroup. -/
theorem inclusionHom_comp_mkBialgHom {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [AddCommGroup Λ] (φ : H →ₐc[k] AddMonoidAlgebra k Λ) (l : Λ →+ ℤ) :
    (inclusionHom (k := k) (attractorIdeal_le_fixedIdeal (innerAction φ) l)).comp
      (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction φ) l)) =
        Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction φ) l) :=
  BialgHom.ext fun _ => rfl

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  (hGd : IsReductive k Hd)
  {H₂ : Type u} [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  [ConnectedSpace (PrimeSpectrum H₂)]
  {Λ₂ : Type u} [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  {Hd₂ : Type u} [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₂)]
  {Z : Type u} [AddCommGroup Z] [Module.Free ℤ Z] [Module.Finite ℤ Z]
  (hG₂ : IsReductive k H₂) {P₂ : Pinning k H₂ Λ₂} (hGd₂ : IsReductive k Hd₂)
  {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)} (hdual₂ : P₂.IsDual Pd₂) {l : Λ₂ →+ ℤ}
  (hl : P₂.IsDominant l) {m : Module.Dual ℤ Λ₂ →+ ℤ} (hm : Pd₂.IsDominant m)
  {M : DoubledGroup Z P Pd (leviPinning hG₂ P₂ hl) (leviPinning hGd₂ Pd₂ hm)} {n : ℕ}
  {β : Fin n → Module.Dual ℤ Λ} {β' : Fin (2 * n + 1) → Module.Dual ℤ Λ₂}
  (hM : M.IsBlockLevi Pd₂ m β β') {θ : X.left.Modules}
  (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))

include hGd hdual₂ hM hθ hθω

section Model

variable {L : Over (animatedAlgebras k) ⥤ Prestack k} {η : 𝟭 _ ⟶ L ⋙ ObjectProperty.ι _}
  (hη : ∀ A, IsUniversalMapTo IsDerivedStack (η.app A))
  {Y : StackLine (bunStack X (hopfGroup k H₂))} (hL : IsDetLine Y)
  {S : representationFamily X (stackOf L Hd₂) ⟶ (automorphicFamily k H₂ X : SSet.{u + 1})}
  (hS : IsSatakeMap P₂.toBorelTorus Pd₂.toBorelTorus (η.app (classifyingPoints k Hd₂)) S)
  {coeff : (LanglandsStatement.halfTwisted Y : SSet.{u + 1}) ⟶ QCoh (point k)}
  (hcoeff : CoarseFunctor.IsVacuumCoefficient P₂ θ coeff)
  {c : (LanglandsStatement.halfTwisted Y : SSet.{u + 1}) ⟶ QCoh (localSystems X (stackOf L Hd₂))}
  (hc : SSet.PreservesSmallColimits.{u} c)
  (hc' : HasLanglandsLaws (η.app (classifyingPoints k Hd₂)) S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X (stackOf L Hd₂))) ⥤
    StableHomotopy (isStableCategory_halfTwisted Y)}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted Y)
    (isStableCategory_qcoh (localSystems X (stackOf L Hd₂))) c)

include hη hL hS hcoeff hc hc' adj in
/-- The exchange of values for a doubled Levi subgroup and a model of the stacks. -/
theorem exists_comp_toImage_eq_of_isBlockLevi {T : _}
    (b : inverseImage (systemMap X L M.diagonal) ⊣ T) {R : _}
    (a : inverseImage (systemMap X L (Bialgebra.Quotient.mkBialgHom (R := k)
      (fixedIdeal (innerAction Pd₂.torus) m))) ⊣ R) : ∃ i₁ i₂, ∀ (N : _) (i : ℤ)
      (v : e.obj (unitObject _) ⟶ (e.obj (R.obj ((inverseImage (systemMap X L M.fst)).obj N)))⟦i⟧),
      ∃ v' : e.obj (unitObject _) ⟶ (e.obj (R.obj ((inverseImage (systemMap X L M.snd)).obj N)))⟦i⟧,
        v ≫ (e.map (R.map (toImage b i₁ (𝟙 N))))⟦i⟧' =
          v' ≫ (e.map (R.map (toImage b i₂ (𝟙 N))))⟦i⟧' := by
  obtain ⟨s, w, g, p, hs, hw, hg, hδ, h₁₂, h₂₁⟩ := hM.exists_conjugation hm hGd hGd₂
  obtain ⟨α, hα, h₀, h⟩ := hM.exists_simpleRoot hm
  exact exists_comp_toImage_eq_of_conjugation hη (T := Pd₂.toBorelTorus)
    (isLeviDatum_leviHom Pd₂.torus m) hGd₂ hc adj p hs hw hg hδ M.diagonal_comp_fst
    M.diagonal_comp_snd h₁₂ h₂₁ a b fun d hd E hE => eq_zero_of_isWeightColour_map hθ hθω hG₂ hGd₂
      hdual₂ hL hcoeff (isLeviDatum_leviHom Pd₂.torus m) hα h₀ h hη hS hc hc' adj
      (inclusionHom_comp_mkBialgHom Pd₂.torus m) a hd hE

end Model

/-- **The exchange of values for a doubled Levi subgroup**: the values of the Langlands functor of
the large group at the inverse images along the two maps to the dual group of `G` agree. -/
theorem exists_blockExchange : ∃ (D₂ : LanglandsDatum X P₂ Pd₂) (BM : Prestack k)
    (ηM : classifyingPoints k (Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m) ⟶ BM.obj)
    (S : BlockStacks M ηM D₂.η), D₂.θ = θ ∧ IsClassifyingStack k _ ηM ∧
      ∀ {R : _} (a : hoPull (localSystemsMap X S.diagonal) ⊣ R)
        {R₂ : _} (_ : hoPull (localSystemsMap X S.inclusion) ⊣ R₂), ∃ i₁ i₂,
        ∀ (N : _) (i : ℤ) (x : D₂.Value (R₂.obj ((hoPull (localSystemsMap X S.fst)).obj N)) i),
          ∃ y : D₂.Value (R₂.obj ((hoPull (localSystemsMap X S.snd)).obj N)) i,
            x ≫ (shiftFunctor _ i).map (D₂.e.map (R₂.map (toImage a i₁ (𝟙 N)))) =
              y ≫ (shiftFunctor _ i).map (D₂.e.map (R₂.map (toImage a i₂ (𝟙 N)))) := by
  obtain ⟨L₀, η₀, hη₀⟩ := exists_stackification k
  let L : Over (animatedAlgebras k) ⥤ Prestack k := ObjectProperty.lift _ L₀ fun T => (hη₀ T).1
  let η : 𝟭 _ ⟶ L ⋙ ObjectProperty.ι _ := η₀
  have hη : ∀ A, IsUniversalMapTo IsDerivedStack (η.app A) := hη₀
  obtain ⟨S₂, hS₂⟩ := exists_isSatakeMap hG₂ hGd₂
    ⟨⟨θ, StatementNotions.isInvertible_of_rank_one hθ⟩, hθω.some⟩ hdual₂
    (hη (classifyingPoints k Hd₂))
  obtain ⟨L₂, f₂, c₂, e₂, hL₂, hf₂, hc₂, hc₂', ⟨a₂⟩⟩ := exists_langlandsFunctor_of_isSatakeMap
    hG₂ hGd₂ hθ hθω (hη (classifyingPoints k Hd₂)) hS₂
  exact ⟨⟨θ, stackOf L _, η.app _, L₂, S₂, f₂, c₂, e₂, hθ, hθω, hη _, hL₂, hS₂, hf₂, hc₂,
      hc₂', a₂⟩,
    stackOf L _, η.app _,
    { isClassifyingStack := hη (classifyingPoints k Hd)
      fst := L.map (classifyingPointsMap M.fst)
      snd := L.map (classifyingPointsMap M.snd)
      diagonal := L.map (classifyingPointsMap M.diagonal)
      inclusion := L.map (classifyingPointsMap (Bialgebra.Quotient.mkBialgHom (R := k) _))
      diagonal_fst := map_comp_map_eq_id M.diagonal_comp_fst
      diagonal_snd := map_comp_map_eq_id M.diagonal_comp_snd
      isInduced_fst := isInducedClassifyingMap_map η M.fst
      isInduced_snd := isInducedClassifyingMap_map η M.snd
      isInduced_diagonal := isInducedClassifyingMap_map η M.diagonal
      isInduced_inclusion := isInducedClassifyingMap_map η _ }, rfl, hη _, fun a _ b =>
      exists_comp_toImage_eq_of_isBlockLevi hGd hG₂ hGd₂ hdual₂ hl hm hM hθ hθω hη hL₂ hS₂ hf₂ hc₂
        hc₂' a₂ a b⟩

end SatakeTheory.MainEquivalence

end
