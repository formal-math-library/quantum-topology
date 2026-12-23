import Canon.Lemmas.LanglandsStatement.LanglandsFunctorLaws
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.LanglandsDatum
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.BlockExchange
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.CentralWeights
import Canon.Lemmas.MainEquivalence.LeviDatum.DualRoots
import Canon.Lemmas.MainEquivalence.LeviDatum.RadicalCoroots
import Canon.Lemmas.MainEquivalence.Parabolic.LeviInclusions
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PureLeviWords

/-!
# Values at words of a maximal Levi subgroup

Let `M` be a maximal Levi subgroup of the dual group of `G`.  The values of a Langlands functor of
`G` at the direct images of words of representations of `M` are those of a Langlands functor of the
dual group of `M`.

## Main results

* `SatakeTheory.MainEquivalence.exists_agreeOnWords_levi`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry InfinityCat DerivedGeometry DerivedGeometry.Prestack
  ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsSpectral HopfAlgebra
  SatakeTheory.Parabolic SatakeTheory.CoarseFunctor _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) {l : Λ →+ ℤ} (hl : P.IsDominant l) {m : Module.Dual ℤ Λ →+ ℤ}
  (hm : Pd.IsDominant m) (hdual' : (leviPinning hG P hl).IsDual (leviPinning hGd Pd hm))

include hdual hdual'

/-- **Words of a maximal Levi subgroup**: the values of a Langlands functor at their direct images
are those of a Langlands functor of the Levi subgroup. -/
theorem exists_agreeOnWords_levi (hlr : P.toBorelTorus.radicalCoroots l = l)
    (D : LanglandsDatum X P Pd) {α : Module.Dual ℤ Λ} (hα : α ∈ Pd.toBorelTorus.simpleRoots)
    (h₀ : 0 < m α) (h : ∀ β ∈ Pd.toBorelTorus.simpleRoots, β ≠ α → m β = 0) {BM : Prestack k}
    {ηM : classifyingPoints k (Hd ⧸ fixedIdeal (innerAction Pd.torus) m) ⟶ BM.obj}
    (hηM : IsClassifyingStack k _ ηM) (x : point k ⟶ schemeDeRham X) :
    ∃ (E : LanglandsDatum X (leviPinning hG P hl) (leviPinning hGd Pd hm)), E.θ = D.θ ∧
      (⟨E.BG, E.η⟩ : Σ B : Prestack k, classifyingPoints k _ ⟶ B.obj) = ⟨BM, ηM⟩ ∧
    ∃ (m' : Module.Dual ℤ Λ →+ ℤ) (A : Type u) (_ : CommRing A) (_ : HopfAlgebra k A)
      (π : Hd →ₐc[k] A) (ι : A →ₐc[k] Hd ⧸ fixedIdeal (innerAction Pd.torus) m)
      (ρ : Hd ⧸ fixedIdeal (innerAction Pd.torus) m →ₐc[k] A)
      (ζ : Hd ⧸ fixedIdeal (innerAction Pd.torus) m →ₐc[k] AddMonoidAlgebra k ℤ),
      Pd.IsDominant m' ∧ IsLeviDatum Pd.torus m' π ι ρ ζ ∧
      ι.comp π = Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction Pd.torus) m) ∧
      ∀ (D₀ : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k m').comp Pd.torus) (ι.comp π))
        {G : _} (hG : IsRealisation E.η G) {v : E.BG ⟶ D.BG} (_ : IsInducedClassifyingMap
          (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction Pd.torus) m)) E.η D.η v)
        {R : _} (_ : inverseImage (localSystemsMap X v) ⊣ R) (i : ℤ),
        AgreeOnWords x hG.sheaves D₀.functor (ofSheafColours _ ⋙ R ⋙ vacuumValues D.e i)
          (ofSheafColours _ ⋙ vacuumValues E.e i) := by
  have := hGd.1
  -- the sum of the coroots of the radical has the same Levi subgroup
  let m' := Pd.toBorelTorus.radicalCoroots m
  have hm₀ {β} (hβ : β ∈ Pd.positiveRoots) : 0 ≤ m' β ∧ (m' β = 0 ↔ m β = 0) :=
    BorelTorus.apply_radicalCoroots hGd hm hβ
  have hα₀ : 0 < m' α := by
    have h := hm₀ (Pd.simpleRoots_subset hα)
    omega
  have h' : ∀ β ∈ Pd.toBorelTorus.simpleRoots, β ≠ α → m' β = 0 := fun β hβ hβα =>
    (hm₀ (Pd.simpleRoots_subset hβ)).2.2 (h β hβ hβα)
  obtain ⟨π, ι, ρ, ζ, hD, hι⟩ := exists_isLeviDatum (φ := Pd.torus) (l := m')
    (j := Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction Pd.torus) m))
    Ideal.Quotient.mk_surjective (Ideal.mk_ker.trans
      (fixedIdeal_eq_of_positiveRoots hGd Pd.toBorelTorus fun β hβ => (hm₀ hβ).2.symm))
  obtain ⟨Q⟩ := nonempty_parabolicStack (π := π) (ι := ι) (ρ := ρ) D.isClassifyingStack hηM
  have hE := hasEdges_of_isDominant D.isLocallyFreeOfRank D.nonempty_iso hG hGd hdual
    D.isClassifyingStack D.isDetLine D.isSatakeMap D.isVacuumCoefficient D.preservesSmallColimits
    D.hasLanglandsLaws D.adj hD hηM Q x hα hα₀ h'
  obtain ⟨L', S', coeff', c', e', ⟨h₁, h₂, h₃, h₄, h₅, ⟨h₆⟩⟩, hw⟩ :=
    exists_langlandsFunctor_agreeOnWordsIn hG hGd hdual D.isClassifyingStack hD hηM Q x
      D.isLocallyFreeOfRank D.nonempty_iso D.isDetLine D.isSatakeMap D.isVacuumCoefficient
      D.preservesSmallColimits D.hasLanglandsLaws D.adj hE
      (μ := l.toIntLinearMap) hl hlr
      hdual' (by rw [hι]; rfl) (BorelTorus.radicalCoroots_radicalCoroots hGd hm) hα hα₀ h'
      fun β hβ c hc => (hm₀ hβ).2.trans (eq_zero_iff_of_isDual hG hGd hdual hl hm hdual' hβ hc)
  let E : LanglandsDatum X (leviPinning hG P hl) (leviPinning hGd Pd hm) :=
    ⟨D.θ, BM, ηM, L', S', coeff', c', e', D.isLocallyFreeOfRank, D.nonempty_iso, hηM, h₁, h₂, h₃,
      h₄, h₅, h₆⟩
  refine ⟨E, rfl, rfl, m', _, _, _, π, ι, ρ, ζ, fun β hβ => (hm₀ hβ).1, hD, hι,
    fun D₀ G hG' v hv R a i => ?_⟩
  -- one direct image
  have hQ := Tori.isInducedClassifyingMap_comp Q.isInduced_ofLevi Q.isInduced_toWhole
  obtain ⟨j⟩ := nonempty_inverseImage_iso (areNaturallyEquivalentOver_localSystemsMap X
    (Tori.areNaturallyEquivalentOver_of_induced hηM D.isClassifyingStack hv (hι ▸ hQ)))
  have a' := a.ofNatIsoLeft j
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh _) (preservesSmallColimits_underlyingPullback_field
      (localSystemsMap X v))
  have := a.right_adjoint_additive
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hD := isStableCategory_qcoh _)
    (hC := isStableCategory_halfTwisted D.L) D.preservesSmallColimits
  have := D.adj.left_adjoint_additive
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hD := isStableCategory_qcoh _)
    (hC := isStableCategory_halfTwisted L') h₄
  have : E.e.Additive := h₆.left_adjoint_additive
  refine agreeOnWords_of_isWeightColour hGd hD x D₀ hG' (F := R ⋙ vacuumValues D.e i)
    (F' := vacuumValues E.e i) (fun hd hN => ?_) (fun hd hN => ?_) (hw D₀ hG' a' i)
  · have key := eq_zero_of_isWeightColour D.isLocallyFreeOfRank D.nonempty_iso hG hGd hdual
      D.isDetLine D.isVacuumCoefficient hD hα hα₀ h' D.isClassifyingStack D.isSatakeMap
      D.preservesSmallColimits D.hasLanglandsLaws D.adj hηM Q a' hd hN i
    exact @AddCommGrpCat.isZero_of_subsingleton _ ⟨fun f g => (key f).trans (key g).symm⟩
  · have key := E.eq_zero_of_isCentralCocharacter (isReductive_levi hG _ _)
      (isReductive_levi hGd _ _) hdual' hD.isCentralCocharacter hd hN i
    exact @AddCommGrpCat.isZero_of_subsingleton _ ⟨fun f g => (key f).trans (key g).symm⟩

end SatakeTheory.MainEquivalence

end
