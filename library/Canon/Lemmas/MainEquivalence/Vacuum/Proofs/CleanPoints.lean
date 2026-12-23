import Canon.Lemmas.MainEquivalence.Chart.VacuumCoordinates
import Canon.Lemmas.MainEquivalence.Chart.VacuumPoint
import Canon.Lemmas.MainEquivalence.Covectors.FormCovectors
import Canon.Lemmas.MainEquivalence.Covectors.KodairaSpencerForms
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.FieldValues
import Canon.Lemmas.MainEquivalence.Vacuum.CleanCoefficients
import Canon.Lemmas.MainEquivalence.Vacuum.Proofs.ChartSymbols

/-!
# The operators of a chart at the vacuum meet a crystal in one covector

A field acts on a half-twisted crystal whose covectors kill the derivations of their fields. On an
adapted chart along exponentials the operators of the weighted coordinates meet its characteristic
variety only in the covector at the origin, if covectors that agree with this one in large weights
have gradings of their own.

## Main definition

* `SatakeTheory.MainEquivalence.HasCovectorGradings`: these gradings.

## Main results

* `SatakeTheory.MainEquivalence.eq_vacuum_of_isCharacteristic`: points over the ground field.
* `SatakeTheory.MainEquivalence.isClean_chartModule`: the characteristic variety.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry TensorProduct RightComodule
open DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open ClassicalLanglands ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor.ExponentialChart (toTwist)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint SatakeTheory.CoarseFunctor.Presentation

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  [Algebra.Smooth k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom}
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}
  {T₀ : TwoChartTorsor H C.toTwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R] {d n : ℕ}
  (V : RootedChart L T₀ R d n) {N : StableHomotopy (isStableCategory_halfTwisted L)}
  [Algebra.Smooth k R] {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
  {e₀ : Module.End k T₀.P₀} {e₁ : Module.End k T₀.P₁} {e : Module.End k T₀.P}
  (he : IsFamilyGrading T₀ e₀ e₁ e) {f : Module.Dual k (Module.End k T₀.P)}
  (hf : extensions T₀.ι₀ ⊔ extensions T₀.ι₁ ≤ LinearMap.ker f)
  (hfe : ∀ m ≠ 2, weightDerivations T₀.P e m ≤ LinearMap.ker f) {s : ℕ} {t : Fin s → Atiyah T₀}
  {J : Fin s ↪ Fin (d + n)} (hV : V.IsAdapted e f t J)

section Points

variable {A : Type u} [CommRing A] [Algebra k A] (α : A →ₐ[k] End ((ofHalfTwisted L).obj N))

variable (e f) in
/-- **Covectors with gradings**: a covector of the crystal that agrees with a linear form in large
weights has weight 2 for a lift of the grading to its bundle. -/
def HasCovectorGradings : Prop :=
  ∀ (a : Fin n → k) (_ : ∀ i, V.weight i ≤ 0 → a i = 0)
    (τ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of k)).asOver (Spec (.of k)))) (q₀ : (V.twist a).P₀.torsor.tot ⟶ τ.tot)
    (q₁ : (V.twist a).P₁.torsor.tot ⟶ τ.tot) (h : IsRealisation τ (V.twist a) q₀ q₁)
    (ξ : (V.twist a).AdjointForm) (l : Module.Dual k (Module.End k T₀.P)),
    IsCovectorOf α (AdjointForm.covector (b := ⟨.of k k, τ⟩) (B := ⟨V.twist a, q₀, q₁, h⟩) ξ hμ) →
    (∀ κ η, (∀ a, κ.1 a = -η a) → l η = ξ.toFun κ) →
    (∀ v ∈ verticalDerivations T₀.P, v ∈ e.raising 2 → l v = f v) →
    ∃ x ∈ extensions T₀.ι₀, x ∈ extensions (V.twist a).ι₁ ∧ x - e ∈ e.raising 1 ∧
      ∀ v ∈ verticalDerivations T₀.P, l (x.commutator v) = 2 * l v

variable [IsNoetherianRing A] {α} (hx : HasCovectorGradings V hμ e f α)

include he hf hfe hV hx in
/-- **The covectors of a crystal at the points of the chart** that agree with the vacuum. -/
theorem eq_vacuum_of_isCharacteristic {K : Type u} [Field K] [Algebra k K] (χ : A →ₐ[k] K)
    {q : V.functions →ₐ[k] k} {η : Fin (d + n) → k} {i : ℤ}
    (hη : V.coordinates.IsCharacteristic (chartAction α V.rootPoint i)
      (Algebra.TensorProduct.productMap χ ((Algebra.ofId k K).comp q)).toRingHom
        fun l => algebraMap k K (η l))
    (hq : ∀ i, V.weights i ≤ 0 → q (V.coordinates.coord i) = 0)
    (hηf : ∀ i, 0 < V.weight i → η (i.natAdd d) = f (V.pointDerivation i).1)
    (hηJ : ∀ j, η (J j) = 0) :
    (∀ i, 0 < V.weights i → q (V.coordinates.coord i) = 0) ∧ ∀ i, V.weights i ≤ 0 → η i = 0 := by
  obtain ⟨τ, q₀, q₁, hτ⟩ := exists_isRealisation_torsor (V.twist fun i ↦ q (V.x i))
  let b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨.of k k, τ⟩
  let B : Restriction C b := ⟨_, q₀, q₁, hτ⟩
  obtain ⟨p, hp⟩ := V.restriction.exists_hom_eq B (f := CommAlgCat.ofHom q) (toTwist hq)
  let u : V.rootPoint.point ⟶ b := ⟨CommAlgCat.ofHom q, p⟩
  obtain ⟨N', hN, sq, hs, m, hm⟩ := LanglandsSpectral.exists_squareRootPoint_push V.rootPoint u
  let P : SquareRootPoint L := ⟨b, N', hN, sq, hs⟩
  have hmq : ((squareRootGerbe L).p.map m).hom = q := congrArg (fun v ↦ v.map.hom) hm
  obtain ⟨ξ, hξ, hξα⟩ := exists_isCovectorOf_of_field α (P := P) (Field.toIsField k)
    (V.hasInfinitesimalLifting hμ) V.coordinates m (Algebra.ofId k K) χ (i := i)
    (η := η) (by rw [hmq]; exact hη)
  obtain ⟨l, rfl⟩ := AdjointForm.exists_covector_eq (B := B) hμ ξ
  obtain ⟨g, hg, hgl⟩ := l.exists_dual
  refine hV.eq_vacuum hq hμ he hf hfe (ξ := η) (l := g) hηf hηJ hg (fun j κ hκ ↦ ?_)
    (hx _ (fun i hi ↦ (congrArg q (V.coordinates_coord_natAdd i)).symm.trans
      (hq _ ((V.weights_natAdd i).trans_le hi))) τ q₀ q₁ hτ l g hξα hgl)
  obtain ⟨κ', hκ'⟩ := HopfAlgebra.AffineTorsor.exists_vertical_eq (fun _ ↦ rfl)
    (neg_mem (isKodairaSpencer_iff.1 hκ).1)
  have h := l.covector_apply hμ (A := V.restriction) (g := u) (D := V.coordinates.tangentVector q j)
    (hp ▸ hκ.isLiftDifference hκ')
  refine (hgl κ' κ hκ').trans (h.symm.trans (Eq.trans ?_ (congrFun hξ j)))
  exact Covector.toFun_eq (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) _
    (m := 𝟙 V.rootPoint.point) (p := m.point) ((Category.id_comp _).trans hm) fun a ↦
      (DFunLike.congr_fun hmq _).symm

end Points

variable {K : Type u} [Field K] [Algebra k K] (α : K →ₐ[k] End ((ofHalfTwisted L).obj N))
  (hx : HasCovectorGradings V hμ e f α)
  (hder : ∀ (E : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (_ : IsField E.algebra)
    (ξ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) E),
    IsCovectorOf α ξ → ∀ D, ξ.toFun (𝟙 E) D = 0)
  {v : Fin (d + n) → k} (hv : ∀ i, V.weights i ≠ 1 → v i = 0)
  (hfv : ∀ i κ, IsKodairaSpencer V.toOrigin (V.coordinates.deriv i) κ → f κ = v i)

include he hf hfe hV hx hder hfv in
/-- **The operators of the vacuum chart meet a crystal only in the vacuum covector.** -/
theorem partnerSymbol_mem_chartModule (i : ℤ) :
    letI := coefficientModule (chartAction α V.rootPoint i)
    ∀ P ∈ (V.rootCoordinates.differentialFrame.withCoefficients
      (fun a => (mulOperator (k := k)).commutes a) K).characteristicPrimes
        ((chartModule V.rootPoint).obj (((ofHalfTwisted L).obj N)⟦i⟧)),
      (∀ j, ((V.rootWeighted v hv).withCoefficients K).symbol j ∈ P.asIdeal) →
      (∀ j ∈ Finset.univ.map J,
        ((V.rootWeighted v hv).withCoefficients K).partnerSymbol j ∈ P.asIdeal) →
      ∀ j, ((V.rootWeighted v hv).withCoefficients K).partnerSymbol j ∈ P.asIdeal := by
  let := coefficientModule (chartAction α V.rootPoint i)
  intro P hP h₀ h₁ j
  refine (V.rootWeighted v hv).partnerSymbol_withCoefficients_mem V.rootCoordinates
    (fun _ _ ↦ rfl) (J := Finset.univ.map J) (fun F _ _ q η h δ ↦ ?_) (fun _ _ ↦ ?_)
    (fun q η h h₂ h₃ h₄ ↦ ?_) hP h₀ h₁ j
  · exact sum_derivation_eq_zero α (V.hasInfinitesimalLifting hμ) V.rootCoordinates hder i q h δ
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 ‹_›
    exact hV.weights_nonpos i
  · exact eq_vacuum_of_isCharacteristic V hμ he hf hfe hV hx (.id k K) (i := i) h h₃
      (fun i hi ↦ (h₂ _ (hi.trans_eq (V.weights_natAdd i).symm)).trans
        (hfv _ _ (V.isKodairaSpencer_natAdd (fun i ↦ (V.pointDerivation i).2.1)
          (fun i a ↦ (V.pointDerivation_map i a).symm) i)).symm) fun j ↦ h₄ _ (by simp)

include hμ he hf hfe hV hx hder hfv in
/-- **The operators of the vacuum chart meet half-twisted crystals cleanly.** -/
theorem isClean_chartModule [IsDomain R] (i : ℤ) :
    letI := coefficientModule (chartAction α V.rootPoint i)
    ((V.rootWeighted v hv).withCoefficients K).IsClean (Finset.univ.map J)
      ((chartModule V.rootPoint).obj (((ofHalfTwisted L).obj N)⟦i⟧)) :=
  letI := coefficientModule (chartAction α V.rootPoint i)
  { weight_nonpos j hj := by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
      exact hV.weights_nonpos i
    partnerSymbol_mem := partnerSymbol_mem_chartModule V hμ he hf hfe hV α hx hder hv hfv i
    symbol_mem := symbol_mem_chartModule α hv hμ hV hf hfv i }

end SatakeTheory.MainEquivalence
