import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.FiniteCharts
import Canon.Lemmas.MainEquivalence.Vacuum.FiniteKoszul
import Canon.Lemmas.MainEquivalence.Vacuum.Proofs.CleanPoints

/-!
# Families of crystals on the vacuum chart

An algebra of finite type acts on a half-twisted crystal. Over the algebra the operators of the
weighted coordinates of an adapted chart meet the characteristic variety only over the origin, if
this is so at the points over the ground field. If the crystal is finite on charts, then the
cohomology of its Koszul complexes is finite over the algebra.

## Main results

* `WeightedCoordinates.partnerSymbol_mem_of_forall`: the points over the ground field suffice.
* `SatakeTheory.MainEquivalence.isClean_chartModule_of_finiteType`
* `SatakeTheory.MainEquivalence.finite_koszulHomology_chartModule`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry TensorProduct RightComodule
open DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open ClassicalLanglands ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint SatakeTheory.CoarseFunctor.Presentation

namespace DifferentialFrame.WeightedCoordinates

open MvPolynomial

variable {k A R D M : Type*} [Field k] [IsAlgClosed k] [CommRing A] [CommRing R] [Algebra k R]
  [Algebra.FiniteType k R] [Ring D] [Algebra A R] [Algebra A D] {n : ℕ}
  {Φ : DifferentialFrame R D n} (W : Φ.WeightedCoordinates A) [AddCommGroup M] [Module D M]

/-- **The intersection over an algebra of finite type** is determined by the points with values in
the ground field. -/
theorem partnerSymbol_mem_of_forall {J : Finset (Fin n)}
    (h : ∀ (q : R →ₐ[k] k) (η : Fin n → k), Φ.IsCharacteristic M q.toRingHom η →
      (∀ i, eval₂ q.toRingHom η (W.symbol i) = 0) →
      (∀ j ∈ J, eval₂ q.toRingHom η (W.partnerSymbol j) = 0) →
        ∀ i, eval₂ q.toRingHom η (W.partnerSymbol i) = 0)
    {P : PrimeSpectrum (MvPolynomial (Fin n) R)} (hP : P ∈ Φ.characteristicPrimes M)
    (h0 : ∀ i, W.symbol i ∈ P.asIdeal) (h1 : ∀ j ∈ J, W.partnerSymbol j ∈ P.asIdeal) (i : Fin n) :
    W.partnerSymbol i ∈ P.asIdeal := by
  by_contra hi
  obtain ⟨q, η, hq, hqi⟩ := exists_eval₂_ne_zero (K := k) P.isPrime hi
  exact hqi (h q η (mem_characteristicPrimes_of_le hP hq) (fun i => hq _ (h0 i))
    (fun j hj => hq _ (h1 j hj)) i)

end DifferentialFrame.WeightedCoordinates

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
  {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
  {α : A →ₐ[k] End ((ofHalfTwisted L).obj N)} (hx : HasCovectorGradings V hμ e f α)
  {v : Fin (d + n) → k} (hv : ∀ i, V.weights i ≠ 1 → v i = 0)
  (hfv : ∀ i κ, IsKodairaSpencer V.toOrigin (V.coordinates.deriv i) κ → f κ = v i)

include he hf hfe hV hx hfv in
/-- **The operators of the vacuum chart meet a family of crystals only over the origin.** -/
theorem partnerSymbol_mem_chartModule_of_finiteType (i : ℤ) :
    letI := coefficientModule (chartAction α V.rootPoint i)
    ∀ P ∈ (V.rootCoordinates.differentialFrame.withCoefficients
      (fun a => (mulOperator (k := k)).commutes a) A).characteristicPrimes
        ((chartModule V.rootPoint).obj (((ofHalfTwisted L).obj N)⟦i⟧)),
      (∀ j, ((V.rootWeighted v hv).withCoefficients A).symbol j ∈ P.asIdeal) →
      (∀ j ∈ Finset.univ.map J,
        ((V.rootWeighted v hv).withCoefficients A).partnerSymbol j ∈ P.asIdeal) →
      ∀ j, ((V.rootWeighted v hv).withCoefficients A).partnerSymbol j ∈ P.asIdeal := by
  let := coefficientModule (chartAction α V.rootPoint i)
  intro P hP h₀ h₁ j
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : Algebra.FiniteType k (A ⊗[k] (squareRootGerbe L).p.obj V.rootPoint) :=
    .trans ‹Algebra.FiniteType k A› inferInstance
  let W := (V.rootWeighted v hv).withCoefficients A
  refine W.partnerSymbol_mem_of_forall (k := k) (fun q η h h₂ h₃ l => ?_) hP h₀ h₁ j
  have hq : Algebra.TensorProduct.productMap (q.comp Algebra.TensorProduct.includeLeft)
      ((Algebra.ofId k k).comp (q.comp Algebra.TensorProduct.includeRight)) = q :=
    Algebra.TensorProduct.ext (Algebra.TensorProduct.productMap_left _ _)
      ((Algebra.TensorProduct.productMap_right _ _).trans (AlgHom.ext fun _ => rfl))
  have h₄ (i) (hi : 0 < V.weights i) : η i = v i := by
    have h₅ : q (algebraMap A (A ⊗[k] (squareRootGerbe L).p.obj V.rootPoint)
        (algebraMap k A (v i))) = v i :=
      (congrArg q (IsScalarTower.algebraMap_apply k A _ (v i)).symm).trans (q.commutes _)
    exact (sub_eq_zero.1 ((W.eval₂_symbol_of_pos q.toRingHom η hi).symm.trans (h₂ i))).trans h₅
  obtain ⟨h₅, h₆⟩ := eq_vacuum_of_isCharacteristic V hμ he hf hfe hV hx (i := i) (η := η)
    (q.comp Algebra.TensorProduct.includeLeft)
    (q := (q.comp Algebra.TensorProduct.includeRight :
      (squareRootGerbe L).p.obj V.rootPoint →ₐ[k] k)) (hq.symm ▸ h)
    (fun i hi => (W.eval₂_symbol_of_nonpos q.toRingHom η (not_lt.2 hi)).symm.trans (h₂ i))
    (fun i hi => (h₄ _ (hi.trans_eq (V.weights_natAdd i).symm)).trans
      (hfv _ _ (V.isKodairaSpencer_natAdd (fun i ↦ (V.pointDerivation i).2.1)
        (fun i a ↦ (V.pointDerivation_map i a).symm) i)).symm) fun j =>
    (W.eval₂_partnerSymbol_of_nonpos q.toRingHom η (not_lt.2 (hV.weights_nonpos j))).symm.trans
      (h₃ _ (by simp))
  by_cases hl : 0 < V.weights l
  · exact (W.eval₂_partnerSymbol_of_pos q.toRingHom η hl).trans (h₅ l hl)
  · exact (W.eval₂_partnerSymbol_of_nonpos q.toRingHom η hl).trans (h₆ l (not_lt.1 hl))

include hμ he hf hfe hV hx hfv in
/-- **The operators of the vacuum chart meet families of crystals cleanly.** -/
theorem isClean_chartModule_of_finiteType [IsDomain R] (i : ℤ) :
    letI := coefficientModule (chartAction α V.rootPoint i)
    ((V.rootWeighted v hv).withCoefficients A).IsClean (Finset.univ.map J)
      ((chartModule V.rootPoint).obj (((ofHalfTwisted L).obj N)⟦i⟧)) :=
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  letI := coefficientModule (chartAction α V.rootPoint i)
  { weight_nonpos j hj := by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
      exact hV.weights_nonpos i
    partnerSymbol_mem :=
      partnerSymbol_mem_chartModule_of_finiteType V hμ he hf hfe hV hx hv hfv i
    symbol_mem := symbol_mem_chartModule α hv hμ hV hf hfv i }

include hμ he hf hfe hV hx hfv in
/-- **The Koszul cohomology of a family of crystals** that is finite on charts is finite over the
algebra. -/
theorem finite_koszulHomology_chartModule [IsDomain R] (hα : HasFiniteCharts α) (i : ℤ) {l : ℕ}
    (σ : Fin l ≃ Fin (d + n)) (m : ℤ) : Module.Finite A (valueModule
      (koszulHomology k (fun i j => (V.rootWeighted v hv).commute_operator (σ i) (σ j)) m)
        (chartAction α V.rootPoint i).toRingHom) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsNoetherianRing (A ⊗[k] (squareRootGerbe L).p.obj V.rootPoint) :=
    Algebra.FiniteType.isNoetherianRing A _
  let : Module ℚ ((chartModule V.rootPoint).obj (((ofHalfTwisted L).obj N)⟦i⟧)) :=
    Module.compHom _ ((algebraMap k (differentialOperators k
      ((squareRootGerbe L).p.obj V.rootPoint))).comp (algebraMap ℚ k))
  exact finite_valueModule_of_isClean (chartAction α V.rootPoint i)
    (hα V.rootPoint inferInstance _ V.rootCoordinates i (V.hasInfinitesimalLifting hμ))
    (iSup_eigenspace_chartModule hv _)
    (isClean_chartModule_of_finiteType V hμ he hf hfe hV hx hv hfv i) σ m

end SatakeTheory.MainEquivalence

end
