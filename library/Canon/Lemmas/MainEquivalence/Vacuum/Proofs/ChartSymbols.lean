import Canon.Lemmas.MainEquivalence.Chart.RootedPoints
import Canon.Lemmas.MainEquivalence.Chart.VacuumCoordinates
import Canon.Lemmas.MainEquivalence.Scaling.Proofs.ChartEigenvectors
import Canon.Lemmas.MainEquivalence.Vacuum.Proofs.FieldSymbols
import Canon.Lemmas.MainEquivalence.Vacuum.WeightedKoszul

/-!
# Half-twisted crystals on charts with adapted coordinates

On a chart along exponentials the modules of half-twisted crystals are spanned by eigenvectors of
the Euler operator. Adapted coordinates vanish on their characteristic varieties near the origin.

## Main results

* `SatakeTheory.MainEquivalence.symbol_mem_of_atiyah`
* `SatakeTheory.MainEquivalence.iSup_eigenspace_chartModule`
* `SatakeTheory.MainEquivalence.symbol_mem_chartModule`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement
open TensorProduct AlgebraicGeometry ClassicalLanglands ClassicalLanglands.Picard
open ClassicalLanglands.BunG RightComodule
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint SatakeTheory.CoarseFunctor.Presentation

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))} {A : Type u} [CommRing A]
  [Algebra k A] {N : StableHomotopy (isStableCategory_halfTwisted L)}
  (α : A →ₐ[k] End ((ofHalfTwisted L).obj N)) {T₀ : TwoChartTorsor H C.toTwoChartCurve k}
  {f : Module.Dual k (Module.End k T₀.P)} {s : ℕ} {t : Fin s → Atiyah T₀}

section Point

variable [IsNoetherianRing A] {w : SquareRootPoint L}
  [Algebra.Smooth k ((squareRootGerbe L).p.obj w)] {n : ℕ}
  {c : CoordinateSystem k ((squareRootGerbe L).p.obj w) (Fin n)}
  {W : c.differentialFrame.WeightedCoordinates k} {B : Restriction C w.point}
  {z : (squareRootGerbe L).p.obj w →ₐ[k] k}
  {h : TwoChartTorsor.Hom (R := (squareRootGerbe L).p.obj w) z B.family T₀} {J : Fin s ↪ Fin n}

/-- **Adapted coordinates vanish** on the characteristic variety of a half-twisted crystal near the
origin. -/
theorem symbol_mem_of_atiyah [IsNoetherianRing (A ⊗[k] (squareRootGerbe L).p.obj w)]
    (hw : (squareRootGerbe L).HasInfinitesimalLifting w)
    (hW : ⨆ m, W.homogeneous m = ⊤) (hB : IsSubmersive B.family)
    (hz : RingHom.ker z = Ideal.span (Set.range W.coord))
    (hf : extensions T₀.ι₀ ⊔ extensions T₀.ι₁ ≤ LinearMap.ker f)
    (hfW : ∀ i, ∃ κ, IsKodairaSpencer h (c.deriv i) κ ∧ f κ = W.value i)
    (hJ : ∀ j, W.weight (J j) ≤ 0) (ht : ∀ j, (t j).base = 0)
    (hfJ : ∀ l κ, IsKodairaSpencer h (c.deriv l) κ →
      ∀ j, f ⁅κ, ((t j).map : Module.End k T₀.P)⁆ = if J j = l then 1 else 0) (i : ℤ)
    [Module ℚ ((chartModule w).obj (((ofHalfTwisted L).obj N)⟦i⟧))] :
    letI := coefficientModule (chartAction α w i)
    ⨆ μ, ((W.withCoefficients A).eulerEnd
      ((chartModule w).obj (((ofHalfTwisted L).obj N)⟦i⟧))).eigenspace μ = ⊤ →
    ∀ P ∈ (c.differentialFrame.withCoefficients (fun a => (mulOperator (k := k)).commutes a)
      A).characteristicPrimes ((chartModule w).obj (((ofHalfTwisted L).obj N)⟦i⟧)),
      P.asIdeal ⊔ (W.withCoefficients A).origin ≠ ⊤ →
      (∀ i ∉ Finset.univ.map J, (W.withCoefficients A).symbol i ∈ P.asIdeal) →
      ∀ j ∈ Finset.univ.map J, (W.withCoefficients A).symbol j ∈ P.asIdeal := by
  let := coefficientModule (chartAction α w i)
  intro hE P hP hP₀ hu
  choose θ hθ hfθ using hfW
  choose x hx₀ hx using fun j ↦ hB.exists_field hf hθ (ht j)
  let y : Fin n → Fin n → (squareRootGerbe L).p.obj w :=
    Function.extend J (fun j l ↦ (x j).base (c.coord l)) 0
  have hy (j : Fin s) : y (J j) = fun l ↦ (x j).base (c.coord l) := J.injective.extend_apply _ _ j
  have hJ' {p : Fin n → Prop} (h : ∀ j, p (J j)) : ∀ j ∈ Finset.univ.map J, p j := by
    simpa using h
  let : Algebra ℚ (A ⊗[k] (squareRootGerbe L).p.obj w) :=
    ((algebraMap k _).comp (algebraMap ℚ k)).toAlgebra
  refine DifferentialFrame.WeightedCoordinates.symbol_mem_withCoefficients hW hE (hJ' hJ) y
    (hJ' fun j ↦ ?_) (hJ' fun j l ↦ ?_) (hJ' fun j ↦ hJ' fun l ↦ ?_) hP hP₀ hu
  · rw [hy]
    exact sum_mem_of_atiyah α hw c B (x j) i
  · rw [hy, ← hz]
    exact hx₀ j _
  · have h₁ := (hx j (J l)).trans (hfJ (J l) _ (hθ _) j)
    rw [hy, ← hz, RingHom.mem_ker, map_sub, map_sum, sub_eq_zero, apply_ite z, map_one, map_zero,
      ← h₁]
    refine Finset.sum_congr rfl fun i _ ↦ (map_mul z _ _).trans ?_
    rw [AlgHom.commutes, hfθ]
    rfl

end Point

section Chart

variable {R : Type u} [CommRing R] [IsDomain R] [Algebra k R] [Algebra.Smooth k R] {d n : ℕ}
  {V : RootedChart L T₀ R d n} {v : Fin (d + n) → k} (hv : ∀ i, V.weights i ≠ 1 → v i = 0)

/-- **The modules of crystals on a chart along exponentials** are spanned by eigenvectors of the
Euler operator. -/
theorem iSup_eigenspace_chartModule
    (F : StableHomotopy (Prestack.isStableCategory_qcoh (squareRootGerbe L).deRham))
    [Module ℚ ((chartModule V.rootPoint).obj F)] :
    ⨆ μ, ((V.rootWeighted v hv).eulerEnd ((chartModule V.rootPoint).obj F)).eigenspace μ = ⊤ := by
  obtain ⟨b, i, s, a, ρ, hi, hs, h₁, h₂⟩ := V.exists_rootScaling hv
  exact iSup_eigenspace_eulerEnd_chartModule a hi hs h₁ _ four_ne_zero h₂ _

variable [Algebra.Smooth k H] {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) [IsNoetherianRing A]
  {e : Module.End k T₀.P} {J : Fin s ↪ Fin (d + n)} (hV : V.IsAdapted e f t J)
  (hf : extensions T₀.ι₀ ⊔ extensions T₀.ι₁ ≤ LinearMap.ker f)
  (hfv : ∀ i κ, IsKodairaSpencer V.toOrigin (V.coordinates.deriv i) κ → f κ = v i)

include hμ hV hf hfv in
/-- **Adapted coordinates vanish** on the characteristic variety of a half-twisted crystal near the
origin of a chart along exponentials. -/
theorem symbol_mem_chartModule (i : ℤ) :
    letI := coefficientModule (chartAction α V.rootPoint i)
    ∀ P ∈ (V.rootCoordinates.differentialFrame.withCoefficients
      (fun a => (mulOperator (k := k)).commutes a) A).characteristicPrimes
        ((chartModule V.rootPoint).obj (((ofHalfTwisted L).obj N)⟦i⟧)),
      P.asIdeal ⊔ ((V.rootWeighted v hv).withCoefficients A).origin ≠ ⊤ →
      (∀ i ∉ Finset.univ.map J,
        ((V.rootWeighted v hv).withCoefficients A).symbol i ∈ P.asIdeal) →
      ∀ j ∈ Finset.univ.map J,
        ((V.rootWeighted v hv).withCoefficients A).symbol j ∈ P.asIdeal := by
  let := coefficientModule (chartAction α V.rootPoint i)
  let : Module ℚ ((chartModule V.rootPoint).obj (((ofHalfTwisted L).obj N)⟦i⟧)) :=
    Module.compHom _ ((algebraMap k (differentialOperators k
      ((squareRootGerbe L).p.obj V.rootPoint))).comp (algebraMap ℚ k))
  have : IsNoetherianRing (A ⊗[k] (squareRootGerbe L).p.obj V.rootPoint) :=
    Algebra.FiniteType.isNoetherianRing A _
  have hE := iSup_eigenspace_chartModule hv (((ofHalfTwisted L).obj N)⟦i⟧)
  rw [← (V.rootWeighted v hv).eulerEnd_withCoefficients (chartAction α V.rootPoint i)] at hE
  exact symbol_mem_of_atiyah α (V.hasInfinitesimalLifting hμ) (V.iSup_homogeneous hv)
    (B := V.restriction) (h := V.toOrigin) V.isSubmersive V.ker_origin hf
    (fun i ↦ (exists_isKodairaSpencer hμ V.toOrigin _).imp fun κ hκ ↦ ⟨hκ, hfv i κ hκ⟩)
    hV.weights_nonpos hV.base_eq_zero hV.apply_lie i hE

end Chart

end SatakeTheory.MainEquivalence
