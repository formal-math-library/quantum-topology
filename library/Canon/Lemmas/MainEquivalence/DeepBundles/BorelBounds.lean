import Canon.Lemmas.MainEquivalence.CurveBundle.BundleParts
import Canon.Lemmas.MainEquivalence.DeepBundles.SourceBounds
import Canon.Lemmas.MainEquivalence.Reduced.LowestLine
import Canon.Lemmas.MainEquivalence.Reducible.BorelDegree
import Canon.Lemmas.MainEquivalence.Truncation.OpenParts

/-!
# Bounds from a reduction to a Borel subgroup

A family of bundles with a reduction to a Borel subgroup has bounds for the first cohomology of the
bundles of a representation.  They are those of its lowest weight if the degrees of the others are
small.  The bounds hold for all families that come from this one.

## Main results

* `MainEquivalence.lineDegreeLE_of_hasBorelDegree`: all degrees are small.
* `MainEquivalence.lineDegreeLE_of_hasBorelDegree_of_lowest`: all degrees but the lowest are small.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicSet ClassicalLanglands ClassicalLanglands.BunG CurveField LanglandsSpectral
  LanglandsStatement MainEquivalence TensorProduct HopfAlgebra LanglandsTheory.BunPicard
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

namespace MainEquivalence

/-- Bounds for the first cohomology hold for a family of bundles if they hold at its points over the
ground field. -/
theorem lineDegreeLE_of_forall_point {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
    {E : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (hE : Algebra.FiniteType k E.algebra)
    {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c) {δ g : ℕ} {θ : ℤ}
    (h : ∀ (W : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))), (E ⟶ W) →
      Function.Bijective (algebraMap k W.algebra) →
        (restriction C W).family.LineDegreeLE c δ g θ)
    {y : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (f : E ⟶ y) :
    (restriction C y).family.LineDegreeLE c δ g θ := by
  have hU := isOpenPart_cohomologyLE hc ((θ - 1) / δ) (g + ((θ - 1) % δ).toNat) C
  have : Algebra.FiniteType k ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj E) := hE
  obtain ⟨I, hI⟩ := hU.exists_ideal E
  exact (hI y f).2 (DerivedGeometry.ClassicalPrestack.map_eq_top_of_forall_point (J := ⊤)
    (fun W g hW _ ↦ (hI W g).1 (h W g hW)) _ (Ideal.map_top _))

variable {k H Λ F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
  [Field F] [Algebra k F] [IsCurveField k F]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ)
  {δ : ℕ} (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  (hH : IsReductive k H) {P : BorelTorus k H Λ} {E : BunPoint X P.ambientGroup} {d : Λ →+ ℤ}
  (hE : HasBorelDegree P E d) (hE' : Algebra.FiniteType k E.algebra) {n : ℕ}
  {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c) {χ : Fin n → Λ}
  (hχ : ∀ p q, P.torus (c p q) = if p = q then AddMonoidAlgebra.single (χ p) 1 else 0)
  {y : BunPoint X P.ambientGroup} (f : E ⟶ y) {θ : ℤ}

include hψ hδ hH hE hE' hc hχ f

/-- **Bounds from a reduction to the Borel subgroup**, if the degrees of all weights are small. -/
theorem lineDegreeLE_of_hasBorelDegree
    (h : ∀ p, 2 * (genus k F : ℤ) - 2 + δ < θ - d (χ p)) :
    (restriction C y).family.LineDegreeLE c δ (genus k F) θ := by
  refine lineDegreeLE_of_forall_point hE' hc (fun W g hW ↦ ?_) f
  obtain ⟨ι, _, D, b, R, hD, -, -, _, -, -, -, -, -, hb⟩ := P.exists_cellDatum hH
  obtain ⟨W', s, β, hβ, rfl, hW'⟩ := CellDatum.exists_borelForm_of_hasBorelDegree (C := C) hψ hH
    hD hb hW (hE.of_hom hH g)
  exact (hW' hc).2 (CellDatum.BorelForm.lineDegreeLE_of_forall_lt hψ hβ hc (hD ▸ hχ) hδ h)

/-- **Bounds from a reduction to the Borel subgroup**, if the degrees of all weights but the lowest
one are small. -/
theorem lineDegreeLE_of_hasBorelDegree_of_lowest {l : Λ →+ ℤ} (hl : P.IsDominant l) {q : Fin n}
    (hq : ∀ p ≠ q, l (χ q) < l (χ p)) (h : d (χ q) ≤ θ)
    (h' : ∀ p ≠ q, 2 * (genus k F : ℤ) - 2 + δ < θ - d (χ p)) :
    (restriction C y).family.LineDegreeLE c δ (genus k F) θ := by
  refine lineDegreeLE_of_forall_point hE' hc (fun W g hW ↦ ?_) f
  obtain ⟨ι, _, D, b, R, hD, -, -, _, hev, -, -, -, -, hb⟩ := P.exists_cellDatum hH
  obtain ⟨W', s, β, hβ, rfl, hW'⟩ := CellDatum.exists_borelForm_of_hasBorelDegree (C := C) hψ hH
    hD hb hW (hE.of_hom hH g)
  obtain ⟨r, hr⟩ := b.exists_forall_root'_pos
  let N : ℤ := 1 + ∑ p, |r (χ p) - r (χ q)|
  have hN (p) : r (χ q) - r (χ p) < N := by
    have := Finset.single_le_sum (f := fun p ↦ |r (χ p) - r (χ q)|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ p)
    have := neg_abs_le (r (χ p) - r (χ q))
    omega
  have hN₀ : 0 < N := (sub_self (r (χ q))) ▸ hN q
  refine (hW' hc).2 (CellDatum.BorelForm.lineDegreeLE_of_lowest hψ hβ hc (hD ▸ hχ) hδ
    (r := N • l + r) (fun i hi ↦ ?_) (fun p hp ↦ ?_) h h')
  · have h₁ : 0 ≤ l (D.P.root i) := hl _ (hb ▸ Set.mem_image_of_mem _ hi)
    have h₂ : 0 < r (D.P.root i) := (hev _ _).subst (hr i hi)
    have : D.P.root' i (N • l + r) = N * l (D.P.root i) + r (D.P.root i) := hev _ _
    rw [this]
    positivity
  · rw [hev, hev]
    change N * l (χ q) + r (χ q) < N * l (χ p) + r (χ p)
    have := hN p
    have := hq p hp
    nlinarith

end MainEquivalence

end
