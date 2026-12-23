import Canon.Lemmas.MainEquivalence.CurveBundle.ReducedForm
import Canon.Lemmas.MainEquivalence.DeepBundles.NearlyDominantDegrees
import Canon.Lemmas.MainEquivalence.Parabolic.TupleSources

/-!
# Degrees of modifications of deep bundles

A modification of a deep bundle has bounds for the degrees of its highest weights: those of the
bundle, raised by the orders of the poles.

## Main results

* `HopfAlgebra.CellDatum.exists_borelForm_of_hasBorelDegree`: rational points of a bundle with a
  given Borel degree.
* `HopfAlgebra.CellDatum.exists_forall_lineDegreeLE_source`: the bounds for a modification.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicSet ClassicalLanglands ClassicalLanglands.BunG CurveField LanglandsSpectral
  LanglandsStatement MainEquivalence TensorProduct
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

namespace HopfAlgebra.CellDatum

variable {k H Λ ι Y F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
  {D : CellDatum k H ι Λ Y} {b : D.P.Base} [Field F] [Algebra k F] [IsCurveField k F]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ)
  (hH : IsReductive k H) {P : BorelTorus k H Λ} (hD : D.torus = P.torus)
  (hb : P.positiveRoots = D.P.root '' {i | b.IsPos i})

include hψ hH hD hb

/-- A bundle over the ground field with a Borel degree comes from a torsor with a rational point
that has these degrees. -/
theorem exists_borelForm_of_hasBorelDegree {E : BunPoint X P.ambientGroup}
    (hE : Function.Bijective (algebraMap k E.algebra)) {d : Λ →+ ℤ} (hd : HasBorelDegree P E d) :
    ∃ (W : TwoChartTorsor H C.toTwoChartCurve k) (s : W.RationalPoint ψ) (β : D.BorelForm F b),
      (∀ x, (s.act (β.point x)).IsRegularAt x) ∧ β.degree = d ∧
        ∀ {m : ℕ} {c : Fin m → Fin m → H} (_ : FDComod.IsComatrix (k := k) c) {δ g : ℕ} {t : ℤ},
          (restriction C E).family.LineDegreeLE c δ g t ↔ W.LineDegreeLE c δ g t := by
  obtain ⟨W, _, rfl, ⟨s, β, m, hβ, hs⟩, ⟨u⟩⟩ := degreePart_of_hasBorelDegree (b := b) (C := C) hψ
    hH hD hb hH (φ := BialgHom.id k H) (P' := P) (fun _ ↦ rfl) (fun _ h ↦ h) hE hd
  refine ⟨W, s, β, fun x ↦ ?_, hβ, fun hc _ _ _ ↦ u.cohomologyLE_iff hE hc _ _⟩
  rw [← (hs x).1]
  exact (hs x).2

/-- **Bounds for the degrees of a modification** of a deep bundle. -/
theorem exists_forall_lineDegreeLE_source [D.P.IsReduced] {n : b.support → ℕ}
    (V : ∀ i : b.support, D.FundamentalRep b i (n i)) {δ : ℕ}
    (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k)))) {r : ℕ}
    {κ : Fin r → H} {χ : Fin r → Λ}
    (hκ : ∀ a, FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ a))
    (hκχ : ∀ a, D.torus (κ a) = AddMonoidAlgebra.single (χ a) 1) :
    ∃ N : ℚ, ∀ (θ : b.support → ℤ) (d : Fin r → ℤ), (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
        {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
        {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
          (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} (m : Modification k x Q)
        {E : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
        {v : (⟨.of k R, Q⟩ : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶ E}
        {e : E.algebra →ₐ[k] k}, Function.Bijective e → e.comp v.map.hom = m.map →
        D.HasDegreesLE V κ δ (genus k F) θ d (restriction C E).family →
        ∀ i {a : I → ℤ}, HasPolesLE a (V i).c m.off → ∀ t t' : ℤ, θ i ≤ t + 1 →
          (restriction C E).family.LineDegreeLE (V i).c δ (genus k F) t → t + ∑ j, a j ≤ t' →
          (restriction C ⟨.of k k, m.source⟩).family.LineDegreeLE (V i).c δ (genus k F) t' := by
  obtain ⟨N₁, hN₁⟩ := exists_forall_hasBorelDegree V hψ hδ hκ hκχ hH hD hb
  obtain ⟨N₂, hN₂⟩ := exists_forall_lt_sub_weight V (c := 2 * genus k F) (by positivity)
    (2 * genus k F + δ)
  refine ⟨max N₁ N₂, fun θ d hθ I _ R _ _ x Q m E v e he hv hE i a ha t t' ht hEt hle ↦ ?_⟩
  have hE' : Function.Bijective (algebraMap k E.algebra) := (he.of_comp_iff' _).1 <|
    (funext e.commutes : e ∘ algebraMap k E.algebra = id) ▸ Function.bijective_id
  obtain ⟨μ, ⟨h₁, h₂, -, -⟩, hμ⟩ := hN₁ θ d (fun i ↦ (le_max_left _ _).trans (hθ i)) E hE' hE
  have h₃ := hN₂ θ (fun i ↦ (le_max_right _ _).trans (hθ i)) μ h₁ h₂ i
  obtain ⟨W, s, β, hβ, rfl, hW⟩ := exists_borelForm_of_hasBorelDegree (C := C) hψ hH hD hb hE' hμ
  have h₄ := (V i).degree_le_of_lineDegreeLE hψ hβ hδ ((hW (V i).isComatrix).1 hEt)
  obtain ⟨μ', hμ', hμμ'⟩ := HasBorelDegree.exists_source_tuple hH m hv hμ
  have h₅ := hμμ' (V i).isComatrix (hD ▸ (V i).torus_c) ha
  obtain ⟨W', s', β', hβ', rfl, hW'⟩ :=
    exists_borelForm_of_hasBorelDegree (C := C) hψ hH hD hb Function.bijective_id hμ'
  refine (hW' (V i).isComatrix).2 ((V i).lineDegreeLE_of_degree_le hψ hβ' hδ i.2 ?_ fun p hp ↦ ?_)
  · have := h₅ 0
    omega
  · have := h₅ p
    have := h₃ p hp
    omega

end HopfAlgebra.CellDatum

end
