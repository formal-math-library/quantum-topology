import Canon.Lemmas.MainEquivalence.Reducible.Proofs.CarriedMultiples

/-!
# Bundles where words begin

## Main result

* `SatakeTheory.MainEquivalence.eventually_ofBorelDegree_le`: bundles for a maximal Levi subgroup that
  have the degrees of the first coefficient, moved by a multiple of a coweight, have deep types.
-/

universe u

open AlgebraicGeometry CategoryTheory CurveField Filter HopfAlgebra SatakeTheory.Parabolic
  TensorProduct _root_.MainEquivalence
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- **The degrees of the first coefficient** belong to bundles of the Levi subgroup that have a deep
type. -/
theorem eventually_ofBorelDegree_le {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
    [ConnectedSpace (PrimeSpectrum H)]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
    {μ : Module.Dual ℤ Λ} (hμ : P.IsDominant μ.toAddMonoidHom)
    {t : ℤ} {I F : Type u} [Finite I] {C₀ : CellDatum k H I Λ (Λ →+ ℤ)} [C₀.P.IsReduced]
    {b : C₀.P.Base} {n : b.support → ℕ} {V : ∀ i : b.support, C₀.FundamentalRep b i (n i)} [Field F]
    [Algebra k F] [IsCurveField k F] {C : TwoChartCover X.hom}
    {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
    (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
    (R : RootDecomposition P.torus C₀.P) (hC₀ : C₀.torus = P.torus) {j₀ : b.support}
    (hj₀ : μ (C₀.P.root j₀) < 0) (hj₀' : ∀ j ∈ b.support, j ≠ j₀ → μ (C₀.P.root j) = 0)
    (hb : leviBorelTorus hG (R.toBorelTorus P.isMaximalTorus b) μ.toAddMonoidHom =
      leviBorelTorus hG P.toBorelTorus μ.toAddMonoidHom)
    (β : CellDatum.DeepTypes V (t • ∑ᶠ β ∈ P.toBorelTorus.positiveCoroots, (β : Λ →+ ℤ))
      μ.toAddMonoidHom j₀) : ∀ᶠ N : ℕ in atTop,
    ofBorelDegree (leviPinning hG P hμ).toBorelTorus {startDegree P t - N • μ} ≤
      β.leviPart (X := X) C δ (genus k F) N hC₀ := by
  obtain ⟨P₀, tor, root, lneg, lpos, h1, h2, h3, h4, h5, h6⟩ := C₀
  obtain rfl : tor = P.torus := hC₀
  have key := CellDatum.eventually_ofBorelDegree_le
    (D := ⟨P₀, P.torus, root, lneg, lpos, h1, h2, h3, h4, h5, h6⟩) V hψ hδ (J := {j₀})
    (l := μ.toAddMonoidHom) (by simpa) (fun j hj ↦ hj₀' j j.2 fun h ↦ hj (Subtype.ext h))
    (κ := Fin.elim0) (χ := Fin.elim0) (fun a ↦ a.elim0) (fun a ↦ a.elim0) hG
    (P := R.toBorelTorus P.isMaximalTorus b) rfl
    (RootDecomposition.positiveRoots_eq (F := R) (P := R.toBorelTorus P.isMaximalTorus b) rfl)
    (P' := (leviPinning hG P hμ).toBorelTorus) (fun _ ↦ rfl)
    (fun _ ha ↦ (congrArg BorelTorus.radical hb).le (Ideal.mem_map_of_mem _ ha)) (X := X) (C := C)
    (d := startDegree P t) (g := β.room) (by simpa using β.room_self)
    (by simpa using β.eventually_le_room) β.eventually_le_sum (c := 0) (w := 0) one_ne_zero
    (by simp) (by simp) (fun i ↦ i.elim0) (fun i ↦ i.elim0)
  refine key.mono fun N h ↦ (ofBorelDegree_mono ?_).trans (h N (zero_add _))
  rintro _ rfl x
  simp

end SatakeTheory.MainEquivalence

end
