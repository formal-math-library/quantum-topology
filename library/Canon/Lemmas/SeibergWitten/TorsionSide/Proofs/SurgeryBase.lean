/-
The surgery equation of the base structure from the polynomial of the parallels.
-/
import Canon.Lemmas.GroupRing.ConeSeries.Product
import Canon.Lemmas.SeibergWitten.TorsionSide.Proofs.SurgeryTranslate

/-!
# The surgery equation of the base structure

The theorems from a surgery presentation ask for an equation for the torsion of the structure
`S₀` with `δ S₀ = 0`, for every polynomial of the parallels of the exterior.  The polynomial is
determined by one class, so it is that of the identity of the parallels with the Alexander–Conway
function, and the equation of a field of charge `k = π m + 2 d` and structure `S` gives the one of
`S₀`, with translate `δ S - ∑ d i • μ i`.

* `SeibergWitten.TorsionSide.exists_hsurg_base`: the equation.
-/

open CategoryTheory AlgebraicTopology Topology Set Complex GroupRing AddMonoidAlgebra
open scoped Manifold ContDiff

noncomputable section

universe u

namespace SeibergWitten.TorsionSide

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [BoundarylessManifold (𝓡∂ 3) M]

/-- **The surgery equation of the base structure.**  `ser` stands for the series of the exterior
and `lam` for its parallels; `hpoly` is their identity with `F`, `hclause` the clause of the
surgery data for the field of structure `S` and charge `k`. -/
theorem exists_hsurg_base (o : Manifold.Orientation (𝓡∂ 3) M) {w : HomologyOrientation M}
    {δS : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    {S S₀ : SmoothEulerStructure (𝓡∂ 3) M}
    (hδ : ∀ q q₀, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) S w q →
      SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) S₀ w q₀ →
        q = algebraMap _ _ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd δS)) * q₀)
    {n : ℕ} {H : Type} [AddCommGroup H] (π : H →+ Fin n → ℤ)
    (incl : H →+ ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (μ : Fin n → ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (lam : Fin n → H) {c₀ : H →+ ℤ} (hc₀ : ∀ i, c₀ (lam i) ≠ 0) (ser : (H →+ ℤ) → H → ℤ)
    {F : (Fin n → ℂ) → ℂ} (k d : Fin n → ℤ) (m : H) (hk : ∀ i, k i = π m i + 2 * d i)
    (hpoly : ∃ (σ : ℤˣ) (z : AddMonoidAlgebra ℤ H),
      (∀ c : H →+ ℤ, (∀ i, c (lam i) ≠ 0) → IsFiniteBelow c (ser c) ∧
        seriesAction (∏ i, (single (lam i) 1 - 1)) (ser c) = ⇑z.coeff) ∧
      ∀ s : Fin n → ℂ, (∀ j, exp (2 * s j) ≠ 1) →
        (∏ j, (exp (-(2 * ∑ i, (π (lam j) i : ℂ) * s i)) - 1)) *
            (exp (∑ i, (π m i : ℂ) * s i) * F s) =
          ((σ : ℤ) : ℂ) * z.coeff.sum fun c r =>
            (r : ℂ) * exp (-(2 * ∑ i, (π c i : ℂ) * s i)))
    (hclause : ∀ (η : Fin n → ℤˣ) (σ : ℤˣ) (z : AddMonoidAlgebra ℤ H) (m' : H) (d' : Fin n → ℤ)
      (_ : ∀ i, k i = π m' i + 2 * d' i)
      (_ : ∀ s : Fin n → ℂ, (∀ j, exp (2 * s j) ≠ 1) →
        (∏ j, (exp (-(2 * ∑ i, (π (lam j) i : ℂ) * s i)) - 1)) *
            (exp (∑ i, (π m' i : ℂ) * s i) * F s) =
          ((σ : ℤ) : ℂ) * z.coeff.sum fun c r =>
            (r : ℂ) * exp (-(2 * ∑ i, (π c i : ℂ) * s i))),
      ∃ ν' : ℤˣ, ∀ q, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) S w q →
        q * algebraMap _ _ (AddMonoidAlgebra.toMultiplicative ℤ _
            (∏ b : Fin n ⊕ Fin n,
              (single (-(Sum.elim (fun i => (η i : ℤ) • μ i) (incl ∘ lam) b)) 1 - 1))) =
          algebraMap _ _ (AddMonoidAlgebra.toMultiplicative ℤ _
            ((ν' : ℤ) • mapDomain (fun c =>
              -((∑ i, (-d' i + if η i = 1 then 1 else 0) • μ i) + incl c)) z)))
    (z : AddMonoidAlgebra ℤ H)
    (hz : ∀ c : H →+ ℤ, (∀ i, c (lam i) ≠ 0) →
      seriesAction (∏ i, (single (lam i) 1 - 1)) (ser c) = ⇑z.coeff) :
    ∃ ν' : ℤˣ, ∀ q₀, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) S₀ w q₀ →
      q₀ * algebraMap _ _ (AddMonoidAlgebra.toMultiplicative ℤ _
          (∏ b : Fin n ⊕ Fin n,
            (single (-(Sum.elim (fun i => -μ i) (incl ∘ lam) b)) 1 - 1))) =
        algebraMap _ _ (AddMonoidAlgebra.toMultiplicative ℤ _
          ((ν' : ℤ) • mapDomain (fun c => -((δS - ∑ i, d i • μ i) + incl c)) z)) := by
  obtain ⟨σ, z₀, hz₀, hid⟩ := hpoly
  obtain rfl : z₀ = z := AddMonoidAlgebra.coeff_injective
    (DFunLike.coe_injective (((hz₀ c₀ hc₀).2.symm).trans (hz c₀ hc₀)))
  obtain ⟨ν', hν'⟩ := hclause (fun _ => -1) σ z₀ m d hk hid
  have h1 : ¬((-1 : ℤˣ) = 1) := by decide
  simp only [Units.val_neg, Units.val_one, neg_zsmul, one_zsmul, if_neg h1, add_zero,
    Finset.sum_neg_distrib] at hν'
  obtain ⟨ν, hν⟩ := exists_equation_base o hδ incl ⟨ν', hν'⟩
  exact ⟨ν, fun q₀ hq₀ => by simpa only [sub_eq_add_neg] using hν q₀ hq₀⟩

end SeibergWitten.TorsionSide

end
