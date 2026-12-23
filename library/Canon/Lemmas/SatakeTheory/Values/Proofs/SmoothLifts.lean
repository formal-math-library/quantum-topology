import Canon.Lemmas.SatakeTheory.Values.Proofs.Supports
import Canon.Lemmas.SatakeTheory.Values.QuasiFiniteLifts

/-!
# Bounds and supports are seen smooth locally

Where the points of a prestack over reduced algebras lift smooth locally along a map, bounds at
smooth charts and supports of a crystal are those of its pullback.

## Main definitions and results

* `SatakeTheory.LiftsSmoothLocally`: the condition.
* `SatakeTheory.LiftsSmoothLocally.valueVanishes`: bounds.
* `SatakeTheory.LiftsSmoothLocally.isSupportedIn`: supports.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {P' P : ClassicalPrestack k}
  (Φ : P'.toBasedCategory ⥤ᵇ P.toBasedCategory)

/-- Points over reduced algebras lift smooth locally. -/
def LiftsSmoothLocally : Prop :=
  ∀ a : P.obj, IsReduced (P.p.obj a) → ∀ p : PrimeSpectrum (P.p.obj a),
    ∃ (b : P'.obj) (m : a ⟶ Φ.obj b), (P.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (P.p.map m).hom.toRingHom)

namespace LiftsSmoothLocally

variable {Φ} (h : LiftsSmoothLocally Φ)

include h

/-- Points over domains of finite type lift after an extension. -/
theorem exists_lift {a : P.obj} (hdom : IsDomain (P.p.obj a))
    (hft : Algebra.FiniteType k (P.p.obj a)) (hfin : HasFiniteRationalFibres P a) :
    ∃ (a' : P'.obj) (m : a ⟶ Φ.obj a'), IsDomain (P'.p.obj a') ∧
      Algebra.FiniteType k (P'.p.obj a') ∧ HasFiniteRationalFibres P' a' ∧
      ringKrullDim (P'.p.obj a') = ringKrullDim (P.p.obj a) ∧
      Function.Injective (P.p.map m).hom := by
  obtain ⟨b, m, hm, q, hq⟩ := h a inferInstance ⟨⊥, Ideal.isPrime_bot⟩
  exact exists_quasiFinite_lift Φ hdom hft hfin m (.of_finitePresentation hm.finitePresentation)
    (congrArg PrimeSpectrum.asIdeal hq)

variable [CharZero k] {F : (Prestack.QCoh P.deRham : SSet.{u + 1}) _⦋0⦌}

/-- **Bounds at charts are seen smooth locally.** -/
theorem valueVanishes [IsAlgClosed k] {s : ℤ}
    (hF : ∀ (d : ℕ) z, IsSmoothQuasiFiniteChart P' d z → ∀ n, s - d < n →
      ValueVanishes P' ((underlyingPullback (ClassicalPrestack.deRhamMap Φ)).app _ F) z n)
    {d : ℕ} {z : (Prestack.dgPoints P.deRham : SSet.{u + 1}) _⦋0⦌}
    (hz : IsSmoothQuasiFiniteChart P d z) {n : ℤ} (hn : s - d < n) : ValueVanishes P F z n :=
  valueVanishes_of_lifts F s (fun a hdom hft hfin => by
    obtain ⟨a', m, h₁, h₂, h₃, h₄, h₅⟩ := h.exists_lift hdom hft hfin
    exact Or.inr ⟨P', Φ, a', m, h₁, h₂, h₃, h₄, h₅, hF⟩) hz hn

/-- **Supports are seen smooth locally.** -/
theorem isSupportedIn [IsAlgClosed k] {Z : Set P.obj} (hF : IsSupportedIn P'
    ((underlyingPullback (ClassicalPrestack.deRhamMap Φ)).app _ F) (Φ.obj ⁻¹' Z)) :
    IsSupportedIn P F Z :=
  isSupportedIn_of_lifts F fun a hdom hft hfin hZ => by
    obtain ⟨a', m, h₁, h₂, h₃, -, h₅⟩ := h.exists_lift hdom hft hfin
    exact Or.inr ⟨P', Φ, Φ.obj ⁻¹' Z, a', m, h₁, h₂, h₃, fun b hb ⟨e⟩ =>
      ⟨fun ψ => (hZ (Φ.obj b) hb ⟨eqToIso (Φ.w_obj b) ≪≫ e⟩).false (m ≫ Φ.map ψ)⟩, h₅, hF⟩

end LiftsSmoothLocally

end SatakeTheory

end
