/-
Diagrams with an integral top generator.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteRule
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.Tops
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ExchangeTops

/-!
# Diagrams with an integral top generator

A diagram has an integral top when for the absolute signs, over one marked surface, its two families
have a hat top.

## Main definitions

* `RefinedNotions.SignedNaturality.HasIntegralTop`: diagrams with an integral top.

## Main results

* `RefinedNotions.SignedNaturality.hasIntegralTop_of_unique`: a single generator.
* `RefinedNotions.SignedNaturality.HasIntegralTop.of_marked`: another complex structure.
-/

open Set Function HeegaardFloer FloerAnalysis Finsupp FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- A single generator with torsion is a hat top, for all signs. -/
theorem SignRule.hasHatTop_of_unique {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {i j : Fin N}
    (σ : SignRule D.Surface D.d) (hij : i ≠ j) {x : D.Generator i j}
    (hx : ∀ y : D.Generator i j, y = x) (ht : x ∈ torsionGenerators D m i j)
    (h1 : AreInOneSpinClass (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) x x) (P : D.PathOn) :
    σ.HasHatTop m i j P := by
  have hM : IsTorsionDegree (range ∘ D.curve i) (range ∘ D.curve j) (D.w m)
      (0 : D.Generator i j → ℤ) := fun y y' hy hy' φ μ n hμ hn => by
    obtain rfl := hx y
    obtain rfl := hx y'
    simp [ht φ μ n hμ hn]
  have h0 : σ.differential m P (torsionGenerators D m i j) = 0 := by
    have := (D.pair i j hij).finite_generator
    refine lhom_ext fun y r => Finsupp.ext fun y' => ?_
    rw [SignRule.differential, matrixMap_single_apply]
    by_contra hne
    have := SignRule.sub_eq_one_of_discs_ne_zero hM y.2 y'.2 (right_ne_zero_of_mul hne)
    simp at this
  have hall : ∀ s : torsionGenerators D m i j →₀ ℤ, s = s ⟨x, ht⟩ • single ⟨x, ht⟩ 1 := fun s =>
    Finsupp.ext fun y => by
      rw [show y = ⟨x, ht⟩ from Subtype.ext (hx y.1)]
      simp
  refine ⟨single ⟨x, ht⟩ 1, fun y y' _ _ => hx y ▸ hx y' ▸ h1, 0, 0, hM, ?_⟩
  rw [h0]
  refine ⟨⟨single_mem_supported ℤ _ rfl, rfl, fun r hr => ?_, fun s _ _ => ⟨s ⟨x, ht⟩, ?_⟩⟩,
    fun {k} hk s hs _ => ?_⟩
  · rw [LinearMap.range_zero, Submodule.mem_bot] at hr
    simpa using DFunLike.congr_fun hr ⟨x, ht⟩
  · rw [← hall s, sub_self]
    exact zero_mem _
  · rw [hall s, (mem_supported' _ _).1 hs _ hk.ne, zero_smul]
    exact zero_mem _

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- The diagram has a hat top for the absolute signs, over a marked surface. -/
def HasIntegralTop (E : PointedDiagram) (m : Fin E.k) : Prop :=
  ∃ (Z : MarkedSurface E.Surface) (r : PathDatum (diagramTorsion E m) Z),
    (absoluteRule _ _).HasHatTop (D := twoFamilies (markedDiagram E Z)) m 0 1 r.2.1

/-- Integral tops with another complex structure. -/
theorem HasIntegralTop.of_marked {E : PointedDiagram} {m : Fin E.k} {X : MarkedSurface E.Surface}
    (h : HasIntegralTop (markedDiagram E X) m) : HasIntegralTop E m := by
  have key : ∀ {S : Set (markedDiagram E X).Generator},
      markedGenerator E X '' diagramTorsion E m = S →
      (∃ (Z : MarkedSurface X.Carrier) (r : PathDatum (D := markedDiagram E X) S Z),
        (absoluteRule _ _).HasHatTop (D := twoFamilies (markedDiagram (markedDiagram E X) Z)) m 0 1
          r.2.1) → HasIntegralTop E m := by
    rintro _ rfl ⟨Z, r, hr⟩
    exact ⟨markedThrough X Z, throughDatum r, hr⟩
  exact key (image_markedGenerator_torsion X) h

/-- The integral top of a regular path. -/
theorem hasIntegralTop_of_isRegularPath {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {i j : Fin N}
    {hij : i ≠ j} {Δ : MultiAnalyticData D} {P : D.PathOn} (hP : Δ.IsRegularPath 3 i j hij P)
    (h : (absoluteRule _ _).HasHatTop m i j P) : HasIntegralTop (D.pair i j hij) m := by
  obtain ⟨Δ₀, rfl⟩ := exists_markedMultiData_eq (MarkedSurface.refl D.Surface) Δ
  exact ⟨MarkedSurface.refl D.Surface, ⟨Δ₀.pairData i j hij, lowPathOf _ hP⟩,
    h.imp fun _ h => ⟨h.1, h.2⟩⟩

/-- A single generator without periodic domains is an integral top. -/
theorem hasIntegralTop_of_unique {E : PointedDiagram} {m : Fin E.k} (hk : E.k = 1) {x : E.Generator}
    (hx : ∀ y : E.Generator, y = x)
    (hper : ∀ P : E.Surface → ℤ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet E.lower)
      (Manifold3.circleSet E.upper) (range E.w) P →
        ∀ p ∈ offCurves (range ∘ E.lower) (range ∘ E.upper), P p = 0) : HasIntegralTop E m := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData (twoFamilies E)
  obtain ⟨Q, hQ⟩ := exists_regularPath Δ h01
  obtain ⟨ht, h1⟩ := isTorsionGenerator_of_isPeriodicDomain (m := m) hk x hper
  exact hasIntegralTop_of_isRegularPath hQ
    ((absoluteRule _ _).hasHatTop_of_unique (D := twoFamilies E) (i := 0) (j := 1) h01 hx ht h1 Q)

end RefinedNotions.SignedNaturality
