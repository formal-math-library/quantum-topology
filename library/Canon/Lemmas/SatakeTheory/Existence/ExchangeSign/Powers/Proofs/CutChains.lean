import Canon.Lemmas.LanglandsTheory.Translations.Proofs.StepPoints
import Canon.Lemmas.SatakeTheory.Existence.ClassValues.ArrowValues
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.PartChains
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.PowerArrows

/-!
# Powers of a step as translations of two steps

Some steps at one point, translated by one cocharacter and convolved, and one more are translations
of two steps.

## Main results

* `SatakeTheory.StepsPart.exists_cutChain`: the map to the translations of two steps.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  FactorisationOperation LanglandsTheory LanglandsSpectral
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.Powers (cutSteps output_cutSteps_zero output_cutSteps_one)

namespace SatakeTheory.StepsPart

variable {k H : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [CommRing H] [HopfAlgebra k H] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {K : CommAlgCat.{u} k} {p : ChartedPoint K X}
  {T : HopfAlgebra.BorelTorus k H Λ} {l : Λ →+ ℤ}

/-- The numbers of steps below the two steps. -/
theorem finsum_cutSteps {N n : ℕ} (h : n < N) (b : Fin 2) :
    ∑ᶠ a ∈ {a : Fin (N + 1) | (cutSteps.{u + 1} h).index a = some b}, (1 : ℤ) =
      (![n + 1, 1] : Fin 2 → ℤ) b := by
  obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  · have e : {a : Fin (N + 1) | (cutSteps.{u + 1} h).index a = some (0 : Fin 2)} =
        (Finset.Iic (⟨n, h.trans N.lt_succ_self⟩ : Fin (N + 1)) : Set (Fin (N + 1))) :=
      Set.ext fun a => (output_cutSteps_zero h).trans (by simp [Fin.le_def])
    rw [e, finsum_mem_coe_finset]
    simp
  · have e : {a : Fin (N + 1) | (cutSteps.{u + 1} h).index a = some (1 : Fin 2)} =
        {⟨n + 1, Nat.succ_lt_succ h⟩} :=
      Set.ext fun a => (output_cutSteps_one h).trans (by simp [Fin.ext_iff])
    rw [e]
    exact finsum_mem_singleton

/-- **Some steps convolved and the next one are translations of two steps.** -/
theorem exists_cutChain {x : testScheme K ⟶ X} {v : (functionsFunctor.obj
      ((Translations.offNode (Translations.isHecke_outputPart 1)).disc fun _ => x) : Type u)ˣ}
    (hv : ∀ m : Fin 2 → ℤ,
      ((⟨2, 1, convolveSteps 1, 0⟩ : StepsPart.{u + 1}).placed p.value m).chain p T l =
        (Translations.translationChain T v fun a => m a • l).1) {N n : ℕ} (h : n < N) :
    ∃ f : (chain p T l ⟨N + 1, 1, cutSteps h ≫ convolveSteps 1, 0⟩ :
        ChainPoint.{u, u + 1} X (hopfGroup k H)) ⟶
          (Translations.translationChain T v fun a => (![n + 1, 1] : Fin 2 → ℤ) a • l).1,
      IsIso (ChainPoint.Hom.map f) ∧
        ChainPoint.Hom.operation f = SatakeTheory.toSecond (π := FactorisationOperad.toFinPtd)
          (f := cutSteps h) (f' := convolveSteps 1) rfl (0 : Fin 1) := by
  let x : StepsPart.{u + 1} := ⟨N + 1, 1, cutSteps h ≫ convolveSteps 1, 0⟩
  let y : StepsPart.{u + 1} := ⟨2, 1, convolveSteps 1, 0⟩
  let e : x.operation ⟶ y.operation := SatakeTheory.toSecond
    (π := FactorisationOperad.toFinPtd) (f := cutSteps h) (f' := convolveSteps 1) rfl (0 : Fin 1)
  let f : (chain p T l x : ChainPoint.{u, u + 1} X (hopfGroup k H)) ⟶
      (y.placed p.value ![n + 1, 1]).chain p T l :=
    (placedMap p.value e fun b _ => finsum_cutSteps.{u} h b).chain p T l
  have key : ∀ {c : ChainPoint.{u, u + 1} X (hopfGroup k H)}
      (hc : (y.placed p.value ![n + 1, 1]).chain p T l = c)
      (ho : y.operation = c.operation),
      IsIso (ChainPoint.Hom.map (f ≫ eqToHom hc)) ∧
        ChainPoint.Hom.operation (f ≫ eqToHom hc) = e ≫ eqToHom ho := by
    rintro _ rfl ho
    exact ⟨inferInstanceAs (IsIso (𝟙 K ≫ 𝟙 K)), rfl⟩
  obtain ⟨h₁, h₂⟩ := key (hv _) rfl
  exact ⟨_, h₁, h₂.trans (Category.comp_id _)⟩

end SatakeTheory.StepsPart
