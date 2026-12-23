/-
The signed number of the discs of two families of circles in the other order.
-/
import Canon.Lemmas.FloerAnalysis.ISO.DualDifferential
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.SignRule

/-!
# Turned discs

The half turn carries the rigid discs of two families of circles to those of the families in the
other order and the reversed path, in the other direction.  So the signed numbers of discs agree, up
to the sign by which a half turn changes the signs of the discs.

## Main definitions

* `RefinedNotions.SignedNaturality.turnDisc`: a rigid disc turned round.

## Main results

* `RefinedNotions.SignedNaturality.SignRule.discCount_reverse`: the signed numbers.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Degeneration (Gen Disc)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a b : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
  {P : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {x x' : Gen a b}

/-- A rigid disc turned round. -/
def turnDisc (t : Disc a b P x x') :
    Disc b a (fun s => P (1 - s)) ⟨x'.1, x'.2.symm⟩ ⟨x.1, x.2.symm⟩ :=
  ⟨⟨Duality.classEquiv t.1.1, (Duality.hasClassMaslovIndex_classEquiv_iff
    (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') ha hb hab t.1.1 1).2 t.1.2⟩,
    Duality.halfTurn '' t.2.1, (Duality.unparametrizedModuli_reverse 𝓘(ℝ, Fin d → ℂ)
      (J := P)).ge (mem_image_of_mem _ t.2.2)⟩

theorem bijective_turnDisc : Bijective (turnDisc ha hb hab (P := P) (x := x) (x' := x')) := by
  have hinj : Injective fun O : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d) =>
      Duality.halfTurn '' O :=
    image_injective.2 (LeftInverse.injective Duality.halfTurn_halfTurn)
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨φ, hφ⟩, O, hO⟩ ⟨⟨φ', hφ'⟩, O', hO'⟩ h
    obtain rfl : φ = φ' := Duality.classEquiv.injective (congrArg (fun t => t.1.1) h)
    obtain rfl : O = O' := hinj (congrArg (fun t => t.2.1) h)
    rfl
  · rintro ⟨⟨φ, hφ⟩, O, hO⟩
    obtain ⟨φ, rfl⟩ := Duality.classEquiv.surjective φ
    obtain ⟨O', hO', rfl⟩ := (Duality.unparametrizedModuli_reverse 𝓘(ℝ, Fin d → ℂ) (J := P)).le hO
    exact ⟨⟨⟨φ, (Duality.hasClassMaslovIndex_classEquiv_iff
      (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') ha hb hab φ 1).1 hφ⟩, O', hO'⟩, rfl⟩

/-- **The signed number of the discs** of two families in the other order. -/
theorem SignRule.discCount_reverse (σ : SignRule S d) {s : ℤ}
    (h : ∀ t : Disc a b P x x', σ.disc (turnDisc ha hb hab t) = s * σ.disc t) (w : S) :
    σ.discCount w (fun s => P (1 - s)) ⟨x'.1, x'.2.symm⟩ ⟨x.1, x.2.symm⟩ =
      s * σ.discCount w P x x' := by
  have hm : ∀ t : Disc a b P x x', IsClassMultiplicity (range ∘ b) (range ∘ a) w
      (turnDisc ha hb hab t).1.1 0 ↔ IsClassMultiplicity (range ∘ a) (range ∘ b) w t.1.1 0 :=
    fun t => Duality.hasClassMultiplicity_classEquiv_iff t.1.1 0
  refine Eq.trans ?_ (mul_finsum _ _).symm
  exact (finsum_eq_of_bijective _ ((Equiv.ofBijective _ (bijective_turnDisc ha hb hab)).subtypeEquiv
    fun t => (hm t).symm).bijective fun t => (h t.1).symm).symm

end RefinedNotions.SignedNaturality
