/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Checks.AmpleSections.Points
import Canon.QuantumRep.SUn.Representation

/-!
# Ampleness of the prequantum bundle, analytic and algebraic

If the holomorphic sections of the powers of the prequantum bundle are the sections of the powers of
a line bundle on a proper complex variety, then the analytic criterion for ampleness says that this
line bundle is ample.

## Main results

* `QuantumRep.SUn.eventuallyEmbeds_iff`: the criterion for sections of another kind.
* `QuantumRep.SUn.QuantumModuli.eventuallyEmbeds_iff_isAmple_of_range`: ampleness of line bundles.
-/

open AlgebraicGeometry CategoryTheory Scheme.Modules StatementNotions FlatConnection
open scoped MatrixGroups

namespace QuantumRep.SUn

/-- The criterion of `EventuallyEmbeds` for functions that are given by sections of another kind
with the same zeros. -/
theorem eventuallyEmbeds_iff {T A B : Type*} {proj : T → B} (hproj : Function.Surjective proj)
    (Φ : A ≃ B) {S : ℕ+ → Set (T → ℂ)} {σ : ℕ → Type*} {e : ∀ k : ℕ+, σ k → T → ℂ}
    (he : ∀ k, Set.range (e k) = S k) {z : ∀ k, σ k → A → Prop}
    (hz : ∀ (k : ℕ+) s p, e k s p = 0 ↔ z k s (Φ.symm (proj p))) :
    EventuallyEmbeds proj S ↔ ∀ᶠ k in Filter.atTop, (∀ a, ∃ s : σ k, ¬ z k s a) ∧
      ∀ a b, a ≠ b → ∃ s : σ k, z k s a ∧ ¬ z k s b := by
  have key (k : ℕ+) : NoCommonZero (S k) ∧ SeparatesFibres proj (S k) ↔
      (∀ a, ∃ s : σ k, ¬ z k s a) ∧ ∀ a b, a ≠ b → ∃ s : σ k, z k s a ∧ ¬ z k s b := by
    have hp (a) : ∃ p, Φ.symm (proj p) = a :=
      (hproj (Φ a)).imp fun p hp => (congrArg Φ.symm hp).trans (Φ.symm_apply_apply a)
    simp only [NoCommonZero, SeparatesFibres, ← he, Set.exists_range_iff, ne_eq, hz]
    refine and_congr ⟨fun H a => ?_, fun H p => H _⟩ ⟨fun H a b hab => ?_, fun H x y hxy =>
      H _ _ fun h => hxy (Φ.symm.injective h)⟩
    · obtain ⟨p, rfl⟩ := hp a
      exact H p
    · obtain ⟨x, rfl⟩ := hp a
      obtain ⟨y, rfl⟩ := hp b
      exact H x y fun h => hab (congrArg Φ.symm h)
  refine (Filter.eventually_congr (.of_forall key)).trans ?_
  simp only [Filter.eventually_atTop]
  exact ⟨fun ⟨a, h⟩ => ⟨a, fun b hb => h ⟨b, a.pos.trans_le hb⟩ hb⟩, fun ⟨a, h⟩ =>
    ⟨a.succPNat, fun b hb => h b ((Nat.le_succ a).trans (PNat.coe_le_coe _ _ |>.2 hb))⟩⟩

/-- **Ampleness of the line bundle over the moduli space.** Let `X` be a proper complex variety
whose points are those of the moduli space, and `L` a line bundle on it whose sections are the
holomorphic sections of the powers of the prequantum bundle, with the same zeros. The holomorphic
sections of all large powers embed the moduli space exactly if `L` is ample. -/
theorem QuantumModuli.eventuallyEmbeds_iff_isAmple_of_range {g n : ℕ} {d : ZMod n}
    (Q : QuantumModuli g n d) {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}
    (X : Over (Spec (CommRingCat.of ℂ))) [IsProper X.hom] {L : X.left.Modules}
    (hL : L.IsInvertible) (Φ : analyticPoints X ≃ SpecialUnitaryModuli g n d)
    {e : ∀ k : ℕ+, Γ(tensorPower L k, ⊤) → Q.Total → ℂ}
    (he : ∀ k, Set.range (e k) = Q.globalSections k h hh)
    (he₀ : ∀ k s p, e k s p = 0 ↔ pullbackSec (Φ.symm (Q.proj p)).1 _ ⊤ s = 0) :
    EventuallyEmbeds Q.proj (fun k => Q.globalSections k h hh) ↔ StatementNotions.IsAmple L :=
  (eventuallyEmbeds_iff Q.isQuotientMap_proj.surjective Φ he he₀).trans
    (Checks.AmpleSections.isAmple_iff_analyticPoints X hL).symm

end QuantumRep.SUn
