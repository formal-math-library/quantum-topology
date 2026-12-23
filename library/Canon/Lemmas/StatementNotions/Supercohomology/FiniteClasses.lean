import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.Classes
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Supercohomology of a finite supergroup is finite

Two cocycles on a finite supergroup `(G, ε)` with the same lower layers differ by an ordinary
cocycle of degree four.  The sum of its values over the first vertex shows that a multiple of it is
a coboundary, so the phases of one of the cocycles can be changed, within its class, until they
differ from those of the other by roots of unity of a fixed order.

## Main results

* `AdditionalLemmas.finite_supercohomologyFour`: for `ε ≠ 1` the group `SH⁴_{Bℤ/2}(BG)` is finite.
-/

open CategoryTheory Opposite HigherFusion StatementNotions StatementNotions.Supercocycle
open FurtherProofs.EmergentFermions

namespace AdditionalLemmas

/-- Every element of the group `ℂˣ` is divisible. -/
theorem exists_nsmul_eq {n : ℕ} (hn : n ≠ 0) (z : Additive ℂˣ) : ∃ w, n • w = z := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z.toMul : ℂ) (Nat.pos_of_ne_zero hn)
  have h0 : w ≠ 0 := fun h => z.toMul.ne_zero (by rw [← hw, h, zero_pow hn])
  exact ⟨.ofMul (Units.mk0 w h0), Additive.toMul.injective (Units.ext hw)⟩

/-- The sum of the values of a cocycle over its first vertex bounds a multiple of it. -/
theorem deltaThree_sum {V A : Type} [Fintype V] [AddCommGroup A] {u : V → V → V → V → V → A}
    (hu : ∀ a b c d e f, deltaFour u a b c d e f = 0) (a b c d e : V) :
    deltaThree (fun a b c d => ∑ g, u g a b c d) a b c d e = Fintype.card V • u a b c d e := by
  have h (g : V) : u g b c d e - u g a c d e + u g a b d e - u g a b c e + u g a b c d =
      u a b c d e := by
    have h' := hu g a b c d e
    simp only [deltaFour] at h'
    rw [← sub_eq_zero, ← neg_eq_zero, ← h']
    abel
  simp only [deltaThree, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, h, Finset.sum_const,
    Finset.card_univ]

variable {S : FiniteSupergroup.{0}}

/-- A cocycle with the same lower layers as `x` can be changed within its class so that its phases
differ from those of `x` by roots of unity. -/
theorem exists_cls_eq_of_layers {x y : Supersimplex S.carrier} (hx : IsInvariant (move S) x)
    (hy : IsInvariant (move S) y) (h1 : y.parity = x.parity) (h2 : y.majorana = x.majorana)
    (h3 : y.fermion = x.fermion) :
    ∃ (z : Supersimplex S.carrier) (hz : IsInvariant (move S) z), hz.cls = hy.cls ∧
      z.parity = x.parity ∧ z.majorana = x.majorana ∧ z.fermion = x.fermion ∧
      ∀ a b c d e, (z.phase a b c d e / x.phase a b c d e) ^ Nat.card S.carrier = 1 := by
  have := Fintype.ofFinite S.carrier
  let u a b c d e := Additive.ofMul (y.phase a b c d e) - Additive.ofMul (x.phase a b c d e)
  have hu (a b c d e f) : deltaFour u a b c d e f = 0 := by
    have h (w : Supersimplex S.carrier) (hw : w.parity = x.parity) (hw' : w.majorana = x.majorana)
        (hw'' : w.fermion = x.fermion) :
        deltaFour (fun a b c d e => Additive.ofMul (w.phase a b c d e)) a b c d e f =
          Additive.ofMul (phaseCoboundary (twist x.parity) x.fermion
            (fermionCoboundary (twist x.parity) x.majorana) a b c d e f) := by
      rw [← hw, ← hw', ← hw'', ← w.coboundary_phase]
      simp only [deltaFour, ofMul_mul, ofMul_div]
    rw [← sub_eq_zero.2 ((h y h1 h2 h3).trans (h x rfl rfl rfl).symm)]
    simp only [deltaFour, u]
    abel
  have hn : Nat.card S.carrier ≠ 0 := Nat.card_pos.ne'
  choose r hr using exists_nsmul_eq hn
  let F a b c d := ∑ g, u g a b c d
  have hF (p q s t : ZMod 2) (g a b c d : S.carrier) :
      F (move S p g a) (move S q g b) (move S s g c) (move S t g d) = F a b c d := by
    refine (Fintype.sum_equiv (Equiv.mulRight g) _ _ fun k => ?_).symm
    have h : k * g = move S 0 g k := by simp [move]
    change _ = u (k * g) _ _ _ _
    rw [h]
    exact (congrArg₂ (fun v w => Additive.ofMul v - Additive.ofMul w)
      (hy.phase 0 p q s t g k a b c d) (hx.phase 0 p q s t g k a b c d)).symm
  let E a b c d := (-r (F a b c d)).toMul
  have hE (p q s t : ZMod 2) (g a b c d : S.carrier) :
      E (move S p g a) (move S q g b) (move S s g c) (move S t g d) = E a b c d := by
    simp only [E, hF]
  refine ⟨_, hy.rephase hE, hy.cls_rephase hE, h1, h2, h3, fun a b c d e => ?_⟩
  refine Additive.ofMul.injective ?_
  have h4 := deltaThree_sum hu a b c d e
  have h5 := ofMul_phase_rephase (fun a b c d => -r (F a b c d)) y a b c d e
  rw [ofMul_pow, ofMul_div, h5, ofMul_one]
  have h6 : deltaThree (fun a b c d => -r (F a b c d)) a b c d e =
      -deltaThree (fun a b c d => r (F a b c d)) a b c d e := by
    simp only [deltaThree]
    abel
  have h7 : Nat.card S.carrier • deltaThree (fun a b c d => r (F a b c d)) a b c d e =
      deltaThree F a b c d e := by
    simp only [deltaThree, nsmul_add, nsmul_sub, hr]
  rw [h6, ← sub_eq_add_neg, sub_right_comm, nsmul_sub, h7]
  exact sub_eq_zero.2 (h4.trans (congrArg (· • _) Nat.card_eq_fintype_card.symm)).symm

/-- **Supercohomology of a finite supergroup with fermions is finite.** -/
theorem finite_supercohomologyFour (hS : S.IsFermionic) :
    Finite (supercohomologyFour.obj (op (classifyingSuperspace S))) := by
  classical
  obtain ⟨γ, ⟨x₀⟩⟩ := nonempty_groupCocycle hS
  have hn : NeZero (Nat.card S.carrier) := ⟨Nat.card_pos.ne'⟩
  -- a cocycle with given lower layers
  let P (l : (S.carrier → S.carrier → S.carrier → ZMod 2) ×
      (S.carrier → S.carrier → S.carrier → S.carrier → ZMod 2)) (x : Supersimplex S.carrier) :=
    IsInvariant (move S) x ∧ x.parity = γ ∧ x.majorana = l.1 ∧ x.fermion = l.2
  let c l : Supersimplex S.carrier := if h : ∃ x, P l x then h.choose else x₀.val
  let T := {x : Supersimplex S.carrier // IsInvariant (move S) x ∧ x.parity = γ ∧
    ∀ a b d e f, (x.phase a b d e f / (c (x.majorana, x.fermion)).phase a b d e f) ^
      Nat.card S.carrier = 1}
  have hT : Finite T := by
    have : Finite (S.carrier → S.carrier → S.carrier → ZMod 2) := inferInstance
    have : Finite (rootsOfUnity (Nat.card S.carrier) ℂ) := inferInstance
    refine Finite.of_injective (β := (S.carrier → S.carrier → S.carrier → ZMod 2) ×
      (S.carrier → S.carrier → S.carrier → S.carrier → ZMod 2) ×
      (S.carrier → S.carrier → S.carrier → S.carrier → S.carrier →
        rootsOfUnity (Nat.card S.carrier) ℂ))
      (fun x => (x.1.majorana, x.1.fermion, fun a b d e f => ⟨_, x.2.2.2 a b d e f⟩)) ?_
    rintro ⟨x, hx, hx', hx''⟩ ⟨y, hy, hy', hy''⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h2
    dsimp only at h1 h2 h3
    refine Subtype.ext (Supersimplex.ext (hx'.trans hy'.symm) h1 h2 ?_)
    funext a b d e f
    have h4 := congrArg (fun q => (q a b d e f).1) h3
    dsimp only at h4
    rw [h1, h2] at h4
    exact div_left_injective h4
  refine Finite.of_surjective (fun x : T => x.2.1.cls) fun ω => ?_
  obtain ⟨y, rfl⟩ := x₀.exists_cls_eq hS ω
  have h : ∃ x, P (y.val.majorana, y.val.fermion) x := ⟨y.val, y.isInvariant, y.parity_eq, rfl, rfl⟩
  have hc : c (y.val.majorana, y.val.fermion) = h.choose := dif_pos h
  obtain ⟨h1, h2, h3, h4⟩ := h.choose_spec
  obtain ⟨z, hz, h5, h6, h7, h8, h9⟩ := exists_cls_eq_of_layers h1 y.isInvariant
    (y.parity_eq.trans h2.symm) h3.symm h4.symm
  refine ⟨⟨z, hz, h6.trans h2, ?_⟩, h5⟩
  rw [h7, h8, h3, h4, hc]
  exact h9

end AdditionalLemmas
