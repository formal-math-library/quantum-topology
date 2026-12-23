/-
The state without interaction on one or two one-letter boundary fields in dimension one.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.FreeTheory
import Canon.Lemmas.FieldTheory.BVBFV.PointPowerIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.SegmentGluing.PointSeam

/-!
# Two boundary fields joined by the propagator

In dimension one without interaction the state vanishes on one one-letter boundary field, and on a
`𝔹`- and an `𝔸`-field it is the one edge between them, `-i/ħ` times the signed sum over pairs of
boundary points of the values times the propagator.

## Main results

* `QuantisationTheory.BVBFV.SegmentGluing.coeff_zero_state_single`
* `QuantisationTheory.BVBFV.SegmentGluing.coeff_zero_state_pair`

This file contains lemmas and auxiliary definitions only.
-/

open Set Module
open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SegmentGluing

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (0 + 1)) M]
  [IsManifold (𝓡∂ (0 + 1)) ∞ M] {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N] [IsManifold (𝓡 0) ∞ N]

/-- A one-letter boundary field of degree zero, `𝔸` for `true` and `𝔹` for `false`. -/
def boundaryField (G : GaugeData 0 M N) (inA : Bool)
    (α : sideForms 0 N (bif inA then G.aPart else G.aPartᶜ) 0) : (G.variables Unit).Point :=
  ⟨Sum.inr (inA, ⟨[()], List.cons_ne_nil _ _⟩, 0), α⟩

variable {G : GaugeData 0 M N} (V : Interaction 0 M Unit)

omit [IsManifold (𝓡∂ (0 + 1)) ∞ M] in
/-- On one field there is no graph. -/
theorem not_isGraph_single (inA : Bool) (α : sideForms 0 N (bif inA then G.aPart else G.aPartᶜ) 0)
    (τ : Fin 0 → V.Monomial)
    (P : HalfEdge V G τ [boundaryField G inA α] →
      HalfEdge V G τ [boundaryField G inA α] ⊕ Fin [boundaryField G inA α].length) :
    ¬ IsGraph V G τ [boundaryField G inA α] P := by
  intro hP
  let h₀ : HalfEdge V G τ [boundaryField G inA α] := Sum.inr ⟨(0 : Fin 1), (0 : Fin 1)⟩
  have huniq : ∀ h : HalfEdge V G τ [boundaryField G inA α], h = h₀ := by
    rintro (⟨v, _⟩ | ⟨b, q⟩)
    · exact v.elim0
    · obtain rfl : b = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl
  cases e : P h₀ with
  | inl h' =>
    rw [huniq h'] at e
    rcases (hP.1 _ _ e).2.1 with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩ <;> simp [h1] at h2
  | inr p =>
    obtain rfl : p = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨i, r, ⟨-, h⟩ | ⟨-, h⟩⟩ := hP.2.1 _ _ e <;> exact Sum.inr_ne_inl h

/-- The other of two insertions. -/
def partner (β : sideForms 0 N G.aPartᶜ 0) (α : sideForms 0 N G.aPart 0) (τ : Fin 0 → V.Monomial)
    (h : HalfEdge V G τ [boundaryField G false β, boundaryField G true α]) :
    HalfEdge V G τ [boundaryField G false β, boundaryField G true α] ⊕
      Fin [boundaryField G false β, boundaryField G true α].length :=
  match h with
  | Sum.inl g => g.1.elim0
  | Sum.inr ⟨⟨0, _⟩, _⟩ => Sum.inl (Sum.inr ⟨⟨1, Nat.one_lt_two⟩, (0 : Fin 1)⟩)
  | Sum.inr ⟨⟨_ + 1, _⟩, _⟩ => Sum.inl (Sum.inr ⟨⟨0, Nat.zero_lt_two⟩, (0 : Fin 1)⟩)

variable (β : sideForms 0 N G.aPartᶜ 0) (α : sideForms 0 N G.aPart 0) (τ : Fin 0 → V.Monomial)

omit [IsManifold (𝓡∂ (0 + 1)) ∞ M] in
/-- The two insertions. -/
theorem insertion_cases (h : HalfEdge V G τ [boundaryField G false β, boundaryField G true α]) :
    h = Sum.inr ⟨⟨0, Nat.zero_lt_two⟩, (0 : Fin 1)⟩ ∨
      h = Sum.inr ⟨⟨1, Nat.one_lt_two⟩, (0 : Fin 1)⟩ := by
  rcases h with ⟨v, _⟩ | ⟨⟨b, hb⟩, q⟩
  · exact v.elim0
  · match b, hb with
    | 0, hb =>
      obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact Or.inl rfl
    | 1, hb =>
      obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact Or.inr rfl
    | b + 2, hb => exact absurd (show b + 2 < 2 from hb) (by omega)

omit [IsManifold (𝓡∂ (0 + 1)) ∞ M] in
/-- **The one graph on a `𝔹`- and an `𝔸`-field is their edge.** -/
theorem isGraph_pair_iff
    (P : HalfEdge V G τ [boundaryField G false β, boundaryField G true α] →
      HalfEdge V G τ [boundaryField G false β, boundaryField G true α] ⊕
        Fin [boundaryField G false β, boundaryField G true α].length) :
    IsGraph V G τ [boundaryField G false β, boundaryField G true α] P ↔
      P = partner V β α τ := by
  constructor
  · intro hP
    funext h
    cases e : P h with
    | inl h' =>
      have hj := (hP.1 h h' e).2.1
      rcases insertion_cases V β α τ h with rfl | rfl <;>
        rcases insertion_cases V β α τ h' with rfl | rfl
      · rcases hj with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩ <;> simp [h1] at h2
      · rfl
      · rfl
      · rcases hj with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩ <;> simp [h1] at h2
    | inr p =>
      obtain ⟨i, r, ⟨-, hl⟩ | ⟨-, hl⟩⟩ := hP.2.1 _ _ e <;>
        (exfalso; revert hl; fin_cases p <;> exact Sum.inr_ne_inl)
  · rintro rfl
    refine ⟨fun h h' e => ?_, fun h p e => ?_, fun p hp => ?_⟩
    · rcases insertion_cases V β α τ h with rfl | rfl
      · obtain rfl := Sum.inl.inj e
        exact ⟨rfl, Or.inl ⟨(), rfl, rfl⟩, fun g g' hg _ => absurd hg Sum.inr_ne_inl⟩
      · obtain rfl := Sum.inl.inj e
        exact ⟨rfl, Or.inr ⟨(), rfl, rfl⟩, fun g g' hg _ => absurd hg Sum.inr_ne_inl⟩
    · rcases insertion_cases V β α τ h with rfl | rfl <;> exact absurd e Sum.inl_ne_inr
    · exfalso
      revert hp
      fin_cases p <;> exact fun hp => Option.some_ne_none _ hp

omit [IsManifold (𝓡∂ (0 + 1)) ∞ M] in
/-- It has one edge. -/
theorem edgeCount_partner :
    edgeCount V G τ [boundaryField G false β, boundaryField G true α] (partner V β α τ) = 1 := by
  unfold edgeCount
  rw [Finset.filter_true_of_mem fun h _ => by
    rcases insertion_cases V β α τ h with rfl | rfl <;> rfl, Finset.card_univ, Fintype.card_sum,
    Fintype.card_sigma, Fintype.card_sigma]
  show ((∑ v : Fin 0, _) + ∑ b : Fin 2, _) / 2 = 1
  rw [Fin.sum_univ_two, Fin.sum_univ_zero, Fintype.card_fin, Fintype.card_fin]
  with_unfolding_all rfl

set_option maxHeartbeats 2000000 in
-- unfolding the signs of the concrete graph
omit [IsManifold (𝓡∂ (0 + 1)) ∞ M] in
/-- The form of that graph: minus the two values times the propagator at the two points, the sign
of gathering the two odd vertices. -/
theorem graphIntegrand_partner (x : Fin 0 → M)
    (y : Fin (boundaryCount G [boundaryField G false β, boundaryField G true α]) → N) :
    graphIntegrand V G τ [boundaryField G false β, boundaryField G true α] (partner V β α τ) x y 0 =
      -((β.1 (y ⟨0, Nat.zero_lt_two⟩) ![] : ℂ) * ((α.1 (y ⟨1, Nat.one_lt_two⟩) ![] : ℂ) *
        (G.eta (G.incl (y ⟨0, Nat.zero_lt_two⟩), G.incl (y ⟨1, Nat.one_lt_two⟩)) ![] : ℂ))) := by
  unfold graphIntegrand
  rw [show sortingSign (actionOrder V G τ [boundaryField G false β, boundaryField G true α]
      (HalfEdge.rank (partner V β α τ))) = -1 from rfl,
    show parameterSign (graphFactors V G τ [boundaryField G false β, boundaryField G true α]
      (partner V β α τ) x y) (0 * (0 + 1) +
        boundaryCount G [boundaryField G false β, boundaryField G true α] * 0) = 1 from rfl,
    mul_one, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, neg_inj,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj]
  refine (wedgeValue_cons_scalar _ _ _).trans (congrArg₂ (· * ·) ?_ ?_)
  · exact congrArg (β.1 _) (Subsingleton.elim _ _)
  refine (wedgeValue_cons_scalar _ _ _).trans (congrArg₂ (· * ·) ?_ ?_)
  · exact congrArg (α.1 _) (Subsingleton.elim _ _)
  refine (wedgeValue_cons_scalar _ _ _).trans ((mul_one _).trans ?_)
  exact congrArg (G.eta _) (Subsingleton.elim _ _)

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  (oM : Manifold.Orientation (𝓡∂ (0 + 1)) M) (oN : Manifold.Orientation (𝓡 0) N)

/-- **One field has coefficient zero.** -/
theorem coeff_zero_state_single (inA : Bool)
    (γ : sideForms 0 N (bif inA then G.aPart else G.aPartᶜ) 0) :
    PowerSeries.coeff 0 (feynmanState V G oM oN [boundaryField G inA γ]) = 0 := by
  classical
  rw [feynmanState, PowerSeries.coeff_mk]
  exact smul_eq_zero_of_right _ (Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun P hP =>
    absurd (Finset.mem_filter.1 hP).2 (not_isGraph_single V inA γ τ P))

open Classical in
/-- **A `𝔹`- and an `𝔸`-field give `-i/ħ` times the propagator between their points.** -/
theorem coeff_zero_state_pair [Fintype N] :
    PowerSeries.coeff 0 (feynmanState V G oM oN [boundaryField G false β, boundaryField G true α]) =
      hbarMonomial (-Complex.I * ∑ e : Fin 2 → N, if Function.Injective e then
        ((∏ v, pointSign oN (e v) : ℝ) : ℂ) * ((β.1 (e 0) ![] : ℂ) *
          ((α.1 (e 1) ![] : ℂ) * (G.eta (G.incl (e 0), G.incl (e 1)) ![] : ℂ))) else 0) (-1) := by
  rw [feynmanState, PowerSeries.coeff_mk, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    Fintype.sum_unique]
  rw [show Finset.univ.filter
        (IsGraph V G default [boundaryField G false β, boundaryField G true α])
      = {partner V β α default} by ext P; simp [isGraph_pair_iff],
    Finset.sum_singleton]
  unfold graphWeight
  set S : ℂ := ∑ e : Fin 2 → N, if Function.Injective e then
    ((∏ v, pointSign oN (e v) : ℝ) : ℂ) * ((β.1 (e 0) ![] : ℂ) *
      ((α.1 (e 1) ![] : ℂ) * (G.eta (G.incl (e 0), G.incl (e 1)) ![] : ℂ))) else 0 with hS
  have hI : configurationIntegral oM oN
      (graphIntegrand V G default [boundaryField G false β, boundaryField G true α]
        (partner V β α default)) = -S := by
    rw [hS, ← Finset.sum_neg_distrib, configurationIntegral_tuples oM oN]
    exact Finset.sum_congr rfl fun e _ => by
      rw [graphIntegrand_partner V β α default, mul_neg]
      split_ifs with h h' h'
      · rfl
      · exact absurd h h'
      · exact absurd h' h
      · exact neg_zero.symm
  rw [edgeCount_partner, hI]
  show hbarMonomial (Complex.I ^ 0 * (∏ b : Fin 2, blockConstant 0 (![false, true] b) 1) *
    ((-1) ^ (0 + 1) * Complex.I) ^ 1 * -S)
      (((1 : ℕ) : ℤ) - (0 : ℕ) - ∑ _b : Fin 2, ((1 : ℕ) : ℤ)) = _
  rw [Fin.prod_univ_two, Fin.sum_univ_two]
  refine congrArg₂ hbarMonomial ?_ (by norm_num)
  simp [blockConstant]

end QuantisationTheory.BVBFV.SegmentGluing

end
