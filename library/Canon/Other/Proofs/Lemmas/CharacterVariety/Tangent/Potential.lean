import Canon.Other.Proofs.Lemmas.CharacterVariety.SUTwo.SurfaceForm
import Canon.Other.Proofs.Lemmas.CharacterVariety.Tangent.Nondegenerate

/-!
# Cocycles of potentials on the polygon of a surface group

Cut along standard generators, a surface of genus `g` is a polygon whose vertex meets each handle
in four ports: `a` leaves, `b` arrives, `a` arrives, `b` leaves. A potential gives a tangent
vector to each of the gaps between consecutive ports so that the jumps at the two ends of a band
are opposite after transport along it. Such a potential is the crossing record of a family of
loops in the model. It gives a cocycle, and Goldman's pairing with it is read off the jumps at
the ports at which the bands leave.

## Main results

* `Potential.exists_cocycle`: the cocycle and its pairings.
-/

noncomputable section

open Matrix
open scoped MatrixGroups commutatorElement

namespace Canon.CharacterVariety.Tangent

universe u

variable {π : Type u} [Group π] {g : ℕ}

/-- A potential on the gaps between the ports of the handles. -/
structure Potential (a b : Fin g → π) (ρ : π →* SL(2, ℂ)) where
  /-- the value before the `i`th handle -/
  edge : ℕ → M₂
  /-- the value after the port where `a i` leaves -/
  afterOutA : Fin g → M₂
  /-- the value after the port where `b i` arrives -/
  afterInB : Fin g → M₂
  /-- the value after the port where `a i` arrives -/
  afterInA : Fin g → M₂
  trace_edge : ∀ i, (edge i).trace = 0
  trace_afterOutA : ∀ i, (afterOutA i).trace = 0
  trace_afterInB : ∀ i, (afterInB i).trace = 0
  closed : edge g = edge 0
  band_a : ∀ i, afterInA i - afterInB i =
    -adjointAction (ρ (a i))⁻¹ (afterOutA i - edge i)
  band_b : ∀ i : Fin g, afterInB i - afterOutA i =
    -adjointAction (ρ (b i))⁻¹ (edge (i + 1) - afterInA i)

namespace Potential

variable {a b : Fin g → π} {ρ : π →* SL(2, ℂ)} (y : Potential a b ρ)

/-- The values of the cocycle of a potential at the generators. -/
def value (p : Fin g × Fin 2) : M₂ :=
  ![y.afterOutA p.1 - adjointAction (ρ (a p.1)) (y.afterInB p.1),
    y.edge (p.1 + 1) - adjointAction (ρ (b p.1)) (y.afterOutA p.1)] p.2

theorem trace_value (p : Fin g × Fin 2) : (y.value p).trace = 0 := by
  obtain ⟨i, j⟩ := p
  fin_cases j <;>
    simp [value, trace_sub, trace_adjointAction, y.trace_edge, y.trace_afterOutA, y.trace_afterInB]

/-- A potential gives a cocycle whose pairing with any cocycle is read off the jumps at the ports
at which the bands leave. -/
theorem exists_cocycle (h : IsStandardSurfaceGenerators a b) :
    ∃ u : cocycles ρ,
      (∀ i, u.1 (a i) = y.afterOutA i - adjointAction (ρ (a i)) (y.afterInB i)) ∧
      (∀ i, u.1 (b i) = y.edge (i + 1) - adjointAction (ρ (b i)) (y.afterOutA i)) ∧
      ∀ v, goldmanPairing a b ρ v u = -∑ i, ((v.1 (a i) * (y.afterOutA i - y.edge i)).trace +
        (v.1 (b i) * (y.edge (i + 1) - y.afterInA i)).trace) := by
  classical
  set f := generatorMap a b with hf
  set σ := ρ.comp f with hσ
  set w := freeCocycle σ y.value
  have hw : w ∈ cocycles σ := freeCocycle_mem y.trace_value
  have hfa : ∀ i, f (FreeGroup.of (i, (0 : Fin 2))) = a i := fun i => by simp [hf, generatorMap]
  have hfb : ∀ i, f (FreeGroup.of (i, (1 : Fin 2))) = b i := fun i => by simp [hf, generatorMap]
  have hwa : ∀ i, w (FreeGroup.of (i, 0)) =
      y.afterOutA i - adjointAction (ρ (a i)) (y.afterInB i) := fun i => by simp [w, value]
  have hwb : ∀ i, w (FreeGroup.of (i, 1)) =
      y.edge (i + 1) - adjointAction (ρ (b i)) (y.afterOutA i) := fun i => by simp [w, value]
  have hT : ∀ i : Fin g, w (FreeGroup.of (i, 0) * FreeGroup.of (i, 1) * (FreeGroup.of (i, 0))⁻¹) =
      y.edge i -
        adjointAction (σ (FreeGroup.of (i, 0) * FreeGroup.of (i, 1) * (FreeGroup.of (i, 0))⁻¹))
          (y.afterOutA i) := fun i => by
    have hb := congrArg (adjointAction (ρ (b i))) (y.band_b i)
    have ha := congrArg (adjointAction (ρ (a i))) (y.band_a i)
    simp only [map_neg, map_sub, ← adjointAction_mul, mul_inv_cancel, adjointAction_one] at hb ha
    have hb' := congrArg (adjointAction (ρ (a i))) hb
    simp only [map_neg, map_sub, ← adjointAction_mul] at hb'
    rw [hw.2, hw.2, map_inv_of_mem hw, hwa, hwb]
    simp only [hσ, MonoidHom.comp_apply, map_mul, map_inv, hfa, hfb, map_sub, map_neg,
      adjointAction_mul] at hb' ⊢
    simp only [← adjointAction_mul (ρ (a i))⁻¹, inv_mul_cancel, adjointAction_one]
    linear_combination (norm := abel) hb' + ha
  have hC : ∀ i, w (block i) = y.edge i - adjointAction (σ (block i)) (y.edge (i + 1)) :=
    fun i => by
    rw [show block i = FreeGroup.of (i, 0) * FreeGroup.of (i, 1) * (FreeGroup.of (i, 0))⁻¹ *
      (FreeGroup.of (i, 1))⁻¹ from rfl, hw.2, hT, map_inv_of_mem hw, hwb]
    simp only [hσ, MonoidHom.comp_apply, map_mul, map_inv, hfa, hfb, map_sub, map_neg,
      adjointAction_mul]
    simp only [← adjointAction_mul (ρ (b i))⁻¹, inv_mul_cancel, adjointAction_one]
    abel
  set pre := fun k : ℕ => commutatorPrefix (freeA (g := g)) freeB k with hpre
  have hstep : ∀ i : Fin g, pre ((i : ℕ) + 1) = pre i * block i := fun i =>
    (commutatorPrefix_mul i).symm
  have hwP : ∀ k ≤ g, w (pre k) = y.edge 0 - adjointAction (σ (pre k)) (y.edge k) := fun k => by
    induction k with
    | zero => simp [hpre, commutatorPrefix, map_one_of_mem hw]
    | succ k ih =>
      intro hk
      have e := hstep ⟨k, hk⟩
      simp only at e
      rw [e, hw.2, ih (Nat.le_of_succ_le hk), hC, map_sub, map_mul, adjointAction_mul]
      abel
  have hpreg : pre g = SurfaceWord.orientableWord g := commutatorPrefix_free
  have hR : w (SurfaceWord.orientableWord g) = 0 := by
    rw [← hpreg, hwP g le_rfl, hpreg, eval_generatorMap_relator h, adjointAction_one, y.closed,
      sub_self]
  obtain ⟨u, hu, huw⟩ := exists_cocycle_descend h hw hR
  refine ⟨⟨u, hu⟩, fun i => ?_, fun i => ?_, fun v => ?_⟩
  · show u (a i) = _
    conv_lhs => rw [← hfa]
    exact (congrFun huw _).trans (hwa i)
  · show u (b i) = _
    conv_lhs => rw [← hfb]
    exact (congrFun huw _).trans (hwb i)
  rw [goldmanPairing_apply, ← hf, ← hσ, show (⟨u, hu⟩ : cocycles ρ).1 ∘ f = w from huw]
  set z := v.1 ∘ f with hzdef
  have hz : z ∈ cocycles σ := comp_generatorMap_mem v.2 f
  have hza : ∀ i, z (FreeGroup.of (i, 0)) = v.1 (a i) := fun i => by simp [z, hfa]
  have hzb : ∀ i, z (FreeGroup.of (i, 1)) = v.1 (b i) := fun i => by simp [z, hfb]
  set L : Fin g → ℂ := fun i => (v.1 (a i) * (y.afterOutA i - y.edge i)).trace +
    (v.1 (b i) * (y.edge (i + 1) - y.afterInA i)).trace with hL
  have hblock : ∀ i, cupValue σ z w (block i) =
      -L i - (z (block i) * adjointAction (σ (block i)) (y.edge (i + 1))).trace := fun i => by
    set A := σ (FreeGroup.of (i, (0 : Fin 2))) with hA
    set B := σ (FreeGroup.of (i, (1 : Fin 2))) with hB
    set T := σ (FreeGroup.of (i, 0) * FreeGroup.of (i, 1) * (FreeGroup.of (i, 0))⁻¹) with hTdef
    have hTd : T = A * B * A⁻¹ := by simp [hTdef, hA, hB]
    have hCd : σ (block i) = T * B⁻¹ := by
      rw [show block i = FreeGroup.of (i, 0) * FreeGroup.of (i, 1) * (FreeGroup.of (i, 0))⁻¹ *
        (FreeGroup.of (i, 1))⁻¹ from rfl, map_mul σ, map_inv σ]
    have hAρ : ρ (a i) = A := by simp [hA, hσ, hfa]
    have hBρ : ρ (b i) = B := by simp [hB, hσ, hfb]
    have hCB : ∀ X, adjointAction (σ (block i)) (adjointAction B X) = adjointAction T X :=
      fun X => by
      rw [← adjointAction_mul, hCd, inv_mul_cancel_right]
    have hTA : ∀ X, adjointAction T (adjointAction A X) = adjointAction A (adjointAction B X) :=
      fun X => by rw [← adjointAction_mul, ← adjointAction_mul, hTd, inv_mul_cancel_right]
    have hzT : z (FreeGroup.of (i, 0) * FreeGroup.of (i, 1) * (FreeGroup.of (i, 0))⁻¹) =
        v.1 (a i) + adjointAction A (v.1 (b i)) - adjointAction T (v.1 (a i)) := by
      rw [hz.2, hz.2, map_inv_of_mem hz, map_neg, ← adjointAction_mul, ← map_inv, ← map_mul,
        hza, hzb, sub_eq_add_neg]
    have hzC : z (block i) = v.1 (a i) + adjointAction A (v.1 (b i)) -
        adjointAction T (v.1 (a i)) - adjointAction (σ (block i)) (v.1 (b i)) := by
      rw [show block i = FreeGroup.of (i, 0) * FreeGroup.of (i, 1) * (FreeGroup.of (i, 0))⁻¹ *
        (FreeGroup.of (i, 1))⁻¹ from rfl, hz.2, hzT, map_inv_of_mem hz, map_neg,
        ← adjointAction_mul, ← map_inv, ← map_mul, hzb]
      abel
    have hb := congrArg (fun X => (v.1 (b i) * adjointAction B X).trace) (y.band_b i)
    have hb' := congrArg (fun X => (v.1 (a i) * adjointAction A (adjointAction B X)).trace)
      (y.band_b i)
    have ha := congrArg (fun X => (v.1 (a i) * adjointAction A X).trace) (y.band_a i)
    simp only [hAρ, hBρ, map_neg, map_sub, ← adjointAction_mul, mul_inv_cancel, adjointAction_one,
      mul_sub, mul_neg, trace_sub, trace_neg] at hb hb' ha
    simp only [adjointAction_mul] at hb hb' ha
    rw [cupValue_block hz hw, hzT, hzC, hwa, hwb, hza, hzb, hz.2, hza, hzb, hAρ, hBρ, hL]
    simp only [← hA, ← hTdef, map_sub, hCB, hTA, mul_sub, sub_mul, add_mul, trace_sub, trace_add,
      trace_adjointAction_mul]
    linear_combination ha + hb' + hb
  have hsum : ∀ k ≤ g, cupValue σ z w (pre k) =
      -(∑ i : Fin g, if (i : ℕ) < k then L i else 0) -
        (z (pre k) * adjointAction (σ (pre k)) (y.edge k)).trace := fun k => by
    induction k with
    | zero => simp [hpre, commutatorPrefix, cupValue_one hz hw, map_one_of_mem hz]
    | succ k ih =>
      intro hk
      have e := hstep ⟨k, hk⟩
      simp only at e
      have hs : (∑ i : Fin g, if (i : ℕ) < k + 1 then L i else 0) =
          (∑ i : Fin g, if (i : ℕ) < k then L i else 0) + L ⟨k, hk⟩ := by
        rw [← Fintype.sum_ite_eq' (⟨k, hk⟩ : Fin g) L, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h1 : i = ⟨k, hk⟩
        · subst h1; simp
        · have h2 : (i : ℕ) ≠ k := fun e => h1 (Fin.ext e)
          simp [h1, show (i : ℕ) < k + 1 ↔ (i : ℕ) < k by omega]
      rw [e, cupValue_mul hz hw, ih (Nat.le_of_succ_le hk), hblock, hs, hC, hz.2, map_mul,
        adjointAction_mul]
      simp only [map_sub, mul_sub, add_mul, trace_sub, trace_add, trace_adjointAction_mul]
      ring
  rw [← hpreg, hsum g le_rfl, hpreg, eval_generatorMap_relator h, hzdef, Function.comp_apply,
    h.generatorMap_relator, map_one_of_mem v.2, zero_mul, trace_zero, sub_zero]
  simp

end Potential

end Canon.CharacterVariety.Tangent
