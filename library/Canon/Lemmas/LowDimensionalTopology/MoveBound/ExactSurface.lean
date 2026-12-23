/-
Discs among bordered surfaces given by flags, recognised by cochains mod 2.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bordered
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Exact bordered surfaces are discs

Choose on each side of a surface given by flags one flag at each polygon.  A cochain mod 2 gives a
value to each side and is closed when the chosen values add up to zero round every polygon.  If
every closed cochain is the change of values at the points, then there are at most as many sides as
points and polygons less one, so a connected surface with boundary is a disc.

## Main results

* `LowDimensionalTopology.eulerChar_eq_one_of_forall_exact`.

This file contains auxiliary lemmas only.
-/

open Equiv StateCircles FlagSurface NormalSurfaces.Knottedness

namespace LowDimensionalTopology

variable {Φ : Type*}

/-- **Exactness makes a disc.**  The predicate `sel` chooses the flags that are summed round each
polygon. -/
theorem eulerChar_eq_one_of_forall_exact [Fintype Φ] {r₀ r₁ r₂ : Perm Φ}
    [DecidableRel (circleSetoid r₀ r₁).r] (h : IsBorderedSurface r₀ r₁ r₂)
    (hc : IsConnected r₀ r₁ r₂) {φ₀ : Φ} (hb : r₂ φ₀ = φ₀) (sel : Φ → Prop) [DecidablePred sel]
    (hexact : ∀ c : Φ → ZMod 2, (∀ φ, c (r₀ φ) = c φ) → (∀ φ, c (r₂ φ) = c φ) →
      (∀ φ, ∑ ψ with circleSetoid r₀ r₁ φ ψ ∧ sel ψ, c ψ = 0) →
      ∃ G : Φ → ZMod 2, (∀ φ, G (r₁ φ) = G φ) ∧ (∀ φ, G (r₂ φ) = G φ) ∧
        ∀ φ, c φ = G φ + G (r₀ φ)) :
    eulerChar r₀ r₁ r₂ = 1 := by
  classical
  refine le_antisymm (h.eulerChar_le_one hc hb) ?_
  let sV := circleSetoid r₁ r₂
  let sE := circleSetoid r₀ r₂
  let sF := circleSetoid r₀ r₁
  have : Fintype (Quotient sV) := Fintype.ofFinite _
  have : Fintype (Quotient sE) := Fintype.ofFinite _
  have : Fintype (Quotient sF) := Fintype.ofFinite _
  let δ₀ : (Quotient sV → ZMod 2) →ₗ[ZMod 2] (Φ → ZMod 2) :=
    { toFun := fun g φ => g ⟦φ⟧ + g ⟦r₀ φ⟧
      map_add' := fun g g' => funext fun _ => add_add_add_comm _ _ _ _
      map_smul' := fun a g => funext fun _ => (mul_add a _ _).symm }
  let δ₁ : (Quotient sE → ZMod 2) →ₗ[ZMod 2] (Quotient sF → ZMod 2) :=
    { toFun := fun z q => ∑ ψ with (⟦ψ⟧ : Quotient sF) = q ∧ sel ψ, z ⟦ψ⟧
      map_add' := fun _ _ => funext fun _ => Finset.sum_add_distrib
      map_smul' := fun _ _ => funext fun _ => (Finset.mul_sum _ _ _).symm }
  let ι : (Quotient sE → ZMod 2) →ₗ[ZMod 2] (Φ → ZMod 2) :=
    LinearMap.funLeft (ZMod 2) (ZMod 2) fun φ => ⟦φ⟧
  have hι : Function.Injective ι := fun z z' e => funext fun q => by
    induction q using Quotient.ind with
    | _ φ => exact congrFun e φ
  have hle : (LinearMap.ker δ₁).map ι ≤ LinearMap.range δ₀ := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨G, h₁, h₂, hG⟩ := hexact (ι z)
      (fun φ => congrArg z (Quotient.sound (circleSetoid_left r₀ r₂ φ)).symm)
      (fun φ => congrArg z (Quotient.sound (circleSetoid_right r₀ r₂ φ)).symm) fun φ => by
        refine Eq.trans ?_ (congrFun (LinearMap.mem_ker.1 hz) ⟦φ⟧)
        refine Finset.sum_congr (Finset.filter_congr fun ψ _ => and_congr_left fun _ => ?_)
          fun _ _ => rfl
        exact ⟨fun e => (Quotient.sound e).symm, fun e => Setoid.symm' _ (Quotient.exact e)⟩
    refine ⟨Quotient.lift G fun a b e => ?_, funext fun φ => (hG φ).symm⟩
    exact circleSetoid_le (r := Setoid.ker G) (fun x => (h₁ x).symm) (fun x => (h₂ x).symm) e
  have d₁ := LinearMap.finrank_range_add_finrank_ker δ₁
  have d₀ := LinearMap.finrank_range_add_finrank_ker δ₀
  have hker : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker δ₀) := by
    have hmem : (fun _ => 1 : Quotient sV → ZMod 2) ∈ LinearMap.ker δ₀ :=
      LinearMap.mem_ker.2 (funext fun _ => CharTwo.add_self_eq_zero _)
    have : Nontrivial (LinearMap.ker δ₀) :=
      ⟨⟨⟨_, hmem⟩, 0, fun e => one_ne_zero (congrFun (congrArg Subtype.val e) ⟦φ₀⟧)⟩⟩
    exact Module.finrank_pos
  have hdim := Submodule.finrank_mono hle
  rw [← ((LinearMap.ker δ₁).equivMapOfInjective ι hι).finrank_eq] at hdim
  have hrange := Submodule.finrank_le (LinearMap.range δ₁)
  simp only [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at d₀ d₁ hrange
  simp only [eulerChar, numCircles]
  dsimp only [sV, sE, sF] at *
  omega

end LowDimensionalTopology
