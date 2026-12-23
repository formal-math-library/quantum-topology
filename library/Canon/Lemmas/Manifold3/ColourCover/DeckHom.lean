/-
The deck transformation of a loop in the base of a quotient covering.
-/
import Canon.Lemmas.Covering.Classification
import Canon.Lemmas.FundamentalGroup.BasePoint
import Mathlib.Topology.Homotopy.Lifting

/-!
# The deck transformation of a loop

A point over the base point of a quotient covering gives a homomorphism of the fundamental group
of the base to the group of the covering, injective when the covering space is simply connected.
A path upstairs changes it by the element that the path ends with.

## Main definitions

* `IsQuotientCoveringMap.deckHom`.

## Main results

* `IsQuotientCoveringMap.deckHom_mk`: the value on a loop with a given lift;
* `IsQuotientCoveringMap.deckHom_mulEquivOfPath`: the change of base point.
-/

noncomputable section

open Topology unitInterval
open FundamentalGroup (fundamentalGroupMulEquivOfPath fromPath toPath)

namespace IsQuotientCoveringMap

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {q : E → B} {H : Type*}
  [Group H] [MulAction H E]

/-- The homomorphism to the group of a quotient covering given by a point upstairs: the inverse
of the element that the lift of a loop ends with. -/
def deckHom (hq : IsQuotientCoveringMap q H) (e : E) : FundamentalGroup B (q e) →* H where
  toFun γ := (hq.fundamentalGroupToMulOpposite ⟨e, rfl⟩ γ).unop⁻¹
  map_one' := by rw [map_one, MulOpposite.unop_one, inv_one]
  map_mul' γ δ := by rw [map_mul, MulOpposite.unop_mul, mul_inv_rev]

/-- The value of the homomorphism by monodromy. -/
theorem deckHom_eq_iff (hq : IsQuotientCoveringMap q H) {e : E} {γ : FundamentalGroup B (q e)}
    {k : H} : hq.deckHom e γ = k ↔ k⁻¹ • e = hq.isCoveringMap.monodromy γ ⟨e, rfl⟩ := by
  have h := hq.fundamentalGroupToMulOpposite_apply_eq_Iff (e := ⟨e, rfl⟩) (γ := γ)
    (g := MulOpposite.op k⁻¹)
  rw [MulOpposite.unop_op] at h
  rw [← h, ← MulOpposite.unop_inj, MulOpposite.unop_op]
  exact ⟨fun h => by rw [← h]; simp [deckHom], fun h => by simp [deckHom, h]⟩

/-- The homomorphism is injective when the covering space is simply connected. -/
theorem deckHom_injective [SimplyConnectedSpace E] (hq : IsQuotientCoveringMap q H) (e : E) :
    Function.Injective (hq.deckHom e) := fun _ _ h =>
  hq.fundamentalGroupToMulOpposite_injective ⟨e, rfl⟩
    (MulOpposite.unop_injective (inv_injective h))

/-- A loop that lifts to a path from `e` to `h • e` has value `h⁻¹`. -/
theorem deckHom_mk (hq : IsQuotientCoveringMap q H) {e : E} {h : H} (Γ : Path e (h • e))
    (l : Path (q e) (q e)) (hl : ∀ t, q (Γ t) = l t) :
    hq.deckHom e (fromPath (Path.Homotopic.Quotient.mk l)) = h⁻¹ := by
  rw [deckHom_eq_iff, inv_inv]
  exact ((hq.isCoveringMap.monodromy_mk_eq_of_lift l ⟨e, rfl⟩ Γ.continuous hl Γ.source).trans
    Γ.target).symm

/-- **Change of base point.** A path upstairs from `e` to `h • e'` over a path `w` turns the
homomorphism at `e` into that at `e'`, conjugated by `h`. -/
theorem deckHom_mulEquivOfPath (hq : IsQuotientCoveringMap q H) {e e' : E} {h : H}
    (Ω : Path e (h • e')) (w : Path (q e) (q e')) (hw : ∀ t, q (Ω t) = w t)
    (γ : FundamentalGroup B (q e)) :
    hq.deckHom e' (fundamentalGroupMulEquivOfPath w γ) = h⁻¹ * hq.deckHom e γ * h := by
  set k := hq.deckHom e γ
  have hk := hq.deckHom_eq_iff.1 (rfl : hq.deckHom e γ = k)
  have move : ∀ {x y : B} (δ : Path.Homotopic.Quotient x y) (g : H) (a : q ⁻¹' {x}),
      (hq.isCoveringMap.monodromy δ (hq.toPermFiber x g a) : E) =
        g • (hq.isCoveringMap.monodromy δ a : E) := fun δ g a =>
    congrArg Subtype.val hq.monodromy_toPermFiber
  have m₁ : (hq.isCoveringMap.monodromy (.mk w.symm) ⟨e', rfl⟩ : E) = h⁻¹ • e := by
    refine (hq.isCoveringMap.monodromy_mk_eq_of_lift w.symm ⟨e', rfl⟩
      (Γ := fun t => h⁻¹ • Ω (σ t)) ((hq.toContinuousConstSMul.continuous_const_smul h⁻¹).comp (Ω.continuous.comp unitInterval.continuous_symm)) (fun t => ?_) ?_).trans ?_
    · rw [hq.map_smul, hw]
      rfl
    · simp
    · simp
  have m₃ : (hq.isCoveringMap.monodromy (.mk w) ⟨e, rfl⟩ : E) = h • e' :=
    (hq.isCoveringMap.monodromy_mk_eq_of_lift w ⟨e, rfl⟩ Ω.continuous hw Ω.source).trans Ω.target
  rw [deckHom_eq_iff, FundamentalGroup.fundamentalGroupMulEquivOfPath_apply,
    hq.isCoveringMap.monodromy_trans_apply, hq.isCoveringMap.monodromy_trans_apply,
    show hq.isCoveringMap.monodromy (.mk w.symm) ⟨e', rfl⟩ = hq.toPermFiber (q e) h⁻¹ ⟨e, rfl⟩ from
      Subtype.ext m₁]
  have m₂ : hq.isCoveringMap.monodromy (toPath γ) (hq.toPermFiber (q e) h⁻¹ ⟨e, rfl⟩) =
      hq.toPermFiber (q e) (h⁻¹ * k⁻¹) ⟨e, rfl⟩ := Subtype.ext (by
    rw [move, show (hq.isCoveringMap.monodromy (toPath γ) ⟨e, rfl⟩ : E) = k⁻¹ • e from hk.symm,
      smul_smul]
    rfl)
  rw [m₂, move, m₃, smul_smul]
  group

end IsQuotientCoveringMap

end
