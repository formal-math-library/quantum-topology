import Canon.Other.Proofs.FiniteType.KZMonodromy
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.DrinfeldValue
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# The chords of an invariant tensor on a tensor power of a module

The tensor power `U(g)^{⊗n}` acts on `V^{⊗n}`, a leg on each factor, and a placed tensor acts as the
operator of the Knizhnik–Zamolodchikov connection on the two places. So the operators of a symmetric
invariant tensor satisfy the infinitesimal braid relations, and exchanging two factors relabels
them.

## Main definitions

* `Canon.FiniteType.KZ.placeAction`: the action of `U(g)^{⊗n}` on `V^{⊗n}`.
* `Canon.FiniteType.KZ.chord`: the operator of a tensor on two places.
-/

open scoped TensorProduct
open Function

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType.KZ

universe u

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {V : Type u} [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V] {n : ℕ}

variable (V) in
/-- An operator on the factor at the place `a`. -/
def placeEnd (a : Fin n) : Module.End ℂ V →ₗ[ℂ] Module.End ℂ (⨂[ℂ] _ : Fin n, V) :=
  (PiTensorProduct.mapMultilinear ℂ (fun _ : Fin n => V) fun _ => V).toLinearMap
    (fun _ => LinearMap.id) a

/-- An operator at a place on a pure tensor. -/
theorem placeEnd_tprod (a : Fin n) (f : Module.End ℂ V) (v : Fin n → V) :
    placeEnd V a f (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (update v a (f (v a))) := by
  simp only [placeEnd, MultilinearMap.toLinearMap_apply, PiTensorProduct.mapMultilinear_apply,
    PiTensorProduct.map_tprod]
  congr 1
  funext b
  rcases eq_or_ne b a with rfl | h
  · simp
  · simp [h]

/-- Operators at one place compose as the operators do. -/
theorem placeEnd_mul (a : Fin n) (f f' : Module.End ℂ V) :
    placeEnd V a (f * f') = placeEnd V a f * placeEnd V a f' :=
  PiTensorProduct.ext (MultilinearMap.ext fun v => by
    simp [placeEnd_tprod, Module.End.mul_apply])

/-- Operators at two places commute. -/
theorem commute_placeEnd {a b : Fin n} (h : a ≠ b) (f f' : Module.End ℂ V) :
    Commute (placeEnd V a f) (placeEnd V b f') :=
  PiTensorProduct.ext (MultilinearMap.ext fun v => by
    simp [placeEnd_tprod, Module.End.mul_apply, update_of_ne h, update_of_ne h.symm,
      update_comm h])

variable (g V) in
/-- The action of `g` on the factor at the place `a`. -/
def placeLie (a : Fin n) : g →ₗ⁅ℂ⁆ Module.End ℂ (⨂[ℂ] _ : Fin n, V) where
  toLinearMap := placeEnd V a ∘ₗ (LieModule.toEnd ℂ g V).toLinearMap
  map_lie' {x y} := by
    simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieHom.map_lie,
      AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LieRing.of_associative_ring_bracket, map_sub,
      placeEnd_mul]

/-- Legs act by commuting operators. -/
theorem commute_placeLie (a b : Fin n) (h : a ≠ b) (x y : g) :
    Commute (placeLie g V a x) (placeLie g V b y) :=
  commute_placeEnd h _ _

/-- The action of an element at a place. -/
theorem placeLie_apply (a : Fin n) (x : g) :
    placeLie g V a x = placeEnd V a (LieModule.toEnd ℂ g V x) := rfl

variable (g V) in
/-- The action of `U(g)^{⊗n}` on `V^{⊗n}`, a leg on each factor. -/
def placeAction : EnvelopingPower ℂ g n →ₐ[ℂ] Module.End ℂ (⨂[ℂ] _ : Fin n, V) :=
  EnvelopingPower.lift (placeLie g V) commute_placeLie

/-- A placed tensor acts as the tensor on the two places. -/
theorem placeAction_placeTwo {a b : Fin n} (h : a ≠ b) (s : g ⊗[ℂ] g) :
    placeAction g V (EnvelopingPower.placeTwo a b s) = pairMap (pairAction V s) h := by
  induction s with
  | zero =>
    simp only [map_zero]
    exact PiTensorProduct.ext (MultilinearMap.ext fun v => by simp [pairMap_tprod])
  | add s s' hs hs' =>
    simp only [map_add, hs, hs']
    exact PiTensorProduct.ext (MultilinearMap.ext fun v => by simp [pairMap_tprod])
  | tmul x y =>
    rw [EnvelopingPower.placeTwo_tmul, map_mul, placeAction, EnvelopingPower.lift_leg,
      EnvelopingPower.lift_leg]
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    simp [placeLie_apply, placeEnd_tprod, Module.End.mul_apply, pairMap_tprod, pairAction,
      update_of_ne h, update_comm h]

variable (V) in
/-- The operator of `t` on the places `a` and `b`, zero on the diagonal. -/
def chord (t : g ⊗[ℂ] g) (a b : Fin n) : Module.End ℂ (⨂[ℂ] _ : Fin n, V) :=
  placeAction g V (if a = b then 0 else EnvelopingPower.placeTwo a b t)

/-- Off the diagonal a chord is the operator of the connection. -/
theorem chord_eq_pairMap (t : g ⊗[ℂ] g) {a b : Fin n} (h : a ≠ b) :
    chord V t a b = pairMap (pairAction V t) h := by
  rw [chord, if_neg h, placeAction_placeTwo h]

/-- The chords of a symmetric invariant tensor satisfy the infinitesimal braid relations. -/
theorem isInfinitesimalBraidFamily_chord {t : g ⊗[ℂ] g} (ht : IsQuasitriangularTensor t) :
    IsInfinitesimalBraidFamily (chord (n := n) V t) :=
  have h := EnvelopingPower.isInfinitesimalBraidFamily_placements ht n
  { symm := fun a b => congrArg (placeAction g V) (h.symm a b)
    diag := fun a => (congrArg (placeAction g V) (h.diag a)).trans (map_zero _)
    disjoint := fun h₁ h₂ h₃ h₄ h₅ h₆ => (h.disjoint h₁ h₂ h₃ h₄ h₅ h₆).map (placeAction g V)
    fourTerm := fun h₁ h₂ h₃ => by
      simpa [chord] using (h.fourTerm h₁ h₂ h₃).map (placeAction g V) }

/-- The exchange relabels the operators on single places. -/
theorem exchange_mul_placeEnd (i : Fin (n - 1)) (a : Fin n) (f : Module.End ℂ V) :
    exchange V i * placeEnd V a f =
      placeEnd V (Equiv.swap (BraidGroup.left i) (BraidGroup.right i) a) f * exchange V i := by
  have hlr : BraidGroup.left i ≠ BraidGroup.right i := by
    simp [BraidGroup.left, BraidGroup.right, Fin.ext_iff]
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  have he : ∀ w : Fin n → V, exchange V i (PiTensorProduct.tprod ℂ w) =
      PiTensorProduct.tprod ℂ (w ∘ Equiv.swap (BraidGroup.left i) (BraidGroup.right i)) := by
    intro w
    simp only [exchange, pairMap_tprod, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      insertPair_tmul]
    congr 1
    rw [Equiv.comp_swap_eq_update, update_comm hlr]
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, he, placeEnd_tprod]
  congr 1
  funext c
  rcases eq_or_ne c (Equiv.swap (BraidGroup.left i) (BraidGroup.right i) a) with rfl | hc
  · simp
  · have : Equiv.swap (BraidGroup.left i) (BraidGroup.right i) c ≠ a := fun e => hc (by simp [← e])
    simp [update_of_ne hc, update_of_ne this]

/-- The exchange relabels the chords. -/
theorem exchange_mul_chord (t : g ⊗[ℂ] g) (i : Fin (n - 1)) (a b : Fin n) :
    exchange V i * chord V t a b =
      chord V t (Equiv.swap (BraidGroup.left i) (BraidGroup.right i) a)
        (Equiv.swap (BraidGroup.left i) (BraidGroup.right i) b) * exchange V i := by
  set σ := Equiv.swap (BraidGroup.left i) (BraidGroup.right i)
  rcases eq_or_ne a b with rfl | h
  · simp [chord]
  rw [chord, chord, if_neg h, if_neg (σ.injective.ne h)]
  induction t with
  | zero => simp
  | add s s' hs hs' => simp only [map_add, mul_add, add_mul, hs, hs']
  | tmul x y =>
    simp only [EnvelopingPower.placeTwo_tmul, map_mul, placeAction, EnvelopingPower.lift_leg]
    have hx := exchange_mul_placeEnd (V := V) i a (LieModule.toEnd ℂ g V x)
    have hy := exchange_mul_placeEnd (V := V) i b (LieModule.toEnd ℂ g V y)
    simp only [placeLie_apply]
    rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]

end Canon.FiniteType.KZ
