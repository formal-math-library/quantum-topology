import Canon.Lemmas.Supergeometry.Values
import Canon.Supergeometry.ModuleSheaf

/-!
# Constant morphisms

## Main definitions

* `Supermanifold.Hom.const M x`: the constant morphism from `M` to the point `x`.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

variable {N : Supermanifold.{u}}

theorem subsingleton_functions (M : Supermanifold.{u}) {U : Opens M.space} (hU : ∀ x, x ∉ U) :
    Subsingleton (M.functions U) := by
  obtain rfl : iSup (PEmpty.elim : PEmpty.{u + 1} → Opens M.space) = U :=
    le_antisymm (iSup_le fun i => i.elim) fun x hx => (hU x hx).elim
  exact ⟨fun a b => (M.glue _ (fun i => i.elim) fun i => i.elim).unique (fun i => i.elim)
    fun i => i.elim⟩

/-- A function and its parity have the same values. -/
theorem evalAt_parity {V : Opens N.space} (x : V) (a : N.functions V) :
    N.evalAt x ((N.functions V).parity a) = N.evalAt x a :=
  evalAt_pullback (parityHom N) a x

open Classical in
/-- The constant morphism from `M` to the point `x`. -/
def Hom.const (M : Supermanifold.{u}) (x : N.space) : Hom M N where
  toContinuousMap := .const _ x
  pullback V :=
    if h : x ∈ V then
      { toAlgHom := (Algebra.ofId ℝ _).comp (N.evalAt ⟨x, h⟩)
        map_parity := fun a => (congrArg (algebraMap ℝ _) (evalAt_parity _ a)).trans
          ((M.functions _).parity.commutes _).symm }
    else
      have := M.subsingleton_functions (U := Opens.comap (.const _ x) V) fun _ => h
      { toFun := fun _ => 0
        map_one' := Subsingleton.elim _ _
        map_mul' := fun _ _ => Subsingleton.elim _ _
        map_zero' := rfl
        map_add' := fun _ _ => Subsingleton.elim _ _
        commutes' := fun _ => Subsingleton.elim _ _
        map_parity := fun _ => Subsingleton.elim _ _ }
  pullback_restrict {V V'} hV a := by
    by_cases h : x ∈ V
    · rw [dif_pos h, dif_pos (hV h)]
      exact (congrArg (algebraMap ℝ _) (evalAt_restrict hV ⟨x, h⟩ a)).trans
        ((M.restrict _).toAlgHom.commutes _).symm
    · have := M.subsingleton_functions (U := Opens.comap (.const _ x) V) fun _ => h
      exact Subsingleton.elim _ _

theorem Hom.pullback_const (M : Supermanifold.{u}) {x : N.space} {V : Opens N.space} (h : x ∈ V)
    (a : N.functions V) : (const M x).pullback V a = algebraMap ℝ _ (N.evalAt ⟨x, h⟩ a) :=
  congrArg (fun f : SuperCommAlgebra.Hom _ _ => f a) (dif_pos h)

end Supermanifold

end
