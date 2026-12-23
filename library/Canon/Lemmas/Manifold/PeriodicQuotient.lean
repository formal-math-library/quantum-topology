/-
The orbit space of a free periodic smooth map.
-/
import Canon.Lemmas.Manifold.QuotientManifold
import Mathlib.Algebra.Field.ZMod
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The orbit space of a free periodic map

A `C^n` self-map `f` of a manifold with `f^[p] = id` whose powers `f^[i]`, `0 < i < p`, have no
fixed point generates a free action of `ℤ/p` by `C^n` maps.  Its orbit space is a `C^n` manifold
and the projection is a quotient covering map and a local diffeomorphism.

## Main results

* `Manifold.exists_periodicQuotient`
-/

open Function Set
open scoped Manifold ContDiff

namespace Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {n : WithTop ℕ∞} {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I n X]
  [T2Space X] [LocallyCompactSpace X]

/-- The orbit space of a free periodic `C^n` map is a `C^n` manifold, covered by the manifold with
deck group `ℤ/p` acting by the powers of the map. -/
theorem exists_periodicQuotient (p : ℕ) [NeZero p] {f : X → X} (hf : ContMDiff I I n f)
    (hper : ∀ x, f^[p] x = x) (hfree : ∀ x i, 0 < i → i < p → f^[i] x ≠ x) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace H M) (_ : IsManifold I n M)
      (_ : MulAction (Multiplicative (ZMod p)) X) (π : X → M),
      T2Space M ∧ IsQuotientCoveringMap π (Multiplicative (ZMod p)) ∧
        IsLocalDiffeomorph I I n π ∧
        ∀ (a : Multiplicative (ZMod p)) (x : X), a • x = f^[a.toAdd.val] x := by
  have hmod : ∀ m x, f^[m % p] x = f^[m] x := fun m x => by
    conv_rhs => rw [← Nat.mod_add_div m p, iterate_add_apply, iterate_mul]
    rw [(iterate_fixed (hper x) (m / p) : (f^[p])^[m / p] x = x)]
  let act : MulAction (Multiplicative (ZMod p)) X :=
    { smul := fun a x => f^[a.toAdd.val] x
      one_smul := fun x => by
        change f^[(Multiplicative.toAdd (1 : Multiplicative (ZMod p))).val] x = x
        simp
      mul_smul := fun a b x => by
        change f^[(a.toAdd + b.toAdd).val] x = f^[a.toAdd.val] (f^[b.toAdd.val] x)
        rw [ZMod.val_add, hmod, iterate_add_apply] }
  have hs : ∀ (a : Multiplicative (ZMod p)) (x : X), a • x = f^[a.toAdd.val] x := fun _ _ => rfl
  have hsmul : ∀ a : Multiplicative (ZMod p), ContMDiff I I n (a • · : X → X) := fun a =>
    hf.iterate a.toAdd.val
  have : ContinuousConstSMul (Multiplicative (ZMod p)) X := ⟨fun a => (hsmul a).continuous⟩
  have : IsCancelSMul (Multiplicative (ZMod p)) X := isCancelSMul_iff_eq_one_of_smul_eq.2
    fun a x hax => by
      by_contra ha
      exact hfree x a.toAdd.val (Nat.pos_of_ne_zero fun h0 => ha (by simpa using h0))
        (ZMod.val_lt _) hax
  exact ⟨MulAction.orbitRel.Quotient (Multiplicative (ZMod p)) X, inferInstance, inferInstance,
    MulAction.isManifold_orbitRelQuotient hsmul, act, Quotient.mk _, inferInstance,
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul,
    MulAction.isLocalDiffeomorph_quotientMk hsmul, hs⟩

end Manifold
