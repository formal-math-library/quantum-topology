/-
The infinitesimal twist along a family of disjoint axes.
-/
import Canon.Lemmas.Teichmuller.Penner.WPStrip
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Infinitesimal twists

A family of oriented axes `k`, each with a traceless generator `A k` and a set of points on its
left, gives the infinitesimal twist `shift x y`: the sum of the generators of the axes with `y`
on the left and `x` not, minus those of the axes with `x` on the left and `y` not.  Moving the
vector of each cusp `c` by `shift b c` from a base point `b` is the twist deformation: it changes
the lambda length of an edge only through the axes that separate its ends, it is equivariant
with the cocycle `shift b (g • b)`, and it keeps the length of every axis that no axis crosses.
-/

namespace Teichmuller.Penner

open Matrix

variable {K X P : Type*} [Field K] (A : P → Matrix (Fin 2) (Fin 2) K) (left : P → X → Prop)

open Classical in
/-- The sign with which the axis `k` enters between the points `x` and `y`: `1` if only `y` is
on its left, `-1` if only `x` is, `0` otherwise. -/
noncomputable def crossSign (k : P) (x y : X) : K :=
  (if left k y then 1 else 0) - (if left k x then 1 else 0)

/-- The infinitesimal twist between two points. -/
noncomputable def shift (x y : X) : Matrix (Fin 2) (Fin 2) K :=
  ∑ᶠ k, crossSign (K := K) left k x y • A k

/-- The signs add up. -/
theorem crossSign_add (k : P) (x y z : X) :
    crossSign (K := K) left k x y + crossSign left k y z = crossSign left k x z := by
  simp only [crossSign]
  ring

/-- The shift is additive when only finitely many axes separate two points. -/
theorem shift_add (hfin : ∀ x y : X, {k | ¬(left k x ↔ left k y)}.Finite) (x y z : X) :
    shift A left x y + shift A left y z = shift A left x z := by
  have hs : ∀ x y : X, (Function.support fun k => crossSign (K := K) left k x y • A k).Finite :=
    fun x y => (hfin x y).subset fun k hk h => hk (by
      simp only [crossSign]; split_ifs <;> simp_all)
  rw [shift, shift, ← finsum_add_distrib (hs x y) (hs y z)]
  exact finsum_congr fun k => by rw [← add_smul, crossSign_add]

/-- The shift is traceless. -/
theorem shift_trace (hA : ∀ k, A k 0 0 + A k 1 1 = 0) (x y : X) :
    shift A left x y 0 0 + shift A left x y 1 1 = 0 := by
  refine finsum_induction (fun B : Matrix (Fin 2) (Fin 2) K => B 0 0 + B 1 1 = 0) (by simp)
    (fun B B' h h' => ?_) fun k => ?_
  · simp only [Matrix.add_apply]
    linear_combination h + h'
  · simp only [Matrix.smul_apply, smul_eq_mul]
    linear_combination crossSign left k x y * hA k

variable {G : Type*} [Group G] [MulAction G X] [MulAction G P]

/-- The shift is equivariant. -/
theorem shift_smul (g : G) {M : Matrix (Fin 2) (Fin 2) K}
    (hA : ∀ k, A (g • k) = M * A k * M.adjugate)
    (hleft : ∀ k x, left (g • k) (g • x) ↔ left k x)
    (hfin : ∀ x y : X, {k | ¬(left k x ↔ left k y)}.Finite) (x y : X) :
    shift A left (g • x) (g • y) = M * shift A left x y * M.adjugate := by
  have hs : (Function.support fun k => crossSign (K := K) left k x y • A k).Finite :=
    (hfin x y).subset fun k hk h => hk (by
      simp only [crossSign]; split_ifs <;> simp_all)
  let f : Matrix (Fin 2) (Fin 2) K →+ Matrix (Fin 2) (Fin 2) K :=
    AddMonoidHom.mk' (fun B => M * B * M.adjugate) fun B B' => by
      rw [Matrix.mul_add, Matrix.add_mul]
  have hf := f.map_finsum (f := fun k => crossSign (K := K) left k x y • A k) hs
  have : M * shift A left x y * M.adjugate = f (∑ᶠ k, crossSign left k x y • A k) := rfl
  rw [this, hf, shift, ← finsum_comp_equiv (MulAction.toPerm g)]
  refine finsum_congr fun k => ?_
  show crossSign left (g • k) (g • x) (g • y) • A (g • k) =
    M * (crossSign left k x y • A k) * M.adjugate
  have hx := hleft k x
  have hy := hleft k y
  simp only [crossSign]
  split_ifs <;> simp_all

/-- The twisted variation of the vector carried by a deck element. -/
theorem shift_mulVec_smul (g : G) {M : Matrix (Fin 2) (Fin 2) K} (hM : M.det = 1)
    (hA : ∀ k, A (g • k) = M * A k * M.adjugate)
    (hleft : ∀ k x, left (g • k) (g • x) ↔ left k x)
    (hfin : ∀ x y : X, {k | ¬(left k x ↔ left k y)}.Finite) (b c : X) (u : Fin 2 → K) :
    shift A left b (g • c) *ᵥ (M *ᵥ u) =
      (shift A left b (g • b) * M) *ᵥ u + M *ᵥ (shift A left b c *ᵥ u) := by
  rw [← shift_add A left hfin b (g • b) (g • c), shift_smul A left g hA hleft hfin, add_mulVec,
    mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, Matrix.adjugate_mul, hM,
    one_smul, Matrix.mul_one]

/-- The lambda length of an edge sees only the shift between its ends. -/
theorem det_shift_mulVec_add (hA : ∀ k, A k 0 0 + A k 1 1 = 0)
    (hfin : ∀ x y : X, {k | ¬(left k x ↔ left k y)}.Finite) (b c d : X) (u v : Fin 2 → K) :
    det (of ![shift A left b c *ᵥ u, v]) + det (of ![u, shift A left b d *ᵥ v]) =
      det (of ![shift A left d c *ᵥ u, v]) := by
  have h := det_mulVec_add_det_mulVec (shift_trace A left hA b d) u v
  rw [← shift_add A left hfin b d c, add_mulVec, det_pair_add_left]
  linear_combination h

end Teichmuller.Penner
