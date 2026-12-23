/-
A twisted pair next to a vector of odd square is a hyperbolic plane.
-/
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Converting `⟨1⟩ ⊕ ⟨-1⟩` into a hyperbolic plane

If a symmetric form `Q` on `M` takes an odd value `Q w w = 2 m - 1`, then `Q ⊕ H` and
`Q ⊕ ⟨1⟩ ⊕ ⟨-1⟩` are isometric by an explicit map, natural for isometries carrying `w` to the
chosen vector.
-/

noncomputable section

namespace TopologicalFour

variable {M M' : Type*} [AddCommGroup M] [AddCommGroup M'] (Q : LinearMap.BilinForm ℤ M) (w : M)
  (m : ℤ)

/-- The map taking a hyperbolic plane next to `M` to a pair of squares `1` and `-1`: the basis
vectors of the plane go to `(0, 1, 1)` and `(w, 1 - m, -m)`. -/
def twistedOfHyperbolic : (M × ℤ × ℤ) ≃ₗ[ℤ] (M × ℤ × ℤ) :=
  { toFun := fun x => (x.1 + x.2.2 • w,
      x.2.1 - Q x.1 w + x.2.2 * (1 - m), x.2.1 - Q x.1 w - x.2.2 * m)
    invFun := fun y => (y.1 - (y.2.1 - y.2.2) • w,
      y.2.2 + Q (y.1 - (y.2.1 - y.2.2) • w) w + (y.2.1 - y.2.2) * m, y.2.1 - y.2.2)
    map_add' := fun x y => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, Prod.mk_add_mk,
        add_smul]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> [abel; ring; ring]
    map_smul' := fun r x => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, Prod.smul_mk,
        smul_eq_mul, RingHom.id_apply]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> [module; ring; ring]
    left_inv := fun ⟨x, a, c⟩ => by
      have h : a - Q x w + c * (1 - m) - (a - Q x w - c * m) = c := by ring
      simp only [h, add_sub_cancel_right]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      ring
    right_inv := fun ⟨y, u, v⟩ => by
      simp only [sub_add_cancel]
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> ring }

/-- The value of the conversion. -/
theorem twistedOfHyperbolic_apply (x : M) (a c : ℤ) :
    twistedOfHyperbolic Q w m (x, a, c) =
      (x + c • w, a - Q x w + c * (1 - m), a - Q x w - c * m) := rfl

/-- The conversion carries `Q ⊕ H` to `Q ⊕ ⟨1⟩ ⊕ ⟨-1⟩`. -/
theorem apply_twistedOfHyperbolic (hQ : Q.IsSymm) (hw : Q w w = 2 * m - 1) (x y : M × ℤ × ℤ) :
    let x' := twistedOfHyperbolic Q w m x
    let y' := twistedOfHyperbolic Q w m y
    Q x'.1 y'.1 + x'.2.1 * y'.2.1 - x'.2.2 * y'.2.2 =
      Q x.1 y.1 + x.2.1 * y.2.2 + x.2.2 * y.2.1 := by
  obtain ⟨x, a, c⟩ := x
  obtain ⟨y, b, d⟩ := y
  simp only [twistedOfHyperbolic_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hQ.eq w y, hw]
  ring

/-- The conversion commutes with isometries carrying `w` to the chosen vector. -/
theorem twistedOfHyperbolic_map {Q' : LinearMap.BilinForm ℤ M'} {w' : M'} (Φ : M ≃ₗ[ℤ] M')
    (hΦ : ∀ x y, Q' (Φ x) (Φ y) = Q x y) (hw : Φ w = w') (x : M) (a c : ℤ) :
    twistedOfHyperbolic Q' w' m (Φ x, a, c) =
      (Φ (x + c • w), a - Q x w + c * (1 - m), a - Q x w - c * m) := by
  subst hw
  simp [twistedOfHyperbolic_apply, hΦ]

end TopologicalFour
