import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CuspData
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Sl2

/-!
# Equivariant Čech cochains

The translates of finitely many balls, cut down to the core region, cover it. Equivariant
cochains on this cover with values in `𝔰𝔩(2, ℂ)` are the finite-dimensional spaces in which the
deformations of a hyperbolic structure are found.

## Main results

* `Canon.CoreCover.cell`
* `Canon.CoreCover.cochains`
* `Canon.CoreCover.coboundary`
-/

noncomputable section

open Set Topology Metric
open scoped MatrixGroups

namespace Canon.CoreCover

open UpperHalfSpace3

variable {ι V : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- The cell of index `(γ, v)`: the part in the core region of the translate by `γ` of the ball of
radius `r` about `c v`. -/
def cell (g : ι → SL(2, ℂ)) (h : ι → ℝ) (c : V → UpperHalfSpace3) (r : ℝ) (x : Γ × V) :
    Set UpperHalfSpace3 :=
  ball (x.1 • c x.2) r ∩ coreRegion Γ g h

/-- The indices of `n + 1` cells have a common point. -/
def Meets (g : ι → SL(2, ℂ)) (h : ι → ℝ) (c : V → UpperHalfSpace3) (r : ℝ) {n : ℕ}
    (s : Fin (n + 1) → Γ × V) : Prop :=
  (⋂ j, cell g h c r (s j)).Nonempty

/-- The translate of a tuple of indices. -/
def translate (γ : Γ) {n : ℕ} (s : Fin n → Γ × V) (j : Fin n) : Γ × V := (γ * (s j).1, (s j).2)

/-- The equivariant cochains of degree `n`: functions of `n + 1` indices, zero unless the cells
meet, that turn translation by `γ` into the action of `γ` on the Lie algebra. -/
def cochains (g : ι → SL(2, ℂ)) (h : ι → ℝ) (c : V → UpperHalfSpace3) (r : ℝ) (n : ℕ) :
    Submodule ℝ ((Fin (n + 1) → Γ × V) → Sl2) where
  carrier := {x | (∀ s, ¬ Meets g h c r s → x s = 0) ∧
    ∀ (γ : Γ) s, x (translate γ s) = Sl2.adjoint γ.1 (x s)}
  add_mem' := fun {x y} hx hy => ⟨fun s hs => by simp [hx.1 s hs, hy.1 s hs], fun γ s => by
    simp [hx.2 γ s, hy.2 γ s]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => by simp⟩
  smul_mem' := fun a x hx => ⟨fun s hs => by simp [hx.1 s hs], fun γ s => by
    simp [hx.2 γ s, map_smul]⟩

open Classical in
/-- The coboundary, cut down to indices whose cells meet. -/
def coboundary (g : ι → SL(2, ℂ)) (h : ι → ℝ) (c : V → UpperHalfSpace3) (r : ℝ) (n : ℕ) :
    ((Fin (n + 1) → Γ × V) → Sl2) →ₗ[ℝ] ((Fin (n + 2) → Γ × V) → Sl2) where
  toFun x s :=
    if Meets g h c r s then ∑ j : Fin (n + 2), (-1 : ℝ) ^ (j : ℕ) • x (s ∘ j.succAbove) else 0
  map_add' := fun x y => funext fun s => by
    simp only [Pi.add_apply]
    split_ifs <;> simp [Finset.sum_add_distrib]
  map_smul' := fun a x => funext fun s => by
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [Finset.smul_sum, smul_comm a]

end Canon.CoreCover

end
