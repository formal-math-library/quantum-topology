/-
The equation for the meetings of a twisted handlebody with another one near an abelian
representation.
-/
import Canon.Lemmas.Walker.Meeting.Matrix
import Canon.Lemmas.Walker.Perturbation.Twist
import Canon.Lemmas.Walker.WallCrossing.LetterMove

/-!
# The equation near an abelian meeting

Two maps `f₁`, `f₂` from the representations of free groups to those of a surface group meet at the
diagonal representations `σ₀`, `τ₀`.  For the meetings of the twists of `f₁` with `f₂` near this
point we have a square system of real equations: the unknowns are the coordinates of two
representations near `σ₀`, `τ₀` and three numbers that move the letters of one handle; the equations
say that the moved twist of the first representation is the second one, on the letters, and fix a
representation in its conjugacy class.

## Main definitions

* `ComparisonTheorems.Walker.nearRep`: the representations near a given one.
* `ComparisonTheorems.Walker.wallEquation`: the equation.
* `ComparisonTheorems.Walker.diagCoords`, `ComparisonTheorems.Walker.offCoords`: the diagonal parts and the
  upper right entries in a list of unknowns or equations.
-/

open Matrix SU2Rep WittenVolume Casson.HeegaardSign

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {Γ G : Type*} [Group Γ] [Group G] {a b : Fin g → Γ}

/-- The representation of a free group with the coordinates `ξ` around `σ₀`. -/
def nearRep (x : FreeGroupBasis (Fin g) G) (σ₀ : G →* specialUnitaryGroup (Fin 2) ℂ)
    (ξ : Fin g × Fin 3 → ℝ) : G →* specialUnitaryGroup (Fin 2) ℂ :=
  x.lift (genFamily (fun j => σ₀ (x j)) ξ)

/-- The letters of the representation with the coordinates `ξ`. -/
theorem nearRep_apply (x : FreeGroupBasis (Fin g) G) (σ₀ : G →* specialUnitaryGroup (Fin 2) ℂ)
    (ξ : Fin g × Fin 3 → ℝ) (j : Fin g) :
    nearRep x σ₀ ξ (x j) = genFamily (fun j => σ₀ (x j)) ξ j :=
  congrFun (x.lift.symm_apply_apply _) j

/-- The representation with the coordinates `0`. -/
@[simp] theorem nearRep_zero (x : FreeGroupBasis (Fin g) G)
    (σ₀ : G →* specialUnitaryGroup (Fin 2) ℂ) : nearRep x σ₀ 0 = σ₀ :=
  x.ext_hom _ _ fun j => by rw [nearRep_apply, genFamily_zero]

/-- The coordinates of the first representation in a list of unknowns. -/
def firstSide (g : ℕ) : (Slot g ⊕ Fin 3 → ℝ) →ₗ[ℝ] Fin g × Fin 3 → ℝ :=
  LinearMap.funLeft ℝ ℝ fun p => Sum.inl (sideSlots g (Sum.inl p))

/-- The coordinates of the second representation in a list of unknowns. -/
def secondSide (g : ℕ) : (Slot g ⊕ Fin 3 → ℝ) →ₗ[ℝ] Fin g × Fin 3 → ℝ :=
  LinearMap.funLeft ℝ ℝ fun p => Sum.inl (sideSlots g (Sum.inr p))

/-- The numbers that move the letters of a handle in a list of unknowns. -/
def movePart (g : ℕ) : (Slot g ⊕ Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ :=
  LinearMap.funLeft ℝ ℝ Sum.inr

/-- The equation for the common values of the families `P` and `Q` of representations of the surface
group, after a twist of `P` by the time `t`.  The last three equations fix the gauge. -/
def wallEquation (hab : IsStandardGenerators a b) (i : Fin g) (q : Fin 2) (v : ℂ)
    (P Q : (Fin g × Fin 3 → ℝ) → Γ →* specialUnitaryGroup (Fin 2) ℂ) (t : ℝ)
    (x : Slot g ⊕ Fin 3 → ℝ) : Slot g ⊕ Fin 3 → ℝ :=
  Sum.elim
    (fun s => su2CoordLin s.2 (handleTwist hab i t (P (firstSide g x)) (standardTuple a b s.1) *
      letterMove i q v (movePart g x) s.1 * (Q (secondSide g x) (standardTuple a b s.1))⁻¹).1)
    ![((P (firstSide g x) (handle (standardTuple a b) i)).1 0 1).im,
      ((P (firstSide g x) (standardTuple a b (i, q))).1 0 1).re,
      ((P (firstSide g x) (standardTuple a b (i, q))).1 0 1).im]

/-- The diagonal parts in a list of unknowns or equations. -/
def diagCoords (x : Slot g ⊕ Fin 3 → ℝ) (p : Fin g × Fin 2) : ℝ := x (Sum.inl (p, 0))

/-- The upper right entries in a list of unknowns or equations. -/
def offCoords (x : Slot g ⊕ Fin 3 → ℝ) (p : Fin g × Fin 2) : ℂ :=
  x (Sum.inl (p, 1)) + x (Sum.inl (p, 2)) * Complex.I

end ComparisonTheorems.Walker

end
