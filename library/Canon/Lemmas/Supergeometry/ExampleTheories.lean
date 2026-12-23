/-
Examples of field theories of dimension 0|1.
-/
import Canon.Lemmas.Supergeometry.ConnectedValues
import Canon.Lemmas.Supergeometry.OddPathGlobal

/-!
# Examples of field theories of dimension `0|1`

## Main definitions

* `Supermanifold.TheorySanity.constTheory hn c`: the theory with the constant value `c`.
* `Supermanifold.TheorySanity.zeroTheory n`: the theory that vanishes on non-empty families.
* `Supermanifold.TheorySanity.differentialTheory f`: the theory of the form `df`.
* `Supermanifold.TheorySanity.areaTheory f g`: the theory of the form `df ∧ dg`.
* `Supermanifold.TheorySanity.shiftDegree Φ`: a theory of degree `n` as one of degree `n + 2`.
-/

open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold.TheorySanity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {S : Supermanifold.{u}} {n : ℤ}

/-- The theory of even degree with a constant value on connected families. -/
def constTheory (hn : Even n) (c : ℝ) : EuclideanFieldTheory n I X :=
  .ofConnected n (fun _ => algebraMap ℝ _ c)
    (fun _ f => (AlgHom.commutes f.onGlobal.toAlgHom _).symm) fun _ g => by
      rw [g.sign_pow_congr (l := 0) (Nat.even_iff.1 (Int.natAbs_even.2 hn)), pow_zero, one_mul]

theorem constTheory_onPath (hn : Even n) (c : ℝ) (P : OddPath I X S) :
    (constTheory hn c).onPath P = algebraMap ℝ _ c :=
  EuclideanFieldTheory.ofConnected_onPath _ _ P

variable (n) in
/-- The theory, of any degree, that vanishes on every non-empty family. -/
def zeroTheory : EuclideanFieldTheory n I X :=
  .ofConnected n (fun _ => 0) (fun _ f => (map_zero f.onGlobal.toAlgHom).symm)
    fun _ _ => (mul_zero _).symm

theorem zeroTheory_onPath (P : OddPath I X S) : (zeroTheory n).onPath P = 0 :=
  EuclideanFieldTheory.ofConnected_onPath _ _ P

/-- A theory of degree `n` is one of degree `n + 2`: the degree matters only modulo two. -/
def shiftDegree (Φ : EuclideanFieldTheory n I X) : EuclideanFieldTheory (n + 2) I X :=
  .ofConnected (n + 2) Φ.onPath Φ.onPath_comp fun P g => by
    rw [g.sign_pow_congr (l := n.natAbs) (by omega), Φ.onPath_reparam]

theorem shiftDegree_onPath (Φ : EuclideanFieldTheory n I X) (P : OddPath I X S) :
    (shiftDegree Φ).onPath P = Φ.onPath P :=
  EuclideanFieldTheory.ofConnected_onPath _ _ P

/-- The theory of degree one of the exact form `df`: on a connected family it is the coefficient of
`θ` in the pullback of `f`. -/
def differentialTheory (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) : EuclideanFieldTheory 1 I X :=
  .ofConnected 1 (fun P => (P.onGlobal f).coeff) (fun P h => (P.comp_onGlobal h f).2) fun P g => by
    rw [(P.reparam_onGlobal g f).2, Int.natAbs_one, pow_one]

theorem differentialTheory_onPath (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (P : OddPath I X S) :
    (differentialTheory f).onPath P = (P.onGlobal f).coeff :=
  EuclideanFieldTheory.ofConnected_onPath _ _ P

/-- The theory of degree zero of the form `df ∧ dg`: on a connected family it is the product of the
two coefficients of `θ`. -/
def areaTheory (f g : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) : EuclideanFieldTheory 0 I X :=
  .ofConnected 0 (fun P => (P.onGlobal f).coeff * (P.onGlobal g).coeff)
    (fun P h => by
      rw [(P.comp_onGlobal h f).2, (P.comp_onGlobal h g).2]
      exact (map_mul h.onGlobal.toAlgHom _ _).symm)
    fun {S} P h => by
      rw [(P.reparam_onGlobal h f).2, (P.reparam_onGlobal h g).2, Int.natAbs_zero, pow_zero,
        one_mul, (S.functions ⊤).even_comm _ (P.onGlobal f).coeff h.parity_sign, mul_assoc,
        ← mul_assoc h.sign, h.sign_mul_sign, one_mul]

theorem areaTheory_onPath (f g : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (P : OddPath I X S) :
    (areaTheory f g).onPath P = (P.onGlobal f).coeff * (P.onGlobal g).coeff :=
  EuclideanFieldTheory.ofConnected_onPath _ _ P

end Supermanifold.TheorySanity

end
