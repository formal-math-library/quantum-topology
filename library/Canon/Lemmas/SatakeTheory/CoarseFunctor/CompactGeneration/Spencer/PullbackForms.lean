import Canon.Lemmas.ClassicalLanglands.DeRham.BaseChangeForms

/-!
# The pullback of forms along a homomorphism of Lie–Rinehart rings

Let `γ : L' → L` be a homomorphism of Lie–Rinehart rings and `j : N → N'` a map of flat connections
over it.  Forms on `L` with values in `N` pull back to forms on `L'` with values in `N'`, and this
commutes with the de Rham differentials.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Spencer.pullbackForm`: the pullback.
* `SatakeTheory.CoarseFunctor.Spencer.diff_pullbackForm`: it commutes with the differentials.
-/

noncomputable section

open ClassicalLanglands ClassicalLanglands.DeRhamForm AlternatingMap

namespace SatakeTheory.CoarseFunctor.Spencer

variable {A A' : Type*} [CommRing A] [CommRing A'] [Algebra A' A] {L L' N N' : Type*} [LieRing L]
  [LieRing L'] [Module A L] [Module A' L] [IsScalarTower A' A L] [Module A' L'] [AddCommGroup N]
  [AddCommGroup N'] [Module A N] [Module A' N] [IsScalarTower A' A N] [Module A' N']
  (γ : L' →ₗ[A'] L) (j : N →ₗ[A'] N') {p : ℕ}

/-- The pullback of forms along a linear map, with a map of the values. -/
def pullbackForm (p : ℕ) : (L [⋀^Fin p]→ₗ[A] N) →+ (L' [⋀^Fin p]→ₗ[A'] N') :=
  AddMonoidHom.mk' (fun θ => j.compAlternatingMap (pullForm γ θ)) fun _ _ =>
    AlternatingMap.ext fun _ => map_add j _ _

@[simp]
theorem pullbackForm_apply (θ : L [⋀^Fin p]→ₗ[A] N) (v : Fin p → L') :
    pullbackForm γ j p θ v = j (θ fun i => γ (v i)) :=
  rfl

theorem curryLeft_pullbackForm (θ : L [⋀^Fin (p + 1)]→ₗ[A] N) (x : L') :
    (pullbackForm γ j (p + 1) θ).curryLeft x = pullbackForm γ j p (θ.curryLeft (γ x)) :=
  AlternatingMap.ext fun _ => congrArg (fun w => j (θ w)) <| funext fun i =>
    i.cases rfl fun _ => rfl

variable [LieRingModule L A] [LieRinehartRing A L] [LieRingModule L' A'] [LieRinehartRing A' L']
  [LieRingModule L N] [IsFlatConnection A L N] [LieRingModule L' N'] [IsFlatConnection A' L' N']
  {γ j} (hγ : ∀ x y, γ ⁅x, y⁆ = ⁅γ x, γ y⁆) (hj : ∀ x n, j ⁅γ x, n⁆ = ⁅x, j n⁆)

include hγ hj

theorem lieDeriv_pullbackForm : ∀ (p : ℕ) (x : L') (θ : L [⋀^Fin p]→ₗ[A] N),
    lieDeriv p x (pullbackForm γ j p θ) = pullbackForm γ j p (lieDeriv p (γ x) θ)
  | 0, x, θ => ext_zero <| by
    rw [lieDeriv_zero_apply, pullbackForm_apply, pullbackForm_apply, Subsingleton.elim
      (fun i : Fin 0 => γ (![] i)) ![], lieDeriv_zero_apply, hj]
  | p + 1, x, θ => ext_curryLeft fun y => by
    rw [curryLeft_lieDeriv, curryLeft_pullbackForm, curryLeft_pullbackForm, curryLeft_pullbackForm,
      curryLeft_lieDeriv, lieDeriv_pullbackForm p, hγ, _root_.map_sub]

/-- **The pullback of forms commutes with the differentials.** -/
theorem diff_pullbackForm : ∀ (p : ℕ) (θ : L [⋀^Fin p]→ₗ[A] N),
    diff p (pullbackForm γ j p θ) = pullbackForm γ j (p + 1) (diff p θ)
  | 0, θ => ext_curryLeft fun x => by
    rw [curryLeft_diff_zero, curryLeft_pullbackForm, curryLeft_diff_zero,
      lieDeriv_pullbackForm hγ hj]
  | p + 1, θ => ext_curryLeft fun x => by
    rw [curryLeft_diff, curryLeft_pullbackForm, curryLeft_pullbackForm, curryLeft_diff,
      lieDeriv_pullbackForm hγ hj, diff_pullbackForm p, _root_.map_sub]

end SatakeTheory.CoarseFunctor.Spencer

end
