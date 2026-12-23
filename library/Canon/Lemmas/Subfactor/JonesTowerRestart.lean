import Canon.Lemmas.Subfactor.JonesProjection
import Canon.Lemmas.Subfactor.JonesTowerBasis

/-!
# Restarting a Jones tower at a higher level

The Jones tower is the iterated basic construction, so the levels from `T k` on, with the Jones
projections from `e (k + 1)` on, form a tower again.

* `Subfactor.IsAlgebraicJonesTower.restart`: the algebraic properties of the iterated basic
  construction pass to the tower restarted at the level `k`.
* `Subfactor.IsAlgebraicJonesTower.jonesIndex_level_eq`: if the levels are factors on one
  Hilbert space and `tr` restricts to the trace of each of them, every step `L k ⊆ L (k + 1)`
  has the index `(tr (e 1))⁻¹`.
* `Subfactor.IsAlgebraicJonesTower.isJonesTower_restart`: if moreover the levels are of type
  II₁, the tower restarted at the level `k` is the Jones tower of `L k ⊆ L (k + 1)`.
-/

namespace Subfactor

namespace IsAlgebraicJonesTower

section Algebra

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- **The tower restarted at the level `k`**: the levels `T k ⊆ T (k + 1) ⊆ ⋯` with the Jones
projections `e (k + 1), e (k + 2), …` again have the algebraic properties of the iterated basic
construction. -/
theorem restart (h : IsAlgebraicJonesTower T e tr) (k : ℕ) :
    IsAlgebraicJonesTower (fun j => T (k + j)) (fun j => if j = 0 then 0 else e (k + j)) tr := by
  have he : ∀ j : ℕ, (if j + 1 = 0 then (0 : B) else e (k + (j + 1))) = e (k + j + 1) :=
    fun j => if_neg (Nat.succ_ne_zero j)
  refine ⟨fun j => h.mono (k + j), h.tr_one, fun j => h.tr_mul_comm (k + j),
    fun j => h.tr_star_mul_self_pos (k + j), if_pos rfl, fun j => ?_, fun j => ?_, fun j => ?_,
    fun j x hx => ?_⟩
  · simp only [he]
    exact h.e_isStarProjection (k + j)
  · simp only [he]
    exact h.e_mul_mul_e (k + j)
  · simp only [he]
    exact h.span_eq (k + j)
  · simp only [he]
    rw [h.tr_e (k + 0)]
    exact h.markov (k + j) x hx

end Algebra

section VonNeumann

open VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {L : ℕ → VonNeumannAlgebra H} {e : ℕ → H →L[ℂ] H} {tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ}

/-- **Every step of a tower of factors has the same index.** Let von Neumann algebras
`L 0 ⊆ L 1 ⊆ ⋯` on one Hilbert space have the algebraic properties of the iterated basic
construction, for projections `e` and a functional `tr` that restricts to a trace of every
level, and let every level be a factor. Then `[L (k + 1) : L k] = (tr (e 1))⁻¹` for every `k`. -/
theorem jonesIndex_level_eq (h : IsAlgebraicJonesTower (fun k => (L k).toStarSubalgebra) e tr)
    (hL : ∀ k, (L k).IsFactorB) (htr : ∀ k, (L k).IsTrace (fun x => tr x)) (k : ℕ) :
    jonesIndex (L k) (L (k + 1)) = ENNReal.ofReal ((tr (e 1)).re)⁻¹ := by
  have h1 := (h.restart k).jonesIndex_eq (hL k) (h.mono k) (htr (k + 1))
    (StarAlgEquiv.refl ℂ (L (k + 1)).toStarSubalgebra) (fun _ => Iff.rfl) (fun _ => rfl)
  rw [h1, if_neg Nat.one_ne_zero, h.tr_e k]

/-- **The tower restarted at the level `k` is the Jones tower of `L k ⊆ L (k + 1)`.** Let von
Neumann algebras `L 0 ⊆ L 1 ⊆ ⋯` on one Hilbert space, all of them factors of type II₁, have
the algebraic properties of the iterated basic construction, for projections `e` and a
functional `tr` that restricts to the trace of every level. Then for every `k` the levels
`L k ⊆ L (k + 1) ⊆ ⋯` with the projections `e (k + 1), e (k + 2), …` form the Jones tower of
the inclusion `L k ⊆ L (k + 1)`. -/
theorem isJonesTower_restart (h : IsAlgebraicJonesTower (fun k => (L k).toStarSubalgebra) e tr)
    (hL : ∀ k, (L k).IsIIOneFactor) (htr : ∀ k, (L k).IsTrace (fun x => tr x)) (k : ℕ) :
    IsJonesTower (L k) (L (k + 1)) (fun j => (L (k + j)).toStarSubalgebra)
      (fun j => if j = 0 then 0 else e (k + j)) tr := by
  refine isJonesTower_of_isAlgebraicJonesTower (hL k) (hL (k + 1)) (h.mono k) ?_ (h.restart k)
    ⟨StarAlgEquiv.refl ℂ (L (k + 1)).toStarSubalgebra, fun _ => Iff.rfl, fun τ hτ x => ?_⟩
  · rw [h.jonesIndex_level_eq (fun j => (hL j).1) htr k]
    exact ENNReal.ofReal_ne_top
  · exact IsTrace.eq_of_isFactor (hL (k + 1)).1 hτ (htr (k + 1)) x.2

end VonNeumann

end IsAlgebraicJonesTower

end Subfactor
