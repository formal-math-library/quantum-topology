import Canon.Lemmas.Subfactor.JonesProjection

/-!
# Jones projections of towers with finite-dimensional levels

On a finite-dimensional level of a tower with the laws of `Subfactor.IsAlgebraicJonesTower`,
left multiplication by an element of the level is bounded for the norm `tr (star x * x)`, as
every linear map on a finite-dimensional normed space is bounded. So the Jones projection of the
next step is the orthogonal projection of the space `L²` of that level onto the space `L²` of
the level below (`Subfactor.IsJonesProjection`): this is the case of the towers of
finite-dimensional algebras, where no von Neumann algebra is needed for the bound.

## Main results

* `Subfactor.IsAlgebraicJonesTower.exists_bound_of_finiteDimensional`: the bound.
* `Subfactor.IsAlgebraicJonesTower.isJonesProjection_of_finiteDimensional`: the Jones projection
  over a finite-dimensional level is a Jones projection on `L²`.
-/

namespace Subfactor

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

namespace IsAlgebraicJonesTower

/-- On a finite-dimensional level, left multiplication by an element of the level is bounded
for `tr (star x * x)`. -/
theorem exists_bound_of_finiteDimensional (h : IsAlgebraicJonesTower T e tr) (k : ℕ)
    [FiniteDimensional ℂ (T k)] {a : B} (ha : a ∈ T k) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ b ∈ T k,
      (tr (star (a * b) * (a * b))).re ≤ r * (tr (star b * b)).re := by
  let cd : InnerProductSpace.Core ℂ (T k) :=
    { h.core k with
      definite := fun x hx => Subtype.ext (h.eq_zero_of_tr_star_mul_self x.2 hx) }
  let _ : NormedAddCommGroup (T k) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ (T k) _ _ _ cd
  let _ : NormedSpace ℂ (T k) := @InnerProductSpace.Core.toNormedSpace ℂ (T k) _ _ _ cd.toCore
  let L : T k →ₗ[ℂ] T k :=
    { toFun := fun b => ⟨a * b, mul_mem ha b.2⟩
      map_add' := fun x y => Subtype.ext (mul_add a x y)
      map_smul' := fun c x => Subtype.ext (mul_smul_comm c a (x : B)) }
  let Lc : T k →L[ℂ] T k := ⟨L, L.continuous_of_finiteDimensional⟩
  have hnorm : ∀ x : T k, ‖x‖ ^ 2 = (tr (star (x : B) * x)).re := fun x => by
    have h1 : ‖x‖ = Real.sqrt (tr (star (x : B) * x)).re := rfl
    rw [h1, Real.sq_sqrt (h.re_tr_star_mul_self_nonneg x.2)]
  refine ⟨‖Lc‖ ^ 2, sq_nonneg _, fun b hb => ?_⟩
  have h1 := Lc.le_opNorm ⟨b, hb⟩
  have h2 : ‖Lc ⟨b, hb⟩‖ ^ 2 ≤ (‖Lc‖ * ‖(⟨b, hb⟩ : T k)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow, hnorm, hnorm] at h2
  exact h2

/-- **The Jones projection over a finite-dimensional level.** In a tower with the laws of
`IsAlgebraicJonesTower` whose level `T (k + 1)` is finite-dimensional, `e (k + 1)` is the Jones
projection of `T k ⊆ T (k + 1)`: the orthogonal projection of `L²(T (k + 1), tr)` onto the
closure of `T k`. -/
theorem isJonesProjection_of_finiteDimensional (h : IsAlgebraicJonesTower T e tr) (k : ℕ)
    [FiniteDimensional ℂ (T (k + 1))] :
    IsJonesProjection (T k) (T (k + 1)) (e (k + 1)) tr :=
  h.isJonesProjection k fun _ ha => h.exists_bound_of_finiteDimensional (k + 1) ha

end IsAlgebraicJonesTower

end Subfactor
