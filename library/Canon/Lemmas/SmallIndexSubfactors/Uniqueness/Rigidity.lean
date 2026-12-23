import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.Cells

/-!
# Elementary rigidity of biunitary cells

A linear relation among two complex numbers of known absolute values and a real number fixes
both numbers when it is degenerate, and families of cells are compared on a list of the cells.

## Main results

* `SmallIndexSubfactors.eq_of_degenerate`.
* `SmallIndexSubfactors.Square.IsBiunitary.ext_mem`.
* `SmallIndexSubfactors.Square.IsBiunitary.sum_norm_sq_X`: the absolute values on the diagonal of
  the unitarity relations.
-/

open scoped ComplexConjugate

namespace SmallIndexSubfactors

/-- In a relation `A p + B q + C = 0` with real coefficients and known absolute values, `q` is
the real number `t` as soon as `t` has the absolute value of `q` and `-(C + B t)` that of
`A p`. -/
theorem eq_of_degenerate {p q : ℂ} {A B C r s t : ℝ} (h : (A : ℂ) * p + B * q + C = 0)
    (hp : ‖p‖ = r) (hq : ‖q‖ = s) (hts : t ^ 2 = s ^ 2) (hsq : (C + B * t) ^ 2 = (A * r) ^ 2)
    (hB : B ≠ 0) (hC : C ≠ 0) : q = t ∧ (A : ℂ) * p = -((C + B * t : ℝ) : ℂ) := by
  have h1 : A * p.re + B * q.re + C = 0 := by simpa using congrArg Complex.re h
  have h2 : A * p.im + B * q.im = 0 := by simpa using congrArg Complex.im h
  have hpn : p.re * p.re + p.im * p.im = r ^ 2 := by
    rw [← hp, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hqn : q.re * q.re + q.im * q.im = s ^ 2 := by
    rw [← hq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : q.re = t := by
    have : 2 * B * C * (q.re - t) = 0 := by
      linear_combination -hsq - B ^ 2 * hqn + A ^ 2 * hpn + B ^ 2 * hts -
        (A * p.re - B * q.re - C) * h1 - (A * p.im - B * q.im) * h2
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 (by positivity)
    · linarith
  have him : q.im = 0 := by
    rw [hre] at hqn
    exact mul_self_eq_zero.1 (by linarith [pow_two t])
  have hq' : q = t := Complex.ext (by simpa using hre) (by simpa using him)
  refine ⟨hq', ?_⟩
  rw [hq'] at h
  push_cast
  linear_combination h

variable {X Y Z U : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [DecidableEq X]
  [DecidableEq Y] [DecidableEq Z] [DecidableEq U]

/-- Two biunitary families that agree on a list holding all cells are equal. -/
theorem Square.IsBiunitary.ext_mem {G : Square X Y Z U} {W W' : Cells X Y Z U}
    (hW : G.IsBiunitary W) (hW' : G.IsBiunitary W') (l : List (X × U × Z × Y))
    (hl : ∀ x u z y, G.IsCell x u z y → (x, u, z, y) ∈ l)
    (h : ∀ k ∈ l, W k.1 k.2.1 k.2.2.1 k.2.2.2 = W' k.1 k.2.1 k.2.2.1 k.2.2.2) : W = W' := by
  funext x u z y
  by_cases hc : G.IsCell x u z y
  · exact h _ (hl x u z y hc)
  · rw [hW.eq_zero x u z y hc, hW'.eq_zero x u z y hc]

namespace Square.IsBiunitary

variable {G : Square X Y Z U} {W : Cells X Y Z U}

/-- The squares of the absolute values in a row of the first reading sum to one. -/
theorem sum_norm_sq_Y (hW : G.IsBiunitary W) (x : X) (u : U) (z : Z) (hl : G.left x z)
    (hb : G.bottom z u) : ∑ y, ‖W x u z y‖ ^ 2 = 1 := by
  have h := hW.sum_Y x u z z hl hb hl hb
  simp only [Complex.mul_conj', if_pos] at h
  exact_mod_cast h

/-- The squares of the absolute values in a column of the first reading sum to one. -/
theorem sum_norm_sq_Z (hW : G.IsBiunitary W) (x : X) (u : U) (y : Y) (ht : G.top x y)
    (hr : G.right y u) : ∑ z, ‖W x u z y‖ ^ 2 = 1 := by
  have h := hW.sum_Z x u y y ht hr ht hr
  simp only [Complex.mul_conj', if_pos] at h
  exact_mod_cast h

/-- The weighted squares of the absolute values in a column of the renormalised reading. -/
theorem sum_norm_sq_X (hW : G.IsBiunitary W) (z : Z) (y : Y) (u : U) (hb : G.bottom z u)
    (hr : G.right y u) : ∑ x, G.wX x * ‖W x u z y‖ ^ 2 = G.wY y * G.wZ z / G.wU u := by
  have h := hW.sum_X z y u u hb hr hb hr
  simp only [Complex.mul_conj', if_pos] at h
  exact_mod_cast h

/-- The weighted squares of the absolute values in a row of the renormalised reading. -/
theorem sum_norm_sq_U (hW : G.IsBiunitary W) (z : Z) (y : Y) (x : X) (hl : G.left x z)
    (ht : G.top x y) : ∑ u, G.wU u * ‖W x u z y‖ ^ 2 = G.wY y * G.wZ z / G.wX x := by
  have h := hW.sum_U z y x x hl ht hl ht
  simp only [Complex.mul_conj', if_pos] at h
  exact_mod_cast h

/-- A cell alone in its row of the first reading has absolute value one. -/
theorem norm_eq_one (hW : G.IsBiunitary W) {x : X} {u : U} {z : Z} {y : Y}
    (hl : G.left x z) (hb : G.bottom z u) (h : ∀ y', G.IsCell x u z y' → y' = y) :
    ‖W x u z y‖ = 1 := by
  have hs := hW.sum_norm_sq_Y x u z hl hb
  rw [Finset.sum_eq_single y (fun y' _ hy => by
    rw [hW.eq_zero x u z y' fun hc => hy (h y' hc)]; simp) (by simp)] at hs
  exact (sq_eq_one_iff.1 hs).resolve_right fun h' => by linarith [norm_nonneg (W x u z y)]

end Square.IsBiunitary

/-- A non-negative number with the square of `r` is `r`. -/
theorem norm_eq_of_sq_eq {w : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : ‖w‖ ^ 2 = r ^ 2) : ‖w‖ = r :=
  (sq_eq_sq₀ (norm_nonneg w) hr).1 h

end SmallIndexSubfactors
