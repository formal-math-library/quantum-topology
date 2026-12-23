/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.ExchangeType
import Canon.Lemmas.Surface.FlipSide
import Canon.Lemmas.Surface.IdealTriangulation.SkewAdjacency
import Canon.Lemmas.Surface.SignedAdjacency.Flip
import Canon.Lemmas.Teichmuller.LambdaTwoForm
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# The exchange two-form under a flip

The exchange map `y ↦ y'` of a flip, with `y' e = (y a * y c + y b * y d) / y e` at the diagonal
`e` of the square with sides `a, b, c, d`, carries the two-form of the triangulation to that of
the flipped one.  When no triangle is self-folded before or after the flip, the skew-adjacency
matrix mutates and the exchange map is the exchange relation of that matrix.

## Main results

* `Teichmuller.lambdaTwoForm_flipMap`: the exchange map keeps the two-form.
* `Teichmuller.skewAdjacency_eq_matrixMutation`: without self-folded triangles a flip mutates
  the skew-adjacency matrix.
* `Teichmuller.prod_pow_toNat_skewAdjacency`: the two monomials of the exchange relation.
-/

open Finset

namespace Teichmuller

section Algebra

/-- The wedge identity of a square: if the variation of the new diagonal plus that of the old one
is a combination, with weights adding up to one, of the variations of the two pairs of opposite
sides, the two pairs of triangles have equal wedge sums. -/
theorem wedge_square {a a' b b' c c' d d' e e' g g' : ℝ} (s : ℝ)
    (hg : g + e = b + d + s * (a + c - (b + d)))
    (hg' : g' + e' = b' + d' + s * (a' + c' - (b' + d'))) :
    (g * b' - g' * b) + (b * c' - b' * c) + (c * g' - c' * g) +
        ((g * d' - g' * d) + (d * a' - d' * a) + (a * g' - a' * g)) =
      (e * a' - e' * a) + (a * b' - a' * b) + (b * e' - b' * e) +
        ((e * c' - e' * c) + (c * d' - c' * d) + (d * e' - d' * e)) := by
  obtain rfl : g = b + d + s * (a + c - (b + d)) - e := by linarith
  obtain rfl : g' = b' + d' + s * (a' + c' - (b' + d')) - e' := by linarith
  ring

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The exchange map of a square with sides `a, b, c, d` at the diagonal `e₀`. -/
theorem exists_hasFDerivAt_exchange (a b c d e₀ : E) {y : E → ℝ} (hy : y e₀ ≠ 0) :
    ∃ L : (E → ℝ) →L[ℝ] (E → ℝ),
      HasFDerivAt (fun z : E → ℝ => Function.update z e₀ ((z a * z c + z b * z d) / z e₀)) L y ∧
      (∀ v e, e ≠ e₀ → L v e = v e) ∧
      ∀ v, L v e₀ = (v a * y c + y a * v c + (v b * y d + y b * v d)) / y e₀ -
        (y a * y c + y b * y d) * v e₀ / y e₀ ^ 2 := by
  let P : ∀ e : E, (E → ℝ) →L[ℝ] ℝ := fun e => ContinuousLinearMap.proj e
  have hp : ∀ e, HasFDerivAt (fun z : E → ℝ => z e) (P e) y := fun e => hasFDerivAt_apply e y
  have hn := ((hp a).mul (hp c)).add ((hp b).mul (hp d))
  have hi := (hasDerivAt_inv hy).comp_hasFDerivAt y (hp e₀)
  obtain ⟨D, hD, hDv⟩ : ∃ D : (E → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun z : E → ℝ => (z a * z c + z b * z d) / z e₀) D y ∧
      ∀ v, D v = (v a * y c + y a * v c + (v b * y d + y b * v d)) / y e₀ -
        (y a * y c + y b * y d) * v e₀ / y e₀ ^ 2 :=
    ⟨_, by simpa [div_eq_mul_inv] using! hn.mul hi, fun v => by simp [P]; ring⟩
  refine ⟨ContinuousLinearMap.pi (Function.update P e₀ D), hasFDerivAt_pi.2 fun e => ?_,
    fun v e he => by simp [Function.update_of_ne he, P], fun v => by simpa using hDv v⟩
  by_cases he : e = e₀
  · subst he
    simpa only [Function.update_self] using hD
  · simpa [Function.update_of_ne he] using hp e

end Algebra

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [Fintype E] [DecidableEq F]
  [DecidableEq E] {T T' : Surface.IdealTriangulation S F E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- **The exchange map of a flip keeps the two-form.** -/
theorem lambdaTwoForm_flipMap (hne : f₁ ≠ f₂) (he : T.side f₁ k₁ = T.side f₂ k₂)
    (hside : T'.side = Surface.flipSide T.side f₁ k₁ f₂ k₂) {y : E → ℝ} (hy : ∀ e, 0 < y e) :
    let Φ : (E → ℝ) → E → ℝ := fun z => Function.update z (T.side f₁ k₁)
      ((z (T.side f₁ (k₁ + 1)) * z (T.side f₂ (k₂ + 1)) +
        z (T.side f₁ (k₁ + 2)) * z (T.side f₂ (k₂ + 2))) / z (T.side f₁ k₁))
    DifferentiableAt ℝ Φ y ∧ ∀ v w,
      lambdaTwoForm T' (Φ y) (fderiv ℝ Φ y v) (fderiv ℝ Φ y w) = lambdaTwoForm T y v w := by
  intro Φ
  have honly : ∀ f k, T.side f k = T.side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂) := by
    intro f k h
    rcases T.side_le_two (f, k) (f₁, k₁) (f₂, k₂) h he with e | e | e
    · exact Or.inl ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    · exact absurd (congrArg Prod.fst e) hne
    · exact Or.inr ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  obtain ⟨ha, hb, hc, hd, hrest⟩ := Surface.side_ne_diag_of_only T.side f₁ k₁ f₂ k₂ hne honly
  set e₀ := T.side f₁ k₁ with he₀
  set a := T.side f₁ (k₁ + 1) with a_def
  set b := T.side f₁ (k₁ + 2) with b_def
  set c := T.side f₂ (k₂ + 1) with c_def
  set d := T.side f₂ (k₂ + 2) with d_def
  obtain ⟨L, hL, hLne, hLe⟩ := exists_hasFDerivAt_exchange a b c d e₀ (hy e₀).ne'
  refine ⟨hL.differentiableAt, fun v w => ?_⟩
  rw [hL.fderiv]
  have hΦ : ∀ e, e ≠ e₀ → Φ y e = y e := fun e h => Function.update_of_ne h _ _
  have hΦe : Φ y e₀ = (y a * y c + y b * y d) / y e₀ := Function.update_self ..
  set s := y a * y c / (y a * y c + y b * y d)
  have hg : ∀ u : E → ℝ, L u e₀ / Φ y e₀ + u e₀ / y e₀ =
      u b / y b + u d / y d + s * (u a / y a + u c / y c - (u b / y b + u d / y d)) := by
    intro u
    have := hy a; have := hy b; have := hy c; have := hy d; have := hy e₀
    have h : 0 < y a * y c + y b * y d := by positivity
    rw [hLe, hΦe]
    simp only [s]
    field_simp
    ring
  rw [lambdaTwoForm_eq_sum_side_wedges, lambdaTwoForm_eq_sum_side_wedges, hside]
  have hmem₂ : f₂ ∈ (univ : Finset F).erase f₁ := mem_erase.mpr ⟨hne.symm, mem_univ _⟩
  rw [← add_sum_erase _ _ (mem_univ f₁), ← add_sum_erase _ _ hmem₂,
    ← add_sum_erase _ _ (mem_univ f₁), ← add_sum_erase _ _ hmem₂]
  have hrest' : ∀ f ∈ ((univ : Finset F).erase f₁).erase f₂, ∀ k,
      Surface.flipSide T.side f₁ k₁ f₂ k₂ f k = T.side f k ∧ T.side f k ≠ e₀ := fun f hf k => by
    obtain ⟨h₂, h₁, -⟩ : f ≠ f₂ ∧ f ≠ f₁ ∧ f ∈ (univ : Finset F) := by simpa using hf
    exact ⟨Surface.flipSide_of_ne T.side f₁ k₁ f₂ k₂ h₁ h₂ k, hrest f h₁ h₂ k⟩
  rw [← add_assoc, ← add_assoc]
  congr 1
  · have hsum : ∀ (g : Fin 3 → ℝ) (j : Fin 3), ∑ t, g t = g j + g (j + 1) + g (j + 2) :=
      fun g j => by fin_cases j <;> simp [Fin.sum_univ_three] <;> ring
    rw [hsum _ k₁, hsum _ k₂, hsum _ k₁, hsum _ k₂]
    simp only [Surface.fin_three_add_one_add_one, Surface.fin_three_add_two_add_one,
      Surface.flipSide_fst T.side f₁ k₁ f₂ k₂ hne,
      Surface.flipSide_fst_add_one T.side f₁ k₁ f₂ k₂ hne,
      Surface.flipSide_fst_add_two T.side f₁ k₁ f₂ k₂ hne,
      Surface.flipSide_snd T.side f₁ k₁ f₂ k₂ hne,
      Surface.flipSide_snd_add_one T.side f₁ k₁ f₂ k₂ hne,
      Surface.flipSide_snd_add_two T.side f₁ k₁ f₂ k₂ hne, ← he, ← he₀, ← a_def, ← b_def, ← c_def,
      ← d_def]
    simp only [hLne _ _ ha, hLne _ _ hb, hLne _ _ hc, hLne _ _ hd, hΦ _ ha, hΦ _ hb, hΦ _ hc,
      hΦ _ hd]
    linear_combination wedge_square s (hg v) (hg w)
  · refine sum_congr rfl fun f hf => sum_congr rfl fun k _ => ?_
    obtain ⟨h1, h1'⟩ := hrest' f hf k
    obtain ⟨h2, h2'⟩ := hrest' f hf (k + 1)
    simp only [h1, h2, hLne _ _ h1', hLne _ _ h2', hΦ _ h1', hΦ _ h2']

section NoFolded

variable (hne : f₁ ≠ f₂) (he : T.side f₁ k₁ = T.side f₂ k₂)

include hne he

omit [Fintype E] in
/-- The column of the skew-adjacency matrix at the diagonal of a square. -/
theorem skewAdjacency_apply_diag (x : E) : T.skewAdjacency x (T.side f₁ k₁) =
    ((if T.side f₁ (k₁ + 2) = x then 1 else 0) + (if T.side f₂ (k₂ + 2) = x then 1 else 0)) -
      ((if T.side f₁ (k₁ + 1) = x then 1 else 0) + if T.side f₂ (k₂ + 1) = x then 1 else 0) := by
  obtain ⟨ha, hb, hc, hd⟩ := Surface.square_ne_diag T.side_le_two hne he
  rw [Surface.IdealTriangulation.skewAdjacency, Surface.skewAdjacency_eq_outer_add hne k₁ k₂,
    (Surface.outerTerm_eq_zero (Surface.diag_mem_square T.side_le_two hne he) x).2]
  simp [Surface.triangleTerm, ← he, ha, hb, hc, hd]
  ring

omit [Fintype E] in
/-- Without self-folded triangles a flip mutates the skew-adjacency matrix at the diagonal. -/
theorem skewAdjacency_eq_matrixMutation
    (hside : T'.side = Surface.flipSide T.side f₁ k₁ f₂ k₂)
    (hT : ∀ f i, T.side f i ≠ T.side f (i + 1)) (hT' : ∀ f i, T'.side f i ≠ T'.side f (i + 1)) :
    T'.skewAdjacency = Cluster.matrixMutation id T.skewAdjacency (T.side f₁ k₁) := by
  have hsc : ∀ U : Surface.IdealTriangulation S F E, (∀ f i, U.side f i ≠ U.side f (i + 1)) →
      Surface.signedCount U.side = -U.skewAdjacency := fun U hU => by
    ext i j
    refine Surface.signedCount_apply (π := id) (fun x => ?_) i j
    exact Surface.enclosingEdges_eq_singleton fun f k h1 h2 => hU f k (h1.trans h2.symm)
  have h := Surface.signedCount_flipSide T.side_le_two hne he
  rw [← hside, hsc T hT, hsc T' hT'] at h
  ext i j
  have hij := congrFun (congrFun h i) j
  rcases em (i = T.side f₁ k₁ ∨ j = T.side f₁ k₁) with hc | hc
  · rw [Cluster.matrixMutation_of_eq id _ _ i j hc] at hij ⊢
    simp only [Matrix.neg_apply] at hij
    linarith
  · rw [not_or] at hc
    rw [Cluster.matrixMutation_of_ne id _ _ i j hc.1 hc.2] at hij ⊢
    simp only [Matrix.neg_apply, id_eq, neg_neg] at hij ⊢
    have h1 := Cluster.max_zero_sub_max_neg_zero (T.skewAdjacency i (T.side f₁ k₁))
    have h2 := Cluster.max_zero_sub_max_neg_zero (T.skewAdjacency (T.side f₁ k₁) j)
    linear_combination -hij - T.skewAdjacency (T.side f₁ k₁) j * h1 +
      T.skewAdjacency i (T.side f₁ k₁) * h2

/-- Without self-folded triangles the two monomials of the exchange relation at a diagonal are
the products of the two pairs of opposite sides of its square. -/
theorem prod_pow_toNat_skewAdjacency
    (hside : T'.side = Surface.flipSide T.side f₁ k₁ f₂ k₂)
    (hT : ∀ f i, T.side f i ≠ T.side f (i + 1)) (hT' : ∀ f i, T'.side f i ≠ T'.side f (i + 1))
    (y : E → ℝ) :
    (∏ e, y e ^ (T.skewAdjacency e (T.side f₁ k₁)).toNat =
        y (T.side f₁ (k₁ + 2)) * y (T.side f₂ (k₂ + 2))) ∧
      ∏ e, y e ^ (-T.skewAdjacency e (T.side f₁ k₁)).toNat =
        y (T.side f₁ (k₁ + 1)) * y (T.side f₂ (k₂ + 1)) := by
  have hab := hT f₁ (k₁ + 1)
  have hcd := hT f₂ (k₂ + 1)
  have hbc := hT' f₁ (k₁ + 1)
  have hda := hT' f₂ (k₂ + 1)
  simp only [hside, Surface.fin_three_add_one_add_one,
    Surface.flipSide_fst_add_one T.side f₁ k₁ f₂ k₂ hne,
    Surface.flipSide_fst_add_two T.side f₁ k₁ f₂ k₂ hne,
    Surface.flipSide_snd_add_one T.side f₁ k₁ f₂ k₂ hne,
    Surface.flipSide_snd_add_two T.side f₁ k₁ f₂ k₂ hne] at hab hcd hbc hda
  set a := T.side f₁ (k₁ + 1)
  set b := T.side f₁ (k₁ + 2)
  set c := T.side f₂ (k₂ + 1)
  set d := T.side f₂ (k₂ + 2)
  have hmono : ∀ p q : E, (∏ e, y e ^ ((if p = e then 1 else 0) + if q = e then 1 else 0)) =
      y p * y q := fun p q => by
    rw [prod_congr rfl fun e _ => pow_add (y e) _ _, prod_mul_distrib]
    simp [pow_ite]
  rw [← hmono b d, ← hmono a c]
  constructor <;> refine prod_congr rfl fun e _ => congrArg (y e ^ ·) ?_ <;>
    rw [skewAdjacency_apply_diag hne he] <;> split_ifs <;> subst_vars <;>
    first | rfl | (exfalso; tauto)

end NoFolded

end Teichmuller
