/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.LieDifferential
import Canon.Lemmas.StatementNotions.OblomkovRozansky.MatrixStabilisation

/-!
# The changes of generators of a Koszul matrix along the unipotent radicals

The unipotent radicals fix the generators of the carrier of the factorization of a Koszul matrix.
As the total operator squares to the potential, the corrections with one form make the differential
invariant.  For the matrix on dual generators their linear changes of the generators therefore
express the derivative of each equation along a root by the equations: `δ a_k = ∑ c_kj a_j`.

## Main results

* `OblomkovRozansky.IsKoszulMatrixFactorization.rep_rootSubgroup`: the radicals fix the carrier.
* `OblomkovRozansky.IsKoszulMatrixFactorization.exists_changes`: the changes and their equation.
-/

noncomputable section

open MatrixFactorization

/-- The corrections with one form express the derivatives of the contracted column by this column,
as far as they do not end at the bottom. -/
theorem OblomkovRozansky.lie_row_add {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ}
    {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} {X : MixedFactorization S F} {ι : Type}
    [Fintype ι] [LinearOrder ι] {a b : ι → S.Point → ℂ} {p₀ : ℕ}
    {e : Module.Basis (Finset ι) ℂ X.carrier} (hfix : ∀ q t v, X.rep (rootSubgroup q t) v = v)
    (hs : ∀ A, X.sign (e A) = (-1 : ℂ) ^ (p₀ + A.card) • e A)
    (hd : ∀ z A A', e.repr (X.diff ∅ z (e A)) A' = koszulCoeff a z A A' + koszulCoeff b z A' A)
    (r : Root n ℓ) (k : ι) (z : S.Point) :
    S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) r (a k) z +
        e.repr (X.diff {r} z (X.diff ∅ z (e {k}))) ∅ =
      ∑ j, e.repr (X.diff {r} z (e {k})) {j} * a j z := by
  let π : X.carrier →ₗ[ℂ] ℂ := e.coord ∅
  have hbot : ∀ z, e.repr (X.diff ∅ z (e {k})) ∅ = a k z := fun z => by
    rw [hd z {k} ∅]
    simp [koszulCoeff, Forms.shuffle]
  have hlie := X.map_lie hfix π (X.homogeneous.regular ∅ (e {k})) r z
  rw [show (fun y => π (X.diff ∅ y (e {k}))) = a k from funext hbot] at hlie
  have hsq : ((-1 : ℂ) ^ p₀) * (-1) ^ p₀ = 1 := by rw [← mul_pow]; simp
  have hsignπ : ∀ w, π (X.sign w) = (-1 : ℂ) ^ p₀ * π w := fun w =>
    LinearMap.congr_fun (f := π ∘ₗ X.sign) (g := ((-1 : ℂ) ^ p₀) • π) (e.ext fun A => by
      rcases eq_or_ne A ∅ with rfl | hA
      · simp [π, hs]
      · simp [π, hs, hA]) w
  have hsignj : ∀ w j, e.coord {j} (X.sign w) = -(-1 : ℂ) ^ p₀ * e.coord {j} w := fun w j =>
    LinearMap.congr_fun (f := e.coord {j} ∘ₗ X.sign) (g := (-(-1 : ℂ) ^ p₀) • e.coord {j})
      (e.ext fun A => by
        rcases eq_or_ne A {j} with rfl | hA
        · simp [hs, pow_succ]
        · simp [hs, hA]) w
  have hπd : ∀ y w, π (X.diff ∅ y w) = ∑ j, e.coord {j} w * a j y := fun y w =>
    (LinearMap.congr_fun (f := π ∘ₗ X.diff ∅ y) (g := ∑ j, a j y • e.coord {j}) (e.ext fun A => by
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        Module.Basis.coord_apply, π, hd y A ∅, e.repr_self, smul_eq_mul]
      simp only [koszulCoeff, Finset.sum_empty, add_zero, Finsupp.single_apply]
      by_cases hA : ∃ j, A = {j}
      · obtain ⟨j, rfl⟩ := hA
        simp [Forms.shuffle]
      · push Not at hA
        rw [Finset.sum_eq_zero fun j hj => if_neg fun e => hA j ?_,
          Finset.sum_eq_zero fun j _ => by simp [hA j]]
        exact (Finset.insert_erase hj).symm.trans (by rw [← e]; rfl)) w).trans
      (by simp [mul_comm])
  have key := congrArg π (X.lie_diff_add hfix r z (e {k}))
  rw [map_add, map_add, map_zero, hlie, hsignπ, hπd] at key
  simp only [hsignj, Module.Basis.coord_apply, π] at key
  rw [Finset.mul_sum, add_left_comm, add_eq_zero_iff_eq_neg] at key
  rw [← neg_eq_iff_eq_neg.2 key, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    linear_combination (e.repr (X.diff {r} z (e {k})) {j} * a j z) * hsq

namespace OblomkovRozansky.IsKoszulMatrixFactorization

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {ι : Type} [Fintype ι] [LinearOrder ι] {a b : ι → S.Point → ℂ}
  {χ : ι → StrongGroup G n ℓ → ℂˣ} {χ₀ : StrongGroup G n ℓ → ℂˣ} {p₀ : ℕ}
  {X : MixedFactorization S F}

/-- An element with trivial diagonals and `T_sc` part acts on the carrier as `1` does. -/
theorem rep_eq_id (h : IsKoszulMatrixFactorization a b χ χ₀ p₀ X) {g : EquivGroup G n ℓ}
    (hg : strongProj G n ℓ g = 1) : X.rep g = LinearMap.id := by
  obtain ⟨-, e, he, -⟩ := h
  refine e.ext fun A => ?_
  have h1 := he 1 A
  rw [map_one, map_one, Module.End.one_apply] at h1
  rw [he g A, hg, LinearMap.id_apply]
  exact h1.symm

/-- The unipotent radicals fix the carrier. -/
theorem rep_rootSubgroup (h : IsKoszulMatrixFactorization a b χ χ₀ p₀ X) (r : Root n ℓ) (t : ℂ)
    (v : X.carrier) : X.rep (rootSubgroup r t) v = v := by
  rw [h.rep_eq_id (strongProj_rootSubgroup r t), LinearMap.id_apply]

/-- The changes of the generators along the roots are the entries of the corrections with one
form between single generators, and they express the derivatives of the equations by the
equations. -/
theorem exists_changes (h : IsKoszulMatrixFactorization a b χ χ₀ p₀ X) :
    ∃ e : Module.Basis (Finset ι) ℂ X.carrier,
      (∀ s A, X.rep (strongIncl G n ℓ s) (e A) = ((χ₀ s * ∏ k ∈ A, χ k s : ℂˣ) : ℂ) • e A) ∧
      (∀ z k, e.repr (X.diff ∅ z (e {k})) ∅ = a k z) ∧
      ∃ c : Root n ℓ → ι → ι → S.Point → ℂ,
        (∀ r z k j, e.repr (X.diff {r} z (e {k})) {j} = c r k j z) ∧
        ∀ r k z, S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) r (a k) z =
          ∑ j, c r k j z * a j z := by
  have hfix := h.rep_rootSubgroup
  obtain ⟨-, e, he, hs, hd, c, hone, -⟩ := h
  have hent : ∀ r z k j, e.repr (X.diff {r} z (e {k})) {j} = c r k j z := fun r z k j => by
    rw [hone r z {k} {j} (by simp)]
    simp [FurtherTheory.derivationCoeff, Forms.shuffle, eq_comm]
  have hbot : ∀ z k, e.repr (X.diff ∅ z (e {k})) ∅ = a k z := fun z k => by
    rw [hd z {k} ∅]
    simp [koszulCoeff, Forms.shuffle]
  refine ⟨e, fun s A => by simpa only [strongProj_strongIncl] using he (strongIncl G n ℓ s) A,
    hbot, c, hent, fun r k z => ?_⟩
  have hπr : ∀ w, e.coord ∅ (X.diff {r} z w) = 0 := fun w =>
    LinearMap.congr_fun (f := e.coord ∅ ∘ₗ X.diff {r} z) (g := 0) (e.ext fun A => by
      simp only [LinearMap.comp_apply, Module.Basis.coord_apply, LinearMap.zero_apply]
      rw [hone r z A ∅ (by simp)]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => if_neg fun h => ?_
      exact Finset.insert_ne_empty i (A.erase j) h.2.symm) w
  rw [← add_zero (S.lie _ _ _ _), ← hπr (X.diff ∅ z (e {k})), Module.Basis.coord_apply,
    lie_row_add hfix hs hd]
  exact Finset.sum_congr rfl fun j _ => by rw [hent]

end OblomkovRozansky.IsKoszulMatrixFactorization
