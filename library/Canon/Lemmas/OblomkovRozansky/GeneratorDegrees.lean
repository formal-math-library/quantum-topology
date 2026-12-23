/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.OblomkovRozansky.Generators
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The degrees in `t` of the differentials of a Koszul stabilisation

The scaling `μ` multiplies the matrices `Y_k` by `μ²` and fixes the other coordinates of `𝒳_ℓ`,
so no regular function other than zero has negative degree in `t`. The equations of the unit and
of the crossings give generators of degree `1` in `t`. Hence in a stabilisation of such a Koszul
complex the component of form degree `|T|` from `θ^A` to `θ^A'` vanishes unless
`|A'| + 1 ≥ |A| + |T|`.

## Main results

* `OblomkovRozansky.eq_zero_of_negative_scaling`: no functions of negative degree.
* `OblomkovRozansky.correction_eq_zero_of_degrees`: the corrections that vanish.
* `OblomkovRozansky.IsKoszulStabilisation.exists_basis_degrees`: the bound on the components.
-/

noncomputable section

open Matrix MatrixFactorization Polynomial

namespace OblomkovRozansky

variable {n ℓ : ℕ}

/-- The element `μ` of `T_sc`. -/
def scalingElement (n ℓ : ℕ) (μ : ℂˣ) : StrongGroup (GL (Fin n) ℂ) n ℓ :=
  (1, 1, 1, μ)

/-- The point with every `Y_k` multiplied by `t`. -/
def scaleY (t : ℂ) (z : ConfigPoint n ℓ) : ConfigPoint n ℓ where
  X := z.X
  g := z.g
  Y k := t • z.Y k
  Y_strict k i j h := by simp [z.Y_strict k i j h]

theorem scalingElement_smul (μ : ℂˣ) (z : ConfigPoint n ℓ) :
    strongIncl (GL (Fin n) ℂ) n ℓ (scalingElement n ℓ μ) • z = scaleY ((μ : ℂ) ^ 2) z := by
  ext1 <;> [skip; funext k; funext k] <;>
    simp [smul_X, smul_g, smul_Y, scaleY, scalingElement, strongIncl]

/-- A regular function is polynomial in the scaling of the `Y_k`. -/
theorem exists_polynomial_scaleY {a : ConfigPoint n ℓ → ℂ} (ha : a ∈ configRing n ℓ)
    (z : ConfigPoint n ℓ) : ∃ p : ℂ[X], ∀ t, a (scaleY t z) = p.eval t := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨q, rfl⟩ | ⟨q, rfl⟩) | ⟨k, rfl⟩) | ⟨q, rfl⟩
    · exact ⟨C (z.X q.1 q.2), fun t => by simp [scaleY]⟩
    · exact ⟨C ((z.g q.1).val q.2.1 q.2.2), fun t => by simp [scaleY]⟩
    · exact ⟨C ((z.g k).val.det)⁻¹, fun t => by simp [scaleY]⟩
    · exact ⟨C (z.Y q.1 q.2.1 q.2.2) * X, fun t => by
        simp only [scaleY, eval_mul, eval_C, eval_X, Matrix.smul_apply, smul_eq_mul]
        ring⟩
  | algebraMap c => exact ⟨C c, fun t => by simp [Pi.algebraMap_apply]⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p + q, fun t => by simp [hp, hq]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p * q, fun t => by simp [hp, hq]⟩

/-- A regular function of negative degree in `t` is zero. -/
theorem eq_zero_of_negative_scaling {a : ConfigPoint n ℓ → ℂ} (ha : a ∈ configRing n ℓ) {k : ℕ}
    (hk : k ≠ 0) (z : ConfigPoint n ℓ)
    (h : ∀ μ : ℂˣ, a (strongIncl (GL (Fin n) ℂ) n ℓ (scalingElement n ℓ μ) • z) * (μ : ℂ) ^ k =
      a z) : a z = 0 := by
  obtain ⟨p, hp⟩ := exists_polynomial_scaleY ha z
  have hpz : p.comp (X ^ 2) * X ^ k = C (a z) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (s := {x : ℂ | x ≠ 0}) ?_ ?_)
    · intro x hx
      have := h (Units.mk0 x hx)
      rw [scalingElement_smul, hp] at this
      simpa [eval_comp] using this
    · exact (Set.finite_singleton (0 : ℂ)).infinite_compl
  simpa [zero_pow hk, eval_comp] using (congrArg (Polynomial.eval 0) hpz).symm

variable {ι : Type} [LinearOrder ι]
  {F : (configurationSpace n ℓ).Point → ℂ}

omit [LinearOrder ι] in
/-- In a basis with generators of degree `1` in `t` the component of form degree `|T|` from
`θ^A` to `θ^A'` vanishes when `|A'| + 1 < |A| + |T|`. -/
theorem diff_eq_zero_of_degrees {X : MixedFactorization (configurationSpace n ℓ) F}
    {χ : ι → StrongGroup (GL (Fin n) ℂ) n ℓ → ℂˣ} {χ₀ : StrongGroup (GL (Fin n) ℂ) n ℓ → ℂˣ}
    {e : Module.Basis (Finset ι) ℂ X.carrier}
    (he : ∀ s A, X.rep (strongIncl (GL (Fin n) ℂ) n ℓ s) (e A) =
      ((χ₀ s * ∏ a ∈ A, χ a s : ℂˣ) : ℂ) • e A)
    (hχ : ∀ a μ, χ a (scalingElement n ℓ μ) = μ) (T : Finset (Root n ℓ))
    (z : (configurationSpace n ℓ).Point) {A A' : Finset ι}
    (hlt : A'.card + 1 < A.card + T.card) : e.repr (X.diff T z (e A)) A' = 0 := by
  have hreg : (fun z => e.repr (X.diff T z (e A)) A') ∈ configRing n ℓ :=
    regularMaps_complex.1 (linearMap_comp_mem_regularMaps
      ((Finsupp.lapply A').comp e.repr.toLinearMap) (X.homogeneous.regular T (e A)))
  refine eq_zero_of_negative_scaling hreg
    (show A.card + T.card - (A'.card + 1) ≠ 0 by omega) z fun μ => ?_
  set s := scalingElement n ℓ μ
  have hmon : ((monomialWeight (GL (Fin n) ℂ) T s : ℂˣ) : ℂ) = ((μ : ℂ) ^ T.card)⁻¹ := by
    simp [monomialWeight, MonoidHom.finsetProd_apply, rootWeight, s, scalingElement]
  have h := X.homogeneous.equivariant s T z (e A)
  rw [he, map_smul] at h
  have hrepr := congrArg (fun v => e.repr v A') h
  have hprod : ∀ B : Finset ι, ∏ a ∈ B, χ a s = μ ^ B.card := fun B =>
    (Finset.prod_congr rfl fun a _ => hχ a μ).trans (Finset.prod_const μ)
  have hρ : ∀ v, e.repr (X.rep (strongIncl (GL (Fin n) ℂ) n ℓ s) v) A' =
      ((χ₀ s * ∏ a ∈ A', χ a s : ℂˣ) : ℂ) * e.repr v A' := LinearMap.congr_fun (f :=
    ((Finsupp.lapply A').comp e.repr.toLinearMap).comp (X.rep (strongIncl (GL (Fin n) ℂ) n ℓ s)))
    (g := ((χ₀ s * ∏ a ∈ A', χ a s : ℂˣ) : ℂ) • (Finsupp.lapply A').comp e.repr.toLinearMap)
    (e.ext fun B => by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, Finsupp.lapply_apply,
        LinearEquiv.coe_coe, he, map_smul, smul_eq_mul, e.repr_self]
      rcases eq_or_ne B A' with rfl | hB
      · rfl
      · simp [Finsupp.single_eq_of_ne hB.symm])
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, hρ, hmon, hprod, zpow_one, Units.val_mul,
    Units.val_pow_eq_pow_val] at hrepr
  have hs : s.2.2.2 = μ := rfl
  rw [hs] at hrepr
  have hμ : (μ : ℂ) ≠ 0 := μ.ne_zero
  have hexp : (μ : ℂ) ^ (A.card + T.card - (A'.card + 1)) * (μ : ℂ) ^ (A'.card + 1) =
      (μ : ℂ) ^ A.card * (μ : ℂ) ^ T.card := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  field_simp at hrepr
  refine mul_right_cancel₀ (pow_ne_zero (A'.card + 1) hμ) ?_
  rw [mul_assoc, hexp]
  rw [pow_succ]
  refine (mul_left_comm _ _ _).trans ((mul_assoc _ _ _).symm.trans (hrepr.trans ?_))
  exact (mul_comm _ _).trans (congrArg _ (mul_comm _ _))

omit [LinearOrder ι] in
/-- In such a basis no correction lowers the degree or ends at the bottom.  A correction from the
bottom to itself would multiply it by a number, while the corrections raise a finite filtration. -/
theorem correction_eq_zero_of_degrees {X : MixedFactorization (configurationSpace n ℓ) F}
    {χ : ι → StrongGroup (GL (Fin n) ℂ) n ℓ → ℂˣ} {χ₀ : StrongGroup (GL (Fin n) ℂ) n ℓ → ℂˣ}
    {e : Module.Basis (Finset ι) ℂ X.carrier}
    (he : ∀ s A, X.rep (strongIncl (GL (Fin n) ℂ) n ℓ s) (e A) =
      ((χ₀ s * ∏ a ∈ A, χ a s : ℂˣ) : ℂ) • e A)
    (hχ : ∀ a μ, χ a (scalingElement n ℓ μ) = μ) {T : Finset (Root n ℓ)} (hT : T ≠ ∅)
    (z : (configurationSpace n ℓ).Point) (A A' : Finset ι) (hA : A'.card < A.card ∨ A' = ∅) :
    e.repr (X.diff T z (e A)) A' = 0 := by
  have hT0 := (Finset.nonempty_iff_ne_empty.2 hT).card_pos
  have h0 : ∀ A : Finset ι, A ≠ ∅ → e.repr (X.diff T z (e A)) ∅ = 0 := fun A hA => by
    have := (Finset.nonempty_iff_ne_empty.2 hA).card_pos
    exact diff_eq_zero_of_degrees he hχ T z (by rw [Finset.card_empty]; omega)
  rcases hA with hA | rfl
  · exact diff_eq_zero_of_degrees he hχ T z (by omega)
  obtain rfl | hA := eq_or_ne A ∅
  · set c := e.repr (X.diff T z (e ∅)) ∅ with hc
    have hmul : ∀ v, e.repr (X.diff T z v) ∅ = c * e.repr v ∅ := LinearMap.congr_fun
      (f := e.coord ∅ ∘ₗ X.diff T z) (g := c • e.coord ∅) (e.ext fun A => by
        rcases eq_or_ne A ∅ with rfl | hA
        · simp [hc]
        · simp [h0 A hA, hA])
    obtain ⟨N, Φ, hΦ, hN, -, -, -, hD⟩ := X.filtered
    have hpow : ∀ k : ℕ, (X.diff T z ^ k) (e ∅) ∈ Φ k ∧
        e.repr ((X.diff T z ^ k) (e ∅)) ∅ = c ^ k := fun k => by
      induction k with
      | zero => simp [hΦ]
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, hmul, ih.2, pow_succ']
        exact ⟨hD T hT z k _ ih.1, rfl⟩
    obtain ⟨h, h'⟩ := hpow N
    rw [hN, Submodule.mem_bot] at h
    rw [h, map_zero, Finsupp.zero_apply] at h'
    exact eq_zero_of_pow_eq_zero h'.symm
  · exact h0 A hA

/-- In a stabilisation whose equations have generators of degree `1` in `t`, the component of
form degree `|T|` from `θ^A` to `θ^A'` vanishes when `|A'| + 1 < |A| + |T|`. -/
theorem IsKoszulStabilisation.exists_basis_degrees {row : ι → (configurationSpace n ℓ).Point → ℂ}
    {χ : ι → StrongGroup (GL (Fin n) ℂ) n ℓ → ℂˣ}
    {χ₀ : StrongGroup (GL (Fin n) ℂ) n ℓ → ℂˣ} {p₀ : ℕ}
    {X : MixedFactorization (configurationSpace n ℓ) F}
    (hX : IsKoszulStabilisation row χ χ₀ p₀ X)
    (hχ : ∀ a μ, χ a (scalingElement n ℓ μ) = μ) :
    ∃ e : Module.Basis (Finset ι) ℂ X.carrier,
      (∀ s A, X.rep (strongIncl (GL (Fin n) ℂ) n ℓ s) (e A) =
        ((χ₀ s * ∏ a ∈ A, χ a s : ℂˣ) : ℂ) • e A) ∧
      (∀ A, X.sign (e A) = (-1 : ℂ) ^ (p₀ + A.card) • e A) ∧
      (∀ z A A', A'.card < A.card → e.repr (X.diff ∅ z (e A)) A' = koszulCoeff row z A A') ∧
      (∀ T, T ≠ ∅ → ∀ z A, e.repr (X.diff T z (e A)) ∅ = 0) ∧
      ∀ T z A A', A'.card + 1 < A.card + T.card → e.repr (X.diff T z (e A)) A' = 0 := by
  obtain ⟨e, he, hsign, hlow, hbot⟩ := hX
  exact ⟨e, he, hsign, hlow, fun T hT z A => hbot T hT z A ∅ (Or.inr rfl),
    fun T z A A' => diff_eq_zero_of_degrees he hχ T z⟩

/-- The generators of the equations of the unit have degree `1` in `t`. -/
theorem unitRowWeight_scalingElement (a : Root n 2) (μ : ℂˣ) :
    unitRowWeight a (scalingElement n 2 μ) = μ := by
  simp [unitRowWeight, scalingElement]

/-- The generators of the equations of a crossing have degree `1` in `t`. -/
theorem crossingRowWeight_scalingElement (i : Fin (n - 1)) (a : Root n 2) (μ : ℂˣ) :
    crossingRowWeight i a (scalingElement n 2 μ) = μ := by
  simp [crossingRowWeight, unitRowWeight, scalingElement]

end OblomkovRozansky
