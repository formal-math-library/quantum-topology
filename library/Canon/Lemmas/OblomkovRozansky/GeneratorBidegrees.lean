/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.GeneratorDegrees
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The bidegrees of the differentials of a Koszul stabilisation

The torus `T_sc` multiplies `X` by `λ⁻²` and every `Y_k` by `λ² μ²`. A regular function that is an
eigenfunction of `T_sc` of weight `λ^(2 d) μ^m` is therefore either zero or homogeneous of degree
`b` in `X` and `a` in the `Y_k`, where `m = 2 a` and `b + d = a`. For a stabilisation whose
generators have weight `μ`, times `λ²` for the equations that are linear in `X`, this gives the
bidegree of each component of the differential and of the corrections.

## Main results

* `OblomkovRozansky.eq_zero_or_bihomogeneous`: eigenfunctions of `T_sc`.
* `OblomkovRozansky.diff_component_bidegree`: the components of the differentials.
* `OblomkovRozansky.unitRowWeight_scalingPair`, `OblomkovRozansky.crossingRowWeight_scalingPair`:
  the weights of the generators of the unit and of the crossings.
-/

noncomputable section

open Matrix MatrixFactorization Polynomial

namespace OblomkovRozansky

variable {n ℓ : ℕ}

/-- The element `(λ, μ)` of `T_sc`. -/
def scalingPair (n ℓ : ℕ) (l μ : ℂˣ) : StrongGroup (GL (Fin n) ℂ) n ℓ :=
  (1, 1, l, μ)

/-- The point with `X` multiplied by `t`. -/
def scaleX (t : ℂ) (z : ConfigPoint n ℓ) : ConfigPoint n ℓ where
  X := t • z.X
  g := z.g
  Y := z.Y
  Y_strict := z.Y_strict

theorem scaleX_one (z : ConfigPoint n ℓ) : scaleX 1 z = z :=
  ConfigPoint.ext (one_smul ℂ z.X) rfl rfl

theorem scaleY_one (z : ConfigPoint n ℓ) : scaleY 1 z = z :=
  ConfigPoint.ext rfl rfl (funext fun k => one_smul ℂ (z.Y k))

theorem scalingPair_smul (l μ : ℂˣ) (z : ConfigPoint n ℓ) :
    strongIncl (GL (Fin n) ℂ) n ℓ (scalingPair n ℓ l μ) • z =
      scaleX ((l : ℂ)⁻¹ ^ 2) (scaleY ((l : ℂ) ^ 2 * (μ : ℂ) ^ 2) z) := by
  ext1 <;> [skip; funext k; funext k] <;>
    simp [smul_X, smul_g, smul_Y, scaleX, scaleY, scalingPair, strongIncl]

/-- A regular function is polynomial in the scaling of `X`. -/
theorem exists_polynomial_scaleX {f : ConfigPoint n ℓ → ℂ} (hf : f ∈ configRing n ℓ)
    (z : ConfigPoint n ℓ) : ∃ p : ℂ[X], ∀ t, f (scaleX t z) = p.eval t := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨q, rfl⟩ | ⟨q, rfl⟩) | ⟨k, rfl⟩) | ⟨q, rfl⟩
    · exact ⟨C (z.X q.1 q.2) * X, fun t => by
        simp only [scaleX, eval_mul, eval_C, eval_X, Matrix.smul_apply, smul_eq_mul]
        ring⟩
    · exact ⟨C ((z.g q.1).val q.2.1 q.2.2), fun t => by simp [scaleX]⟩
    · exact ⟨C ((z.g k).val.det)⁻¹, fun t => by simp [scaleX]⟩
    · exact ⟨C (z.Y q.1 q.2.1 q.2.2), fun t => by simp [scaleX]⟩
  | algebraMap c => exact ⟨C c, fun t => by simp [Pi.algebraMap_apply]⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p + q, fun t => by simp [hp, hq]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p * q, fun t => by simp [hp, hq]⟩

/-- A polynomial that agrees with `t ^ b * c` away from zero agrees with it everywhere. -/
private theorem eval_eq_pow_mul {φ : ℂ → ℂ} {c : ℂ} {b : ℕ} (hφ : ∃ p : ℂ[X], ∀ t, φ t = p.eval t)
    (h : ∀ t ≠ 0, φ t = t ^ b * c) (t : ℂ) : φ t = t ^ b * c := by
  obtain ⟨p, hp⟩ := hφ
  have hp' : p = X ^ b * C c := Polynomial.eq_of_infinite_eval_eq _ _
    (Set.Infinite.mono (s := {x : ℂ | x ≠ 0}) (fun x hx => by
      simp only [Set.mem_ofPred_eq, eval_mul, eval_pow, eval_X, eval_C]
      rw [← hp, h x hx]) (Set.finite_singleton (0 : ℂ)).infinite_compl)
  rw [hp t, hp', eval_mul, eval_pow, eval_X, eval_C]

/-- A polynomial that agrees with a negative power times `c` away from zero has `c = 0`. -/
private theorem eq_zero_of_zpow_neg {φ : ℂ → ℂ} {c : ℂ} {k : ℤ} (hk : k < 0)
    (hφ : ∃ p : ℂ[X], ∀ t, φ t = p.eval t) (h : ∀ t ≠ 0, φ t = t ^ k * c) : c = 0 := by
  obtain ⟨j, hj⟩ := Int.eq_negSucc_of_lt_zero hk
  obtain ⟨p, hp⟩ := hφ
  have h0 := eval_eq_pow_mul (φ := fun t => (p * X ^ (j + 1)).eval t) (b := 0) (c := c)
    ⟨_, fun _ => rfl⟩ (fun t ht => by
      simp only [eval_mul, eval_pow, eval_X, ← hp, h t ht, hj, zpow_negSucc, pow_zero, one_mul]
      field_simp) 0
  simpa using h0.symm

/-- An eigenfunction of `T_sc` of weight `λ^(2 d) μ^m` is zero, or it is homogeneous of some
degree `b` in `X` and `a` in the `Y_k` with `m = 2 a` and `b + d = a`. -/
theorem eq_zero_or_bihomogeneous {f : ConfigPoint n ℓ → ℂ} (hf : f ∈ configRing n ℓ) {m d : ℤ}
    (h : ∀ (l μ : ℂˣ) z, f (strongIncl (GL (Fin n) ℂ) n ℓ (scalingPair n ℓ l μ) • z) =
      (l : ℂ) ^ (2 * d) * (μ : ℂ) ^ m * f z) :
    (∀ z, f z = 0) ∨ ∃ a b : ℕ, m = 2 * (a : ℤ) ∧ (b : ℤ) + d = a ∧
      ∀ u v z, f (scaleX u (scaleY v z)) = u ^ b * v ^ a * f z := by
  rcases Int.even_or_odd m with ⟨a, rfl⟩ | hodd
  swap
  · refine Or.inl fun z => ?_
    have h1 := h 1 (-1) z
    rw [scalingPair_smul] at h1
    simp [scaleX_one, scaleY_one, hodd.neg_one_zpow] at h1
    linear_combination h1 / 2
  have key : ∀ u v, u ≠ 0 → v ≠ 0 → ∀ z,
      f (scaleX u (scaleY v z)) = u ^ (a - d) * v ^ a * f z := fun u v hu hv z => by
    obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq u⁻¹ (by norm_num : 0 < 2)
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (u * v) (by norm_num : 0 < 2)
    have hl0 : l ≠ 0 := fun h0 => inv_ne_zero hu (hl ▸ by simp [h0])
    have hμ0 : μ ≠ 0 := by rintro rfl; simp [hu, hv] at hμ
    have h' := h (Units.mk0 l hl0) (Units.mk0 μ hμ0) z
    have e₁ : l⁻¹ ^ 2 = u := by rw [inv_pow, hl, inv_inv]
    have e₂ : l ^ 2 * μ ^ 2 = v := by rw [hl, hμ, inv_mul_cancel_left₀ hu]
    rw [scalingPair_smul, Units.val_mk0, Units.val_mk0, e₁, e₂] at h'
    rw [h', zpow_mul, zpow_ofNat, hl, ← two_mul, zpow_mul, zpow_ofNat, hμ, mul_zpow, inv_zpow',
      sub_eq_add_neg, zpow_add₀ hu]
    ring
  rcases lt_or_ge a 0 with ha | ha
  · refine Or.inl fun z => eq_zero_of_zpow_neg ha (exists_polynomial_scaleY hf z) fun v hv => ?_
    simpa [scaleX_one] using key 1 v one_ne_zero hv z
  rcases lt_or_ge (a - d) 0 with hb | hb
  · refine Or.inl fun z => eq_zero_of_zpow_neg hb (exists_polynomial_scaleX hf z) fun u hu => ?_
    simpa [scaleY_one] using key u 1 hu one_ne_zero z
  lift a to ℕ using ha
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le hb
  refine Or.inr ⟨a, b, (two_mul _).symm, by omega, fun u v z => ?_⟩
  have hu : ∀ v ≠ 0, ∀ u, f (scaleX u (scaleY v z)) = u ^ b * (v ^ a * f z) := fun v hv =>
    eval_eq_pow_mul (exists_polynomial_scaleX hf _) fun u hu => by
      simpa [hb, mul_assoc] using key u v hu hv z
  rw [mul_comm (u ^ b), mul_assoc]
  exact eval_eq_pow_mul (φ := fun v => f (scaleX u (scaleY v z)))
    (exists_polynomial_scaleY hf (scaleX u z)) (fun v hv => (hu v hv u).trans (by ring)) v

variable {F : (configurationSpace n ℓ).Point → ℂ} {ι : Type} [LinearOrder ι]

/-- In a basis of eigenvectors with characters `χ₀ ∏ χ`, where each `χ a` has weight `μ`, times
`λ²` for `a ∈ Xs`, the component of form degree `|T|` from `θ^A` to `θ^A'` is zero or homogeneous
of degree `b` in `X` and `a` in the `Y_k`, with `2 a = |A'| + 1 - |A| - |T|` and `b` the
difference of `a` and `|A' ∩ Xs| - |A ∩ Xs|`. -/
theorem diff_component_bidegree {χ : ι → StrongGroup (GL (Fin n) ℂ) n ℓ → ℂˣ}
    {χ₀ : StrongGroup (GL (Fin n) ℂ) n ℓ → ℂˣ} {Xs : Finset ι}
    {X : MixedFactorization (configurationSpace n ℓ) F}
    (e : Module.Basis (Finset ι) ℂ X.carrier)
    (he : ∀ s A, X.rep (strongIncl (GL (Fin n) ℂ) n ℓ s) (e A) =
      ((χ₀ s * ∏ a ∈ A, χ a s : ℂˣ) : ℂ) • e A)
    (hχ : ∀ a l μ, χ a (scalingPair n ℓ l μ) = (if a ∈ Xs then l ^ 2 else 1) * μ)
    (T : Finset (Root n ℓ)) (A A' : Finset ι) :
    (∀ z, e.repr (X.diff T z (e A)) A' = 0) ∨
      ∃ a b : ℕ, 2 * a + A.card + T.card = A'.card + 1 ∧
        b + (A' ∩ Xs).card = a + (A ∩ Xs).card ∧
        ∀ u v z, e.repr (X.diff T (scaleX u (scaleY v z)) (e A)) A' =
          u ^ b * v ^ a * e.repr (X.diff T z (e A)) A' := by
  have hreg : (fun z => e.repr (X.diff T z (e A)) A') ∈ configRing n ℓ :=
    regularMaps_complex.1 (linearMap_comp_mem_regularMaps
      ((Finsupp.lapply A').comp e.repr.toLinearMap) (X.homogeneous.regular T (e A)))
  refine (eq_zero_or_bihomogeneous (m := (A'.card : ℤ) + 1 - A.card - T.card)
    (d := ((A' ∩ Xs).card : ℤ) - (A ∩ Xs).card) hreg fun l μ z => ?_).imp_right
      fun ⟨a, b, ha, hb, hhom⟩ => ⟨a, b, by omega, by omega, hhom⟩
  set s := scalingPair n ℓ l μ with hs
  have hμs : s.2.2.2 = μ := rfl
  have hmon : ((monomialWeight (GL (Fin n) ℂ) T s : ℂˣ) : ℂ) = ((μ : ℂ) ^ T.card)⁻¹ := by
    simp [monomialWeight, MonoidHom.finsetProd_apply, rootWeight, hs, scalingPair]
  have hprod : ∀ B : Finset ι, ∏ a ∈ B, χ a s = (l ^ 2) ^ (B ∩ Xs).card * μ ^ B.card := fun B => by
    rw [hs, Finset.prod_congr rfl fun a _ => hχ a l μ, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_ite_mem, Finset.prod_const]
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
  have h := X.homogeneous.equivariant s T z (e A)
  rw [he, map_smul] at h
  have hrepr := congrArg (fun v => e.repr v A') h
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, hρ, hmon, hprod, zpow_one, Units.val_mul,
    Units.val_pow_eq_pow_val, hμs] at hrepr
  have hl : (l : ℂ) ≠ 0 := l.ne_zero
  have hμ : (μ : ℂ) ≠ 0 := μ.ne_zero
  suffices ∀ x y : ℂ, ((l : ℂ) ^ 2) ^ (A ∩ Xs).card * (μ : ℂ) ^ A.card * x * (μ : ℂ) ^ T.card =
      (μ : ℂ) * ((l : ℂ) ^ 2) ^ (A' ∩ Xs).card * (μ : ℂ) ^ A'.card * y →
      x = (l : ℂ) ^ (2 * (((A' ∩ Xs).card : ℤ) - (A ∩ Xs).card)) *
        (μ : ℂ) ^ ((A'.card : ℤ) + 1 - A.card - T.card) * y by
    field_simp at hrepr
    exact this _ _ hrepr
  intro x y hxy
  rw [mul_sub, zpow_sub₀ hl, zpow_sub₀ hμ, zpow_sub₀ hμ, zpow_add₀ hμ, zpow_mul, zpow_mul]
  simp only [zpow_natCast, zpow_ofNat]
  field_simp
  linear_combination hxy

/-- The generators of the equations of the unit have weight `μ`, times `λ²` for those of the
entries of `X̃`. -/
theorem unitRowWeight_scalingPair (a : Root n 2) (l μ : ℂˣ) :
    unitRowWeight a (scalingPair n 2 l μ) =
      (if a ∈ Finset.univ.filter (fun a : Root n 2 => a.copy = 0) then l ^ 2 else 1) * μ := by
  by_cases h : a.copy = 0 <;> simp [unitRowWeight, scalingPair, h, mul_comm]

/-- The generators of the equations of a crossing have weight `μ`, times `λ²` for those linear in
`X`: the entries of `X̃` and the replaced equation. -/
theorem crossingRowWeight_scalingPair (i : Fin (n - 1)) (a : Root n 2) (l μ : ℂˣ) :
    crossingRowWeight i a (scalingPair n 2 l μ) =
      (if a ∈ Finset.univ.filter (fun a : Root n 2 => a.copy = 0 ∨ a = crossingRoot i)
        then l ^ 2 else 1) * μ := by
  by_cases h : a = crossingRoot i
  · simp [crossingRowWeight, scalingPair, h, mul_comm]
  · by_cases h' : a.copy = 0 <;>
      simp [crossingRowWeight, unitRowWeight, scalingPair, h, h', mul_comm]

end OblomkovRozansky
