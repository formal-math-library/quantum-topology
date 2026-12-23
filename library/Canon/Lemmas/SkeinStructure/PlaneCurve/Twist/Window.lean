/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Truncated
import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# The window of a Weierstrass polynomial

The coordinates below `x ^ L` of the remainders modulo a monic `f ∈ ℂ[[x]][y]` turn stable
subspaces into ideals containing `(f, x ^ L)`.  An ideal of colength `l` that contains `f` contains
`x ^ l`, so these ideals are the subspaces of the window of length `l + 1` in `idealSubspaces`.

## Main definitions

* `SkeinStructure.PlaneCurve.windowIdeal`: the ideal of a stable subspace.

## Main results

* `SkeinStructure.PlaneCurve.X_pow_mem_of_finrank_quotient_le`.
* `SkeinStructure.PlaneCurve.windowIdeal_spec`, `SkeinStructure.PlaneCurve.exists_windowIdeal_eq`.
* `SkeinStructure.PlaneCurve.finrank_map_mulX_add`: `x` kills exactly `n` dimensions.
-/

open Module Polynomial

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {f : Polynomial (PowerSeries ℂ)} {L : ℕ}

/-- The ideal of a stable subspace of the window. -/
def windowIdeal (hf : f.Monic) {W : Submodule ℂ (Fin L × Fin f.natDegree → ℂ)}
    (hx : W ≤ W.comap (mulX L f.natDegree)) (hy : W ≤ W.comap (mulY f L f.natDegree)) :
    Ideal (Polynomial (PowerSeries ℂ)) where
  carrier := {a | toCoord f L a ∈ W}
  add_mem' {a b} ha hb := show toCoord f L (a + b) ∈ W by
    rw [map_add]
    exact W.add_mem ha hb
  zero_mem' := show toCoord f L 0 ∈ W by
    rw [map_zero]
    exact W.zero_mem
  smul_mem' r a ha := toCoord_mul_mem hf hx hy ha r

/-- Membership in the ideal of a window. -/
theorem mem_windowIdeal {hf : f.Monic} {W : Submodule ℂ (Fin L × Fin f.natDegree → ℂ)}
    {hx : W ≤ W.comap (mulX L f.natDegree)} {hy : W ≤ W.comap (mulY f L f.natDegree)}
    {a : Polynomial (PowerSeries ℂ)} : a ∈ windowIdeal hf hx hy ↔ toCoord f L a ∈ W :=
  Iff.rfl

/-- An ideal of colength at most `l` contains `x ^ l`. -/
theorem X_pow_mem_of_finrank_quotient_le {I : Ideal (Polynomial (PowerSeries ℂ))}
    [Module.Finite ℂ (Polynomial (PowerSeries ℂ) ⧸ I)] {l : ℕ}
    (hl : finrank ℂ (Polynomial (PowerSeries ℂ) ⧸ I) ≤ l) : C (PowerSeries.X ^ l) ∈ I := by
  let φ : PowerSeries ℂ →ₐ[ℂ] Polynomial (PowerSeries ℂ) ⧸ I :=
    (Ideal.Quotient.mkₐ ℂ I).comp ((Algebra.ofId _ _).restrictScalars ℂ)
  let T := Algebra.lmul ℂ (Polynomial (PowerSeries ℂ) ⧸ I) (φ PowerSeries.X)
  have hco : ∀ P : Polynomial ℂ, Polynomial.aeval PowerSeries.X P = (P : PowerSeries ℂ) :=
    fun P => by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add, hP, hQ, Polynomial.coe_add]
    | monomial m c =>
      rw [aeval_monomial, ← C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_pow,
        Polynomial.coe_C, Polynomial.coe_X]
      rfl
  have h0 : φ (T.charpoly : PowerSeries ℂ) = 0 := by
    have h := LinearMap.aeval_self_charpoly T
    rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, hco] at h
    exact (mul_one _).symm.trans (LinearMap.congr_fun h 1)
  have hne : (T.charpoly : PowerSeries ℂ) ≠ 0 :=
    mt Polynomial.coe_eq_zero_iff.1 T.charpoly_monic.ne_zero
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (T.charpoly : PowerSeries ℂ).order = k :=
    ⟨_, (ENat.natCast_toNat (mt PowerSeries.order_eq_top.1 hne)).symm⟩
  obtain ⟨hdvd, hcoeff⟩ := PowerSeries.order_eq_nat.1 hk |>.symm
  obtain ⟨g, hg⟩ := PowerSeries.X_pow_dvd_iff.2 (hdvd : ∀ m < k, _)
  have hunit : IsUnit g := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have e := PowerSeries.coeff_X_pow_mul g k 0
    rw [zero_add] at e
    rwa [hg, e] at hcoeff
  have hkl : k ≤ l := by
    refine le_trans ?_ ((LinearMap.charpoly_natDegree T).trans_le hl)
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rwa [← Polynomial.coeff_coe]
  have h1 : C (T.charpoly : PowerSeries ℂ) ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 h0
  obtain ⟨u, rfl⟩ := hunit
  have e : C (PowerSeries.X ^ l) = C (T.charpoly : PowerSeries ℂ) *
      C ((↑u⁻¹ : PowerSeries ℂ) * PowerSeries.X ^ (l - k)) := by
    rw [← map_mul, hg, mul_assoc, ← mul_assoc (u : PowerSeries ℂ), Units.mul_inv, one_mul,
      ← pow_add, Nat.add_sub_cancel' hkl]
  exact e ▸ I.mul_mem_right _ h1

/-- A member of `idealSubspaces` is the window of an ideal of colength `l` containing `f` and
`x ^ l`. -/
theorem windowIdeal_spec (hf : f.Monic) {l : ℕ}
    {W : Submodule ℂ (Fin (l + 1) × Fin f.natDegree → ℂ)} (hW : W ∈ idealSubspaces f l) :
    f ∈ windowIdeal hf hW.1 hW.2.1 ∧ C (PowerSeries.X ^ l) ∈ windowIdeal hf hW.1 hW.2.1 ∧
      Module.Finite ℂ (Polynomial (PowerSeries ℂ) ⧸ windowIdeal hf hW.1 hW.2.1) ∧
      finrank ℂ (Polynomial (PowerSeries ℂ) ⧸ windowIdeal hf hW.1 hW.2.1) = l := by
  let π : Polynomial (PowerSeries ℂ) →ₗ[ℂ] (Fin (l + 1) × Fin f.natDegree → ℂ) ⧸ W :=
    W.mkQ ∘ₗ toCoord f (l + 1)
  have hker : LinearMap.ker π = (windowIdeal hf hW.1 hW.2.1).restrictScalars ℂ := by
    ext a
    simp [π, mem_windowIdeal, Submodule.Quotient.mk_eq_zero]
  let e := (Submodule.quotEquivOfEq _ _ hker).symm ≪≫ₗ
    π.quotKerEquivOfSurjective (W.mkQ_surjective.comp (toCoord_surjective hf))
  let e' := (Submodule.Quotient.restrictScalarsEquiv ℂ (windowIdeal hf hW.1 hW.2.1)).symm ≪≫ₗ e
  have hfin : Module.Finite ℂ (Polynomial (PowerSeries ℂ) ⧸ windowIdeal hf hW.1 hW.2.1) :=
    Module.Finite.equiv e'.symm
  have hrank : finrank ℂ (Polynomial (PowerSeries ℂ) ⧸ windowIdeal hf hW.1 hW.2.1) = l := by
    have h := W.finrank_quotient_add_finrank
    rw [← e'.finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin] at h
    have := hW.2.2
    omega
  refine ⟨?_, X_pow_mem_of_finrank_quotient_le hrank.le, hfin, hrank⟩
  rw [mem_windowIdeal, (toCoord_eq_zero_iff hf f).2 self_mem_truncIdeal]
  exact W.zero_mem

/-- Every ideal of colength `l` containing `f` comes from a member of `idealSubspaces`. -/
theorem exists_windowIdeal_eq (hf : f.Monic) {l : ℕ} {I : Ideal (Polynomial (PowerSeries ℂ))}
    (hfI : f ∈ I) [Module.Finite ℂ (Polynomial (PowerSeries ℂ) ⧸ I)]
    (hl : finrank ℂ (Polynomial (PowerSeries ℂ) ⧸ I) = l) :
    ∃ (W : Submodule ℂ (Fin (l + 1) × Fin f.natDegree → ℂ)) (hW : W ∈ idealSubspaces f l),
      windowIdeal hf hW.1 hW.2.1 = I := by
  let W := (I.restrictScalars ℂ).map (toCoord f (l + 1))
  have hxl : C (PowerSeries.X ^ (l + 1)) ∈ I := by
    rw [pow_succ, map_mul]
    exact I.mul_mem_right _ (X_pow_mem_of_finrank_quotient_le hl.le)
  have hmem : ∀ a, toCoord f (l + 1) a ∈ W ↔ a ∈ I := fun a => by
    refine ⟨fun ⟨b, hb, e⟩ => ?_, fun ha => ⟨a, ha, rfl⟩⟩
    obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1 ((toCoord_eq_iff hf a b).1 e.symm)
    rw [eq_add_of_sub_eq' huv.symm]
    exact I.add_mem hb (I.add_mem (I.mul_mem_left _ hfI) (I.mul_mem_left _ hxl))
  have hx : W ≤ W.comap (mulX (l + 1) f.natDegree) := by
    rintro _ ⟨a, ha, rfl⟩
    rw [Submodule.mem_comap, ← toCoord_C_X_mul, hmem]
    exact I.mul_mem_left _ ha
  have hy : W ≤ W.comap (mulY f (l + 1) f.natDegree) := by
    rintro _ ⟨a, ha, rfl⟩
    rw [Submodule.mem_comap, ← toCoord_X_mul hf, hmem]
    exact I.mul_mem_left _ ha
  let π : Polynomial (PowerSeries ℂ) →ₗ[ℂ] (Fin (l + 1) × Fin f.natDegree → ℂ) ⧸ W :=
    W.mkQ ∘ₗ toCoord f (l + 1)
  have hker : LinearMap.ker π = I.restrictScalars ℂ := by
    ext a
    simp [π, hmem, Submodule.Quotient.mk_eq_zero]
  have hrank : finrank ℂ ((Fin (l + 1) × Fin f.natDegree → ℂ) ⧸ W) = l := by
    refine Eq.trans ?_ hl
    rw [← (Submodule.Quotient.restrictScalarsEquiv ℂ I).finrank_eq,
      ← (Submodule.quotEquivOfEq _ _ hker).finrank_eq,
      (π.quotKerEquivOfSurjective (W.mkQ_surjective.comp (toCoord_surjective hf))).finrank_eq]
  have hW : finrank ℂ W + l = (l + 1) * f.natDegree := by
    have h := W.finrank_quotient_add_finrank
    rw [hrank, finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin] at h
    omega
  exact ⟨W, ⟨hx, hy, hW⟩, Ideal.ext hmem⟩

/-- On an ideal of colength `l` the multiplication by `x` kills exactly `n` dimensions of the
window. -/
theorem finrank_map_mulX_add (hf : f.Monic) {l : ℕ}
    {W : Submodule ℂ (Fin (l + 1) × Fin f.natDegree → ℂ)} (hW : W ∈ idealSubspaces f l) :
    finrank ℂ (W.map (mulX (l + 1) f.natDegree)) + f.natDegree = finrank ℂ W := by
  classical
  have hxl := (windowIdeal_spec hf hW).2.1
  have hker : LinearMap.ker (mulX (l + 1) f.natDegree) ≤ W := fun v hv => by
    obtain ⟨a, rfl⟩ := toCoord_surjective hf v
    rw [LinearMap.mem_ker, ← toCoord_C_X_mul, toCoord_eq_zero_iff hf] at hv
    obtain ⟨b, c, hbc⟩ := Ideal.mem_span_pair.1 hv
    rw [mul_comm b, mul_comm c] at hbc
    replace hbc := hbc.symm
    -- the member is `x ^ l c` up to a multiple of `f`
    have hdiv : C PowerSeries.X * (a %ₘ f - C (PowerSeries.X ^ l) * (c %ₘ f)) = 0 := by
      have h := congrArg (fun p => p %ₘ f) hbc
      simp only [add_modByMonic, ← smul_eq_C_mul, smul_modByMonic,
        (modByMonic_eq_zero_iff_dvd hf).2 (dvd_mul_right f b), zero_add] at h
      rw [mul_sub, ← smul_eq_C_mul, ← mul_assoc, ← map_mul, ← pow_succ', ← smul_eq_C_mul,
        sub_eq_zero, h]
    rw [mul_eq_zero, sub_eq_zero, C_eq_zero] at hdiv
    have hr := hdiv.resolve_left PowerSeries.X_ne_zero
    refine (mem_windowIdeal (hf := hf) (hx := hW.1) (hy := hW.2.1)).1 ?_
    rw [← modByMonic_add_div a f, hr]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hxl)
      (Ideal.mul_mem_right _ _ (windowIdeal_spec hf hW).1)
  let e : LinearMap.ker (mulX (l + 1) f.natDegree) ≃ₗ[ℂ] (Fin f.natDegree → ℂ) :=
    { toFun := fun v i => (v : Fin (l + 1) × Fin f.natDegree → ℂ) (Fin.last l, i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun c => ⟨fun q => if q.1 = Fin.last l then c q.2 else 0, by
        rw [LinearMap.mem_ker]
        funext q
        simp only [mulX, LinearMap.pi_apply]
        split
        · next h =>
          rw [LinearMap.proj_apply, if_neg, Pi.zero_apply]
          intro h'
          have h1 : (q.1 : ℕ) - 1 = l := congrArg Fin.val h'
          have := q.1.isLt
          omega
        · rfl⟩
      left_inv := fun v => by
        ext ⟨j, i⟩
        by_cases hj : j = Fin.last l
        · simp [hj]
        · have hjl : (j : ℕ) < l :=
            lt_of_le_of_ne (Nat.lt_succ_iff.1 j.isLt) fun h => hj (Fin.ext h)
          have h := congrFun (v.2 : mulX (l + 1) f.natDegree (v : _ → ℂ) = 0) (⟨j + 1, by omega⟩, i)
          simp only [mulX, LinearMap.pi_apply] at h
          rw [dif_pos (Nat.succ_pos _), Pi.zero_apply, LinearMap.proj_apply] at h
          simpa [hj] using h.symm
      right_inv := fun c => by
        funext i
        simp }
  let g := (mulX (l + 1) f.natDegree).domRestrict W
  have h1 : LinearMap.ker g = (LinearMap.ker (mulX (l + 1) f.natDegree)).comap W.subtype := rfl
  rw [← g.finrank_range_add_finrank_ker, LinearMap.range_domRestrict, h1,
    (Submodule.comapSubtypeEquivOfLe hker).finrank_eq, e.finrank_eq,
    finrank_fintype_fun_eq_card, Fintype.card_fin]

end SkeinStructure.PlaneCurve

end
