/-
Annihilators of two operators near finite rank counted against each other.
-/
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Two operators with kernels in each other's annihilators

An operator `1 + K` with `K` near an operator of finite rank has a kernel as large as its cokernel.
Hence when the kernel of one such operator embeds in the annihilator of the range of a second one,
and the kernel of the second in that of the first, every functional killing the range of the first
comes from the kernel of the second.

## Main results

* `FarTopology.InstantonClosed.Cylinder.finrank_ker_eq_of_finiteRange`: finite rank.
* `FarTopology.InstantonClosed.Cylinder.finrank_ker_eq_of_near_finiteRange`: near finite rank.
* `FarTopology.InstantonClosed.Cylinder.exists_eq_of_annihilates`: the counting.
-/

open Module

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

/-- The identity plus a map of finite rank has a kernel as large as its cokernel. -/
theorem finrank_ker_eq_of_finiteRange {V : Type*} [AddCommGroup V] [Module ℝ V] (F : V →ₗ[ℝ] V)
    [FiniteDimensional ℝ F.range] :
    FiniteDimensional ℝ (LinearMap.id + F).ker ∧
      FiniteDimensional ℝ (V ⧸ (LinearMap.id + F).range) ∧
      finrank ℝ (LinearMap.id + F).ker = finrank ℝ (V ⧸ (LinearMap.id + F).range) := by
  set T : V →ₗ[ℝ] V := LinearMap.id + F
  have hT : ∀ x, T x = x + F x := fun x => rfl
  have hW : ∀ x ∈ F.range, T x ∈ F.range := fun x hx => by
    rw [hT]; exact add_mem hx ⟨x, rfl⟩
  set R := T.restrict hW
  have hk : T.ker ≤ F.range := fun x hx => by
    rw [LinearMap.mem_ker, hT, add_eq_zero_iff_eq_neg] at hx
    rw [hx]; exact neg_mem ⟨x, rfl⟩
  let ek : T.ker →ₗ[ℝ] R.ker :=
    { toFun := fun x => ⟨⟨x.1, hk x.2⟩, Subtype.ext x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hek : Function.Bijective ek :=
    ⟨fun x y h => Subtype.ext (congrArg (fun z : R.ker => (z.1 : V)) h), fun y =>
      ⟨⟨y.1.1, congrArg (fun z : F.range => (z : V)) y.2⟩, rfl⟩⟩
  let eq : (F.range ⧸ R.range) →ₗ[ℝ] V ⧸ T.range := R.range.mapQ T.range F.range.subtype (by
    rintro _ ⟨x, rfl⟩
    exact ⟨x.1, rfl⟩)
  have heq : Function.Bijective eq := by
    refine ⟨(injective_iff_map_eq_zero eq).2 fun z hz => ?_, fun z => ?_⟩
    · obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hz
      obtain ⟨x, hx⟩ := hz
      have hxw : x ∈ F.range := by
        rw [show x = (w : V) - F x by rw [← F.range.subtype_apply w, ← hx, hT]; abel]
        exact sub_mem w.2 ⟨x, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨⟨x, hxw⟩, Subtype.ext hx⟩
    · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      refine ⟨Submodule.Quotient.mk ⟨-F x, neg_mem ⟨x, rfl⟩⟩, ?_⟩
      rw [Submodule.mapQ_apply, Submodule.Quotient.eq]
      exact ⟨-x, by rw [hT, map_neg]; show -x + -F x = -F x - x; abel⟩
  let ek' := LinearEquiv.ofBijective ek hek
  let eq' := LinearEquiv.ofBijective eq heq
  refine ⟨ek'.symm.finiteDimensional, eq'.finiteDimensional, ?_⟩
  rw [ek'.finrank_eq, ← eq'.finrank_eq]
  have h₁ := R.range.finrank_quotient_add_finrank
  have h₂ := R.finrank_range_add_finrank_ker
  omega

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- The identity plus a map near finite rank has a kernel as large as its cokernel. -/
theorem finrank_ker_eq_of_near_finiteRange {K F : X →L[ℝ] X}
    (hF : FiniteDimensional ℝ F.toLinearMap.range) (hKF : ‖K - F‖ < 1) :
    FiniteDimensional ℝ (1 + K).toLinearMap.ker ∧
      FiniteDimensional ℝ (X ⧸ (1 + K).toLinearMap.range) ∧
      finrank ℝ (1 + K).toLinearMap.ker = finrank ℝ (X ⧸ (1 + K).toLinearMap.range) := by
  set U := Units.oneSub (-(K - F)) (by rwa [ContinuousLinearMap.opNorm_neg])
  let E : X ≃ₗ[ℝ] X := (ContinuousLinearEquiv.unitsEquiv ℝ X U).toLinearEquiv
  let F' : X →ₗ[ℝ] X := E.symm.toLinearMap ∘ₗ F.toLinearMap
  have : FiniteDimensional ℝ F'.range := by
    rw [LinearMap.range_comp]; infer_instance
  obtain ⟨hker, hcok, hfin⟩ := finrank_ker_eq_of_finiteRange F'
  have hT : (1 + K).toLinearMap = E.toLinearMap ∘ₗ (LinearMap.id + F') := by
    ext x
    have hE : ∀ y, E y = y + (K - F) y := fun y => by
      show (U : X →L[ℝ] X) y = _
      simp [U, Units.val_oneSub]
      abel
    have hr : E (x + E.symm (F x)) = x + K x := by
      rw [map_add, LinearEquiv.apply_symm_apply, hE, sub_apply]; abel
    simpa [F'] using hr.symm
  rw [hT, LinearMap.ker_comp_of_ker_eq_bot _ E.ker, LinearMap.range_comp]
  let eq : (X ⧸ (LinearMap.id + F').range) ≃ₗ[ℝ]
      X ⧸ (LinearMap.id + F').range.map E.toLinearMap := Submodule.Quotient.equiv _ _ E rfl
  exact ⟨hker, eq.finiteDimensional, hfin.trans eq.finrank_eq⟩

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **Counting annihilators.**  If the kernels of `1 + K` and `1 + L` embed in the functionals
killing the range of the other, every functional killing the range of `1 + K` comes from the
kernel of `1 + L`. -/
theorem exists_eq_of_annihilates {K F : X →L[ℝ] X} {L E : Y →L[ℝ] Y}
    (hF : FiniteDimensional ℝ F.toLinearMap.range) (hKF : ‖K - F‖ < 1)
    (hE : FiniteDimensional ℝ E.toLinearMap.range) (hLE : ‖L - E‖ < 1)
    (a : (1 + K).toLinearMap.ker →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (ha : Function.Injective a)
    (haL : ∀ f y, a f ((1 + L) y) = 0)
    (b : (1 + L).toLinearMap.ker →ₗ[ℝ] X →ₗ[ℝ] ℝ) (hb : Function.Injective b)
    (hbK : ∀ h x, b h ((1 + K) x) = 0) {φ : X →ₗ[ℝ] ℝ} (hφ : ∀ x, φ ((1 + K) x) = 0) :
    ∃ h, b h = φ := by
  obtain ⟨hk₁, hc₁, hd₁⟩ := finrank_ker_eq_of_near_finiteRange hF hKF
  obtain ⟨hk₂, hc₂, hd₂⟩ := finrank_ker_eq_of_near_finiteRange hE hLE
  set p := (1 + K).toLinearMap.range
  set q := (1 + L).toLinearMap.range
  let a' := LinearMap.codRestrict q.dualAnnihilator a fun f => by
    rw [Submodule.mem_dualAnnihilator]; rintro _ ⟨y, rfl⟩; exact haL f y
  let b' := LinearMap.codRestrict p.dualAnnihilator b fun h => by
    rw [Submodule.mem_dualAnnihilator]; rintro _ ⟨x, rfl⟩; exact hbK h x
  have : FiniteDimensional ℝ p.dualAnnihilator :=
    p.dualQuotEquivDualAnnihilator.finiteDimensional
  have : FiniteDimensional ℝ q.dualAnnihilator :=
    q.dualQuotEquivDualAnnihilator.finiteDimensional
  have hp : finrank ℝ p.dualAnnihilator = finrank ℝ (1 + K).toLinearMap.ker := by
    rw [← p.dualQuotEquivDualAnnihilator.finrank_eq, Subspace.dual_finrank_eq, hd₁]
  have hq : finrank ℝ q.dualAnnihilator = finrank ℝ (1 + L).toLinearMap.ker := by
    rw [← q.dualQuotEquivDualAnnihilator.finrank_eq, Subspace.dual_finrank_eq, hd₂]
  have hinja : Function.Injective a' := fun x y h => ha (congrArg Subtype.val h)
  have hinjb : Function.Injective b' := fun x y h => hb (congrArg Subtype.val h)
  have h₁ := LinearMap.finrank_le_finrank_of_injective hinja
  have h₂ := LinearMap.finrank_le_finrank_of_injective hinjb
  have heq : finrank ℝ (1 + L).toLinearMap.ker = finrank ℝ p.dualAnnihilator := by omega
  have hle : b.range ≤ p.dualAnnihilator := fun _ ⟨h, hh⟩ => hh ▸ (b' h).2
  exact (Submodule.eq_of_le_of_finrank_eq hle ((LinearMap.finrank_range_of_inj hb).trans heq)).ge
    ((Submodule.mem_dualAnnihilator φ).2 (by rintro _ ⟨x, rfl⟩; exact hφ x))

end FarTopology.InstantonClosed.Cylinder
