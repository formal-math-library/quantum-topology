/-
The inverse of a Schrödinger operator on the plane with a barrier.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Uniqueness
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The inverse of `P - Δ` on the plane

Let `P` be a nonnegative function on the plane, which need not be bounded, and `b` a positive
function that vanishes at infinity with `P b - Δ b ≥ 1`.  By the maximum principle a function `u`
that vanishes at infinity is bounded by `b` times the supremum of `P u - Δ u`.  The theorem of Hahn
and Banach extends its values to all bounded functions.

## Main results

* `SeibergWitten.PlaneVortex.exists_resolvent_of_barrier`: the inverse.
-/

open Filter InnerProductSpace Laplacian Topology
open scoped ContDiff ENNReal

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {P b u f : ℂ → ℝ}

/-- A function that vanishes at infinity, with its image under `P - Δ`. -/
private def IsDecayingPair (P u f : ℂ → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧ Tendsto u (cocompact ℂ) (𝓝 0) ∧ ∀ z, f z = P z * u z - Δ u z

/-- Sums of solutions are solutions. -/
private theorem IsDecayingPair.add {v g : ℂ → ℝ} (h : IsDecayingPair P u f)
    (h' : IsDecayingPair P v g) : IsDecayingPair P (u + v) (f + g) := by
  obtain ⟨hu, hu0, hf⟩ := h
  obtain ⟨hv, hv0, hg⟩ := h'
  refine ⟨hu.add hv, (add_zero (0 : ℝ)) ▸ hu0.add hv0, fun z => ?_⟩
  rw [hu.contDiffAt.laplacian_add hv.contDiffAt, Pi.add_apply, Pi.add_apply, hf, hg]
  ring

/-- Multiples of solutions are solutions. -/
private theorem IsDecayingPair.smul (h : IsDecayingPair P u f) (t : ℝ) :
    IsDecayingPair P (t • u) (t • f) := by
  obtain ⟨hu, hu0, hf⟩ := h
  refine ⟨contDiff_const.smul hu, (mul_zero t) ▸ hu0.const_mul t, fun z => ?_⟩
  rw [laplacian_smul t hu.contDiffAt, Pi.smul_apply, Pi.smul_apply, hf]
  simp only [smul_eq_mul]
  ring

/-- A barrier bounds the solutions. -/
private theorem IsDecayingPair.le (hP : ∀ z, 0 ≤ P z) (hb : ContDiff ℝ 2 b)
    (hb0 : Tendsto b (cocompact ℂ) (𝓝 0)) (h1 : ∀ z, 1 ≤ P z * b z - Δ b z)
    (h : IsDecayingPair P u f) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ z, f z ≤ M) (z : ℂ) :
    u z ≤ M * b z := by
  obtain ⟨hu, hu0, h⟩ := h
  have hMb : ContDiff ℝ 2 (M • b) := contDiff_const.smul hb
  have h2 := hu0.sub (hb0.const_mul M)
  rw [mul_zero, sub_zero] at h2
  refine sub_nonpos.1 (nonpos_of_laplacian_nonneg (d := u - M • b) (hu.sub hMb) h2
    (fun w hw => ?_) z)
  rw [hu.contDiffAt.laplacian_sub hMb.contDiffAt, laplacian_smul M hb.contDiffAt, smul_eq_mul]
  have h3 := mul_nonneg (hP w) hw.le
  have h4 := mul_le_mul_of_nonneg_left (h1 w) hM
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h3
  linarith [h w, hf w]

/-- **The inverse of `P - Δ`** on the bounded functions of the plane.  Its values are bounded by a
barrier. -/
theorem exists_resolvent_of_barrier (hP : ∀ z, 0 ≤ P z) (hb : ContDiff ℝ 2 b) (hb0 : ∀ z, 0 < b z)
    (hlim : Tendsto b (cocompact ℂ) (𝓝 0)) (h1 : ∀ z, 1 ≤ P z * b z - Δ b z) :
    ∃ T : lp (fun _ : ℂ => ℝ) ∞ →L[ℝ] lp (fun _ : ℂ => ℝ) ∞, ∀ f (u : ℂ → ℝ), ContDiff ℝ 2 u →
      Tendsto u (cocompact ℂ) (𝓝 0) → (∀ z, f z = P z * u z - Δ u z) → ∀ z, b z * T f z = u z := by
  have habs (f : lp (fun _ : ℂ => ℝ) ∞) {u : ℂ → ℝ} (h : IsDecayingPair P u f) (z : ℂ) :
      |u z| ≤ ‖f‖ * b z := by
    have h2 := fun z => abs_le.1 (lp.norm_apply_le_norm (by simp) f z)
    have h3 := (h.smul (-1)).le hP hb hlim h1 (norm_nonneg f) (fun z => by
      simpa using neg_le.1 (h2 z).1) z
    rw [Pi.smul_apply, neg_one_smul] at h3
    exact abs_le'.2 ⟨h.le hP hb hlim h1 (norm_nonneg f) (fun z => (h2 z).2) z, h3⟩
  have h0 {u f : ℂ → ℝ} (h : IsDecayingPair P u f) (hf : ∀ z, f z = 0) (z : ℂ) : u z = 0 :=
    le_antisymm (by simpa using h.le hP hb hlim h1 le_rfl (fun z => (hf z).le) z) (by
      simpa using (h.smul (-1)).le hP hb hlim h1 le_rfl (fun z => by simp [hf z]) z)
  let V : Submodule ℝ (lp (fun _ : ℂ => ℝ) ∞) :=
    { carrier := {f | ∃ u, IsDecayingPair P u f}
      zero_mem' := ⟨0, contDiff_const, tendsto_const_nhds, fun z => by
        rw [show Δ (0 : ℂ → ℝ) z = 0 from congrFun laplacian_const z]
        simp⟩
      add_mem' := fun {f g} ⟨u, hu⟩ ⟨v, hv⟩ => ⟨u + v, hu.add hv⟩
      smul_mem' := fun t f ⟨u, hu⟩ => ⟨t • u, hu.smul t⟩ }
  choose s hs using fun f : V => f.2
  have hs' (f : V) {u : ℂ → ℝ} (h : IsDecayingPair P u f) : s f = u := funext fun z =>
    sub_eq_zero.1 (by
      have h2 := h0 ((hs f).add (h.smul (-1))) (fun z => by simp) z
      simpa [sub_eq_add_neg] using h2)
  have hL (z : ℂ) : ∃ Λ : lp (fun _ : ℂ => ℝ) ∞ →L[ℝ] ℝ, ‖Λ‖ ≤ 1 ∧ ∀ f : V, b z * Λ f = s f z := by
    let L : V →ₗ[ℝ] ℝ :=
      { toFun := fun f => (b z)⁻¹ * s f z
        map_add' := fun f g => by
          rw [hs' (f + g) ((hs f).add (hs g)), Pi.add_apply, mul_add]
        map_smul' := fun t f => by
          rw [hs' (t • f) ((hs f).smul t), Pi.smul_apply, smul_eq_mul, mul_left_comm]
          rfl }
    obtain ⟨Λ, hΛ, hn⟩ := exists_extension_norm_eq V (L.mkContinuous 1 fun f => by
      change |(b z)⁻¹ * s f z| ≤ _
      rw [abs_mul, abs_of_pos (inv_pos.2 (hb0 z)), inv_mul_le_iff₀ (hb0 z), one_mul, mul_comm]
      exact habs f (hs f) z)
    refine ⟨Λ, hn.trans_le (LinearMap.mkContinuous_norm_le _ zero_le_one _), fun f => ?_⟩
    rw [hΛ f]
    exact mul_inv_cancel_left₀ (hb0 z).ne' _
  choose Λ hΛ hΛs using hL
  have hΛ' (f : lp (fun _ : ℂ => ℝ) ∞) (z : ℂ) : ‖Λ z f‖ ≤ 1 * ‖f‖ :=
    (Λ z).le_of_opNorm_le (hΛ z) f
  let T : lp (fun _ : ℂ => ℝ) ∞ →ₗ[ℝ] lp (fun _ : ℂ => ℝ) ∞ :=
    { toFun := fun f => ⟨fun z => Λ z f, memℓp_infty ⟨1 * ‖f‖, by
        rintro _ ⟨z, rfl⟩
        exact hΛ' f z⟩⟩
      map_add' := fun f g => Subtype.ext (funext fun z => map_add (Λ z) f g)
      map_smul' := fun t f => Subtype.ext (funext fun z => map_smul (Λ z) t f) }
  refine ⟨T.mkContinuous 1 fun f => lp.norm_le_of_forall_le (by positivity) (hΛ' f),
    fun f u hu hu0 h z => ?_⟩
  exact (hΛs z ⟨f, u, hu, hu0, h⟩).trans (congrFun (hs' ⟨f, u, hu, hu0, h⟩ ⟨hu, hu0, h⟩) z)

end SeibergWitten.PlaneVortex
