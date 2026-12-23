/-
The resolvent of the Laplacian on the bounded functions of the plane.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Uniqueness
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The resolvent of the Laplacian on bounded functions

For `c > 0` the operator `c - Δ` on the plane has a positive inverse on the Banach space of all
bounded functions. By the maximum principle a bounded function `u` is determined by `c u - Δ u`, and
the theorem of Hahn and Banach extends its value at a point to all bounded functions.

## Main results

* `SeibergWitten.PlaneVortex.le_of_sub_laplacian_le`: the maximum principle.
* `SeibergWitten.PlaneVortex.exists_resolvent`: the inverse.
-/

open Filter InnerProductSpace Laplacian Topology
open scoped ContDiff ENNReal

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {c : ℝ} {u : ℂ → ℝ}

/-- **Maximum principle** for bounded functions. -/
theorem le_of_sub_laplacian_le (hc : 0 < c) (hu : ContDiff ℝ 2 u) {B M : ℝ} (hB : ∀ z, u z ≤ B)
    (h : ∀ z, c * u z - Δ u z ≤ M) (z : ℂ) : c * u z ≤ M := by
  by_contra! hz
  set ε := (c * u z - M) / (2 * (c * ‖z‖ ^ 2 + 4)) with hε
  have hε0 : 0 < ε := div_pos (sub_pos.2 hz) (by positivity)
  have hεz : 2 * (ε * (c * ‖z‖ ^ 2 + 4)) = c * u z - M := by rw [hε]; field_simp
  have hn : ContDiff ℝ 2 (ε • fun w : ℂ => ‖w‖ ^ 2) := contDiff_const.smul (contDiff_norm_sq ℝ)
  have hv : ContDiff ℝ 2 (u - ε • fun w : ℂ => ‖w‖ ^ 2) := hu.sub hn
  obtain ⟨w, hw⟩ := hv.continuous.exists_forall_ge' (x₀ := z) (by
    have h1 := ((tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop
      (max 1 ((B - u z + ε * ‖z‖ ^ 2) / ε)))
    filter_upwards [h1] with w hw
    have h2 : (B - u z + ε * ‖z‖ ^ 2) / ε ≤ ‖w‖ ^ 2 :=
      (le_max_right _ _).trans (hw.trans (le_self_pow₀ ((le_max_left _ _).trans hw) two_ne_zero))
    rw [div_le_iff₀ hε0] at h2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hB w])
  have h1 := laplacian_nonpos_of_isLocalMax hv.contDiffAt (z := w) (Eventually.of_forall hw)
  have h2 : Δ (u - ε • fun w : ℂ => ‖w‖ ^ 2) w = Δ u w - ε * 4 := by
    rw [hu.contDiffAt.laplacian_sub hn.contDiffAt,
      laplacian_smul ε (contDiff_norm_sq ℝ).contDiffAt, laplacian_norm_sq_self, smul_eq_mul]
  have h3 := mul_le_mul_of_nonneg_left (hw z) hc.le
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h3
  have h4 : 0 ≤ c * (ε * ‖w‖ ^ 2) := by positivity
  linarith [h w]

/-- A bounded function with its image under `c - Δ`. -/
private def IsPair (c : ℝ) (u f : ℂ → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧ (∃ B, ∀ z, |u z| ≤ B) ∧ ∀ z, f z = c * u z - Δ u z

private theorem IsPair.add {v f g : ℂ → ℝ} (h : IsPair c u f) (h' : IsPair c v g) :
    IsPair c (u + v) (f + g) := by
  obtain ⟨hu, ⟨B, hB⟩, hf⟩ := h
  obtain ⟨hv, ⟨B', hB'⟩, hg⟩ := h'
  refine ⟨hu.add hv, ⟨B + B', fun z => (abs_add_le _ _).trans (add_le_add (hB z) (hB' z))⟩,
    fun z => ?_⟩
  rw [hu.contDiffAt.laplacian_add hv.contDiffAt, Pi.add_apply, Pi.add_apply, hf, hg]
  ring

private theorem IsPair.smul {f : ℂ → ℝ} (h : IsPair c u f) (t : ℝ) :
    IsPair c (t • u) (t • f) := by
  obtain ⟨hu, ⟨B, hB⟩, hf⟩ := h
  refine ⟨contDiff_const.smul hu, ⟨|t| * B, fun z => ?_⟩, fun z => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB z) (abs_nonneg t)
  · rw [laplacian_smul t hu.contDiffAt, Pi.smul_apply, Pi.smul_apply, hf]
    simp only [smul_eq_mul]
    ring

private theorem IsPair.le {f : ℂ → ℝ} (h : IsPair c u f) (hc : 0 < c) {M : ℝ} (hf : ∀ z, f z ≤ M)
    (z : ℂ) : u z ≤ M / c := by
  obtain ⟨hu, ⟨B, hB⟩, h⟩ := h
  rw [le_div_iff₀ hc, mul_comm]
  exact le_of_sub_laplacian_le hc hu (fun z => (le_abs_self _).trans (hB z))
    (fun z => (h z).symm.trans_le (hf z)) z

/-- The value at zero of the solution of `c u - Δ u = f`, for all bounded functions `f`. -/
private theorem exists_functional (hc : 0 < c) : ∃ Λ : lp (fun _ : ℂ => ℝ) ∞ →L[ℝ] ℝ,
    (∀ f, (∀ z, 0 ≤ f z) → 0 ≤ Λ f) ∧ (∀ f, ‖Λ f‖ ≤ ‖f‖ / c) ∧
      ∀ (u : ℂ → ℝ) (f : lp (fun _ : ℂ => ℝ) ∞), IsPair c u f → Λ f = u 0 := by
  have h0 {u f : ℂ → ℝ} (h : IsPair c u f) (hf : ∀ z, f z = 0) (z : ℂ) : u z = 0 :=
    le_antisymm (by simpa using h.le hc (M := 0) (fun z => (hf z).le) z) (by
      simpa using (h.smul (-1)).le hc (M := 0) (fun z => by simp [hf z]) z)
  let V : Submodule ℝ (lp (fun _ : ℂ => ℝ) ∞) :=
    { carrier := {f | ∃ u, IsPair c u f}
      zero_mem' := ⟨0, contDiff_const, ⟨0, fun z => by simp⟩, fun z => by
        rw [show Δ (0 : ℂ → ℝ) z = 0 from congrFun laplacian_const z]
        simp⟩
      add_mem' := fun {f g} ⟨u, hu⟩ ⟨v, hv⟩ => ⟨u + v, hu.add hv⟩
      smul_mem' := fun t f ⟨u, hu⟩ => ⟨t • u, hu.smul t⟩ }
  choose s hs using fun f : V => f.2
  have hs' (f : V) {u : ℂ → ℝ} (h : IsPair c u f) : s f = u := funext fun z =>
    sub_eq_zero.1 (by
      have h1 := h0 ((hs f).add (h.smul (-1))) (fun z => by simp) z
      simpa [sub_eq_add_neg] using h1)
  let L : V →ₗ[ℝ] ℝ :=
    { toFun := fun f => s f 0
      map_add' := fun f g => congrFun (hs' (f + g) ((hs f).add (hs g))) 0
      map_smul' := fun t f => congrFun (hs' (t • f) ((hs f).smul t)) 0 }
  have hL (f : V) : ‖L f‖ ≤ c⁻¹ * ‖f‖ := by
    have h1 := fun z => abs_le.1 (lp.norm_apply_le_norm (by simp) f.1 z)
    have h2 := (hs f).le hc (fun z => (h1 z).2) 0
    have h3 := ((hs f).smul (-1)).le hc (M := ‖f.1‖) (fun z => by
      simpa using neg_le.1 (h1 z).1) 0
    rw [inv_mul_eq_div]
    rw [Pi.smul_apply, neg_one_smul] at h3
    exact abs_le'.2 ⟨h2, h3⟩
  obtain ⟨Λ, hΛ, hn⟩ := exists_extension_norm_eq V (L.mkContinuous c⁻¹ hL)
  have hΛc (f : lp (fun _ : ℂ => ℝ) ∞) : ‖Λ f‖ ≤ ‖f‖ / c := by
    refine (Λ.le_opNorm f).trans ?_
    rw [hn, ← inv_mul_eq_div]
    gcongr
    exact LinearMap.mkContinuous_norm_le _ (by positivity) _
  have hΛ' {u : ℂ → ℝ} {f : lp (fun _ : ℂ => ℝ) ∞} (h : IsPair c u f) : Λ f = u 0 :=
    (hΛ ⟨f, u, h⟩).trans (congrFun (hs' ⟨f, u, h⟩ h) 0)
  refine ⟨Λ, fun f hf => ?_, hΛc, fun u f => hΛ'⟩
  have h1 : Λ (‖f‖ • 1) = ‖f‖ / c := hΛ' (u := fun _ => ‖f‖ / c)
    ⟨contDiff_const, ⟨|‖f‖ / c|, fun _ => le_rfl⟩, fun z => by
      rw [show Δ (fun _ : ℂ => ‖f‖ / c) z = 0 from congrFun laplacian_const z, lp.coeFn_smul,
        lp.infty_coeFn_one]
      simp [mul_div_cancel₀ _ hc.ne']⟩
  have h2 : ‖‖f‖ • 1 - f‖ ≤ ‖f‖ := lp.norm_le_of_forall_le (norm_nonneg f) fun z => by
    have h3 := lp.norm_apply_le_norm (by simp) f z
    rw [Real.norm_of_nonneg (hf z)] at h3
    rw [lp.coeFn_sub, lp.coeFn_smul, lp.infty_coeFn_one]
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    rw [Real.norm_of_nonneg (sub_nonneg.2 h3)]
    linarith [hf z]
  have h3 := (le_abs_self _).trans (hΛc (‖f‖ • 1 - f))
  rw [map_sub, h1] at h3
  have h4 : ‖‖f‖ • 1 - f‖ / c ≤ ‖f‖ / c := by gcongr
  linarith

/-- **The resolvent of the Laplacian** on the bounded functions of a family of planes. -/
theorem exists_resolvent (ι : Type*) (hc : 0 < c) :
    ∃ T : lp (fun _ : ι × ℂ => ℝ) ∞ →L[ℝ] lp (fun _ : ι × ℂ => ℝ) ∞,
      (∀ f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ T f x) ∧
        ∀ f i (u : ℂ → ℝ), ContDiff ℝ 2 u → (∃ B, ∀ z, |u z| ≤ B) →
          (∀ z, f (i, z) = c * u z - Δ u z) → ∀ z, T f (i, z) = u z := by
  obtain ⟨Λ, hΛ, hΛc, hΛu⟩ := exists_functional hc
  let r (x : ι × ℂ) : lp (fun _ : ι × ℂ => ℝ) ∞ →ₗ[ℝ] lp (fun _ : ℂ => ℝ) ∞ :=
    { toFun := fun f => ⟨fun w => f (x.1, x.2 + w), memℓp_infty ⟨‖f‖, by
        rintro _ ⟨w, rfl⟩
        exact lp.norm_apply_le_norm (by simp) f _⟩⟩
      map_add' := fun f g => rfl
      map_smul' := fun t f => rfl }
  have hr (x : ι × ℂ) (f : lp (fun _ : ι × ℂ => ℝ) ∞) : ‖r x f‖ ≤ ‖f‖ :=
    lp.norm_le_of_forall_le (norm_nonneg f) fun w => lp.norm_apply_le_norm (by simp) f _
  have hT (f : lp (fun _ : ι × ℂ => ℝ) ∞) (x : ι × ℂ) : ‖Λ (r x f)‖ ≤ c⁻¹ * ‖f‖ :=
    (hΛc _).trans (by rw [inv_mul_eq_div]; gcongr; exact hr x f)
  let T : lp (fun _ : ι × ℂ => ℝ) ∞ →ₗ[ℝ] lp (fun _ : ι × ℂ => ℝ) ∞ :=
    { toFun := fun f => ⟨fun x => Λ (r x f), memℓp_infty ⟨c⁻¹ * ‖f‖, by
        rintro _ ⟨x, rfl⟩
        exact hT f x⟩⟩
      map_add' := fun f g => Subtype.ext (funext fun x => by
        change Λ (r x (f + g)) = Λ (r x f) + Λ (r x g)
        rw [map_add, map_add])
      map_smul' := fun t f => Subtype.ext (funext fun x => by
        change Λ (r x (t • f)) = t • Λ (r x f)
        rw [map_smul, map_smul]) }
  refine ⟨T.mkContinuous c⁻¹ fun f =>
    lp.norm_le_of_forall_le (by positivity) (hT f), fun f hf x => hΛ _ fun w => hf _,
    fun f i u hu ⟨B, hB⟩ h z => ?_⟩
  change Λ (r (i, z) f) = u z
  rw [hΛu (fun w => u (z + w)) (r (i, z) f)
    ⟨hu.comp (contDiff_const.add contDiff_id), ⟨B, fun w => hB _⟩, fun w => ?_⟩, add_zero]
  have h1 : Δ (fun w => u (z + w)) w = Δ u (z + w) := by
    simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_comp_add_left]
  rw [h1]
  exact h (z + w)

end SeibergWitten.PlaneVortex
