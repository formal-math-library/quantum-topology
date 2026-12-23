import Canon.Lemmas.SimplyConnectedFour.Proofs.Surgery.Exchange
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# Straightening a disc near a circle and pushing it off

In a tube about a circle a disc which ends on the circle meets each small normal sphere over a
point in one direction.  Two reflections turn that direction to a fixed one, and a small
translation along it, cut off near the boundary of a thin tube, moves the disc off the circle
into itself.

## Main results

* `TopManifold.SphereSurgery.exists_pushOff`: the push.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (CircleModel SphereModel)
open Manifold.CircleSurgery (circleVector norm_circleVector)
open scoped RealInnerProductSpace NNReal

noncomputable section

namespace TopManifold.SphereSurgery

private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The reflection in the plane orthogonal to `u`. -/
private def refl (u x : R3) : R3 := x - (2 * ⟪u, x⟫ / ⟪u, u⟫) • u

private theorem refl_refl {u : R3} (hu : u ≠ 0) (x : R3) : refl u (refl u x) = x := by
  have h : ⟪u, u⟫ ≠ 0 := inner_self_ne_zero.2 hu
  have h' : 2 * ⟪u, refl u x⟫ / ⟪u, u⟫ = -(2 * ⟪u, x⟫ / ⟪u, u⟫) := by
    simp only [refl, inner_sub_right, real_inner_smul_right]
    field_simp
    ring
  conv_lhs => rw [refl, h']
  rw [refl, neg_smul, sub_neg_eq_add, sub_add_cancel]

private theorem norm_refl {u : R3} (hu : u ≠ 0) (x : R3) : ‖refl u x‖ = ‖x‖ := by
  have h : ⟪u, u⟫ ≠ 0 := inner_self_ne_zero.2 hu
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [refl, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm u x]
  field_simp
  ring

/-- The turn carrying `p` to `s`: two reflections. -/
private def turn (p s : S2) (x : R3) : R3 :=
  refl ((p : R3) + s) (refl p x)

private theorem turn_smul {p s : S2} (hs : (p : R3) + s ≠ 0) (t : ℝ) :
    turn p s (t • (p : R3)) = t • (s : R3) := by
  have hp : ⟪(p : R3), p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]; norm_num
  have hs1 : ⟪(s : R3), s⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]; norm_num
  have h1 : refl p (t • (p : R3)) = -(t • (p : R3)) := by
    simp only [refl, real_inner_smul_right, hp]
    module
  have hu : ⟪(p : R3) + s, (p : R3) + s⟫ = 2 * (1 + ⟪(p : R3), (s : R3)⟫) := by
    simp only [inner_add_left, inner_add_right, hp, hs1, real_inner_comm (p : R3) (s : R3)]
    ring
  have hne : 2 * (1 + ⟪(p : R3), (s : R3)⟫) ≠ 0 := hu ▸ inner_self_ne_zero.2 hs
  have h2 : 2 * ⟪(p : R3) + s, -(t • (p : R3))⟫ /
      ⟪(p : R3) + s, (p : R3) + s⟫ = -t := by
    rw [hu, inner_neg_right, real_inner_smul_right, inner_add_left, hp,
      real_inner_comm (p : R3) (s : R3), div_eq_iff hne]
    ring
  rw [turn, h1, refl, h2]
  module

/-- The radial bump of a thin tube. -/
private def bump (r : ℝ) (a : R3) : ℝ := r / 2 * max 0 (1 - ‖a‖ / r)

private theorem bump_lipschitz {r : ℝ} (hr : 0 < r) (a b : R3) :
    |bump r a - bump r b| ≤ 1 / 2 * ‖a - b‖ := by
  rw [bump, bump, ← mul_sub, abs_mul, abs_of_pos (half_pos hr)]
  have h : |max 0 (1 - ‖a‖ / r) - max 0 (1 - ‖b‖ / r)| ≤ ‖a - b‖ / r := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _),
      show (1 - ‖a‖ / r) - (1 - ‖b‖ / r) = -((‖a‖ - ‖b‖) / r) by ring, abs_neg, abs_div,
      abs_of_pos hr]
    exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le a b) hr.le
  calc r / 2 * |max 0 (1 - ‖a‖ / r) - max 0 (1 - ‖b‖ / r)|
      ≤ r / 2 * (‖a - b‖ / r) := mul_le_mul_of_nonneg_left h (half_pos hr).le
    _ = 1 / 2 * ‖a - b‖ := by field_simp

/-- The translation along `p`, cut off at radius `r`. -/
private theorem exists_shift (p : S2) {r : ℝ} (hr : 0 < r) :
    ∃ g : R3 ≃ₜ R3, ∀ a, g a = a + bump r a • (p : R3) := by
  have h : ApproximatesLinearOn (fun a => a + bump r a • (p : R3))
      ((ContinuousLinearEquiv.refl ℝ R3 : R3 ≃L[ℝ] R3) : R3 →L[ℝ] R3) univ (2⁻¹ : ℝ≥0) := by
    intro a _ b _
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply]
    rw [show a + bump r a • (p : R3) - (b + bump r b • (p : R3)) - (a - b) =
      (bump r a - bump r b) • (p : R3) by module, norm_smul, Real.norm_eq_abs,
      norm_eq_of_mem_sphere, mul_one]
    exact (bump_lipschitz hr a b).trans_eq (by push_cast; ring)
  refine ⟨h.toHomeomorph _ (Or.inr ?_), fun a => rfl⟩
  simp
  norm_num

/-- **The push.**  Over a tube about a circle in which a set `D` meets each normal sphere of
radius at most `r` in the point over `γ (ρ θ)`, a homeomorphism supported in the tube moves `D`
and the circle into the part of `D` off the circle. -/
theorem exists_pushOff {γ : R2 → S2} {r : ℝ} (hr : 0 < r) (hγ : ContinuousOn γ (closedBall 0 r))
    (hne : ∀ v, ‖v‖ ≤ r → (γ 0 : R3) + γ v ≠ 0) :
    ∃ g : CircleModel ≃ₜ CircleModel, (∀ z : CircleModel, r ≤ ‖z.1‖ → g z = z) ∧
      ∀ z : CircleModel, ‖z.1‖ ≤ r → z.1 = ‖z.1‖ • (γ (‖z.1‖ • circleVector z.2) : R3) →
        (g z).1 ≠ 0 ∧ ‖(g z).1‖ ≤ r ∧
          (g z).1 = ‖(g z).1‖ • (γ (‖(g z).1‖ • circleVector (g z).2) : R3) := by
  set p := γ 0
  let v : CircleModel → R2 := fun z => min ‖z.1‖ r • circleVector z.2
  have hv : ∀ z, ‖v z‖ ≤ r := fun z => by
    rw [norm_smul, norm_circleVector, mul_one, Real.norm_of_nonneg (le_min (norm_nonneg _) hr.le)]
    exact min_le_right _ _
  let u : CircleModel → R3 := fun z => (p : R3) + γ (v z)
  have hu0 : ∀ z, u z ≠ 0 := fun z => hne _ (hv z)
  have hcv : Continuous circleVector := Manifold.CircleSurgery.contMDiff_circleVector.continuous
  have hvc : Continuous v :=
    ((continuous_norm.comp continuous_fst).min continuous_const).smul (hcv.comp continuous_snd)
  have huc : Continuous u := continuous_const.add (continuous_subtype_val.comp
    (hγ.comp_continuous hvc fun z => mem_closedBall_zero_iff.2 (hv z)))
  have hu' : ∀ z (a : R3), ‖a‖ = ‖z.1‖ → u (a, z.2) = u z := fun z a ha => by
    simp only [u, v, ha]
  have hp0 : (p : R3) ≠ 0 := ne_zero_of_mem_unit_sphere p
  have hrc : ∀ {f g : CircleModel → R3}, Continuous f → Continuous g → (∀ z, f z ≠ 0) →
      Continuous fun z => refl (f z) (g z) := fun {f g} hf hg h0 => by
    have hd : Continuous fun z => 2 * ⟪f z, g z⟫ / ⟪f z, f z⟫ :=
      (continuous_const.mul (hf.inner hg)).div (hf.inner hf) fun z => inner_self_ne_zero.2 (h0 z)
    exact hg.sub (hd.smul hf)
  let S : CircleModel ≃ₜ CircleModel :=
    { toFun := fun z => (refl (u z) (refl p z.1), z.2)
      invFun := fun z => (refl p (refl (u z) z.1), z.2)
      left_inv := fun z => by
        have hn : ‖refl (u z) (refl p z.1)‖ = ‖z.1‖ := by
          rw [norm_refl (hu0 z), norm_refl hp0]
        simp only [hu' z _ hn, refl_refl (hu0 z), refl_refl hp0]
      right_inv := fun z => by
        have hn : ‖refl p (refl (u z) z.1)‖ = ‖z.1‖ := by
          rw [norm_refl hp0, norm_refl (hu0 z)]
        simp only [hu' z _ hn, refl_refl hp0, refl_refl (hu0 z)]
      continuous_toFun := (hrc huc (hrc continuous_const continuous_fst fun _ => hp0) hu0).prodMk
        continuous_snd
      continuous_invFun := (hrc continuous_const (hrc huc continuous_fst hu0) fun _ => hp0).prodMk
        continuous_snd }
  have hS : ∀ z, ‖(S z).1‖ = ‖z.1‖ ∧ (S z).2 = z.2 := fun z =>
    ⟨by show ‖refl (u z) (refl p z.1)‖ = _; rw [norm_refl (hu0 z), norm_refl hp0], rfl⟩
  have hS' : ∀ z, ‖(S.symm z).1‖ = ‖z.1‖ ∧ (S.symm z).2 = z.2 := fun z => by
    obtain ⟨h1, h2⟩ := hS (S.symm z)
    rw [S.apply_symm_apply] at h1 h2
    exact ⟨h1.symm, h2.symm⟩
  have hray : ∀ (t : ℝ) θ, 0 ≤ t → t ≤ r →
      S (t • (p : R3), θ) = (t • (γ (t • circleVector θ) : R3), θ) := fun t θ ht htr => by
    have hn : ‖t • (p : R3)‖ = t := by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg ht]
    have hut : u (t • (p : R3), θ) = (p : R3) + γ (t • circleVector θ) := by
      simp only [u, v, hn, min_eq_left htr]
    refine Prod.ext ?_ rfl
    show refl (u (t • (p : R3), θ)) (refl p (t • (p : R3))) = _
    rw [hut]
    exact turn_smul (by simpa [hut] using hu0 (t • (p : R3), θ)) t
  obtain ⟨sh, hsh⟩ := exists_shift p hr
  refine ⟨(S.symm.trans (sh.prodCongr (Homeomorph.refl Circle))).trans S, fun z hz => ?_,
    fun z hz hzD => ?_⟩
  · have : bump r (S.symm z).1 = 0 := by
      rw [bump, (hS' z).1, max_eq_left (by rw [sub_nonpos, le_div_iff₀ hr]; linarith), mul_zero]
    show S (sh (S.symm z).1, (S.symm z).2) = z
    rw [hsh, this, zero_smul, add_zero]
    exact S.apply_symm_apply z
  · obtain ⟨a, θ⟩ := z
    dsimp only at hz hzD
    have hz' : S.symm (a, θ) = (‖a‖ • (p : R3), θ) := by
      rw [S.symm_apply_eq, hray _ θ (norm_nonneg a) hz, ← hzD]
    set t := ‖a‖ + bump r (‖a‖ • (p : R3))
    have hb : bump r (‖a‖ • (p : R3)) = r / 2 * (1 - ‖a‖ / r) := by
      rw [bump, norm_smul, norm_eq_of_mem_sphere, mul_one, norm_norm,
        max_eq_right (by rw [sub_nonneg, div_le_one hr]; exact hz)]
    have ht : t = r / 2 + ‖a‖ / 2 := by
      simp only [t, hb]
      field_simp
      ring
    have ht0 : 0 < t := by rw [ht]; positivity
    have htr : t ≤ r := by rw [ht]; linarith
    have hg : ((S.symm.trans (sh.prodCongr (Homeomorph.refl Circle))).trans S) (a, θ) =
        (t • (γ (t • circleVector θ) : R3), θ) := by
      show S (sh (S.symm (a, θ)).1, (S.symm (a, θ)).2) = _
      rw [hz', hsh, ← add_smul, hray t θ ht0.le htr]
    rw [hg]
    have hn : ‖t • (γ (t • circleVector θ) : R3)‖ = t := by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg ht0.le]
    exact ⟨smul_ne_zero ht0.ne' (ne_zero_of_mem_unit_sphere _), hn.le.trans htr,
      by dsimp only; rw [hn]⟩

end TopManifold.SphereSurgery
