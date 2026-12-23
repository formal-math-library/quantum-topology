/-
Shifting points of the rim of the disc by an isotopy.
-/
import Canon.Lemmas.Topology.DiscSlide
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.UnitInterval

/-!
# Shifting points of the rim

Finitely many points of the rim of the disc, none at the base point, are carried to given points
in the same order by an isotopy of the disc that turns each circle about the centre into itself.
It is the cone on an isotopy of the rim that is linear in the angle.

## Main results

* `SkeinStructure.Guts.exists_isotopy_rimShift`: the isotopy.
-/

open Set Metric Topology
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

/-- The turn of the point `z` by the amount `r` times the value at its angle. -/
def angleTurn (h : Real.Angle → ℝ) (r : ℝ) (z : ℂ) : ℂ :=
  z * Circle.exp (r * h (Complex.arg z))

/-- A turn keeps the distance to the centre. -/
theorem norm_angleTurn (h : Real.Angle → ℝ) (r : ℝ) (z : ℂ) : ‖angleTurn h r z‖ = ‖z‖ := by
  rw [angleTurn, norm_mul, Circle.norm_coe, mul_one]

/-- A turn by a continuous amount is continuous, at the centre too. -/
theorem continuous_angleTurn {h : Real.Angle → ℝ} (hh : Continuous h) :
    Continuous fun x : ℝ × ℂ => angleTurn h x.1 x.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨r, z⟩ => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · have h0 : angleTurn h r 0 = 0 := zero_mul _
    show Filter.Tendsto _ _ (𝓝 (angleTurn h r 0))
    rw [h0]
    refine squeeze_zero_norm (fun x => (norm_angleTurn h x.1 x.2).le) ?_
    simpa using (continuous_snd.norm.tendsto ((r, 0) : ℝ × ℂ))
  · have he : ContinuousAt (fun x : ℝ × ℂ => x.1 * h (Complex.arg x.2)) (r, z) :=
      continuousAt_fst.mul (ContinuousAt.comp
        (g := fun w : ℂ => h (Complex.arg w)) (f := Prod.snd) (x := (r, z))
        (hh.continuousAt.comp (Complex.continuousAt_arg_coe_angle hz)) continuousAt_snd)
    have hexp : Continuous fun s : ℝ => (Circle.exp s : ℂ) := by fun_prop
    exact continuousAt_snd.mul (hexp.continuousAt.comp he)

/-- A turn in polar coordinates. -/
theorem angleTurn_polar (h : Real.Angle → ℝ) (r : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) :
    angleTurn h r (ρ * Circle.exp θ) = ρ * Circle.exp (θ + r * h θ) := by
  rcases hρ.eq_or_lt with rfl | hρ
  · simp [angleTurn]
  have ha : (Complex.arg ((ρ : ℂ) * Circle.exp θ) : Real.Angle) = θ := by
    have := Complex.arg_mul_cos_add_sin_mul_I_coe_angle hρ (θ : Real.Angle)
    rwa [Real.Angle.cos_coe, Real.Angle.sin_coe, Complex.ofReal_cos, Complex.ofReal_sin,
      ← Complex.exp_mul_I, ← Circle.coe_exp] at this
  rw [angleTurn, ha, mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]

/-- The polar coordinates with the angle from zero to one turn. -/
theorem exists_eq_polar (z : ℂ) :
    ∃ θ ∈ Ico 0 (2 * π), z = (‖z‖ : ℂ) * Circle.exp θ := by
  refine ⟨toIcoMod Real.two_pi_pos 0 (Complex.arg z), ?_, ?_⟩
  · simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg z)
  · rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, Circle.exp_sub, Circle.exp_int_mul_two_pi,
      div_one, Circle.coe_exp]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm

/-- The exponential tells the angles of one turn apart. -/
theorem eq_of_exp_eq {x y : ℝ} (hx : x ∈ Ico 0 (2 * π)) (hy : y ∈ Ico 0 (2 * π))
    (h : Circle.exp x = Circle.exp y) : x = y :=
  Circle.exp_injOn_Ico (by simp) hx hy h

/-- **A rim shift is isotopic to the identity.**  Given points of the rim off the base point and
targets in the same order, an increasing map of the angles carries each to its target, and the
cone on its isotopy to the identity is an isotopy of the disc that keeps the distance to the
centre. -/
theorem exists_isotopy_rimShift (s : Finset ℝ) (t : ℝ → ℝ)
    (hs : ∀ x ∈ s, x ∈ Ioo 0 (2 * π)) (ht : ∀ x ∈ s, t x ∈ Ioo 0 (2 * π))
    (hm : StrictMonoOn t s) :
    ∃ (F : C(I × closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)) (φ : ℝ → ℝ),
      (∀ z, F (0, z) = z) ∧ (∀ r, IsHomeomorph fun z => F (r, z)) ∧
      (∀ r z, ‖(F (r, z) : ℂ)‖ = ‖(z : ℂ)‖) ∧ StrictMono φ ∧ φ 0 = 0 ∧ φ (2 * π) = 2 * π ∧
      (∀ x ∈ s, φ x = t x) ∧
      ∀ r (z : closedBall (0 : ℂ) 1), ∀ θ ∈ Icc 0 (2 * π),
        (z : ℂ) = Circle.exp θ →
        (F (r, z) : ℂ) = Circle.exp (θ + r * (φ θ - θ)) := by
  have : Fact ((0 : ℝ) < 2 * π) := ⟨Real.two_pi_pos⟩
  let p := s.orderEmbOfFin rfl
  have hp : ∀ j, p j ∈ s := fun j => s.orderEmbOfFin_mem rfl j
  obtain ⟨φ, hφc, hφm, hφ0, hφ1, hφp⟩ := DiscSlide.exists_strictMono_interpolation s.card 0
    (2 * π)
    p (fun j => t (p j)) p.strictMono (fun i j hij => hm (hp i) (hp j) (p.strictMono hij))
    (fun j => hs _ (hp j)) (fun j => ht _ (hp j))
  have hφ0' : φ 0 = 0 := hφ0 0 le_rfl
  have hφ1' : φ (2 * π) = 2 * π := hφ1 _ le_rfl
  have hφs : ∀ x ∈ s, φ x = t x := fun x hx => by
    obtain ⟨j, rfl⟩ := (s.range_orderEmbOfFin rfl).symm.subset hx
    exact hφp j
  let h : Real.Angle → ℝ := AddCircle.liftIco (2 * π) 0 fun θ => φ θ - θ
  have hh : Continuous h :=
    AddCircle.liftIco_continuous (by simp [hφ0', hφ1']) (hφc.sub continuous_id).continuousOn
  have hval : ∀ θ ∈ Icc 0 (2 * π), h θ = φ θ - θ := by
    rintro θ ⟨h0, h1⟩
    rcases h1.lt_or_eq with h1 | rfl
    · exact AddCircle.liftIco_coe_apply (by simpa using mem_Ico.2 ⟨h0, h1⟩)
    · rw [Real.Angle.coe_two_pi, ← Real.Angle.coe_zero]
      refine (AddCircle.liftIco_coe_apply (by simp [Real.pi_pos])).trans ?_
      simp [hφ0', hφ1']
  let ψ : I → ℝ → ℝ := fun r θ => θ + r * (φ θ - θ)
  have hψc : ∀ r, Continuous (ψ r) := fun r =>
    continuous_id.add (continuous_const.mul (hφc.sub continuous_id))
  have hψm : ∀ r, StrictMono (ψ r) := fun r a b hab => by
    rcases r.2.1.eq_or_lt with h0 | h0
    · simpa [ψ, ← h0] using hab
    · show a + r * (φ a - a) < b + r * (φ b - b)
      nlinarith [mul_pos h0 (sub_pos.2 (hφm hab)),
        mul_nonneg (sub_nonneg.2 r.2.2) (sub_pos.2 hab).le]
  have hψ0 : ∀ r, ψ r 0 = 0 := fun r => by simp [ψ, hφ0']
  have hψ1 : ∀ r, ψ r (2 * π) = 2 * π := fun r => by simp [ψ, hφ1']
  have hψmem : ∀ r, ∀ θ ∈ Ico 0 (2 * π), ψ r θ ∈ Ico 0 (2 * π) := fun r θ hθ =>
    ⟨hψ0 r ▸ (hψm r).monotone hθ.1, hψ1 r ▸ hψm r hθ.2⟩
  have hpolar : ∀ (r : I) (ρ : ℝ), 0 ≤ ρ → ∀ θ ∈ Icc 0 (2 * π),
      angleTurn h r (ρ * Circle.exp θ) = ρ * Circle.exp (ψ r θ) := fun r ρ hρ θ hθ => by
    rw [angleTurn_polar h r hρ, hval θ hθ]
  let F : C(I × closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
    ⟨fun x => ⟨angleTurn h x.1 x.2, mem_closedBall_zero_iff.2
      ((norm_angleTurn h _ _).le.trans (mem_closedBall_zero_iff.1 x.2.2))⟩,
      ((continuous_angleTurn hh).comp (show Continuous fun x : I × closedBall (0 : ℂ) 1 =>
        ((x.1 : ℝ), (x.2 : ℂ)) by fun_prop)).subtype_mk _⟩
  refine ⟨F, φ, fun z => Subtype.ext (by simp [F, angleTurn]), fun r => ?_,
    fun r z => norm_angleTurn h _ _, hφm, hφ0', hφ1', hφs, fun r z θ hθ hz => ?_⟩
  · have hc : Continuous fun z => F (r, z) := F.continuous.comp (Continuous.prodMk_right r)
    refine isHomeomorph_iff_continuous_bijective.2 ⟨hc, fun z w hzw => ?_, fun w => ?_⟩
    · have e : angleTurn h r z = angleTurn h r w := congrArg Subtype.val hzw
      have hn : ‖(z : ℂ)‖ = ‖(w : ℂ)‖ := by
        rw [← norm_angleTurn h r z, e, norm_angleTurn]
      obtain ⟨a, ha, hza⟩ := exists_eq_polar (z : ℂ)
      obtain ⟨b, hb, hwb⟩ := exists_eq_polar (w : ℂ)
      refine Subtype.ext ?_
      rcases (norm_nonneg (z : ℂ)).eq_or_lt with h0 | h0
      · rw [norm_eq_zero.1 h0.symm, norm_eq_zero.1 (hn.symm.trans h0.symm)]
      rw [hza, hwb, hpolar r _ (norm_nonneg _) a (Ico_subset_Icc_self ha),
        hpolar r _ (norm_nonneg _) b (Ico_subset_Icc_self hb), ← hn] at e
      have hab := (hψm r).injective (eq_of_exp_eq (hψmem r a ha) (hψmem r b hb)
        (Circle.coe_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0.ne') e)))
      rw [hza, hwb, hn, hab]
    · obtain ⟨b, hb, hwb⟩ := exists_eq_polar (w : ℂ)
      obtain ⟨a, ha, hab⟩ := intermediate_value_Icc Real.two_pi_pos.le (hψc r).continuousOn
        (show b ∈ Icc (ψ r 0) (ψ r (2 * π)) by rw [hψ0, hψ1]; exact Ico_subset_Icc_self hb)
      refine ⟨⟨‖(w : ℂ)‖ * Circle.exp a, ?_⟩, Subtype.ext ?_⟩
      · rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          norm_norm]
        exact mem_closedBall_zero_iff.1 w.2
      · show angleTurn h r _ = w
        rw [hpolar r _ (norm_nonneg _) a ha, hab]
        exact hwb.symm
  · show angleTurn h r z = _
    rw [hz]
    simpa [ψ, ← Complex.exp_add, add_mul] using hpolar r 1 zero_le_one θ hθ

end SkeinStructure.Guts

end
