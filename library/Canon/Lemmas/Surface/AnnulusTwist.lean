/-
The twist of the closed annulus, and the winding argument showing that it cannot be undone
while the boundary is kept fixed.
-/
import Canon.Lemmas.Manifold.CollaredDomain
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The twist of the closed annulus

On the closed annulus `Circle × [0, 1]` the twist by `s` turns rotates the circle at height `t`
by the angle `2π s ρ(t)`, where the smooth profile `ρ` vanishes near `0` and is `1` near `1`.
The twists form a one-parameter group of diffeomorphisms that preserve every orientation of the
annulus.  A twist fixes the boundary pointwise exactly when the number of turns is whole, and a
twist by a non-zero whole number of turns cannot be joined to the identity by a continuous
family of homeomorphisms fixing the boundary pointwise.

* `Surface.AnnulusTwist.twist s`: the twist, a self-homeomorphism of the annulus.
* `Surface.AnnulusTwist.contMDiff_twist_joint`: the twist is smooth in the number of turns and
  the point together.
* `Surface.AnnulusTwist.twist_preserves`: a twist preserves every orientation of the annulus.
* `Surface.AnnulusTwist.twist_apply_top`: the top circle is rotated by `s` turns.
* `Surface.AnnulusTwist.twist_intCast_apply_of_mem_boundary`: a twist by a whole number of
  turns fixes the boundary pointwise.
* `Surface.AnnulusTwist.eq_zero_of_isotopy_twist`: the winding argument.
-/

open scoped Manifold ContDiff

namespace Surface.AnnulusTwist

open Set

/-- The angle profile of the twist of the annulus: a smooth function of the height `t` that
vanishes for `t ≤ 1 / 3` and is `1` for `t ≥ 2 / 3`. -/
noncomputable def profile (t : ℝ) : ℝ := Real.smoothTransition (3 * t - 1)

/-- The profile vanishes up to height `1 / 3`. -/
theorem profile_of_le {t : ℝ} (h : t ≤ 1 / 3) : profile t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The profile is `1` from height `2 / 3` on. -/
theorem profile_of_ge {t : ℝ} (h : 2 / 3 ≤ t) : profile t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The profile is a smooth function. -/
theorem contDiff_profile : ContDiff ℝ ∞ profile :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The twist of the closed annulus `Circle × [0, 1]` by `s` turns: the circle at height `t` is
rotated by the angle `2π s` times the profile, so the bottom third is left fixed and the top
third is rotated by `s` full turns. -/
noncomputable def twist (s : ℝ) : Circle × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1 where
  toFun p := (p.1 * Circle.exp (2 * Real.pi * s * profile p.2), p.2)
  invFun p := (p.1 * Circle.exp (-(2 * Real.pi * s * profile p.2)), p.2)
  left_inv p := by simp [mul_assoc]
  right_inv p := by simp [mul_assoc]
  continuous_toFun := by
    have := contDiff_profile.continuous
    fun_prop
  continuous_invFun := by
    have := contDiff_profile.continuous
    fun_prop

/-- The formula for the twist. -/
theorem twist_apply (s : ℝ) (p : Circle × Icc (0 : ℝ) 1) :
    twist s p = (p.1 * Circle.exp (2 * Real.pi * s * profile p.2), p.2) := rfl

/-- The twist by no turn is the identity. -/
theorem twist_zero : twist 0 = 1 := by
  ext p <;> simp [twist_apply]

/-- Twists compose by adding the numbers of turns. -/
theorem twist_add (s s' : ℝ) : twist (s + s') = twist s * twist s' := by
  refine Homeomorph.ext fun p => ?_
  rw [Homeomorph.mul_apply, twist_apply, twist_apply, twist_apply]
  refine Prod.ext ?_ rfl
  change p.1 * Circle.exp _ = p.1 * Circle.exp _ * Circle.exp _
  rw [mul_assoc p.1, ← Circle.exp_add]
  congr 2
  ring

/-- The `k`-th power of the twist by one turn is the twist by `k` turns. -/
theorem twist_one_pow (k : ℕ) : twist 1 ^ k = twist k := by
  induction k with
  | zero => simp [twist_zero]
  | succ k ih => rw [pow_succ, ih, ← twist_add]; norm_num

/-- The inverse of a twist is the opposite twist. -/
theorem twist_inv (s : ℝ) : (twist s)⁻¹ = twist (-s) := by
  rw [inv_eq_iff_eq_inv, eq_inv_iff_mul_eq_one, ← twist_add, add_neg_cancel, twist_zero]

/-- The twist is smooth in the number of turns and the point together. -/
theorem contMDiff_twist_joint :
    ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) ((𝓡 1).prod (𝓡∂ 1)) ∞
      (fun p : ℝ × (Circle × Icc (0 : ℝ) 1) => twist p.1 p.2) := by
  have hz : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) (𝓡 1) ∞
      (fun p : ℝ × (Circle × Icc (0 : ℝ) 1) => p.2.1) := contMDiff_fst.comp contMDiff_snd
  have ht : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) (𝓡∂ 1) ∞
      (fun p : ℝ × (Circle × Icc (0 : ℝ) 1) => p.2.2) := contMDiff_snd.comp contMDiff_snd
  have hv : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × (Circle × Icc (0 : ℝ) 1) => (p.2.2 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp ht
  have hρ : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × (Circle × Icc (0 : ℝ) 1) => profile p.2.2) :=
    contDiff_profile.contMDiff.comp hv
  have ha : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × (Circle × Icc (0 : ℝ) 1) => 2 * Real.pi * p.1 * profile p.2.2) :=
    ((contMDiff_const.mul contMDiff_fst).mul hρ)
  exact (hz.mul (contMDiff_circleExp.comp ha)).prodMk ht

/-- Each twist is a smooth map. -/
theorem contMDiff_twist (s : ℝ) :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ (twist s) := by
  have h : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) ∞
      (fun p : Circle × Icc (0 : ℝ) 1 => (s, p)) := contMDiff_const.prodMk contMDiff_id
  have h2 := contMDiff_twist_joint.comp h
  exact h2

/-- The inverse of each twist is a smooth map. -/
theorem contMDiff_twist_symm (s : ℝ) :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ (twist s).symm := by
  change ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ ((twist s)⁻¹ : _ ≃ₜ _)
  rw [twist_inv]
  exact contMDiff_twist (-s)

/-- Near the bottom circle of the annulus every twist is the identity. -/
theorem twist_eventuallyEq_id (s : ℝ) (z : Circle) :
    twist s =ᶠ[nhds ((z, ⊥) : Circle × Icc (0 : ℝ) 1)] id := by
  have hopen : IsOpen {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) < 1 / 3} :=
    isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  have hmem : ((z, ⊥) : Circle × Icc (0 : ℝ) 1) ∈
      {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) < 1 / 3} := by
    change ((⊥ : Icc (0 : ℝ) 1) : ℝ) < 1 / 3
    rw [Set.Icc.coe_bot]
    norm_num
  filter_upwards [hopen.mem_nhds hmem] with p hp
  rw [twist_apply, profile_of_le (le_of_lt hp)]
  simp

/-- A twist preserves every orientation of the annulus: it is a diffeomorphism of a connected
manifold that is the identity near the bottom circle. -/
theorem twist_preserves (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1))
    (s : ℝ) : o.Preserves o (twist s) := by
  intro x
  have hd : ∀ (r : ℝ) (y : Circle × Icc (0 : ℝ) 1),
      MDifferentiableAt ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) (twist r) y :=
    fun r y => (contMDiff_twist r).mdifferentiableAt (by simp)
  have hinv : ∀ (r : ℝ) (y : Circle × Icc (0 : ℝ) 1), twist (-r) (twist r y) = y := by
    intro r y
    rw [← Homeomorph.mul_apply, ← twist_add, neg_add_cancel, twist_zero, Homeomorph.one_apply]
  have hbij : ∀ y, Function.Bijective
      (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) (twist s) y) := fun y =>
    Manifold.bijective_mfderiv_of_inverse (g := twist (-s)) (hd s y) (hd (-s) _)
      (Filter.Eventually.of_forall fun y => hinv s y)
      (Filter.Eventually.of_forall fun y => by simpa using hinv (-s) y)
  refine Manifold.Orientation.PreservesAt.of_isPreconnected (U := univ) isPreconnected_univ
    (fun y _ => (contMDiff_twist s).contMDiffAt.of_le (by simp)) (fun y _ => hbij y)
    (mem_univ ((1, ⊥) : Circle × Icc (0 : ℝ) 1)) ?_ (mem_univ x)
  exact (Manifold.Orientation.preservesAt_id o _).congr_of_eventuallyEq
    (twist_eventuallyEq_id s 1).symm

/-- A twist by `s` turns rotates the top circle of the annulus by `s` turns. -/
theorem twist_apply_top (s : ℝ) (z : Circle) :
    twist s (z, ⊤) = (z * Circle.exp (2 * Real.pi * s), ⊤) := by
  rw [twist_apply]
  refine Prod.ext ?_ rfl
  change z * Circle.exp (2 * Real.pi * s * profile ((⊤ : Icc (0 : ℝ) 1) : ℝ)) = _
  rw [Set.Icc.coe_top, profile_of_ge (by norm_num), mul_one]

/-- A twist by a whole number of turns fixes every boundary point of the annulus. -/
theorem twist_intCast_apply_of_mem_boundary (n : ℤ) {p : Circle × Icc (0 : ℝ) 1}
    (hp : p ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1)) : twist n p = p := by
  rw [boundary_product] at hp
  obtain ⟨-, h⟩ := hp
  rw [twist_apply]
  refine Prod.ext ?_ rfl
  change p.1 * Circle.exp _ = p.1
  rcases h with h | h
  · rw [h, Set.Icc.coe_bot, profile_of_le (by norm_num), mul_zero, Circle.exp_zero, mul_one]
  · have h2 : 2 * Real.pi * (n : ℝ) * 1 = n * (2 * Real.pi) := by ring
    rw [h, Set.Icc.coe_top, profile_of_ge (by norm_num), h2, Circle.exp_int_mul_two_pi, mul_one]

/-- A twist that fixes the boundary points of the annulus is a twist by a whole number of
turns. -/
theorem exists_int_of_twist_apply_of_mem_boundary {s : ℝ}
    (h : ∀ p ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1), twist s p = p) :
    ∃ n : ℤ, s = n := by
  have h1 := h ((1 : Circle), (⊤ : Icc (0 : ℝ) 1))
    (by rw [boundary_product]; exact ⟨mem_univ _, Or.inr rfl⟩)
  rw [twist_apply_top, one_mul] at h1
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (congrArg Prod.fst h1)
  refine ⟨n, ?_⟩
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h2 : (2 * Real.pi) * s = (2 * Real.pi) * n := by rw [hn]; ring
  exact mul_left_cancel₀ hpi h2

/-- The winding argument: a family of self-homeomorphisms of the annulus, continuous in time
and point together, each of which fixes the boundary pointwise, cannot join the twist by a
non-zero whole number `n` of turns to the identity.  Along such a family the arc from `(1, 0)`
to `(1, 1)` keeps its end points, so the total angle swept by its circle coordinate cannot
change; it is `2π n` for the twist and `0` for the identity. -/
theorem eq_zero_of_isotopy_twist {F : ℝ → Circle × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1}
    (hc : Continuous (fun p : ℝ × (Circle × Icc (0 : ℝ) 1) => F p.1 p.2))
    (hfix : ∀ (r : ℝ) (p : Circle × Icc (0 : ℝ) 1),
      p ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1) → F r p = p)
    {n : ℤ} (h0 : F 0 = twist n) (h1 : F 1 = 1) : n = 0 := by
  let H : C(ℝ × ℝ, Circle) :=
    ⟨fun q => (F q.1 (1, projIcc 0 1 zero_le_one q.2)).1,
      continuous_fst.comp (hc.comp (continuous_fst.prodMk
        (continuous_const.prodMk (continuous_projIcc.comp continuous_snd))))⟩
  have hH : ∀ q : ℝ × ℝ, H q = (F q.1 (1, projIcc 0 1 zero_le_one q.2)).1 := fun _ => rfl
  have hp0 : projIcc (0 : ℝ) 1 zero_le_one 0 = ⊥ := by rw [projIcc_left]; rfl
  have hp1 : projIcc (0 : ℝ) 1 zero_le_one 1 = ⊤ := by rw [projIcc_right]; rfl
  have hbot : ∀ r : ℝ, H (r, 0) = 1 := by
    intro r
    rw [hH, hfix r _ (by rw [boundary_product]; exact ⟨mem_univ _, Or.inl hp0⟩)]
  have htop : ∀ r : ℝ, H (r, 1) = 1 := by
    intro r
    rw [hH, hfix r _ (by rw [boundary_product]; exact ⟨mem_univ _, Or.inr hp1⟩)]
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (H (0, 0))
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    H (0 : ℝ × ℝ) e₀ he₀
  have hL' : ∀ q, Circle.exp (L q) = H q := fun q => congrFun hL q
  have hLc : Continuous L := L.continuous
  have hb : (fun r : ℝ => L (r, 0)) = fun _ => L (0, 0) :=
    Circle.eq_of_exp_eq (by fun_prop) continuous_const
      (fun r => by rw [hL', hL', hbot, hbot]) 0 rfl
  have ht : (fun r : ℝ => L (r, 1)) = fun _ => L (0, 1) :=
    Circle.eq_of_exp_eq (by fun_prop) continuous_const
      (fun r => by rw [hL', hL', htop, htop]) 0 rfl
  have hpc : Continuous fun t : ℝ => profile (projIcc 0 1 zero_le_one t) :=
    contDiff_profile.continuous.comp (continuous_subtype_val.comp continuous_projIcc)
  have h0' : (fun t : ℝ => L (0, t)) =
      fun t => L (0, 0) + 2 * Real.pi * n * profile (projIcc 0 1 zero_le_one t) := by
    refine Circle.eq_of_exp_eq (by fun_prop) (by fun_prop) (fun t => ?_) 0 ?_
    · rw [hL', Circle.exp_add, hL', hbot, one_mul, hH, h0, twist_apply, one_mul]
    · rw [hp0, Set.Icc.coe_bot, profile_of_le (by norm_num)]
      ring
  have h1' : (fun t : ℝ => L (1, t)) = fun _ => L (1, 0) := by
    refine Circle.eq_of_exp_eq (by fun_prop) continuous_const (fun t => ?_) 0 rfl
    rw [hL', hL', hbot, hH, h1, Homeomorph.one_apply]
  have e1 : L (0, 1) = L (0, 0) + 2 * Real.pi * n := by
    have h := congrFun h0' 1
    change L (0, 1) = L (0, 0) + 2 * Real.pi * n * profile (projIcc (0 : ℝ) 1 zero_le_one 1) at h
    rw [hp1, Set.Icc.coe_top, profile_of_ge (by norm_num), mul_one] at h
    exact h
  have e2 : L (1, 1) = L (1, 0) := congrFun h1' 1
  have e3 : L (1, 0) = L (0, 0) := congrFun hb 1
  have e4 : L (1, 1) = L (0, 1) := congrFun ht 1
  have e5 : 2 * Real.pi * (n : ℝ) = 0 := by linarith
  have e6 : (n : ℝ) = 0 := by
    rcases mul_eq_zero.1 e5 with h | h
    · exact absurd h (by positivity)
    · exact h
  exact_mod_cast e6

end Surface.AnnulusTwist
