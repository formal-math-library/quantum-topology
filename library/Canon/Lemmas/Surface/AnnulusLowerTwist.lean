/-
The lower twist of the closed annulus, which fixes the top circle, and the roots of unity on
the top circle as marked points.
-/
import Canon.Lemmas.Surface.AnnulusTwist
import Mathlib.Algebra.Polynomial.Roots

/-!
# The lower twist of the closed annulus and marked points on its top circle

On the closed annulus `Circle × [0, 1]` the twist by `s` turns fixes the bottom circle and
rotates the top circle by `s` turns.  The lower twist by `r` turns does the opposite: it fixes
the top circle and rotates the bottom circle by `-r` turns.  The two agree for a whole number of
turns, so the twist by one turn can be undone while the top circle stays fixed pointwise.

* `Surface.AnnulusTwist.lowerTwist r`: the lower twist, a self-homeomorphism of the annulus.
* `Surface.AnnulusTwist.lowerTwist_intCast`: for a whole number of turns it is the twist.
* `Surface.AnnulusTwist.lowerTwist_preserves`: it preserves every orientation of the annulus.
* `Surface.AnnulusTwist.topRoots k`: the `k`-th roots of unity on the top circle.
* `Surface.AnnulusTwist.twist_image_topRoots`: the twist by `n / k` turns permutes them.
-/

open scoped Manifold ContDiff

namespace Surface.AnnulusTwist

open Set

/-- The lower twist of the closed annulus `Circle × [0, 1]` by `r` turns: the circle at height
`t` is rotated by the angle `2π r` times the profile minus one, so the top third is left fixed
and the bottom third is rotated by `-r` full turns. -/
noncomputable def lowerTwist (r : ℝ) : Circle × Icc (0 : ℝ) 1 ≃ₜ Circle × Icc (0 : ℝ) 1 where
  toFun p := (p.1 * Circle.exp (2 * Real.pi * r * (profile p.2 - 1)), p.2)
  invFun p := (p.1 * Circle.exp (-(2 * Real.pi * r * (profile p.2 - 1))), p.2)
  left_inv p := by simp [mul_assoc]
  right_inv p := by simp [mul_assoc]
  continuous_toFun := by
    have := contDiff_profile.continuous
    fun_prop
  continuous_invFun := by
    have := contDiff_profile.continuous
    fun_prop

/-- The formula for the lower twist. -/
theorem lowerTwist_apply (r : ℝ) (p : Circle × Icc (0 : ℝ) 1) :
    lowerTwist r p = (p.1 * Circle.exp (2 * Real.pi * r * (profile p.2 - 1)), p.2) := rfl

/-- The lower twist by no turn is the identity. -/
theorem lowerTwist_zero : lowerTwist 0 = 1 := by
  ext p <;> simp [lowerTwist_apply]

/-- Lower twists compose by adding the numbers of turns. -/
theorem lowerTwist_add (r r' : ℝ) : lowerTwist (r + r') = lowerTwist r * lowerTwist r' := by
  refine Homeomorph.ext fun p => ?_
  rw [Homeomorph.mul_apply, lowerTwist_apply, lowerTwist_apply, lowerTwist_apply]
  refine Prod.ext ?_ rfl
  change p.1 * Circle.exp _ = p.1 * Circle.exp _ * Circle.exp _
  rw [mul_assoc p.1, ← Circle.exp_add]
  congr 2
  ring

/-- The inverse of a lower twist is the opposite lower twist. -/
theorem lowerTwist_inv (r : ℝ) : (lowerTwist r)⁻¹ = lowerTwist (-r) := by
  rw [inv_eq_iff_eq_inv, eq_inv_iff_mul_eq_one, ← lowerTwist_add, add_neg_cancel,
    lowerTwist_zero]

/-- For a whole number of turns the lower twist is the twist: the two differ by a rotation of
the whole annulus by that many turns, which is the identity. -/
theorem lowerTwist_intCast (n : ℤ) : lowerTwist n = twist n := by
  refine Homeomorph.ext fun p => ?_
  rw [lowerTwist_apply, twist_apply]
  refine Prod.ext ?_ rfl
  change p.1 * Circle.exp _ = p.1 * Circle.exp _
  have h : 2 * Real.pi * (n : ℝ) * (profile p.2 - 1) =
      2 * Real.pi * (n : ℝ) * profile p.2 + ((-n : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [h, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

/-- The lower twist is smooth in the number of turns and the point together. -/
theorem contMDiff_lowerTwist_joint :
    ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) ((𝓡 1).prod (𝓡∂ 1)) ∞
      (fun p : ℝ × (Circle × Icc (0 : ℝ) 1) => lowerTwist p.1 p.2) := by
  have hz : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) (𝓡 1) ∞
      (fun p : ℝ × (Circle × Icc (0 : ℝ) 1) => p.2.1) := contMDiff_fst.comp contMDiff_snd
  have ht : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) (𝓡∂ 1) ∞
      (fun p : ℝ × (Circle × Icc (0 : ℝ) 1) => p.2.2) := contMDiff_snd.comp contMDiff_snd
  have hv : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × (Circle × Icc (0 : ℝ) 1) => (p.2.2 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp ht
  have hρ : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × (Circle × Icc (0 : ℝ) 1) => profile p.2.2 - 1) :=
    (contDiff_profile.contMDiff.comp hv).sub contMDiff_const
  have ha : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × (Circle × Icc (0 : ℝ) 1) => 2 * Real.pi * p.1 * (profile p.2.2 - 1)) :=
    ((contMDiff_const.mul contMDiff_fst).mul hρ)
  exact (hz.mul (contMDiff_circleExp.comp ha)).prodMk ht

/-- Each lower twist is a smooth map. -/
theorem contMDiff_lowerTwist (r : ℝ) :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ (lowerTwist r) := by
  have h : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) ∞
      (fun p : Circle × Icc (0 : ℝ) 1 => (r, p)) := contMDiff_const.prodMk contMDiff_id
  have h2 := contMDiff_lowerTwist_joint.comp h
  exact h2

/-- The inverse of each lower twist is a smooth map. -/
theorem contMDiff_lowerTwist_symm (r : ℝ) :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ (lowerTwist r).symm := by
  change ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ ((lowerTwist r)⁻¹ : _ ≃ₜ _)
  rw [lowerTwist_inv]
  exact contMDiff_lowerTwist (-r)

/-- A lower twist fixes every point of the top third of the annulus. -/
theorem lowerTwist_apply_of_ge (r : ℝ) {p : Circle × Icc (0 : ℝ) 1} (hp : 2 / 3 ≤ (p.2 : ℝ)) :
    lowerTwist r p = p := by
  rw [lowerTwist_apply, profile_of_ge hp]
  simp

/-- A lower twist fixes every point of the top circle. -/
theorem lowerTwist_apply_top (r : ℝ) (z : Circle) : lowerTwist r (z, ⊤) = (z, ⊤) :=
  lowerTwist_apply_of_ge r (by
    change (2 / 3 : ℝ) ≤ ((⊤ : Icc (0 : ℝ) 1) : ℝ)
    rw [Set.Icc.coe_top]
    norm_num)

/-- Near the top circle of the annulus every lower twist is the identity. -/
theorem lowerTwist_eventuallyEq_id (r : ℝ) (z : Circle) :
    lowerTwist r =ᶠ[nhds ((z, ⊤) : Circle × Icc (0 : ℝ) 1)] id := by
  have hopen : IsOpen {p : Circle × Icc (0 : ℝ) 1 | 2 / 3 < (p.2 : ℝ)} :=
    isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
  have hmem : ((z, ⊤) : Circle × Icc (0 : ℝ) 1) ∈
      {p : Circle × Icc (0 : ℝ) 1 | 2 / 3 < (p.2 : ℝ)} := by
    change (2 / 3 : ℝ) < ((⊤ : Icc (0 : ℝ) 1) : ℝ)
    rw [Set.Icc.coe_top]
    norm_num
  filter_upwards [hopen.mem_nhds hmem] with p hp
  exact lowerTwist_apply_of_ge r (le_of_lt hp)

/-- A lower twist preserves every orientation of the annulus: it is a diffeomorphism of a
connected manifold that is the identity near the top circle. -/
theorem lowerTwist_preserves
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1)) (r : ℝ) :
    o.Preserves o (lowerTwist r) := by
  intro x
  have hd : ∀ (r : ℝ) (y : Circle × Icc (0 : ℝ) 1),
      MDifferentiableAt ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) (lowerTwist r) y :=
    fun r y => (contMDiff_lowerTwist r).mdifferentiableAt (by simp)
  have hinv : ∀ (r : ℝ) (y : Circle × Icc (0 : ℝ) 1), lowerTwist (-r) (lowerTwist r y) = y := by
    intro r y
    rw [← Homeomorph.mul_apply, ← lowerTwist_add, neg_add_cancel, lowerTwist_zero,
      Homeomorph.one_apply]
  have hbij : ∀ y, Function.Bijective
      (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) (lowerTwist r) y) := fun y =>
    Manifold.bijective_mfderiv_of_inverse (g := lowerTwist (-r)) (hd r y) (hd (-r) _)
      (Filter.Eventually.of_forall fun y => hinv r y)
      (Filter.Eventually.of_forall fun y => by simpa using hinv (-r) y)
  refine Manifold.Orientation.PreservesAt.of_isPreconnected (U := univ) isPreconnected_univ
    (fun y _ => (contMDiff_lowerTwist r).contMDiffAt.of_le (by simp)) (fun y _ => hbij y)
    (mem_univ ((1, ⊤) : Circle × Icc (0 : ℝ) 1)) ?_ (mem_univ x)
  exact (Manifold.Orientation.preservesAt_id o _).congr_of_eventuallyEq
    (lowerTwist_eventuallyEq_id r 1).symm

/-- The `m`-th power of the twist by `s` turns is the twist by `m s` turns. -/
theorem twist_pow (s : ℝ) (m : ℕ) : twist s ^ m = twist (m * s) := by
  induction m with
  | zero => simp [twist_zero]
  | succ m ih =>
    rw [pow_succ, ih, ← twist_add]
    congr 1
    push_cast
    ring

/-- Powers of a point of the circle given by an angle. -/
theorem circleExp_pow (x : ℝ) (m : ℕ) : Circle.exp x ^ m = Circle.exp (m * x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, ← Circle.exp_add]
    congr 1
    push_cast
    ring

/-- The `k`-th roots of unity on the top circle of the annulus, a set of `k` marked points on
one boundary circle. -/
def topRoots (k : ℕ) : Set (Circle × Icc (0 : ℝ) 1) := {p | p.1 ^ k = 1 ∧ p.2 = ⊤}

/-- The point `1` of the top circle is a `k`-th root of unity. -/
theorem one_top_mem_topRoots (k : ℕ) : ((1, ⊤) : Circle × Icc (0 : ℝ) 1) ∈ topRoots k :=
  ⟨one_pow k, rfl⟩

/-- For `k ≠ 0` there are finitely many `k`-th roots of unity on the top circle. -/
theorem finite_topRoots {k : ℕ} (hk : k ≠ 0) : (topRoots k).Finite := by
  have h2 : {w : ℂ | w ^ k = 1}.Finite := by
    refine Set.Finite.subset (Polynomial.nthRootsFinset k (1 : ℂ)).finite_toSet fun w hw => ?_
    exact (Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hk) 1).2 hw
  have h1 : {z : Circle | z ^ k = 1}.Finite := by
    refine Set.Finite.subset (h2.preimage Circle.coe_injective.injOn) fun z hz => ?_
    have h3 : ((z ^ k : Circle) : ℂ) = ((1 : Circle) : ℂ) := congrArg _ hz
    simpa using h3
  refine Set.Finite.subset (h1.image fun z => ((z, ⊤) : Circle × Icc (0 : ℝ) 1)) ?_
  rintro ⟨z, t⟩ ⟨hz, ht⟩
  exact ⟨z, hz, by rw [show t = ⊤ from ht]⟩

/-- The twist by `n / k` turns maps the `k`-th roots of unity on the top circle to `k`-th roots
of unity on the top circle. -/
theorem twist_mapsTo_topRoots {k : ℕ} (hk : k ≠ 0) (n : ℤ) :
    MapsTo (twist (n / k)) (topRoots k) (topRoots k) := by
  rintro ⟨z, t⟩ ⟨hz, ht⟩
  change z ^ k = 1 at hz
  change t = ⊤ at ht
  subst ht
  rw [twist_apply_top]
  refine ⟨?_, rfl⟩
  change (z * Circle.exp (2 * Real.pi * ((n : ℝ) / k))) ^ k = 1
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have h : (k : ℝ) * (2 * Real.pi * ((n : ℝ) / k)) = (n : ℝ) * (2 * Real.pi) := by
    field_simp
  rw [mul_pow, hz, one_mul, circleExp_pow, h, Circle.exp_int_mul_two_pi]

/-- The twist by `n / k` turns permutes the `k`-th roots of unity on the top circle. -/
theorem twist_image_topRoots {k : ℕ} (hk : k ≠ 0) (n : ℤ) :
    twist (n / k) '' topRoots k = topRoots k := by
  refine Subset.antisymm (twist_mapsTo_topRoots hk n).image_subset fun p hp => ?_
  refine ⟨twist (((-n : ℤ) : ℝ) / k) p, twist_mapsTo_topRoots hk (-n) hp, ?_⟩
  rw [← Homeomorph.mul_apply, ← twist_add]
  have h : (n : ℝ) / k + ((-n : ℤ) : ℝ) / k = 0 := by
    push_cast
    ring
  rw [h, twist_zero, Homeomorph.one_apply]

/-- A twist that maps the point `1` of the top circle to a `k`-th root of unity is a twist by
`n / k` turns for a whole number `n`. -/
theorem exists_int_of_twist_mem_topRoots {k : ℕ} (hk : k ≠ 0) {s : ℝ}
    (h : twist s ((1, ⊤) : Circle × Icc (0 : ℝ) 1) ∈ topRoots k) : ∃ n : ℤ, s = n / k := by
  rw [twist_apply_top, one_mul] at h
  have h1 : Circle.exp (2 * Real.pi * s) ^ k = 1 := h.1
  rw [circleExp_pow] at h1
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h1
  refine ⟨n, ?_⟩
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h2 : (2 * Real.pi) * ((k : ℝ) * s) = (2 * Real.pi) * n :=
    calc (2 * Real.pi) * ((k : ℝ) * s) = (k : ℝ) * (2 * Real.pi * s) := by ring
      _ = (n : ℝ) * (2 * Real.pi) := hn
      _ = (2 * Real.pi) * n := by ring
  have h3 : (k : ℝ) * s = n := mul_left_cancel₀ hpi h2
  rw [eq_div_iff hk', ← h3]
  ring

/-- For `0 < j < k` the twist by `j / k` turns moves the point `1` of the top circle. -/
theorem twist_apply_one_top_ne {k j : ℕ} (hj : 0 < j) (hjk : j < k) :
    twist ((j : ℝ) / k) ((1, ⊤) : Circle × Icc (0 : ℝ) 1) ≠ (1, ⊤) := by
  intro h
  rw [twist_apply_top, one_mul] at h
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (congrArg Prod.fst h)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hj.trans hjk
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h2 : (2 * Real.pi) * ((j : ℝ) / k) = (2 * Real.pi) * n := by
    rw [hn]
    ring
  have h3 : (j : ℝ) / k = n := mul_left_cancel₀ hpi h2
  have h4 : (0 : ℝ) < (j : ℝ) / k := div_pos (by exact_mod_cast hj) hk'
  have h5 : (j : ℝ) / k < 1 := (div_lt_one hk').2 (by exact_mod_cast hjk)
  rw [h3] at h4 h5
  have h6 : (0 : ℤ) < n := by exact_mod_cast h4
  have h7 : n < (1 : ℤ) := by exact_mod_cast h5
  omega

/-- A lower twist fixes every root of unity on the top circle, so it maps them onto
themselves. -/
theorem lowerTwist_image_topRoots (r : ℝ) (k : ℕ) : lowerTwist r '' topRoots k = topRoots k := by
  have h : ∀ p ∈ topRoots k, lowerTwist r p = id p := by
    rintro ⟨z, t⟩ ⟨-, ht⟩
    change t = ⊤ at ht
    subst ht
    exact lowerTwist_apply_top r z
  rw [Set.image_congr h, Set.image_id]

end Surface.AnnulusTwist
