/-
An injective loop in the punctured plane winds at most once around the puncture.
-/
import Canon.Lemmas.Surface.SimpleLoop
import Canon.Lemmas.Surface.Disc
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Embedded circles wind at most once

For a loop `γ` in the plane that misses the point `p`, the winding number of `γ` around `p` is
the degree of the direction map `z ↦ (γ z - p) / ‖γ z - p‖` of the circle.  This file proves that
an injective loop has winding number `0`, `1` or `-1` around every point off the loop
(`Surface.SimpleLoop.natAbs_degree_directionFrom_le_one`).

If the winding number `d` around the origin had absolute value `n ≥ 2`, the loop would have a
continuous `n`-th root, an injective loop of winding number `±1` that is disjoint from its
rotation by the angle `2π / n`; this contradicts `Surface.SimpleLoop.nonempty_inter_image`.
-/

open Set Metric Topology

namespace Surface.SimpleLoop

variable {Y : Type*} [TopologicalSpace Y]

/-- If the origin lies in the unbounded connected component of the complement of a compact loop
(more generally, of the image of a compact space), then the loop does not wind around the origin:
its direction map seen from the origin is null-homotopic. -/
theorem nullhomotopic_directionFrom_of_not_isBounded [CompactSpace Y] (γ : C(Y, ℂ))
    (h0 : ∀ y, γ y ≠ 0) (hU : ¬ Bornology.IsBounded (connectedComponentIn (range γ)ᶜ 0)) :
    (Disc.directionFrom 0 γ h0).Nullhomotopic := by
  obtain ⟨M, hM⟩ := (isCompact_range γ.continuous).isBounded.exists_norm_le
  have hM' : ∀ y, ‖γ y‖ ≤ M := fun y => hM _ (mem_range_self y)
  -- a far away point of the component of the origin
  obtain ⟨q, hqU, hq'⟩ : ∃ q ∈ connectedComponentIn (range γ)ᶜ 0, max M 0 < ‖q‖ := by
    by_contra hnot
    refine hU ((isBounded_closedBall (x := (0 : ℂ)) (r := max M 0)).subset fun q hq => ?_)
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    exact hnot ⟨q, hq, not_le.1 hlt⟩
  have hq : M < ‖q‖ := lt_of_le_of_lt (le_max_left _ _) hq'
  have h0mem : (0 : ℂ) ∈ (range γ)ᶜ := by
    rintro ⟨y, hy⟩
    exact h0 y hy
  have hopen : IsOpen (connectedComponentIn (range γ)ᶜ 0) :=
    (isCompact_range γ.continuous).isClosed.isOpen_compl.connectedComponentIn
  have hpc : IsPathConnected (connectedComponentIn (range γ)ᶜ 0) :=
    hopen.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 h0mem)
  obtain ⟨σ, hσ⟩ := hpc.joinedIn 0 (mem_connectedComponentIn h0mem) q hqU
  have hσγ : ∀ (t : unitInterval) (y : Y), γ y ≠ σ t := by
    intro t y h
    exact connectedComponentIn_subset _ _ (hσ t) ⟨y, h⟩
  have hqγ : ∀ (t : unitInterval) (y : Y), ((1 - (t : ℝ) : ℝ) : ℂ) * γ y ≠ q := by
    intro t y h
    have h1 : ‖((1 - (t : ℝ) : ℝ) : ℂ) * γ y‖ ≤ M := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
      have h2 : (1 - (t : ℝ)) * ‖γ y‖ ≤ 1 * ‖γ y‖ :=
        mul_le_mul_of_nonneg_right (by linarith [t.2.1]) (norm_nonneg _)
      linarith [hM' y]
    rw [h] at h1
    linarith
  have hq0 : -q ≠ 0 := by
    intro h
    rw [neg_eq_zero] at h
    rw [h, norm_zero] at hq'
    exact absurd hq' (not_lt.2 (le_max_right _ _))
  -- first homotopy: move the point of view from the origin to `q` along the path
  have hom1 : (Disc.directionFrom 0 γ h0).Homotopic
      (Disc.directionFrom q γ fun y => by simpa using hσγ 1 y) := by
    refine ⟨⟨⟨fun ty => Disc.direction ⟨γ ty.2 - σ ty.1, sub_ne_zero.2 (hσγ ty.1 ty.2)⟩, ?_⟩,
      ?_, ?_⟩⟩
    · exact Disc.continuous_direction.comp (Continuous.subtype_mk (by fun_prop) _)
    · intro y
      apply Circle.ext
      simp [Disc.coe_directionFrom, Disc.coe_direction]
    · intro y
      apply Circle.ext
      simp [Disc.coe_directionFrom, Disc.coe_direction]
  -- second homotopy: shrink the loop to the origin, seen from the far point `q`
  have hom2 : (Disc.directionFrom q γ fun y => by simpa using hσγ 1 y).Homotopic
      (ContinuousMap.const Y (Disc.direction ⟨-q, hq0⟩)) := by
    refine ⟨⟨⟨fun ty => Disc.direction ⟨((1 - (ty.1 : ℝ) : ℝ) : ℂ) * γ ty.2 - q,
      sub_ne_zero.2 (hqγ ty.1 ty.2)⟩, ?_⟩, ?_, ?_⟩⟩
    · exact Disc.continuous_direction.comp (Continuous.subtype_mk (by fun_prop) _)
    · intro y
      apply Circle.ext
      simp [Disc.coe_directionFrom, Disc.coe_direction]
    · intro y
      apply Circle.ext
      simp [Disc.coe_direction]
  exact ⟨_, hom1.trans hom2⟩

/-- A loop in the punctured plane whose winding number around the origin is `ε * n`, with
`n ≠ 0`, has a continuous `n`-th root, and the root has winding number `ε`. -/
theorem exists_root_of_degree {γ : C(Circle, ℂ)} (h0 : ∀ z, γ z ≠ 0) {n : ℕ} (hn : n ≠ 0)
    {ε : ℤ} (hd : Circle.degree (Disc.directionFrom 0 γ h0) = ε * n) :
    ∃ (γ' : C(Circle, ℂ)) (h0' : ∀ z, γ' z ≠ 0), (∀ z, γ' z ^ n = γ z) ∧
      Circle.degree (Disc.directionFrom 0 γ' h0') = ε := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  -- the direction map is `z ↦ z ^ (ε * n) * exp (φ z)`
  have hw := Circle.degree_zpow_mul_zpow (Disc.directionFrom 0 γ h0)
    ⟨fun z : Circle => z ^ (ε * n), continuous_zpow _⟩ 1 (-1)
  rw [hd, Circle.degree_zpow] at hw
  obtain ⟨φ, hφ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero (hw.trans (by ring))
  have hu : ∀ z, Disc.directionFrom 0 γ h0 z = z ^ (ε * n) * Circle.exp (φ z) := by
    intro z
    have h1 := hφ z
    simp only [ContinuousMap.coe_mk, zpow_one, zpow_neg_one] at h1
    rw [mul_inv_eq_iff_eq_mul] at h1
    rw [h1, mul_comm]
  -- the root of the direction map
  let v : C(Circle, Circle) := ⟨fun z => z ^ ε * Circle.exp (φ z / n), by fun_prop⟩
  have hv : ∀ z, v z ^ n = Disc.directionFrom 0 γ h0 z := by
    intro z
    rw [hu z]
    show (z ^ ε * Circle.exp (φ z / n)) ^ n = z ^ (ε * n) * Circle.exp (φ z)
    rw [mul_pow, ← zpow_natCast (z ^ ε) n, ← zpow_mul, ← Circle.exp_natCast_mul,
      mul_div_cancel₀ _ hn']
  have hr : ∀ z, 0 < ‖γ z‖ ^ ((n : ℝ)⁻¹) := fun z =>
    Real.rpow_pos_of_pos (norm_pos_iff.2 (h0 z)) _
  let γ' : C(Circle, ℂ) := ⟨fun z => ((‖γ z‖ ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) * (v z : ℂ),
    (Complex.continuous_ofReal.comp ((continuous_norm.comp γ.continuous).rpow_const
      fun z => Or.inl (norm_ne_zero_iff.2 (h0 z)))).mul
      (continuous_subtype_val.comp v.continuous)⟩
  have hγ' : ∀ z, γ' z = ((‖γ z‖ ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) * (v z : ℂ) := fun z => rfl
  have h0' : ∀ z, γ' z ≠ 0 := fun z =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 (hr z).ne') (Circle.coe_ne_zero _)
  refine ⟨γ', h0', fun z => ?_, ?_⟩
  · rw [hγ', mul_pow, ← Complex.ofReal_pow, Real.rpow_inv_natCast_pow (norm_nonneg _) hn,
      ← Circle.coe_pow, hv z, Disc.coe_directionFrom, sub_zero,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 z)))]
  · have hdir : Disc.directionFrom 0 γ' h0' = v := by
      ext z : 1
      apply Circle.ext
      rw [Disc.coe_directionFrom, sub_zero, hγ', norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hr z).le, Circle.norm_coe, mul_one,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (hr z).ne')]
    rw [hdir]
    have hE : Circle.degree ⟨fun z : Circle => Circle.exp (φ z / n), by fun_prop⟩ = 0 := by
      refine Circle.degree_eq_of_lift (F := fun t => φ (Circle.exp t) / n) (by fun_prop)
        (fun t => rfl) (t := 0) ?_
      simp only [Int.cast_zero, zero_mul, add_zero]
      rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
    have hv' := Circle.degree_zpow_mul_zpow (ContinuousMap.id Circle)
      ⟨fun z : Circle => Circle.exp (φ z / n), by fun_prop⟩ ε 1
    rw [Circle.degree_id, hE] at hv'
    have hveq : v = ⟨fun z => (ContinuousMap.id Circle) z ^ ε *
        (⟨fun z : Circle => Circle.exp (φ z / n), by fun_prop⟩ : C(Circle, Circle)) z ^ (1 : ℤ),
        ((continuous_zpow ε).comp (ContinuousMap.id Circle).continuous).mul
          ((continuous_zpow 1).comp
            (⟨fun z : Circle => Circle.exp (φ z / n), by fun_prop⟩ :
              C(Circle, Circle)).continuous)⟩ := by
      ext z : 1
      simp [v]
    rw [hveq, hv']
    ring

/-- **An injective loop winds at most once around the origin.**  If `γ` is an injective loop in
the plane that misses the origin, the degree of its direction map `z ↦ γ z / ‖γ z‖` is `0`, `1`
or `-1`. -/
theorem natAbs_degree_directionFrom_zero_le_one (γ : C(Circle, ℂ)) (hγ : Function.Injective γ)
    (h0 : ∀ z, γ z ≠ 0) : (Circle.degree (Disc.directionFrom 0 γ h0)).natAbs ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have hn : (Circle.degree (Disc.directionFrom 0 γ h0)).natAbs ≠ 0 := by omega
  have hε : Circle.degree (Disc.directionFrom 0 γ h0) =
      (Circle.degree (Disc.directionFrom 0 γ h0)).sign *
        ((Circle.degree (Disc.directionFrom 0 γ h0)).natAbs : ℤ) :=
    (Int.sign_mul_natAbs _).symm
  have hε0 : (Circle.degree (Disc.directionFrom 0 γ h0)).sign ≠ 0 := by
    rw [Ne, Int.sign_eq_zero_iff_zero]
    intro h
    rw [h] at hn
    exact hn rfl
  obtain ⟨γ', h0', hpow, hdeg⟩ := exists_root_of_degree h0 hn hε
  -- the origin lies in a bounded component of the complement of the root
  have hb : Bornology.IsBounded (connectedComponentIn (range γ')ᶜ 0) := by
    by_contra hnb
    have hnull := nullhomotopic_directionFrom_of_not_isBounded γ' h0' hnb
    rw [← Circle.degree_eq_zero_iff_nullhomotopic, hdeg] at hnull
    exact hε0 hnull
  -- the root is disjoint from its rotation
  have hζ := Complex.isPrimitiveRoot_exp _ hn
  have hζ0 : Complex.exp (2 * Real.pi * Complex.I /
      ((Circle.degree (Disc.directionFrom 0 γ h0)).natAbs : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨x, ⟨z, hz⟩, ⟨_, ⟨w, rfl⟩, hw⟩⟩ := nonempty_inter_image
    (isCompact_range γ'.continuous) (isConnected_range γ'.continuous)
    (fun ⟨z, hz⟩ => h0' z hz) hb (Homeomorph.mulLeft₀ _ hζ0) (by simp) hn
    (fun z => by
      rw [Homeomorph.coe_mulLeft₀, mul_left_iterate_apply, hζ.pow_eq_one, one_mul])
  have hw' : Complex.exp (2 * Real.pi * Complex.I /
      ((Circle.degree (Disc.directionFrom 0 γ h0)).natAbs : ℂ)) * γ' w = x := hw
  have h1 : γ z = γ w := by
    rw [← hpow z, ← hpow w, hz, ← hw', mul_pow, hζ.pow_eq_one, one_mul]
  have hzw := hγ h1
  rw [hzw] at hz
  have h2 : Complex.exp (2 * Real.pi * Complex.I /
      ((Circle.degree (Disc.directionFrom 0 γ h0)).natAbs : ℂ)) = 1 := by
    refine mul_right_cancel₀ (h0' w) ?_
    rw [hw', one_mul, hz]
  exact hζ.ne_one hlt h2

/-- **An injective loop winds at most once around any point.**  If `γ` is an injective loop in
the plane that misses the point `p`, the degree of its direction map
`z ↦ (γ z - p) / ‖γ z - p‖` is `0`, `1` or `-1`. -/
theorem natAbs_degree_directionFrom_le_one (γ : C(Circle, ℂ)) (hγ : Function.Injective γ)
    (p : ℂ) (hp : ∀ z, γ z ≠ p) : (Circle.degree (Disc.directionFrom p γ hp)).natAbs ≤ 1 := by
  have h0 : ∀ z, (⟨fun z => γ z - p, by fun_prop⟩ : C(Circle, ℂ)) z ≠ 0 := fun z =>
    sub_ne_zero.2 (hp z)
  have heq : Disc.directionFrom p γ hp =
      Disc.directionFrom 0 (⟨fun z => γ z - p, by fun_prop⟩ : C(Circle, ℂ)) h0 := by
    ext z : 1
    apply Circle.ext
    simp [Disc.coe_directionFrom]
  rw [heq]
  exact natAbs_degree_directionFrom_zero_le_one _ (fun z w h => hγ (sub_left_injective h)) h0

end Surface.SimpleLoop
