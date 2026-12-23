import Canon.Lemmas.Manifold3.ComplexSphere.Quaternion
import Canon.Lemmas.Manifold3.ComplexSphere.CellPoint
import Canon.Lemmas.Manifold3.LensSpace.Covering
import Canon.Lemmas.HomotopyGroup.SphereConnectivity
import Canon.Lemmas.Topology.CubeGauge

/-!
# Deforming an equivariant map into the unit quaternions to a map trivial on the cell boundaries

Let `ζ = exp (2πi/p)`. The sphere is cut by the discs `{z ∈ ℝ≥0 ζ ^ n}` into `p` cells
`cellPoint (φ, w)`, `n ≤ p φ ≤ n + 1`, which the rotation `T = (ζ, ζ ^ q)` permutes. A map `D` into
the unit quaternions is equivariant when `D ∘ T = twist η ∘ D`. An equivariant map is determined by
its values on one cell; it is deformed through equivariant maps to one that is `1` on the boundary
of the cells, first on the axis `z = 0`, as the group is simply connected, then on the discs, as
its second homotopy group is trivial.

## Main results

* `Manifold3.ComplexSphere.exists_equivariant_extension`,
  `Manifold3.ComplexSphere.eq_of_equivariant_of_cell`: extension from one cell, and uniqueness.
* `Manifold3.ComplexSphere.exists_equivariant_homotopy_one_on_cell_boundary`: the deformation.
-/

open Metric Set
open scoped Quaternion unitInterval Topology Topology.Homotopy

namespace Manifold3.ComplexSphere

variable {p : ℕ} {q : ℤ} {η : Circle}

/-- The angle `2π n / p` gives the `n`-th power of `exp (2πi/p)`. -/
theorem exp_two_pi_mul_div (p : ℕ) (n : ℤ) :
    Circle.exp (2 * Real.pi * ((n : ℝ) / p)) = Circle.exp (2 * Real.pi / p) ^ n := by
  rw [← Circle.exp_zsmul, zsmul_eq_mul]
  congr 1
  ring

/-- An equivariant map intertwines the powers of the rotation with the powers of the twist. -/
theorem equivariant_zpow {ζ a : Circle}
    {D : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → sphere (0 : ℍ[ℝ]) 1}
    (hD : ∀ x, D (rot ζ a x) = twist η (D x)) (n : ℤ) :
    ∀ x, D (rot (ζ ^ n) (a ^ n) x) = twist (η ^ n) (D x) := by
  induction n using Int.induction_on with
  | zero => intro x; simp [twist_one]
  | succ k ih =>
    intro x
    rw [zpow_add_one, zpow_add_one, mul_comm _ ζ, mul_comm _ a, rot_mul, hD, ih, ← twist_mul,
      zpow_add_one, mul_comm]
  | pred k ih =>
    intro x
    have h := hD (rot (ζ ^ (-(k : ℤ) - 1)) (a ^ (-(k : ℤ) - 1)) x)
    rw [← rot_mul, ← zpow_one_add, ← zpow_one_add, add_sub_cancel, ih] at h
    have h2 := congrArg (twist η⁻¹) h
    rw [← twist_mul, ← twist_mul, inv_mul_cancel, twist_one] at h2
    rw [← h2, zpow_sub_one, mul_comm]

/-- Shifting the parameter of the cells by `n` applies the `n`-th power of the rotation. -/
theorem cellPoint_shift (n : ℤ) (φ : ℝ) (w : closedBall (0 : ℂ) 1) :
    cellPoint (φ + (n : ℝ) / p, cellDiscRot (Circle.exp (2 * Real.pi / p) ^ (q * n)) w) =
      rot (Circle.exp (2 * Real.pi / p) ^ n) (Circle.exp (2 * Real.pi / p) ^ (q * n))
        (cellPoint (φ, w)) := by
  rw [cellPoint_add, exp_two_pi_mul_div]

/-- Two equivariant maps that agree on one cell are equal. -/
theorem eq_of_equivariant_of_cell (hp : p ≠ 0)
    {D D' : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → sphere (0 : ℍ[ℝ]) 1}
    (hD : ∀ x, D (rot (Circle.exp (2 * Real.pi / p)) (Circle.exp (2 * Real.pi / p) ^ q) x) =
      twist η (D x))
    (hD' : ∀ x, D' (rot (Circle.exp (2 * Real.pi / p)) (Circle.exp (2 * Real.pi / p) ^ q) x) =
      twist η (D' x))
    (h : ∀ (s : I) (w : closedBall (0 : ℂ) 1),
      D (cellPoint ((s : ℝ) / p, w)) = D' (cellPoint ((s : ℝ) / p, w))) :
    ∀ x, D x = D' x := by
  intro x
  obtain ⟨φ, w, rfl⟩ := exists_cellPoint_eq x
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  set ζ := Circle.exp (2 * Real.pi / p)
  set n := ⌊(p : ℝ) * φ⌋ with hn
  let s : I := ⟨Int.fract ((p : ℝ) * φ), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hφ : (φ : ℝ) = (s : ℝ) / p + (n : ℝ) / p := by
    rw [← add_div, eq_div_iff hp', mul_comm, hn]
    exact (Int.fract_add_floor _).symm
  have hw : cellDiscRot (ζ ^ (q * n)) (cellDiscRot (ζ ^ (q * n))⁻¹ w) = w := by
    rw [← discRot_mul, mul_inv_cancel, discRot_one]
  rw [hφ, ← hw, cellPoint_shift, zpow_mul, equivariant_zpow hD, equivariant_zpow hD', h]

/-- **Equivariant extension from a cell**, with a compact parameter space: a map on the cell
whose end discs correspond under the twist, and that does not depend on the height over the
boundary circle, extends to an equivariant map of the sphere. -/
theorem exists_equivariant_extension (hp : p ≠ 0) (hη : η ^ p = 1) {T : Type*} [TopologicalSpace T]
    [CompactSpace T] [T2Space T] (ψ : C(T × I × closedBall (0 : ℂ) 1, sphere (0 : ℍ[ℝ]) 1))
    (hglue : ∀ t w, ψ (t, 1, w) =
      twist η (ψ (t, 0, cellDiscRot (Circle.exp (2 * Real.pi / p) ^ (-q)) w)))
    (hbd : ∀ t s (w : closedBall (0 : ℂ) 1), ‖(w : ℂ)‖ = 1 → ψ (t, s, w) = ψ (t, 0, w)) :
    ∃ K : C(T × sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : ℍ[ℝ]) 1),
      (∀ t (s : I) w, K (t, cellPoint ((s : ℝ) / p, w)) = ψ (t, s, w)) ∧
      ∀ t x, K (t, rot (Circle.exp (2 * Real.pi / p)) (Circle.exp (2 * Real.pi / p) ^ q) x) =
        twist η (K (t, x)) := by
  set ζ := Circle.exp (2 * Real.pi / p) with hζ
  have hζp : ζ ^ p = 1 := Circle.exp_two_pi_div_pow_self p
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  let f : ℤ → C(I × (T × closedBall (0 : ℂ) 1), sphere (0 : ℍ[ℝ]) 1) := fun n =>
    ⟨fun x => twist (η ^ n) (ψ (x.2.1, x.1, cellDiscRot (ζ ^ (-(q * n))) x.2.2)),
      (continuous_twist _).comp (ψ.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.prodMk ((continuous_discRot _).comp
          (continuous_snd.comp continuous_snd)))))⟩
  have hf : ∀ n x, f n (1, x) = f (n + 1) (0, x) := by
    rintro n ⟨t, w⟩
    simp only [f, ContinuousMap.coe_mk]
    rw [hglue, ← discRot_mul, ← twist_mul, ← zpow_add_one, ← zpow_add]
    congr 4
    ring
  obtain ⟨Ψ, hΨ⟩ := exists_continuousMap_intervals f hf
  -- the values one step further
  have hstep : ∀ (r : ℝ) t w, Ψ (r + 1, (t, cellDiscRot (ζ ^ q) w)) = twist η (Ψ (r, (t, w))) := by
    intro r t w
    obtain ⟨n, s, rfl⟩ : ∃ (n : ℤ) (s : I), (n : ℝ) + s = r :=
      ⟨⌊r⌋, ⟨Int.fract r, Int.fract_nonneg r, (Int.fract_lt_one r).le⟩, Int.floor_add_fract r⟩
    rw [show (n : ℝ) + s + 1 = ((n + 1 : ℤ) : ℝ) + s by push_cast; ring, hΨ, hΨ]
    simp only [f, ContinuousMap.coe_mk]
    rw [← twist_mul, ← discRot_mul, ← zpow_add, ← zpow_one_add, add_comm 1 n]
    congr 4
    ring
  have hperiod : ∀ (r : ℝ) x, Ψ (r + p, x) = Ψ (r, x) := by
    intro r x
    obtain ⟨n, s, rfl⟩ : ∃ (n : ℤ) (s : I), (n : ℝ) + s = r :=
      ⟨⌊r⌋, ⟨Int.fract r, Int.fract_nonneg r, (Int.fract_lt_one r).le⟩, Int.floor_add_fract r⟩
    rw [show (n : ℝ) + s + (p : ℝ) = ((n + p : ℤ) : ℝ) + s by push_cast; ring, hΨ, hΨ]
    simp only [f, ContinuousMap.coe_mk]
    have hn : n + p ≡ n [ZMOD p] := Int.modEq_iff_dvd.2 ⟨-1, by ring⟩
    rw [zpow_eq_zpow_of_modEq hη hn, zpow_eq_zpow_of_modEq hζp (hn.mul_left q).neg]
  have hbd' : ∀ t (r : ℝ) (w : closedBall (0 : ℂ) 1), ‖(w : ℂ)‖ = 1 →
      Ψ (r, (t, w)) = Ψ (0, (t, w)) := by
    intro t r w hw
    have hw' : ∀ n : ℤ, ‖(cellDiscRot (ζ ^ (-(q * n))) w : ℂ)‖ = 1 := fun n => by
      rw [norm_discRot, hw]
    have hc : ∀ (n : ℤ) (s : I), Ψ ((n : ℝ) + s, (t, w)) = Ψ (((n : ℝ)), (t, w)) := by
      intro n s
      have h0 := hΨ n 0 (t, w)
      rw [show (((0 : I) : ℝ)) = 0 from rfl, add_zero] at h0
      rw [hΨ, h0]
      exact congrArg (twist (η ^ n)) (hbd t s _ (hw' n))
    have hP : Function.Periodic (fun n : ℤ => Ψ ((n : ℝ), (t, w))) 1 := by
      intro n
      have h := hc n 1
      rw [show (((1 : I) : ℝ)) = 1 from rfl] at h
      exact (congrArg (fun c : ℝ => Ψ (c, (t, w))) (Int.cast_add n 1)).trans
        (by rw [Int.cast_one]; exact h)
    have h := hc ⌊r⌋ ⟨Int.fract r, Int.fract_nonneg r, (Int.fract_lt_one r).le⟩
    rw [Int.floor_add_fract] at h
    rw [h]
    simpa using hP.int_mul ⌊r⌋ 0
  obtain ⟨K, hK⟩ := exists_comp_cellPoint (Y := sphere (0 : ℍ[ℝ]) 1)
    ⟨fun x : T × ℝ × closedBall (0 : ℂ) 1 => Ψ ((p : ℝ) * x.2.1, (x.1, x.2.2)),
      Ψ.continuous.comp ((continuous_const.mul (continuous_fst.comp continuous_snd)).prodMk
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩
    (fun t φ w => by simp only [ContinuousMap.coe_mk, mul_add, mul_one, hperiod])
    (fun t φ w hw => by simp only [ContinuousMap.coe_mk, hbd' t _ w hw, mul_zero])
  refine ⟨K, fun t s w => ?_, fun t x => ?_⟩
  · rw [hK]
    have h := hΨ 0 s (t, w)
    simp only [f, ContinuousMap.coe_mk, Int.cast_zero, zero_add, zpow_zero, mul_zero, neg_zero,
      twist_one, discRot_one] at h
    rw [← h, ContinuousMap.coe_mk, mul_div_cancel₀ _ hp']
  · obtain ⟨φ, w, rfl⟩ := exists_cellPoint_eq x
    have h := cellPoint_shift (p := p) (q := q) 1 φ w
    rw [zpow_one, mul_one, Int.cast_one] at h
    rw [← h, hK, hK]
    simp only [ContinuousMap.coe_mk]
    rw [mul_add, mul_one_div_cancel hp', hstep]

/-- An equivariant map that is a difference of equivariant maps: products and inverses of
equivariant maps are equivariant. -/
theorem equivariant_mul_inv {T : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 →
      sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    {D D' : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → sphere (0 : ℍ[ℝ]) 1}
    (hD : ∀ x, D (T x) = twist η (D x)) (hD' : ∀ x, D' (T x) = twist η (D' x))
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    D (T x) * (D' (T x))⁻¹ = twist η (D x * (D' x)⁻¹) := by
  rw [hD, hD', map_mul, map_inv]

/-- The unit quaternions are simply connected. -/
theorem simplyConnectedSpace_unitQuaternion :
    SimplyConnectedSpace (sphere (0 : ℍ[ℝ]) 1) := by
  refine Metric.simplyConnectedSpace_sphere ?_
  rw [← Module.finrank_eq_rank, Quaternion.finrank_eq_four]
  norm_num

/-- A loop of dimension two in the unit quaternions is null-homotopic relative to the boundary
circle of the disc. -/
theorem exists_homotopy_disc (δ : C(closedBall (0 : ℂ) 1, sphere (0 : ℍ[ℝ]) 1))
    (hδ : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ = 1 → δ w = 1) :
    ∃ H : C(I × closedBall (0 : ℂ) 1, sphere (0 : ℍ[ℝ]) 1), (∀ w, H (0, w) = 1) ∧
      (∀ w, H (1, w) = δ w) ∧ ∀ t (w : closedBall (0 : ℂ) 1), ‖(w : ℂ)‖ = 1 → H (t, w) = 1 := by
  obtain ⟨h, hh⟩ := Cube.exists_homeomorph_closedBall (E := ℂ)
    ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).trans Complex.equivRealProdCLM.symm)
  obtain ⟨e⟩ := nonempty_homeomorph_real_sphere
  have hsub : Subsingleton (HomotopyGroup (Fin 2) (sphere (0 : ℍ[ℝ]) 1) 1) := by
    have h := HomotopyGroup.subsingleton_of_homeomorph (N := Fin 2) (e.symm.trans toQuaternion)
      (EuclideanSpace.subsingleton_homotopyGroup_sphere_of_lt (a := 2) (b := 3) (by norm_num)
        (by norm_num) ((e.symm.trans toQuaternion).symm 1))
    rwa [Homeomorph.apply_symm_apply] at h
  let g : Ω^ (Fin 2) (sphere (0 : ℍ[ℝ]) 1) 1 :=
    ⟨δ.comp (h : C(Fin 2 → I, closedBall (0 : ℂ) 1)), fun v hv => hδ _ ((hh v).1 hv)⟩
  obtain ⟨F⟩ := (HomotopyGroup.subsingleton_iff.1 hsub g).symm
  refine ⟨F.toContinuousMap.comp ⟨fun x => (x.1, h.symm x.2),
    continuous_fst.prodMk (h.symm.continuous.comp continuous_snd)⟩, fun w => ?_, fun w => ?_,
    fun t w hw => ?_⟩
  · exact F.apply_zero _
  · exact (F.apply_one _).trans (congrArg δ (h.apply_symm_apply w))
  · exact F.eq_fst t ((hh _).2 (by rw [h.apply_symm_apply, hw]))

/-- **Deformation on the axis.** An equivariant map is homotopic through equivariant maps to one
that is `1` on the circle `z = 0`. -/
theorem exists_equivariant_homotopy_one_on_axis (hp : p ≠ 0) (hq : IsCoprime (p : ℤ) q)
    (hη : η ^ p = 1) (D : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : ℍ[ℝ]) 1))
    (hD : ∀ x, D (rot (Circle.exp (2 * Real.pi / p)) (Circle.exp (2 * Real.pi / p) ^ q) x) =
      twist η (D x)) :
    ∃ K : C(I × sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : ℍ[ℝ]) 1),
      (∀ x, K (0, x) = D x) ∧
      (∀ t x, K (t, rot (Circle.exp (2 * Real.pi / p)) (Circle.exp (2 * Real.pi / p) ^ q) x) =
        twist η (K (t, x))) ∧
      ∀ x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
        (x : EuclideanSpace ℂ (Fin 2)) 0 = 0 → K (1, x) = 1 := by
  have hsc := simplyConnectedSpace_unitQuaternion
  have hpc := pathConnectedSpace_unitQuaternion
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  set ζ := Circle.exp (2 * Real.pi / p) with hζ
  have hζp : ζ ^ p = 1 := Circle.exp_two_pi_div_pow_self p
  obtain ⟨c, r, hcr⟩ := hq
  have hqr : q * r ≡ 1 [ZMOD p] := Int.modEq_iff_dvd.2 ⟨c, by linear_combination -hcr⟩
  set ν := η ^ r with hν
  have hνq : ν ^ q = η := by
    rw [hν, ← zpow_mul, mul_comm, zpow_eq_zpow_of_modEq hη hqr, zpow_one]
  have hνp : ν ^ p = 1 := by
    rw [hν, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hη, one_zpow]
  -- the map on the axis, as a function of the angle
  let o : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  let A : C(ℝ, sphere (0 : ℍ[ℝ]) 1) :=
    ⟨fun φ => D (swap (cellPoint (φ, o))), D.continuous.comp (swap.continuous.comp
      (cellPoint.continuous.comp (continuous_id.prodMk continuous_const)))⟩
  have hA : ∀ (n : ℤ) φ, A (φ + (n : ℝ) / p) = twist (ν ^ n) (A φ) := by
    intro n φ
    have ho : ∀ b, cellDiscRot b o = o := fun b => Subtype.ext (mul_zero _)
    have h := equivariant_zpow hD (r * n) (swap (cellPoint (φ, o)))
    rw [hν, ← zpow_mul]
    refine Eq.trans (congrArg D ?_) h
    rw [← ho (ζ ^ (r * n)), cellPoint_add, exp_two_pi_mul_div, ← hζ, ← zpow_mul,
      zpow_eq_zpow_of_modEq hζp (a := q * (r * n)) (b := n)
        (by simpa [mul_assoc] using hqr.mul_right n), ho]
    apply ext <;> simp
  obtain ⟨τ⟩ := PathConnectedSpace.joined (1 : sphere (0 : ℍ[ℝ]) 1) (A 0)
  have hend : A (1 / p) = twist ν (A 0) := by
    have h := hA 1 0
    rwa [zero_add, Int.cast_one, zpow_one] at h
  let arc : Path (A 0) (twist ν (A 0)) :=
    { toFun := fun u => A ((u : ℝ) / p)
      continuous_toFun := A.continuous.comp (continuous_subtype_val.div_const _)
      source' := by simp
      target' := by rw [← hend]; simp }
  let τ' : Path 1 (twist ν (A 0)) := (τ.map (continuous_twist ν)).cast (map_one (twist ν)).symm rfl
  obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic (τ.trans arc) τ'
  -- a family of paths from `1` to the points of the arc, reparametrised
  let j : ℝ → I := projIcc 0 1 zero_le_one
  have hj : Continuous j := continuous_projIcc
  let g : C(I × I, sphere (0 : ℍ[ℝ]) 1) :=
    ⟨fun x => (τ.trans arc).extend ((1 / 2 + min (x.2 : ℝ) (1 / 2)) * x.1) *
        ((τ.trans arc) x.1)⁻¹ * F (j (max (2 * (x.2 : ℝ) - 1) 0), x.1),
      (((τ.trans arc).continuous_extend.comp (by fun_prop)).mul
        ((τ.trans arc).continuous.comp continuous_fst).inv).mul
        (F.continuous.comp ((hj.comp (by fun_prop)).prodMk continuous_fst))⟩
  have hg0 : ∀ u, g (0, u) = 1 := fun u => by simp [g]
  have hF0 : ∀ t, F (0, t) = (τ.trans arc) t := fun t => F.apply_zero t
  have hF1 : ∀ t, F (1, t) = τ' t := fun t => F.apply_one t
  have hgl : ∀ t, g (t, 0) = τ t := by
    intro t
    simp only [g, ContinuousMap.coe_mk]
    rw [show (((0 : I) : ℝ)) = 0 from rfl, min_eq_left (by norm_num), add_zero, mul_zero, zero_sub,
      max_eq_right (by norm_num), show j 0 = 0 from projIcc_left _, hF0,
      inv_mul_cancel_right, Path.extend_trans_of_le_half _ _ (by linarith [t.2.2]),
      ← mul_assoc, mul_one_div_cancel (two_ne_zero (α := ℝ)), one_mul, Path.extend_apply _ t.2]
  have hgr : ∀ t, g (t, 1) = twist ν (τ t) := by
    intro t
    simp only [g, ContinuousMap.coe_mk]
    rw [show (((1 : I) : ℝ)) = 1 from rfl, min_eq_right (by norm_num), add_halves, one_mul,
      Path.extend_apply _ t.2, mul_inv_cancel, one_mul,
      show max (2 * (1 : ℝ) - 1) 0 = 1 by norm_num, show j 1 = 1 from projIcc_right _, hF1]
    rfl
  have hg1 : ∀ u : I, g (1, u) = A (min (2 * (u : ℝ)) 1 / p) := by
    intro u
    simp only [g, ContinuousMap.coe_mk]
    rw [F.target, Path.target, inv_mul_cancel_right, show (((1 : I) : ℝ)) = 1 from rfl, mul_one,
      Path.extend_trans_of_half_le _ _ (by linarith [le_min u.2.1 (by norm_num : (0:ℝ) ≤ 1 / 2)]),
      show 2 * (1 / 2 + min (u : ℝ) (1 / 2)) - 1 = min (2 * (u : ℝ)) 1 by
        rw [mul_add, mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]; norm_num,
      Path.extend_apply _ ⟨le_min (by linarith [u.2.1]) zero_le_one, min_le_right _ _⟩]
    rfl
  let g' : C(I × I, sphere (0 : ℍ[ℝ]) 1) :=
    ⟨fun x => g (j (2 * x.1), x.2) * (A (min (2 * (x.2 : ℝ)) 1 / p))⁻¹ *
        A (((1 - max (2 * (x.1 : ℝ) - 1) 0) * min (2 * (x.2 : ℝ)) 1 +
          max (2 * (x.1 : ℝ) - 1) 0 * (x.2 : ℝ)) / p),
      ((g.continuous.comp ((hj.comp (by fun_prop)).prodMk continuous_snd)).mul
        (A.continuous.comp (by fun_prop)).inv).mul (A.continuous.comp (by fun_prop))⟩
  have hg'0 : ∀ u, g' (0, u) = 1 := by
    intro u
    simp [g', show j 0 = 0 from projIcc_left _, hg0]
  have hg'1 : ∀ u : I, g' (1, u) = A ((u : ℝ) / p) := by
    intro u
    have h2 : j 2 = 1 := projIcc_of_right_le _ (by norm_num)
    simp only [g', ContinuousMap.coe_mk]
    rw [show (((1 : I) : ℝ)) = 1 from rfl, mul_one, h2, hg1, mul_inv_cancel, one_mul,
      show max ((2 : ℝ) - 1) 0 = 1 by norm_num, sub_self, zero_mul, zero_add, one_mul]
  have hg'glue : ∀ t, g' (t, 1) = twist ν (g' (t, 0)) := by
    intro t
    simp only [g', ContinuousMap.coe_mk]
    rw [hgl, hgr, show (((1 : I) : ℝ)) = 1 from rfl, show (((0 : I) : ℝ)) = 0 from rfl, map_mul,
      map_mul, map_inv]
    norm_num
  -- the family for all angles
  let f : ℤ → C(I × I, sphere (0 : ℍ[ℝ]) 1) := fun n =>
    ⟨fun x => twist (ν ^ n) (g' (x.2, x.1)),
      (continuous_twist _).comp (g'.continuous.comp (continuous_snd.prodMk continuous_fst))⟩
  have hf : ∀ n t, f n (1, t) = f (n + 1) (0, t) := fun n t => by
    simp only [f, ContinuousMap.coe_mk, hg'glue]
    rw [← twist_mul, ← zpow_add_one]
  obtain ⟨Γ, hΓ⟩ := exists_continuousMap_intervals f hf
  have hΓshift : ∀ (k : ℤ) (a : ℝ) t, Γ (a + k, t) = twist (ν ^ k) (Γ (a, t)) := by
    intro k a t
    obtain ⟨n, s, rfl⟩ : ∃ (n : ℤ) (s : I), (n : ℝ) + s = a :=
      ⟨⌊a⌋, ⟨Int.fract a, Int.fract_nonneg a, (Int.fract_lt_one a).le⟩, Int.floor_add_fract a⟩
    rw [add_right_comm, ← Int.cast_add, hΓ, hΓ]
    simp only [f, ContinuousMap.coe_mk]
    rw [← twist_mul, ← zpow_add, add_comm n]
  have hΓ0 : ∀ a, Γ (a, 0) = 1 := by
    intro a
    obtain ⟨n, s, rfl⟩ : ∃ (n : ℤ) (s : I), (n : ℝ) + s = a :=
      ⟨⌊a⌋, ⟨Int.fract a, Int.fract_nonneg a, (Int.fract_lt_one a).le⟩, Int.floor_add_fract a⟩
    rw [hΓ]
    simp only [f, ContinuousMap.coe_mk, hg'0, map_one]
  have hΓ1 : ∀ a : ℝ, Γ (a, 1) = A (a / p) := by
    intro a
    obtain ⟨n, s, rfl⟩ : ∃ (n : ℤ) (s : I), (n : ℝ) + s = a :=
      ⟨⌊a⌋, ⟨Int.fract a, Int.fract_nonneg a, (Int.fract_lt_one a).le⟩, Int.floor_add_fract a⟩
    rw [hΓ, add_div, add_comm, hA]
    simp only [f, ContinuousMap.coe_mk, hg'1]
  -- spread it over the sphere
  obtain ⟨K₀, hK₀⟩ := exists_comp_cellPoint (T := I) (Y := sphere (0 : ℍ[ℝ]) 1)
    ⟨fun x => Γ ((p : ℝ) * x.2.1, j ((x.1 : ℝ) * Real.sqrt (1 - ‖(x.2.2 : ℂ)‖ ^ 2))),
      Γ.continuous.comp ((continuous_const.mul (continuous_fst.comp continuous_snd)).prodMk
        (hj.comp ((continuous_subtype_val.comp continuous_fst).mul (continuous_const.sub
          ((continuous_subtype_val.comp
            (continuous_snd.comp continuous_snd)).norm.pow 2)).sqrt)))⟩
    (fun t φ w => by
      simp only [ContinuousMap.coe_mk, mul_add, mul_one, ← Int.cast_natCast (R := ℝ), hΓshift]
      rw [zpow_natCast, hνp, twist_one])
    (fun t φ w hw => by simp [hw, show j 0 = 0 from projIcc_left _, hΓ0])
  let K₁ : C(I × sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : ℍ[ℝ]) 1) :=
    K₀.comp ⟨fun x => (x.1, swap x.2), continuous_fst.prodMk (swap.continuous.comp continuous_snd)⟩
  have hK₁eq : ∀ t x, K₁ (t, rot ζ (ζ ^ q) x) = twist η (K₁ (t, x)) := by
    intro t x
    obtain ⟨φ, z, hz⟩ := exists_cellPoint_eq (swap x)
    have hx : swap (rot ζ (ζ ^ q) x) = cellPoint ((φ : ℝ) + (q : ℝ) / p, cellDiscRot ζ z) := by
      rw [cellPoint_add, exp_two_pi_mul_div, hz]
      refine ext ?_ ?_ <;> simp only [swap_zero, swap_one, rot_zero, rot_one, hζ]
    simp only [K₁, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [hx, ← hz, hK₀, hK₀]
    simp only [ContinuousMap.coe_mk]
    rw [norm_discRot, mul_add, mul_div_cancel₀ _ hp', hΓshift, hνq]
  refine ⟨⟨fun x => D x.2 * (K₁ x)⁻¹, (D.continuous.comp continuous_snd).mul K₁.continuous.inv⟩,
    fun x => ?_, fun t x => equivariant_mul_inv (T := fun x => rot ζ (ζ ^ q) x)
      (D' := fun x => K₁ (t, x)) hD (hK₁eq t) x, fun x hx => ?_⟩
  · obtain ⟨φ, z, hz⟩ := exists_cellPoint_eq (swap x)
    simp [K₁, ← hz, hK₀, show j 0 = 0 from projIcc_left _, hΓ0]
  · obtain ⟨φ, z, hz⟩ := exists_cellPoint_eq (swap x)
    have hz0 : z = o := Subtype.ext (by
      have h := congrArg (fun y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
        (y : EuclideanSpace ℂ (Fin 2)) 1) hz
      rw [cellPoint_one, swap_one] at h
      exact h.trans hx)
    have hxD : D x = A φ := congrArg D (by rw [← hz0, hz, swap_swap])
    simp only [K₁, ContinuousMap.coe_mk, ContinuousMap.comp_apply]
    rw [← hz, hK₀, hxD, hz0]
    simp [o, show j 1 = 1 from projIcc_right _, hΓ1, hp']

/-- **Deformation to a map trivial on the cell boundary.** An equivariant map is homotopic through
equivariant maps to one that takes the value `1` on the boundary of the cell. -/
theorem exists_equivariant_homotopy_one_on_cell_boundary (hp : p ≠ 0) (hq : IsCoprime (p : ℤ) q)
    (hη : η ^ p = 1) (D : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : ℍ[ℝ]) 1))
    (hD : ∀ x, D (rot (Circle.exp (2 * Real.pi / p)) (Circle.exp (2 * Real.pi / p) ^ q) x) =
      twist η (D x)) :
    ∃ K : C(I × sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : ℍ[ℝ]) 1),
      (∀ x, K (0, x) = D x) ∧
      (∀ t x, K (t, rot (Circle.exp (2 * Real.pi / p)) (Circle.exp (2 * Real.pi / p) ^ q) x) =
        twist η (K (t, x))) ∧
      ∀ (s : I) (w : closedBall (0 : ℂ) 1), s = 0 ∨ s = 1 ∨ ‖(w : ℂ)‖ = 1 →
        K (1, cellPoint ((s : ℝ) / p, w)) = 1 := by
  obtain ⟨K₀, hK₀0, hK₀eq, hK₀ax⟩ := exists_equivariant_homotopy_one_on_axis hp hq hη D hD
  set ζ := Circle.exp (2 * Real.pi / p) with hζ
  have hax : ∀ (φ : ℝ) (w : closedBall (0 : ℂ) 1), ‖(w : ℂ)‖ = 1 →
      K₀ (1, cellPoint (φ, w)) = 1 := fun φ w hw =>
    hK₀ax _ (by rw [cellPoint_zero, hw]; simp)
  let δ : C(closedBall (0 : ℂ) 1, sphere (0 : ℍ[ℝ]) 1) :=
    ⟨fun w => K₀ (1, cellPoint (0, w)), K₀.continuous.comp
      (continuous_const.prodMk (cellPoint.continuous.comp
        (continuous_const.prodMk continuous_id)))⟩
  obtain ⟨H, hH0, hH1, hHbd⟩ := exists_homotopy_disc δ fun w hw => hax 0 w hw
  let j : ℝ → I := projIcc 0 1 zero_le_one
  have hj : Continuous j := continuous_projIcc
  let ψ : C(I × I × closedBall (0 : ℂ) 1, sphere (0 : ℍ[ℝ]) 1) :=
    ⟨fun x => H (j ((x.1 : ℝ) * (1 - 2 * (x.2.1 : ℝ))), x.2.2) *
        twist η (H (j ((x.1 : ℝ) * (2 * (x.2.1 : ℝ) - 1)), cellDiscRot (ζ ^ (-q)) x.2.2)),
      (H.continuous.comp ((hj.comp (by fun_prop)).prodMk (continuous_snd.comp continuous_snd))).mul
        ((continuous_twist η).comp (H.continuous.comp ((hj.comp (by fun_prop)).prodMk
          ((continuous_discRot _).comp (continuous_snd.comp continuous_snd)))))⟩
  have hj0 : ∀ a ≤ (0 : ℝ), j a = 0 := fun a ha => projIcc_of_le_left _ ha
  have hψ0 : ∀ t w, ψ (t, 0, w) = H (j t, w) := by
    intro t w
    simp only [ψ, ContinuousMap.coe_mk]
    rw [show (((0 : I) : ℝ)) = 0 from rfl, mul_zero, sub_zero, mul_one, zero_sub,
      hj0 ((t : ℝ) * -1) (by linarith [t.2.1]), hH0, map_one, mul_one]
  have hψbd : ∀ t s (w : closedBall (0 : ℂ) 1), ‖(w : ℂ)‖ = 1 → ψ (t, s, w) = 1 := by
    intro t s w hw
    simp only [ψ, ContinuousMap.coe_mk]
    rw [hHbd _ _ hw, hHbd _ _ (by rw [norm_discRot, hw]), map_one, one_mul]
  obtain ⟨K, hK, hKeq⟩ := exists_equivariant_extension (q := q) hp hη ψ
    (fun t w => by
      rw [hψ0]
      simp only [ψ, ContinuousMap.coe_mk]
      rw [show (((1 : I) : ℝ)) = 1 from rfl, hj0 ((t : ℝ) * (1 - 2 * 1)) (by linarith [t.2.1]),
        hH0, one_mul]
      norm_num [hζ])
    (fun t s w hw => by rw [hψbd t s w hw, hψbd t 0 w hw])
  let L : C(I × sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : ℍ[ℝ]) 1) :=
    ⟨fun x => K₀ x * (K x)⁻¹, K₀.continuous.mul K.continuous.inv⟩
  have hL : ∀ t x, L (t, rot ζ (ζ ^ q) x) = twist η (L (t, x)) := fun t x =>
    equivariant_mul_inv (T := fun x => rot ζ (ζ ^ q) x) (D := fun x => K₀ (t, x))
      (D' := fun x => K (t, x)) (hK₀eq t) (hKeq t) x
  have hK0 : ∀ x, K (0, x) = 1 := eq_of_equivariant_of_cell (D' := fun _ => 1) hp (hKeq 0)
    (fun _ => (map_one _).symm) fun s w => by
      rw [hK]
      simp [ψ, show j 0 = 0 from projIcc_left _, hH0]
  refine ⟨L, fun x => by simp [L, hK0, hK₀0], hL, ?_⟩
  have hzero : ∀ w, L (1, cellPoint (0, w)) = 1 := by
    intro w
    have h := hK 1 0 w
    rw [show (((0 : I) : ℝ)) = 0 from rfl, zero_div, hψ0, show (((1 : I) : ℝ)) = 1 from rfl,
      show j 1 = 1 from projIcc_right _, hH1] at h
    simp only [L, ContinuousMap.coe_mk, h]
    exact mul_inv_cancel _
  rintro s w (rfl | rfl | hw)
  · rw [show (((0 : I) : ℝ)) = 0 from rfl, zero_div]
    exact hzero w
  · have h := cellPoint_shift (p := p) (q := q) 1 0 (cellDiscRot (ζ ^ q)⁻¹ w)
    rw [zpow_one, mul_one, zero_add, Int.cast_one, ← discRot_mul, mul_inv_cancel, discRot_one] at h
    rw [show (((1 : I) : ℝ)) = 1 from rfl, h, hL, hzero, map_one]
  · simp only [L, ContinuousMap.coe_mk, hax _ w hw, hK, hψbd _ _ _ hw, inv_one, one_mul]

end Manifold3.ComplexSphere
