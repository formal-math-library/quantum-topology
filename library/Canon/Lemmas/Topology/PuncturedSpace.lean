/-
The nonzero vectors of a real coordinate space of dimension at least three are simply connected.
-/
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Topology.SphereProjectivization

/-!
# Punctured coordinate spaces are simply connected

The space of the nonzero vectors of `ℝ^(n+1)`, `n ≥ 2`, retracts by deformation onto the unit
sphere, which is simply connected.

## Main results

* `simplyConnectedSpace_pi_ne_zero`: the nonzero vectors of `ℝ^(n+1)` form a simply connected
  space for `n ≥ 2`.
-/

open Metric

/-- The nonzero vectors of `ℝ^(n+1)` form a simply connected space for `2 ≤ n`: the space
retracts by deformation onto the unit sphere. -/
theorem simplyConnectedSpace_pi_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    SimplyConnectedSpace {v : Fin (n + 1) → ℝ // v ≠ 0} := by
  have hS := EuclideanSpace.simplyConnectedSpace_sphere hn
  have htoLp : Continuous (WithLp.toLp 2 : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin (n + 1))) :=
    PiLp.continuous_toLp 2 _
  have hofLp : Continuous (WithLp.ofLp : EuclideanSpace ℝ (Fin (n + 1)) → Fin (n + 1) → ℝ) :=
    PiLp.continuous_ofLp 2 _
  have hne : ∀ v : {v : Fin (n + 1) → ℝ // v ≠ 0},
      (WithLp.toLp 2 v.1 : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := fun v h =>
    v.2 ((WithLp.toLp_eq_zero 2).1 h)
  have hnorm : Continuous fun v : {v : Fin (n + 1) → ℝ // v ≠ 0} =>
      ‖(WithLp.toLp 2 v.1 : EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ :=
    (continuous_norm.comp (htoLp.comp continuous_subtype_val)).inv₀ fun v =>
      norm_ne_zero_iff.2 (hne v)
  let f : C({v : Fin (n + 1) → ℝ // v ≠ 0}, sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    ⟨fun v => Projectivization.normalize ⟨WithLp.toLp 2 v.1, hne v⟩,
      Projectivization.continuous_normalize.comp
        (Continuous.subtype_mk (htoLp.comp continuous_subtype_val) _)⟩
  let g : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, {v : Fin (n + 1) → ℝ // v ≠ 0}) :=
    ⟨fun x => ⟨WithLp.ofLp (x : EuclideanSpace ℝ (Fin (n + 1))), fun h =>
      ne_zero_of_mem_unit_sphere x ((WithLp.ofLp_eq_zero 2).1 h)⟩,
      Continuous.subtype_mk (hofLp.comp continuous_subtype_val) _⟩
  have hfg : f.comp g = ContinuousMap.id _ := by
    ext1 x
    exact Projectivization.normalize_coe x
  have hpos : ∀ (s : unitInterval) (v : {v : Fin (n + 1) → ℝ // v ≠ 0}),
      0 < (1 - (s : ℝ)) * ‖(WithLp.toLp 2 v.1 : EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ + s := by
    intro s v
    have h1 : 0 < ‖(WithLp.toLp 2 v.1 : EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ :=
      inv_pos.2 (norm_pos_iff.2 (hne v))
    have h2 : 0 ≤ (s : ℝ) := s.2.1
    have h3 : (s : ℝ) ≤ 1 := s.2.2
    rcases eq_or_lt_of_le h3 with h4 | h4
    · rw [h4]
      simp
    · have h5 : 0 < (1 - (s : ℝ)) * ‖(WithLp.toLp 2 v.1 : EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ :=
        mul_pos (by linarith) h1
      linarith
  have hgf : (g.comp f).Homotopic (ContinuousMap.id _) := by
    refine ⟨{ toFun := fun q => ⟨((1 - (q.1 : ℝ)) *
          ‖(WithLp.toLp 2 q.2.1 : EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ + q.1) • q.2.1, ?_⟩
              continuous_toFun := ?_
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · exact smul_ne_zero (hpos q.1 q.2).ne' q.2.2
    · have hv : Continuous fun q : unitInterval × {v : Fin (n + 1) → ℝ // v ≠ 0} => q.2.1 :=
        continuous_subtype_val.comp continuous_snd
      have hc : Continuous fun q : unitInterval × {v : Fin (n + 1) → ℝ // v ≠ 0} =>
          (1 - (q.1 : ℝ)) * ‖(WithLp.toLp 2 q.2.1 : EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ + q.1 :=
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (hnorm.comp continuous_snd)).add (continuous_subtype_val.comp continuous_fst)
      exact Continuous.subtype_mk (hc.smul hv) _
    · intro v
      refine Subtype.ext ?_
      change ((1 - ((0 : unitInterval) : ℝ)) * _ + ((0 : unitInterval) : ℝ)) • v.1 = _
      rw [Set.Icc.coe_zero, sub_zero, one_mul, add_zero]
      rfl
    · intro v
      refine Subtype.ext ?_
      change ((1 - ((1 : unitInterval) : ℝ)) * _ + ((1 : unitInterval) : ℝ)) • v.1 = v.1
      rw [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_smul]
  have hfg' : (f.comp g).Homotopic (ContinuousMap.id _) := hfg ▸ ContinuousMap.Homotopic.refl _
  exact (ContinuousMap.HomotopyEquiv.mk f g hgf hfg').simplyConnectedSpace
