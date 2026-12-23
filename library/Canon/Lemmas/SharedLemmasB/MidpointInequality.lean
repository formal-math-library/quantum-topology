import Canon.Lemmas.Geometry.CATZero.Comparison
import Canon.Lemmas.Geometry.CATZero.Contractible
import Canon.Lemmas.Geometry.CATZero.Segments

/-!
# CAT(0) spaces by triangles and by midpoints

A metric space is CAT(0), in the sense of comparison triangles, exactly when it has geodesics and
satisfies the inequality of Bruhat and Tits at midpoints. A complete space with midpoints has
geodesics, so for it the inequality is enough.

## Main results

* `SharedLemmasB.MidpointInequality.isCATZero_iff_hasGeodesics`: metric spaces in general.
* `SharedLemmasB.MidpointInequality.isCATZero_iff`: complete spaces.
-/

namespace SharedLemmasB.MidpointInequality

open Set

variable {X : Type*} [MetricSpace X]

/-- In a CAT(0) space the middle of a side is at most as far from the opposite corner as in the
plane. -/
theorem sq_dist_middle_le (hX : EMetric.IsCATZero X) {γ : ℝ → X} {a : ℝ} {y z : X}
    (hγ : EMetric.IsGeodesic γ a y z) (x : X) :
    dist x (γ (a / 2)) ^ 2 ≤ (dist x y ^ 2 + dist x z ^ 2) / 2 - dist y z ^ 2 / 4 := by
  obtain ⟨α, c, hα⟩ := hX.2.1 x y
  obtain ⟨β, b, hβ⟩ := hX.2.1 z x
  have hd {δ : ℝ → X} {l : ℝ} {p q : X} (h : EMetric.IsGeodesic δ l p q) : dist p q = l := by
    rw [dist_edist, h.edist_eq, ENNReal.toReal_ofReal h.1]
  have hc := hd hα
  have ha := hd hγ
  have hb := hd hβ
  obtain ⟨y', z', hy, hyz, hz⟩ := EMetric.exists_euclidean_triangle hβ.1 hα.1 hγ.1
    (by linarith [dist_triangle y x z, dist_comm x y, dist_comm x z])
    (by linarith [dist_triangle z y x, dist_comm x y, dist_comm y z])
    (by linarith [dist_triangle x z y, dist_comm x z, dist_comm y z])
  have h := hX.2.2 ![x, y, z] ![α, γ, β] ![c, a, b] ![0, y', z']
    (fun i => by
      fin_cases i
      exacts [hα, hγ, hβ])
    (fun i => by
      fin_cases i
      exacts [hy, hyz, hz])
    0 1 0 (left_mem_Icc.2 hα.1) (a / 2) ⟨div_nonneg hγ.1 zero_le_two, half_le_self hγ.1⟩
  have hm : AffineMap.lineMap (k := ℝ) y' z' (a / 2 / a) = (2 : ℝ)⁻¹ • (y' + z') := by
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [dist_eq_zero.1 hyz, ← two_smul ℝ z', smul_smul]
      simp
    · rw [div_right_comm, div_self ha0, AffineMap.lineMap_apply_module, smul_add]
      norm_num
  have h : dist x (γ (a / 2)) ≤ ‖y' + z'‖ / 2 := by
    have e : edist x (γ (a / 2)) ≤ edist 0 ((2 : ℝ)⁻¹ • (y' + z')) := by
      simpa [hα.2.1, hm] using h
    rw [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg, dist_zero_left,
      norm_smul] at e
    norm_num at e
    linarith
  have hp := parallelogram_law_with_norm ℝ y' z'
  rw [← dist_eq_norm y' z', hyz, ← dist_zero_left y', hy, ← dist_zero_right z', hz] at hp
  rw [hc, ha, dist_comm x z, hb]
  nlinarith [pow_le_pow_left₀ dist_nonneg h 2]

/-- **A metric space is CAT(0) exactly when it has geodesics and satisfies the inequality of Bruhat
and Tits.** -/
theorem isCATZero_iff_hasGeodesics :
    EMetric.IsCATZero X ↔ Metric.HasGeodesics X ∧ Metric.IsCATZeroSet (univ : Set X) := by
  refine ⟨fun hX => ?_, fun h => h.2.isCATZero h.1⟩
  have hgeo : Metric.HasGeodesics X := fun x y => by
    obtain ⟨γ, L, hγ⟩ := hX.2.1 x y
    have hm {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : s * L ∈ Icc 0 L :=
      ⟨mul_nonneg hs.1 hγ.1, mul_le_of_le_one_left hγ.1 hs.2⟩
    refine ⟨fun s => γ (s * L), by simpa using hγ.2.1, by simpa using hγ.2.2.1,
      fun u hu w hw => ?_⟩
    rw [hγ.dist_eq (hm hu) (hm hw), ← sub_mul, abs_mul, abs_of_nonneg hγ.1, mul_comm, dist_edist,
      hγ.edist_eq, ENNReal.toReal_ofReal hγ.1]
  refine ⟨hgeo, fun y _ z _ => ?_, fun x _ y _ z _ m _ hm => ?_⟩
  · obtain ⟨γ, rfl, rfl, hγ⟩ := hgeo y z
    exact ⟨_, mem_univ _, Metric.isMidpoint_of_dist_eq zero_le_one hγ⟩
  · obtain ⟨γ, a, hγ⟩ := hX.2.1 y z
    have h := sq_dist_middle_le hX hγ m
    rw [dist_comm m y, hm.1, hm.2] at h
    have h0 : dist m (γ (a / 2)) = 0 := by
      nlinarith [dist_nonneg (x := m) (y := γ (a / 2))]
    rw [dist_eq_zero.1 h0]
    exact sq_dist_middle_le hX hγ x

/-- **A complete metric space is CAT(0) exactly when it has midpoints and satisfies the inequality
of Bruhat and Tits.** -/
theorem isCATZero_iff [CompleteSpace X] :
    EMetric.IsCATZero X ↔ Metric.IsCATZeroSet (univ : Set X) :=
  isCATZero_iff_hasGeodesics.trans <| and_iff_right_of_imp fun h =>
    Metric.hasGeodesics_of_isMidpoint fun y z =>
      (h.exists_midpoint y (mem_univ y) z (mem_univ z)).imp fun _ hm => hm.2

end SharedLemmasB.MidpointInequality
