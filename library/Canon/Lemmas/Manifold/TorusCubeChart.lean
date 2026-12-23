/-
A chart of the three-torus whose image is an open cube of side one.
-/
import Canon.Lemmas.EulerStructure.TorusSquareChart
import Canon.Lemmas.Manifold.TorusFrame

/-!
# A cube chart of the flat torus, and vector fields given by coefficients

Coordinate by coordinate, the map `t ↦ s / (2 (1 + |s|))`, `s = 100 t`, carries `ℝᵈ` onto the
open cube of side `1`; translated to a point `c` and projected it gives an open embedding
`Manifold.FlatTorus.cubeChart c` of `ℝᵈ` into the torus `ℝᵈ / ℤᵈ`.  In dimension three the image
of the unit ball contains the image of the open cube of half-side `12 / 25` about `c`.

A continuous family of coefficients in the coordinate frame gives a continuous family of tangent
vectors of the torus (`Manifold.FlatTorus.continuous_tangent_coeff`).
-/

open Set Metric Topology
open scoped Manifold

namespace Manifold.FlatTorus

variable {d : ℕ}

/-- The chart of the torus whose image is the image of the open cube of side `1` about `c`. -/
noncomputable def cubeChart (c w : EuclideanSpace ℝ (Fin d)) : FlatTorus d :=
  proj (c + WithLp.toLp 2 fun i => squash (100 * w i) / 2)

/-- **The cube chart is an open embedding.** -/
theorem isOpenEmbedding_cubeChart (c : EuclideanSpace ℝ (Fin d)) :
    IsOpenEmbedding (cubeChart c) := by
  let g : ℝ → ℝ := fun t => squash (100 * t) / 2
  have hgc : Continuous g :=
    (continuous_squash.comp (continuous_const.mul continuous_id)).div_const 2
  have hgo : IsOpenMap g := by
    have h1 : IsOpenMap fun t : ℝ => 100 * t :=
      (Homeomorph.mulLeft₀ (100 : ℝ) (by norm_num)).isOpenMap
    have h2 : IsOpenMap fun t : ℝ => t / 2 :=
      (Homeomorph.mulRight₀ (2 : ℝ)⁻¹ (by norm_num)).isOpenMap
    exact h2.comp (isOpenMap_squash.comp h1)
  have hc : Continuous (cubeChart c) :=
    continuous_proj.comp (continuous_const.add ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => hgc.comp (EuclideanSpace.proj i).continuous)))
  have hinj : Function.Injective (cubeChart c) := by
    intro w w' h
    ext i
    obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 h i
    have a := abs_lt.1 (abs_squash_lt_one (100 * w i))
    have a' := abs_lt.1 (abs_squash_lt_one (100 * w' i))
    rw [PiLp.add_apply, PiLp.add_apply, add_sub_add_left_eq_sub] at hn
    change squash (100 * w' i) / 2 - squash (100 * w i) / 2 = n at hn
    have hn0 : n = 0 := by
      have l1 : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith
      have l2 : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      have l1' := Int.cast_lt.1 l1
      have l2' := Int.cast_lt.1 l2
      omega
    rw [hn0, Int.cast_zero] at hn
    have h1 : squash (100 * w i) = squash (100 * w' i) := by linarith
    have h2 := congrArg (fun s => s / (1 - |s|)) h1
    simp only [squash_div_one_sub_abs_squash] at h2
    linarith
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hc hinj ?_
  have h1 : IsOpenMap fun f : Fin d → ℝ => fun i => g (f i) :=
    IsOpenMap.piMap (fun _ => hgo) (by simp)
  exact isOpenMap_proj.comp ((isOpenMap_add_left c).comp
    ((PiLp.homeomorph 2 fun _ : Fin d => ℝ).symm.isOpenMap.comp
      (h1.comp (PiLp.homeomorph 2 fun _ : Fin d => ℝ).isOpenMap)))

/-- The image of the unit ball of `ℝ³` under the cube chart contains the image of the open cube
of half-side `12 / 25` about the point `c`. -/
theorem proj_mem_cubeChart_image_ball {c x : EuclideanSpace ℝ (Fin 3)}
    (hx : ∀ i, |x i - c i| < 12 / 25) :
    proj x ∈ cubeChart c '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have habs : ∀ i, |2 * (x i - c i)| < 24 / 25 := fun i => by
    rw [abs_mul, abs_two]
    linarith [hx i]
  let w : Fin 3 → ℝ := fun i => 2 * (x i - c i) / (1 - |2 * (x i - c i)|) / 100
  have hlt : ∀ i, |w i| < 6 / 25 := fun i => by
    have h1 : (0 : ℝ) < 1 - |2 * (x i - c i)| := by linarith [habs i]
    show |2 * (x i - c i) / (1 - |2 * (x i - c i)|) / 100| < 6 / 25
    rw [abs_div, abs_div, abs_of_pos h1, abs_of_pos (by norm_num : (0 : ℝ) < 100), div_div,
      div_lt_iff₀ (by positivity)]
    linarith [habs i]
  refine ⟨WithLp.toLp 2 w, ?_, ?_⟩
  · rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos, Fin.sum_univ_three]
    show ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2 < 1 ^ 2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [hlt 0, hlt 1, hlt 2, abs_nonneg (w 0), abs_nonneg (w 1), abs_nonneg (w 2)]
  · show proj (c + WithLp.toLp 2 fun i => squash (100 * w i) / 2) = proj x
    congr 1
    ext i
    rw [PiLp.add_apply]
    show c i + squash (100 * w i) / 2 = x i
    have h1 : 100 * w i = 2 * (x i - c i) / (1 - |2 * (x i - c i)|) := by
      show 100 * (2 * (x i - c i) / (1 - |2 * (x i - c i)|) / 100) = _
      ring
    rw [h1, squash_div_one_sub_abs (by linarith [habs i])]
    ring

/-- A continuous family of coefficients in the coordinate frame gives a continuous family of
tangent vectors of the torus. -/
theorem continuous_tangent_coeff {P : Type*} [TopologicalSpace P] {q : P → FlatTorus d}
    (hq : Continuous q) {v : P → EuclideanSpace ℝ (Fin d)} (hv : Continuous v) :
    Continuous fun a => (⟨q a, v a⟩ : TangentBundle (𝓡 d) (FlatTorus d)) := by
  refine continuous_iff_continuousAt.2 fun a₀ => ?_
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hq.continuousAt, hv.continuousAt.congr ?_⟩
  filter_upwards [hq.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓡 d) (q a₀))]
    with a ha
  rw [TangentBundle.trivializationAt_apply]
  have h := tangentCoordChange_eq_id (x := q a) (y := q a₀) (z := q a)
    (mem_extChartAt_source (q a)) ha
  rw [tangentCoordChange_def] at h
  simp only [extChartAt, mfld_simps] at h ⊢
  rw [h]
  rfl

end Manifold.FlatTorus
