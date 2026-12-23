/-
Smooth surfaces in the flat four-torus.
-/
import Canon.Lemmas.GaugeAnalysis.ExcisionSingularTorus.Atlas
import Canon.Lemmas.GaugeAnalysis.ExcisionTwistedTorus
import Canon.Lemmas.Manifold.AdaptedChart

/-!
# Surfaces in the four-torus

Functions of the points of space with independent differentials are coordinates of the flat
four-torus.  In suitable ones the two-torus that crosses the singular two-torus is a plane, and the
upper half of a small sphere that stands on the singular two-torus is a half plane along its edge.

## Main results

* `Supplements.TorusSurfaces.exists_chart`: coordinates from functions.
* `Supplements.TorusSurfaces.exists_planeChart`, `exists_crossingChart`: the two-torus.
* `Supplements.TorusSurfaces.exists_domeChart`, `exists_rimChart`: the half sphere.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb
open GaugeAnalysis.Excision.SingularTorus (Torus singularTorus)
open GaugeAnalysis.Excision.TwistedTorus (dualTorus notMem_off_of_proj_mem)
open _root_.Manifold.FlatTorus (proj proj_eq_proj_iff isLocalDiffeomorph_proj continuous_proj)

namespace Supplements.TorusSurfaces

section Charts

variable {W : Type*} [TopologicalSpace W]

/-- Inside a chart one coordinate can be changed alone, by as little as one likes. -/
theorem exists_shift (φ : OpenPartialHomeomorph W (Coord 4)) {x : W} (hx : x ∈ φ.source) {U : Set W}
    (hU : U ∈ 𝓝 x) (k : Fin 4) :
    ∃ y ∈ U ∩ φ.source, φ y k ≠ φ x k ∧ ∀ l ≠ k, φ y l = φ x l := by
  let γ : ℝ → Coord 4 := fun t => φ x + t • EuclideanSpace.single k (1 : ℝ)
  have hγ : Tendsto γ (𝓝[≠] 0) (𝓝 (φ x)) := by
    have : Continuous γ := by fun_prop
    simpa [γ] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 : φ.target ∩ φ.symm ⁻¹' U ∈ 𝓝 (φ x) :=
    inter_mem (φ.open_target.mem_nhds (φ.map_source hx))
      ((φ.continuousAt_symm (φ.map_source hx)).preimage_mem_nhds (by rwa [φ.left_inv hx]))
  obtain ⟨t, ⟨ht, hU'⟩, h0⟩ := ((hγ.eventually h1).and self_mem_nhdsWithin).exists
  refine ⟨φ.symm (γ t), ⟨hU', φ.map_target ht⟩, ?_, fun l hl => ?_⟩
  · rw [φ.right_inv ht]
    simpa [γ] using h0
  · rw [φ.right_inv ht]
    simp [γ, hl]

/-- A change of charts has an injective derivative. -/
theorem exists_derivative [ChartedSpace (Coord 4) W] [IsManifold (𝓡 4) ∞ W] {φ ψ : OpenPartialHomeomorph W (Coord 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ W) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ W)
    {x : W} (hx : x ∈ φ.source) (hx' : x ∈ ψ.source) :
    ∃ D : Coord 4 →L[ℝ] Coord 4, HasFDerivAt (ψ ∘ φ.symm) D (φ x) ∧ ∀ v, D v = 0 → v = 0 := by
  have key : ∀ {φ ψ : OpenPartialHomeomorph W (Coord 4)}, φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ W →
      ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ W → x ∈ φ.source → x ∈ ψ.source →
        DifferentiableAt ℝ (ψ ∘ φ.symm) (φ x) := fun {φ ψ} hφ hψ hx hx' => by
    have h : ContMDiffAt (𝓡 4) (𝓡 4) ∞ ψ (φ.symm (φ x)) := by
      rw [φ.left_inv hx]
      exact (contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt (ψ.open_source.mem_nhds hx')
    exact (contMDiffAt_iff_contDiffAt.1 (h.comp (φ x)
      ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
        (φ.open_target.mem_nhds (φ.map_source hx))))).differentiableAt (by simp)
  have h1 := (key hφ hψ hx hx').hasFDerivAt
  have h2 := (key hψ hφ hx' hx).hasFDerivAt
  have e : (ψ ∘ φ.symm) (φ x) = ψ x := congrArg ψ (φ.left_inv hx)
  rw [← e] at h2
  refine ⟨_, h1, fun v hv => ?_⟩
  have h3 : (φ ∘ ψ.symm) ∘ (ψ ∘ φ.symm) =ᶠ[𝓝 (φ x)] id := by
    have hn : φ.target ∩ φ.symm ⁻¹' ψ.source ∈ 𝓝 (φ x) :=
      inter_mem (φ.open_target.mem_nhds (φ.map_source hx))
        ((φ.continuousAt_symm (φ.map_source hx)).preimage_mem_nhds
          (by rw [φ.left_inv hx]; exact ψ.open_source.mem_nhds hx'))
    filter_upwards [hn] with y hy
    show φ (ψ.symm (ψ (φ.symm y))) = y
    rw [ψ.left_inv hy.2, φ.right_inv hy.1]
  have h4 := ((h2.comp (φ x) h1).congr_of_eventuallyEq h3.symm).unique (hasFDerivAt_id (φ x))
  simpa [hv] using (congrArg (fun l : Coord 4 →L[ℝ] Coord 4 => l v) h4).symm

end Charts

/-- Four functions with independent differentials at a point of space are coordinates of the
four-torus near its image. -/
theorem exists_chart {z : Coord 4} {V : Set (Coord 4)} (hV : V ∈ 𝓝 z)
    {f : Fin 4 → Coord 4 → ℝ} (hf : ∀ k, ContDiff ℝ ∞ (f k)) {D : Fin 4 → Coord 4 →L[ℝ] ℝ}
    (hD : ∀ k, HasFDerivAt (f k) (D k) z) (hker : ∀ v, (∀ k, D k v = 0) → v = 0) :
    ∃ c ∈ IsManifold.maximalAtlas (𝓡 4) ∞ Torus, proj z ∈ c.source ∧
      ∀ m ∈ c.source, ∃ y ∈ V, proj y = m ∧ ∀ k, c m k = f k y := by
  let A : Coord 4 ≃L[ℝ] Coord 4 := (LinearEquiv.ofInjectiveEndo
    (((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm : (Fin 4 → ℝ) →L[ℝ] Coord 4).comp
      (ContinuousLinearMap.pi D) : Coord 4 →ₗ[ℝ] Coord 4)
      ((injective_iff_map_eq_zero _).2 fun v hv =>
        hker v fun k => congrArg (fun u : Coord 4 => u k) hv)).toContinuousLinearEquiv
  have hA : HasFDerivAt (fun y => WithLp.toLp 2 fun k => f k y) (A : Coord 4 →L[ℝ] Coord 4) z :=
    hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_euclidean.2 fun k =>
      hasFDerivWithinAt_univ.2 (hD k))
  obtain ⟨Φ, hz, hΦ⟩ := isLocalDiffeomorph_proj ∞ z
  obtain ⟨V', hV', hoV, hzV⟩ := mem_nhds_iff.1 hV
  obtain ⟨Γ, hzΓ, hΓV, hΓG, hΓ, hΓs⟩ := _root_.Manifold.exists_openPartialHomeomorph_contDiffOn
    (hoV.inter Φ.open_source) ⟨hzV, hz⟩ (contDiff_euclidean.2 hf).contDiffOn hA
  let e := Φ.toOpenPartialHomeomorph
  have he : ∀ x ∈ e.source, e x = proj x := fun x hx => (hΦ hx).symm
  refine ⟨e.symm.trans Γ, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_, ?_, ?_⟩
  · exact (contMDiffOn_iff_contDiffOn.2 hΓ).comp (Φ.contMDiffOn_invFun.mono fun m hm => hm.1)
      fun m hm => hm.2
  · exact Φ.contMDiffOn_toFun.comp
      ((contMDiffOn_iff_contDiffOn.2 hΓs).mono fun y hy => hy.1) fun y hy => hy.2
  · rw [← he z hz]
    exact ⟨e.map_source hz, show e.symm (e z) ∈ Γ.source by rwa [e.left_inv hz]⟩
  · rintro m ⟨hm, hm'⟩
    refine ⟨e.symm m, hV' (hΓV hm').1, ?_, fun k => congrArg (fun u : Coord 4 => u k) (hΓG _)⟩
    rw [← he _ (e.map_target hm), e.right_inv hm]

/-- The points over the singular two-torus have integral last coordinates. -/
theorem proj_mem_singular {y : Coord 4} :
    proj y ∈ singularTorus ↔ (∃ n : ℤ, y 2 = n) ∧ ∃ n : ℤ, y 3 = n :=
  (GaugeAnalysis.Excision.SingularTorus.proj_mem_iff y).trans not_not

/-- The points over the dual two-torus have integral first coordinates. -/
theorem proj_mem_dual {y : Coord 4} :
    proj y ∈ dualTorus ↔ (∃ n : ℤ, y 0 = n) ∧ ∃ n : ℤ, y 1 = n := by
  have h : (y ∉ GaugeAnalysis.Excision.TwistedTorus.offFirst ∧
      y ∉ GaugeAnalysis.Excision.TwistedTorus.offSecond) ↔ (∃ n : ℤ, y 0 = n) ∧ ∃ n : ℤ, y 1 = n := by
    simp [GaugeAnalysis.Excision.TwistedTorus.offFirst, GaugeAnalysis.Excision.TwistedTorus.offSecond]
  exact ⟨fun hy => h.1 (notMem_off_of_proj_mem hy), fun hy => ⟨y, h.2 hy, rfl⟩⟩

/-- Of the points near one with an integral coordinate those with an integral one are those with
the same. -/
theorem isInt_iff {z y : Coord 4} {k : Fin 4} (hz : ∃ n : ℤ, z k = n) (hy : y ∈ Metric.ball z 1) :
    (∃ n : ℤ, y k = n) ↔ y k - z k = 0 := by
  refine ⟨?_, fun h => sub_eq_zero.1 h ▸ hz⟩
  rintro ⟨n, hn⟩
  obtain ⟨m, hm⟩ := hz
  have h1 : |y k - z k| < 1 :=
    lt_of_le_of_lt (by simpa using PiLp.norm_apply_le (y - z) k) (mem_ball_iff_norm.1 hy)
  have h2 : |n - m| < 1 := (Int.cast_lt (R := ℝ)).1 (by simpa [hn, hm] using h1)
  rw [hn, hm, sub_eq_zero.1 (Int.abs_lt_one_iff.1 h2), sub_self]

/-- The differences of the coordinates, in any order, are coordinates of the torus. -/
theorem exists_flatChart {z : Coord 4} {V : Set (Coord 4)} (hV : V ∈ 𝓝 z) (s : Fin 4 ≃ Fin 4) :
    ∃ c ∈ IsManifold.maximalAtlas (𝓡 4) ∞ Torus, proj z ∈ c.source ∧
      ∀ m ∈ c.source, ∃ y ∈ V ∩ Metric.ball z 1, proj y = m ∧ ∀ k, c m k = y (s k) - z (s k) := by
  let p (k : Fin 4) : Coord 4 →L[ℝ] ℝ := EuclideanSpace.proj k
  refine exists_chart (inter_mem hV (Metric.ball_mem_nhds z one_pos))
    (fun k => (p (s k)).contDiff.sub contDiff_const) (D := fun k => p (s k))
    (fun k => (p (s k)).hasFDerivAt.sub_const _) fun v hv => ?_
  ext k
  simpa [p] using hv (s.symm k)

/-- The two-torus is a surface. -/
theorem exists_planeChart {m : Torus} (hm : m ∈ dualTorus) {U : Set Torus} (hU : U ∈ 𝓝 m) :
    ∃ c ∈ IsManifold.maximalAtlas (𝓡 4) ∞ Torus, m ∈ c.source ∧ c.source ⊆ U ∧
      ∀ y ∈ c.source, y ∈ dualTorus ↔ c y 2 = 0 ∧ c y 3 = 0 := by
  obtain ⟨z, rfl⟩ := _root_.Manifold.FlatTorus.proj_surjective m
  have hz := proj_mem_dual.1 hm
  obtain ⟨c, hc, hzc, h⟩ := exists_flatChart (continuous_proj.continuousAt.preimage_mem_nhds hU)
    ((Equiv.swap 0 2).trans (Equiv.swap 1 3))
  refine ⟨c, hc, hzc, fun m hm => ?_, fun m hm => ?_⟩
  all_goals obtain ⟨y, hy, rfl, e⟩ := h m hm
  · exact hy.1
  · rw [proj_mem_dual, isInt_iff hz.1 hy.2, isInt_iff hz.2 hy.2, e, e]
    rfl

/-- It crosses the singular two-torus transversely. -/
theorem exists_crossingChart {m : Torus} (hm : m ∈ dualTorus) (hS : m ∈ singularTorus) :
    ∃ c ∈ IsManifold.maximalAtlas (𝓡 4) ∞ Torus, m ∈ c.source ∧
      (∀ y ∈ c.source, y ∈ singularTorus ↔ c y 2 = 0 ∧ c y 3 = 0) ∧
        ∀ y ∈ c.source, y ∈ dualTorus ↔ c y 0 = 0 ∧ c y 1 = 0 := by
  obtain ⟨z, rfl⟩ := _root_.Manifold.FlatTorus.proj_surjective m
  have hz := proj_mem_dual.1 hm
  have hS := proj_mem_singular.1 hS
  obtain ⟨c, hc, hzc, h⟩ := exists_flatChart univ_mem (Equiv.refl _)
  refine ⟨c, hc, hzc, fun m hm => ?_, fun m hm => ?_⟩
  all_goals obtain ⟨y, ⟨-, hy⟩, rfl, e⟩ := h m hm
  · rw [proj_mem_singular, isInt_iff hS.1 hy, isInt_iff hS.2 hy, e, e]
    rfl
  · rw [proj_mem_dual, isInt_iff hz.1 hy, isInt_iff hz.2 hy, e, e]
    rfl

/-- The upper half of a sphere that stands on the singular two-torus. -/
def dome : Set (Coord 4) := {x | x 3 = 0 ∧ 0 ≤ x 2 ∧ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 / 16}

/-- Its coordinates are at most one quarter. -/
theorem abs_le_of_mem_dome {x : Coord 4} (hx : x ∈ dome) (k : Fin 4) : |x k| ≤ 1 / 4 := by
  obtain ⟨h3, h2, h⟩ := hx
  rw [abs_le]
  fin_cases k
  · constructor <;> simp <;> nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  · constructor <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
  · constructor <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · simp [h3]

/-- Of the points near one of the dome only those of the dome lie over its image. -/
theorem proj_mem_dome {z y : Coord 4} (hz : z ∈ dome) (hy : y ∈ Metric.ball z (1 / 4)) :
    proj y ∈ proj '' dome ↔ y ∈ dome := by
  refine ⟨?_, fun h => ⟨y, h, rfl⟩⟩
  rintro ⟨x, hx, e⟩
  suffices h : x = y from h ▸ hx
  ext k
  obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 e k
  have h1 : |y k - z k| < 1 / 4 :=
    lt_of_le_of_lt (by simpa using PiLp.norm_apply_le (y - z) k) (mem_ball_iff_norm.1 hy)
  have h2 := abs_le.1 (abs_le_of_mem_dome hz k)
  have h3 := abs_le.1 (abs_le_of_mem_dome hx k)
  have h4 : |(n : ℝ)| < 1 := by
    rw [← hn, abs_lt]
    constructor <;> linarith [abs_lt.1 h1]
  have h5 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
  rw [h5, Int.cast_zero] at hn
  linarith

/-- The dome is compact. -/
theorem isCompact_dome : IsCompact dome := by
  have hc : ∀ k : Fin 4, Continuous fun x : Coord 4 => x k := PiLp.continuous_apply 2 _
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_eq (hc 3) continuous_const).inter ((isClosed_le continuous_const (hc 2)).inter
      (isClosed_eq (((hc 0).pow 2 |>.add ((hc 1).pow 2)).add ((hc 2).pow 2)) continuous_const))
  · refine (Metric.isBounded_closedBall (x := (0 : Coord 4)) (r := 1)).subset fun x hx => ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left zero_le_one,
      Fin.sum_univ_four]
    obtain ⟨h3, -, h⟩ := hx
    simp only [Real.norm_eq_abs, sq_abs, h3]
    linarith

/-- The function of space that vanishes on the sphere of the dome. -/
noncomputable def sphereFunction (y : Coord 4) : ℝ := y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 - 1 / 16

/-- It is smooth. -/
theorem contDiff_sphereFunction : ContDiff ℝ ∞ sphereFunction := by
  have hp (k : Fin 4) : ContDiff ℝ ∞ fun y : Coord 4 => y k :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  exact ((((hp 0).pow 2).add ((hp 1).pow 2)).add ((hp 2).pow 2)).sub contDiff_const

/-- Its derivative. -/
theorem hasFDerivAt_sphereFunction (z : Coord 4) :
    HasFDerivAt sphereFunction ((2 * z 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) +
      (2 * z 1) • EuclideanSpace.proj (1 : Fin 4) +
        (2 * z 2) • EuclideanSpace.proj (2 : Fin 4)) z := by
  have hp (k : Fin 4) : HasFDerivAt (fun y : Coord 4 => y k) (EuclideanSpace.proj (𝕜 := ℝ) k) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have h := ((((hp 0).pow 2).add ((hp 1).pow 2)).add ((hp 2).pow 2)).sub_const (1 / 16 : ℝ)
  simp only [Nat.add_one_sub_one, pow_one, two_nsmul, ← two_mul] at h
  exact h

/-- Off the singular two-torus the dome is a plane. -/
theorem exists_domeChart {m : Torus} (hm : m ∈ proj '' dome) (hS : m ∉ singularTorus) :
    ∃ c ∈ IsManifold.maximalAtlas (𝓡 4) ∞ Torus, m ∈ c.source ∧
      ∀ y ∈ c.source, y ∈ proj '' dome ↔ c y 2 = 0 ∧ c y 3 = 0 := by
  obtain ⟨z, hz, rfl⟩ := hm
  let p (k : Fin 4) : Coord 4 →L[ℝ] ℝ := EuclideanSpace.proj k
  have hz2 : 0 < z 2 := lt_of_le_of_ne hz.2.1 fun h => hS ⟨z, ⟨h.symm, hz.1⟩, rfl⟩
  obtain ⟨c, hc, hzc, h⟩ := exists_chart (z := z)
    (V := Metric.ball z (1 / 4) ∩ {y | 0 < y 2})
    (inter_mem (Metric.ball_mem_nhds z (by norm_num))
      ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 2)).mem_nhds hz2))
    (f := ![p 0, p 1, sphereFunction, p 3])
    (Fin.forall_fin_succ.2 ⟨(p 0).contDiff, Fin.forall_fin_succ.2 ⟨(p 1).contDiff,
      Fin.forall_fin_two.2 ⟨contDiff_sphereFunction, (p 3).contDiff⟩⟩⟩)
    (D := ![p 0, p 1, (2 * z 0) • p 0 + (2 * z 1) • p 1 + (2 * z 2) • p 2, p 3])
    (Fin.forall_fin_succ.2 ⟨(p 0).hasFDerivAt, Fin.forall_fin_succ.2 ⟨(p 1).hasFDerivAt,
      Fin.forall_fin_two.2 ⟨hasFDerivAt_sphereFunction z, (p 3).hasFDerivAt⟩⟩⟩)
    fun v hv => by
      obtain ⟨h0, h1, h2, h3⟩ : v 0 = 0 ∧ v 1 = 0 ∧
          2 * z 0 * v 0 + 2 * z 1 * v 1 + 2 * z 2 * v 2 = 0 ∧ v 3 = 0 := by
        simpa [Fin.forall_fin_succ, p] using hv
      have h2' : v 2 = 0 := by simpa [h0, h1, hz2.ne'] using h2
      ext k
      fin_cases k <;> simp [h0, h1, h2', h3]
  refine ⟨c, hc, hzc, fun m hm => ?_⟩
  obtain ⟨y, ⟨hy, hy2⟩, rfl, e⟩ := h m hm
  rw [proj_mem_dome hz hy, e, e]
  exact ⟨fun h => ⟨sub_eq_zero.2 h.2.2, h.1⟩, fun h => ⟨h.2, le_of_lt hy2, sub_eq_zero.1 h.1⟩⟩

/-- Where it meets the singular two-torus the dome is a half plane that leaves it along the edge. -/
theorem exists_rimChart {m : Torus} (hm : m ∈ proj '' dome) (hS : m ∈ singularTorus) :
    ∃ c ∈ IsManifold.maximalAtlas (𝓡 4) ∞ Torus, m ∈ c.source ∧
      (∀ y ∈ c.source, y ∈ singularTorus ↔ c y 2 = 0 ∧ c y 3 = 0) ∧
        ∀ y ∈ c.source, y ∈ proj '' dome ↔ c y 1 = 0 ∧ c y 3 = 0 ∧ 0 ≤ c y 2 := by
  obtain ⟨z, hz, rfl⟩ := hm
  let p (k : Fin 4) : Coord 4 →L[ℝ] ℝ := EuclideanSpace.proj k
  have hS := proj_mem_singular.1 hS
  have hz2 : z 2 = 0 := by
    obtain ⟨n, hn⟩ := hS.1
    have h : |(n : ℝ)| < 1 := hn ▸ (abs_le_of_mem_dome hz 2).trans_lt (by norm_num)
    rw [hn, (Int.abs_lt_one_iff (a := n)).1 (by exact_mod_cast h), Int.cast_zero]
  have hz0 : z 0 ^ 2 + z 1 ^ 2 = 1 / 16 := by simpa [hz2] using hz.2.2
  let q : Coord 4 →L[ℝ] ℝ := z 0 • p 1 - z 1 • p 0
  obtain ⟨c, hc, hzc, h⟩ := exists_chart (z := z)
    (Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 4))
    (f := ![q, sphereFunction, p 2, p 3])
    (Fin.forall_fin_succ.2 ⟨q.contDiff, Fin.forall_fin_succ.2 ⟨contDiff_sphereFunction,
      Fin.forall_fin_two.2 ⟨(p 2).contDiff, (p 3).contDiff⟩⟩⟩)
    (D := ![q, (2 * z 0) • p 0 + (2 * z 1) • p 1 + (2 * z 2) • p 2, p 2, p 3])
    (Fin.forall_fin_succ.2 ⟨q.hasFDerivAt, Fin.forall_fin_succ.2 ⟨hasFDerivAt_sphereFunction z,
      Fin.forall_fin_two.2 ⟨(p 2).hasFDerivAt, (p 3).hasFDerivAt⟩⟩⟩)
    fun v hv => by
      obtain ⟨h0, h1, h2, h3⟩ : z 0 * v 1 - z 1 * v 0 = 0 ∧
          2 * z 0 * v 0 + 2 * z 1 * v 1 + 2 * z 2 * v 2 = 0 ∧ v 2 = 0 ∧ v 3 = 0 := by
        simpa [Fin.forall_fin_succ, p, q] using hv
      have h0' : v 0 = 0 := by
        linear_combination (-16 * z 1) * h0 + 8 * z 0 * h1 - 16 * v 0 * hz0 - 16 * z 0 * z 2 * h2
      have h1' : v 1 = 0 := by
        linear_combination (16 * z 0) * h0 + 8 * z 1 * h1 - 16 * v 1 * hz0 - 16 * z 1 * z 2 * h2
      ext k
      fin_cases k <;> simp [h0', h1', h2, h3]
  refine ⟨c, hc, hzc, fun m hm => ?_, fun m hm => ?_⟩
  all_goals obtain ⟨y, hy, rfl, e⟩ := h m hm
  · have hy' := Metric.ball_subset_ball (by norm_num : (1 / 4 : ℝ) ≤ 1) hy
    rw [proj_mem_singular, isInt_iff hS.1 hy', isInt_iff hS.2 hy', e, e, hz2, hz.1, sub_zero,
      sub_zero]
    rfl
  · rw [proj_mem_dome hz hy, e, e, e]
    exact ⟨fun h => ⟨sub_eq_zero.2 h.2.2, h.1, h.2.1⟩,
      fun h => ⟨h.2.1, h.2.2, sub_eq_zero.1 h.1⟩⟩

end Supplements.TorusSurfaces
