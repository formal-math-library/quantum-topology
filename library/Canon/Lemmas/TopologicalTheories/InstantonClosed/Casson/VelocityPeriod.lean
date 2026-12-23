/-
The periods of the velocity of a family of flat connections.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.PeriodMap
import Canon.Lemmas.TopologicalTheories.InstantonFloer.TimeFamily

/-!
# Periods of velocities

Let a family of connections be `g⁻¹ dg` for gauges `g` smooth in the parameter and the point.
Then `g⁻¹ ġ` is a primitive of its velocity: along a path with a development `v w` starting at `1`
the period of the velocity is `(v 0)⁻¹ v̇` at the end, the logarithmic derivative of the transport.

## Main definitions

* `FarTopology.InstantonClosed.Casson.IsPureGaugeFamily`,
  `FarTopology.InstantonClosed.Casson.IsDevelopmentFamily`.

## Main results

* `FarTopology.InstantonClosed.Casson.IsPureGaugeFamily.isPrimitiveOn_velocity`.
* `FarTopology.InstantonClosed.Casson.IsDevelopmentFamily.period_eq`: the periods.
-/

open scoped Manifold ContDiff Quaternion Topology unitInterval
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- A unit map of a parameter and a point, smooth in both, with `A w = g⁻¹ dg` on its set. -/
def IsPureGaugeFamily (A : ℝ → Form M) (O : Set (ℝ × M)) (g : ℝ × M → ℍ[ℝ]) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ g O ∧
    ∀ q ∈ O, ‖g q‖ = 1 ∧ ∀ a, e.deriv a (fun y => g (q.1, y)) q.2 = g q * A q.1 a q.2

/-- A development of the family along a map, for the parameters near `0`: near each point a
smooth family of gauges read along the map. -/
def IsDevelopmentFamily (A : ℝ → Form M) {Z : Type*} [TopologicalSpace Z] (γ : Z → M)
    (v : ℝ → Z → ℍ[ℝ]) : Prop :=
  ∀ z, ∃ (O : Set (ℝ × M)) (g : ℝ × M → ℍ[ℝ]), IsOpen O ∧ ((0 : ℝ), γ z) ∈ O ∧
    IsPureGaugeFamily e A O g ∧ ∀ᶠ q in 𝓝 ((0 : ℝ), z), v q.1 q.2 = g (q.1, γ q.2)

variable {e} {A : ℝ → Form M} {b : Form M} {O O' : Set (ℝ × M)} {g g' : ℝ × M → ℍ[ℝ]}

/-- A slice of a family of gauges is smooth. -/
theorem IsPureGaugeFamily.contMDiffAt_slice (hO : IsOpen O) (h : IsPureGaugeFamily e A O g)
    {q : ℝ × M} (hq : q ∈ O) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => g (q.1, y)) q.2 :=
  (h.1.contMDiffAt (hO.mem_nhds hq)).comp q.2 (contMDiffAt_const.prodMk contMDiffAt_id)

/-- A family of gauges is smooth in the parameter. -/
theorem IsPureGaugeFamily.contMDiffAt_time (hO : IsOpen O) (h : IsPureGaugeFamily e A O g)
    {q : ℝ × M} (hq : q ∈ O) :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun w => g (w, q.2)) q.1 :=
  (h.1.contMDiffAt (hO.mem_nhds hq)).comp q.1 (contMDiffAt_id.prodMk contMDiffAt_const)

/-- A family of constants on the left keeps families of gauges. -/
theorem IsPureGaugeFamily.const_mul (hO : IsOpen O) (h : IsPureGaugeFamily e A O g)
    {k : ℝ → ℍ[ℝ]} {J : Set ℝ} (hk : ∀ w ∈ J, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℍ[ℝ]) ∞ k w)
    (hn : ∀ w ∈ J, ‖k w‖ = 1) :
    IsPureGaugeFamily e A (O ∩ J ×ˢ univ) fun q => k q.1 * g q := by
  refine ⟨fun q hq => ?_, fun q hq => ⟨by rw [norm_mul, hn q.1 hq.2.1, (h.2 q hq.1).1, one_mul],
    fun a => ?_⟩⟩
  · exact ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ])).comp_contMDiffAt
      (((hk q.1 hq.2.1).comp q contMDiffAt_fst).prodMk_space
        (h.1.contMDiffAt (hO.mem_nhds hq.1)))).contMDiffWithinAt
  · have hd : e.deriv a (fun y => k q.1 * g (q.1, y)) q.2 =
        k q.1 * e.deriv a (fun y => g (q.1, y)) q.2 :=
      Manifold.frameDeriv_clm_apply e.toFun a (ContinuousLinearMap.mul ℝ ℍ[ℝ] (k q.1))
        ((h.contMDiffAt_slice hO hq.1).mdifferentiableAt (by simp))
    exact hd.trans (by rw [(h.2 q hq.1).2 a, mul_assoc])

variable [T2Space M]

/-- **The velocity has the primitive `g⁻¹ ġ`.** -/
theorem IsPureGaugeFamily.isPrimitiveOn_velocity (hA : IsConnection (A 0)) (hO : IsOpen O)
    (h : IsPureGaugeFamily e A O g) (hb : ∀ a x, HasDerivAt (fun w => A w a x) (b a x) 0) :
    IsPrimitiveOn e (A 0) b {y | ((0 : ℝ), y) ∈ O}
      fun y => star (g (0, y)) * deriv (fun w => g (w, y)) 0 := by
  intro y (hy : ((0 : ℝ), y) ∈ O)
  obtain ⟨G, hG, hGg⟩ := Gauge.exists_contMDiff_eventuallyEq hO
    (fun q hq => h.1.contMDiffAt (hO.mem_nhds hq)) hy
  let F : ℝ → M → ℍ[ℝ] := fun t z => G (t, z)
  have hF : IsSmoothFamily F := hG
  let F' : M → ℍ[ℝ] := fun z => deriv (fun t => F t z) 0
  have hF' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ F' := contMDiff_slice (contMDiff_timeDeriv hF) 0
  have hF0 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (F 0) := contMDiff_slice hF 0
  obtain ⟨L, hL⟩ := exists_clm_eq_star
  have hF0s : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun z => star (F 0 z) := by
    simp only [← hL]
    exact L.contMDiff.comp hF0
  -- near the point the family is that of the gauges
  have hnear : ∀ᶠ q in 𝓝 ((0 : ℝ), y), G =ᶠ[𝓝 q] g ∧ q ∈ O :=
    hGg.eventuallyEq_nhds.and (hO.mem_nhds hy)
  have hev : (fun z => star (g (0, z)) * deriv (fun w => g (w, z)) 0) =ᶠ[𝓝 y]
      fun z => star (F 0 z) * F' z := by
    have hc : Tendsto (fun z : M => ((0 : ℝ), z)) (𝓝 y) (𝓝 ((0 : ℝ), y)) :=
      (continuous_const.prodMk continuous_id).tendsto y
    filter_upwards [hc.eventually hnear] with z hz
    have hw : (fun w => g (w, z)) =ᶠ[𝓝 0] fun w => F w z :=
      ((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ) ((0 : ℝ), z) rfl).eventually hz.1
        |>.mono fun w hw => hw.symm
    show star (g (0, z)) * _ = star (F 0 z) * F' z
    rw [hw.deriv_eq, hw.eq_of_nhds]
  have hkey : ∀ᶠ w in 𝓝 (0 : ℝ), ‖F w y‖ = 1 ∧ ∀ a, e.deriv a (F w) y = F w y * A w a y := by
    filter_upwards [((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ) ((0 : ℝ), y)
      rfl).eventually hnear] with w hw
    have hs : F w =ᶠ[𝓝 y] fun z => g (w, z) :=
      ((continuous_const.prodMk continuous_id).tendsto y).eventually hw.1
    refine ⟨by rw [hs.eq_of_nhds]; exact (h.2 _ hw.2).1, fun a => ?_⟩
    rw [deriv_congr_germ e a hs, hs.eq_of_nhds]
    exact (h.2 (w, y) hw.2).2 a
  have hFt : HasDerivAt (fun w => F w y) (F' y) 0 :=
    ((contDiff_time hF y).differentiable (by simp) 0).hasDerivAt
  have hone : star (F 0 y) * F 0 y = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hkey.self_of_nhds.1]
    simp
  have hre : (star (F 0 y) * F' y).re = 0 := by
    have hst : HasDerivAt (fun w => star (F w y)) (star (F' y)) 0 := by
      simpa only [← hL, Function.comp_def] using L.hasFDerivAt.comp_hasDerivAt 0 hFt
    have h2 := (hst.mul hFt).unique ((hasDerivAt_const (0 : ℝ) (1 : ℍ[ℝ])).congr_of_eventuallyEq
      (hkey.mono fun w hw => by
        show star (F w y) * F w y = 1
        rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hw.1]
        simp))
    have h3 : star (star (F 0 y) * F' y) = -(star (F 0 y) * F' y) := by
      rw [star_mul, star_star]
      exact eq_neg_of_add_eq_zero_left h2
    exact Quaternion.star_eq_neg.1 h3
  refine ⟨((contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ])).comp_contMDiffAt
    ((hF0s y).prodMk_space (hF' y))).congr_of_eventuallyEq hev, ?_, fun a => ?_⟩
  · show (star (g (0, y)) * deriv (fun w => g (w, y)) 0).re = 0
    exact (congrArg (fun q : ℍ[ℝ] => q.re) hev.eq_of_nhds).trans hre
  have hd0 : e.deriv a (F 0) y = F 0 y * A 0 a y := hkey.self_of_nhds.2 a
  have hd1 : e.deriv a F' y = F' y * A 0 a y + F 0 y * b a y :=
    (hasDerivAt_deriv_family e hF a 0 y).unique
      ((hFt.mul (hb a y)).congr_of_eventuallyEq (hkey.mono fun w hw => hw.2 a))
  have hmd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (F 0) y := (hF0 y).mdifferentiableAt (by simp)
  have hsd : e.deriv a (fun z => star (F 0 z)) y = -(A 0 a y) * star (F 0 y) := by
    rw [e.deriv_star a hmd, hd0, star_mul, Quaternion.star_eq_neg.2 ((hA a).2 y)]
  have hcov : covDeriv e (A 0) (fun z => star (F 0 z) * F' z) a y = b a y := by
    simp only [covDeriv, e.deriv_fun_mul a (p := fun z => star (F 0 z)) (q := F')
      ((hF0s y).mdifferentiableAt (by simp)) ((hF' y).mdifferentiableAt (by simp)), hsd, hd1,
      Ring.lie_def, mul_add, neg_mul, ← mul_assoc, hone, one_mul]
    abel
  rw [← hcov]
  simp only [covDeriv, deriv_congr_germ e a hev, hev.eq_of_nhds]

variable {Z : Type*} [TopologicalSpace Z] {γ : Z → M} {v : ℝ → Z → ℍ[ℝ]}

/-- The velocity has the primitive `v⁻¹ v̇` along the map. -/
theorem IsDevelopmentFamily.isPrimitiveAlong (hA : IsConnection (A 0))
    (h : IsDevelopmentFamily e A γ v) (hb : ∀ a x, HasDerivAt (fun w => A w a x) (b a x) 0) :
    IsPrimitiveAlong e (A 0) b γ fun z => star (v 0 z) * deriv (fun w => v w z) 0 := fun z => by
  obtain ⟨O, g, hO, hz, hg, hev⟩ := h z
  refine ⟨_, _, hO.preimage (continuous_const.prodMk continuous_id), hz,
    hg.isPrimitiveOn_velocity hA hO hb, ?_⟩
  filter_upwards [((continuous_const.prodMk continuous_id).tendsto' z ((0 : ℝ), z)
    rfl).eventually (eventually_eventually_nhds.2 hev)] with z' hz'
  have hw : (fun w => v w z') =ᶠ[𝓝 (0 : ℝ)] fun w => g (w, γ z') :=
    ((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ) ((0 : ℝ), z') rfl).eventually hz'
  show star (v 0 z') * _ = _
  rw [hw.deriv_eq, hw.eq_of_nhds]

variable {x y z : M}

/-- **The periods of the velocity**: along a path with a development starting at `1`, the
logarithmic derivative of the development at the end. -/
theorem IsDevelopmentFamily.period_eq (hA : IsConnection (A 0)) {p : Path x y}
    {v : ℝ → I → ℍ[ℝ]} (h : IsDevelopmentFamily e A p v)
    (h0 : ∀ᶠ w in 𝓝 (0 : ℝ), v w 0 = 1)
    (hb : ∀ a x, HasDerivAt (fun w => A w a x) (b a x) 0) :
    period e (A 0) b p = star (v 0 1) * deriv (fun w => v w 1) 0 := by
  refine Casson.period_eq hA (h.isPrimitiveAlong hA hb) ?_
  show star (v 0 0) * _ = 0
  rw [show deriv (fun w => v w (0 : I)) 0 = 0 from
    (EventuallyEq.deriv_eq (f := fun _ => (1 : ℍ[ℝ])) h0).trans
      (deriv_const (0 : ℝ) (1 : ℍ[ℝ])), mul_zero]

end FarTopology.InstantonClosed.Casson

end
