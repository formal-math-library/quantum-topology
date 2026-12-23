/-
Slow changes of the linear equations on a cylinder over a closed orbit.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.SlowEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitCylinder

/-!
# Slow changes on cylinders over closed orbits

On the cylinder over a closed orbit we join two linear equations that depend on the time alone. The
first one is changed slowly to the second one towards both ends, and then in the middle.

## Main results

* `SeibergWitten.VortexSurface.IsOrbitGraph.bijective_termOperator`: equations that are uniquely
  solvable.
* `SeibergWitten.VortexSurface.IsOrbitGraph.exists_isSlowChange`: **slow changes.**
-/

open Complex EmbeddedContact EmbeddedContact.Flat FarFloer.Taubes Filter Function Manifold Set
open SeibergWitten.VortexLine
open FurtherProofs.InstantonKnot
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

/-- The operator of a regular system without further unknowns and equations. -/
theorem CylinderSystem.IsRegular.bijective_periodicMap {a : ℝ × ℝ → ℂ →L[ℝ] ℂ}
    {L : ℤˣ → ℝ → ℂ →L[ℝ] ℂ}
    (h : CylinderSystem.IsRegular ⟨a, L, 0, 0, Fin.elim0, Fin.elim0⟩) :
    Bijective (periodicMap a) := by
  have h1 (x) : CylinderSystem.operator ⟨a, L, 0, 0, Fin.elim0, Fin.elim0⟩ x =
      (periodicMap a x.1, 0) := by
    refine (borderedBy_apply _ _ _ _ x).trans (Prod.ext ?_ (Subsingleton.elim _ _))
    simp
  refine ⟨fun K K' hK => congrArg Prod.fst (h.isInvertible.injective (a₁ := (K, 0)) (a₂ := (K', 0))
    ?_), fun g => ?_⟩
  · rw [h1, h1]
    exact congrArg (·, _) hK
  · obtain ⟨x, hx⟩ := h.isInvertible.bijective.2 (g, 0)
    exact ⟨x.1, congrArg Prod.fst ((h1 x).symm.trans hx)⟩

end FarFloer.Taubes

namespace SeibergWitten.VortexSurface

attribute [local instance] circleBorel borelSpace_circle

attribute [local instance] NormalGraph.compactSpace NormalGraph.t2Space NormalGraph.isManifold

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y}
  {X : Y → ℝ × Space →L[ℝ] ℝ × Space} {E : TangentBundle (𝓡 3) Y → Y}
  {C : NormalGraph α J X E} {T : LinearTube e} {A₀ : ℝ → ℂ →L[ℝ] ℂ} {p q : C.curve.Domain}

/-- The coordinates of the two ends of the cylinder. -/
theorem IsOrbitGraph.exists_endCoordinate_eq (h : IsOrbitGraph C T A₀ p q) {z : C.curve.Domain}
    (hz : z ∈ C.curve.interior) :
    ∃ n : ℤ, endCoordinate C.curve q (-1) z = endCoordinate C.curve p 1 z + n * I := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (h.exp_eq z hz).symm
  refine ⟨n, mul_left_cancel₀ (b := endCoordinate C.curve q (-1) z)
    (show (2 * Real.pi : ℂ) ≠ 0 by simp) (hn.trans (by ring))⟩

/-- An equation on the cylinder over a closed orbit is uniquely solvable if it is so on the
cylinder over the circle. -/
theorem IsOrbitGraph.bijective_termOperator (h : IsOrbitGraph C T A₀ p q) {f : ℝ × ℝ → ℂ →L[ℝ] ℂ}
    {L : ℤˣ → ℝ → ℂ →L[ℝ] ℂ} (hf : CylinderSystem.IsRegular ⟨f, L, 0, 0, Fin.elim0, Fin.elim0⟩)
    (hK : ∃ K, ∀ x, ‖f x‖ ≤ K) {B : C.curve.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ}
    (hB : IsBoundedTerm C.curve B) (hBf : ∀ z ∈ C.curve.interior,
      let ζ := endCoordinate C.curve p 1 z
      B z = -(f (ζ.re, ζ.im)).comp (.fst ℝ ℂ (ℂ × ℂ))) :
    Bijective (termOperator C.isFramedCurve.isSurfaceField hB) := by
  obtain ⟨a, b, h1⟩ := h.exists_cylinderEquiv
  have h2 := h1 hB hf.continuous hf.periodic hK fun z hz w => DFunLike.congr_fun (hBf z hz) w
  refine (b.bijective.of_comp_iff' _).1 ?_
  rw [show b ∘ termOperator C.isFramedCurve.isSurfaceField hB = periodicMap f ∘ a from funext h2]
  exact hf.bijective_periodicMap.comp a.bijective

/-- A family of loops is uniformly continuous. -/
private theorem exists_forall_norm_sub_le {A : ℝ → ℝ → ℂ →L[ℝ] ℂ}
    (hA : Continuous fun x : ℝ × ℝ => A x.1 x.2) (hA1 : ∀ x t, A x (t + 1) = A x t) (N : ℝ) :
    (∃ K, ∀ a ∈ Icc 0 N, ∀ t, ‖A a t‖ ≤ K) ∧ ∀ ε > 0, ∃ δ > 0, ∀ a ∈ Icc 0 N, ∀ b ∈ Icc 0 N,
      |a - b| < δ → ∀ t, ‖A a t - A b t‖ ≤ ε := by
  have h1 (a t : ℝ) : A a (Int.fract t) = A a t := by
    have h1 : Function.Periodic (A a) 1 := hA1 a
    rw [← Int.self_sub_floor]
    simpa using h1.sub_int_mul_eq (x := t) ⌊t⌋
  have h2 (t : ℝ) : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have h3 : IsCompact (Icc 0 N ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  constructor
  · obtain ⟨K, hK⟩ := h3.exists_bound_of_continuousOn hA.continuousOn
    exact ⟨K, fun a ha t => h1 a t ▸ hK (a, Int.fract t) ⟨ha, h2 t⟩⟩
  · intro ε hε
    obtain ⟨δ, hδ, h4⟩ := Metric.uniformContinuousOn_iff.1
      (h3.uniformContinuousOn_of_continuous hA.continuousOn) ε hε
    refine ⟨δ, hδ, fun a ha b hb hab t => ?_⟩
    rw [← h1 a, ← h1 b, ← dist_eq_norm]
    refine (h4 (a, Int.fract t) ⟨ha, h2 t⟩ (b, Int.fract t) ⟨hb, h2 t⟩ ?_).le
    simpa [Prod.dist_eq, Real.dist_eq] using hab

variable {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}

/-- **Slow changes** of the equation on the cylinder over a closed orbit, through uniquely solvable
ones. -/
theorem IsOrbitGraph.exists_isSlowChange (h : IsOrbitGraph C T A₀ p q) {A : ℝ → ℝ → ℂ →L[ℝ] ℂ}
    (hA : ContDiff ℝ ∞ fun x : ℝ × ℝ => A x.1 x.2) (hA1 : ∀ x t, A x (t + 1) = A x t) {N : ℝ}
    {ν : ℝ → ℤ} (hν : AreSlowSigns σ₀ (Icc 0 N) A ν) {B B' : C.curve.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ}
    (hB : ∀ z ∈ C.curve.interior,
      B z = -(A 0 (endCoordinate C.curve p 1 z).im).comp (.fst ℝ ℂ (ℂ × ℂ)))
    (hB' : ∀ z ∈ C.curve.interior,
      B' z = -(A N (endCoordinate C.curve p 1 z).im).comp (.fst ℝ ℂ (ℂ × ℂ))) :
    ∃ c > 0, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∀ x ≤ 0, φ x = 0) → (∀ᶠ x in atTop, φ x = N) →
      (∀ x, 0 ≤ deriv φ x ∧ deriv φ x ≤ c) → ∀ R ≥ 0, ∃ D,
        IsSlowChange C.side C.turn (fun _ => A) N φ R B B' D ∧ ∀ x ∈ Icc (0 : ℝ) 1,
          ∀ hD : IsBoundedTerm C.curve (D x),
            Bijective (termOperator C.isFramedCurve.isSurfaceField hD) := by
  obtain ⟨-, c, hc, h1⟩ := hν
  refine ⟨c, hc, fun φ hφ hφ0 hφN hφc R hR => ?_⟩
  have hφI := mem_Icc_of_deriv_nonneg hφ hφ0 hφN fun x => (hφc x).1
  obtain ⟨⟨K, hK⟩, hAu⟩ := exists_forall_norm_sub_le hA.continuous hA1 N
  -- the parameter on the cylinder
  let y₀ (s : ℝ) : ℝ := φ (s - R) + φ (-s - R)
  let y (x s : ℝ) : ℝ := (1 - x) * y₀ s + x * N
  have hpos {s : ℝ} (hs : 0 ≤ s) : y₀ s = φ (s - R) := by
    simp only [y₀]
    rw [hφ0 (-s - R) (by linarith), add_zero]
  have hneg {s : ℝ} (hs : s ≤ 0) : y₀ s = φ (-s - R) := by
    simp only [y₀]
    rw [hφ0 (s - R) (by linarith), zero_add]
  have hy₀ (s : ℝ) : y₀ s ∈ Icc 0 N := by
    obtain hs | hs := le_total 0 s
    · exact hpos hs ▸ hφI _
    · exact hneg hs ▸ hφI _
  have hy {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (s : ℝ) : y x s ∈ Icc 0 N := by
    have h2 := convex_Icc 0 N (hy₀ s) ⟨(hφI 0).1.trans (hφI 0).2, le_rfl⟩ (sub_nonneg.2 hx.2) hx.1
      (sub_add_cancel 1 x)
    simpa [y] using h2
  have hd (s : ℝ) : HasDerivAt y₀ (deriv φ (s - R) - deriv φ (-s - R)) s := by
    have h2 (t : ℝ) : HasDerivAt φ (deriv φ t) t :=
      (hφ.differentiable (by simp)).differentiableAt.hasDerivAt
    exact (((h2 _).comp_sub_const s R).add
      ((h2 _).comp s ((hasDerivAt_neg s).sub_const R))).congr_deriv (by ring)
  have hys (x : ℝ) : ContDiff ℝ ∞ (y x) := by
    fun_prop
  have hyc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (s : ℝ) : ‖deriv (y x) s‖ ≤ c := by
    rw [(((hd s).const_mul (1 - x)).add_const (x * N)).deriv, norm_mul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hx.2)]
    have h2 : |deriv φ (s - R) - deriv φ (-s - R)| ≤ c := by
      rw [abs_le]
      constructor <;> linarith [hφc (s - R), hφc (-s - R)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hx.1])).trans h2
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℝ, ∀ x s, R₁ ≤ |s| → y x s = N := by
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 hφN
    refine ⟨R₀ + R, fun x s hs => ?_⟩
    have h2 : y₀ s = N := by
      obtain h | h := le_total 0 s
      · rw [hpos h]
        exact hR₀ _ (by linarith [abs_of_nonneg h])
      · rw [hneg h]
        exact hR₀ _ (by linarith [abs_of_nonpos h])
    simp only [y, h2]
    ring
  let D (x : ℝ) (z : C.curve.Domain) : ℂ × ℂ × ℂ →L[ℝ] ℂ :=
    -(A (y x (endCoordinate C.curve p 1 z).re) (endCoordinate C.curve p 1 z).im).comp
      (.fst ℝ ℂ (ℂ × ℂ))
  have hDn (x : ℝ) (z : C.curve.Domain) (w : ℂ × ℂ × ℂ) : D x z w =
      -A (y x (endCoordinate C.curve p 1 z).re) (endCoordinate C.curve p 1 z).im w.1 := rfl
  have hpq {z : C.curve.Domain} (hz : z ∈ C.curve.interior) : z ≠ p ∧ z ≠ q := by
    have h2 : z ∉ (C.curve.punctures : Set C.curve.Domain) := hz
    rw [h.punctures_eq] at h2
    exact ⟨fun h => h2 (.inl h), fun h => h2 (.inr h)⟩
  have hrpq {r : C.curve.Domain} (hr : r ∈ C.curve.punctures) : r = p ∨ r = q := by
    have h2 : r ∈ (C.curve.punctures : Set C.curve.Domain) := hr
    rwa [h.punctures_eq] at h2
  have hend {r z : C.curve.Domain} (hr : r ∈ C.curve.punctures) (hz : z ∈ C.curve.interior) :
      endTurn C.curve r (C.side r) (C.turn r) z = 1 ∧
        (endCoordinate C.curve r (C.side r) z).re = (endCoordinate C.curve p 1 z).re ∧
        ∀ x, A x (endCoordinate C.curve r (C.side r) z).im =
          A x (endCoordinate C.curve p 1 z).im := by
    obtain h2 | h2 := hrpq hr
    · simp [endTurn, h2, h.side_eq.1, h.turn_eq.1]
    · obtain ⟨n, hn⟩ := h.exists_endCoordinate_eq hz
      rw [h2, h.side_eq.2, h.turn_eq.2, hn]
      refine ⟨by simp [endTurn], by simp, fun x => ?_⟩
      have h3 : Function.Periodic (A x) 1 := hA1 x
      simpa using h3.int_mul n (endCoordinate C.curve p 1 z).im
  refine ⟨D, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ, h2⟩ := hAu ε hε
    have hN : 0 ≤ N := (hφI 0).1.trans (hφI 0).2
    refine ⟨δ / (N + 1), by positivity, fun x hx x' hx' hxx z _ => ?_⟩
    have h3 : ‖D x z - D x' z‖ ≤ ‖A (y x (endCoordinate C.curve p 1 z).re)
        (endCoordinate C.curve p 1 z).im - A (y x' (endCoordinate C.curve p 1 z).re)
          (endCoordinate C.curve p 1 z).im‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
      rw [sub_apply, hDn, hDn, neg_sub_neg, norm_sub_rev, ← sub_apply]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le w) (norm_nonneg _))
    refine h3.trans (h2 _ (hy hx _) _ (hy hx' _) ?_ _)
    have h4 (s : ℝ) : y x s - y x' s = (x - x') * (N - y₀ s) := by
      simp only [y]
      ring
    rw [h4, abs_mul]
    have h5 := hy₀ (endCoordinate C.curve p 1 z).re
    have h6 : |N - y₀ (endCoordinate C.curve p 1 z).re| ≤ N := by
      rw [abs_le]
      constructor <;> linarith [h5.1, h5.2]
    rw [lt_div_iff₀ (by positivity)] at hxx
    nlinarith [abs_nonneg (x - x')]
  · intro x hx
    refine ⟨?_, K, fun z _ => ContinuousLinearMap.opNorm_le_bound _ ?_ fun w => ?_⟩
    · have h2 : ContDiff ℝ ∞ fun ζ : ℂ => -(A (y x ζ.re) ζ.im).comp (.fst ℝ ℂ (ℂ × ℂ)) := by
        have h3 : ContDiff ℝ ∞ fun ζ : ℂ => A (y x ζ.re) ζ.im :=
          hA.comp (((hys x).comp reCLM.contDiff).prodMk imCLM.contDiff)
        exact (h3.clm_comp contDiff_const).neg
      intro z hz
      have h3 : z ∈ (chartAt ℂ p).source := h.chart_eq.1 ▸ (hpq hz).2
      exact (contMDiffAt_comp_endCoordinate h2 (fun ζ => by simp [hA1]) 1 h3
        (hpq hz).1).continuousAt.continuousWithinAt
    · exact (norm_nonneg _).trans (hK N ⟨(hφI 0).1.trans (hφI 0).2, le_rfl⟩ 0)
    · rw [hDn, norm_neg]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hK _ (hy hx _) _) (norm_fst_le w) (norm_nonneg _)
          ((norm_nonneg _).trans (hK N ⟨(hφI 0).1.trans (hφI 0).2, le_rfl⟩ 0)))
  · intro x z P hx hz
    rw [hDn, map_zero, neg_zero, norm_zero]
    positivity
  · intro x hx r hr ε hε
    filter_upwards [eventually_mem_interior r,
      (tendsto_re_endCoordinate r (C.side r)).eventually_ge_atTop R₁] with z hz hzR w
    obtain ⟨h3, h4, h5⟩ := hend hr hz
    have h6 : R₁ ≤ |(endCoordinate C.curve p 1 z).re| := by
      rw [h4] at hzR
      refine hzR.trans ((le_abs_self _).trans ?_)
      obtain h | h := Int.units_eq_one_or (C.side r) <;> simp [h]
    rw [h3, h5, one_mul, hDn, hR₁ x _ h6, neg_add_cancel, norm_zero]
    positivity
  · intro z hz
    rw [hB' z hz]
    simp [D, y]
  · intro z hz h2
    have hp : p ∈ (C.curve.punctures : Set C.curve.Domain) := h.punctures_eq ▸ .inl rfl
    have hq : q ∈ (C.curve.punctures : Set C.curve.Domain) := h.punctures_eq ▸ .inr rfl
    have h3 := h2 p hp (h.chart_eq.1 ▸ (hpq hz).2)
    have h4 := h2 q hq (h.source_eq ▸ (hpq hz).1)
    rw [(hend hp hz).2.1, h.side_eq.1] at h3
    rw [(hend hq hz).2.1, h.side_eq.2] at h4
    have h5 : y 0 (endCoordinate C.curve p 1 z).re = 0 := by
      simp only [y, y₀]
      rw [hφ0 _ (by simpa using h3), hφ0 _ (by simpa using h4)]
      ring
    rw [hB z hz]
    simp [D, h5]
  · intro r z w hr hz hzr hR
    obtain ⟨h2, h3, h4⟩ := hend hr hz
    rw [h3] at hR ⊢
    have h5 : y 0 (endCoordinate C.curve p 1 z).re =
        φ ((C.side r : ℤ) * (endCoordinate C.curve p 1 z).re - R) := by
      have h6 : y 0 (endCoordinate C.curve p 1 z).re = y₀ (endCoordinate C.curve p 1 z).re := by
        simp [y]
      obtain h | h := Int.units_eq_one_or (C.side r)
      · have h7 : R < (endCoordinate C.curve p 1 z).re := by simpa [h] using hR
        rw [h6, hpos (by linarith), h]
        simp
      · have h7 : R < -(endCoordinate C.curve p 1 z).re := by simpa [h] using hR
        rw [h6, hneg (by linarith), h]
        simp
    rw [h2, h4, h4, one_mul, one_mul, hB z hz, hDn, h5]
    simp
  · intro x hx hD
    have h2 (σ : ℤˣ) (s : ℝ) (hs : R₁ ≤ σ * s) : y x s = N :=
      hR₁ x s (hs.trans ((le_abs_self _).trans
        (by obtain h | h := Int.units_eq_one_or σ <;> simp [h])))
    obtain ⟨h2, -⟩ := h1 (y x) (fun _ => N) (hys x) (fun s => ⟨hy hx s, hyc hx s⟩) ⟨R₁, h2⟩
    exact h.bijective_termOperator h2 ⟨K, fun _ => hK _ (hy hx _) _⟩ hD fun z _ => rfl

end SeibergWitten.VortexSurface
