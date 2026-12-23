/-
Positive currents near a moving set.
-/
import Canon.Lemmas.FurtherProofs.Manifold.FrameDerivLocal
import Canon.Lemmas.SeibergWitten.MovingPath.LocalVanishing
import Canon.Lemmas.SeibergWitten.MovingPath.SlowWeight

/-!
# Positive currents near a moving set

A positive current on `ℝ × Y` lives on a closed set `A`, which may move. Near this set there is a
one-form whose derivative is positive on complex planes off a set `X`, also if the one-form is
multiplied by a slow function of the time. Then the current vanishes off `X`, by Stokes' theorem.

## Main result

* `SeibergWitten.MovingPath.IsPositiveCurrent.vanishesOn_compl`
-/

open Filter Manifold Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexSurface (curlField formField)
open scoped ContDiff Matrix

noncomputable section

namespace SeibergWitten.MovingPath

open PathForm

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {w : ℝ → Y → Fin 3 → ℝ} {T : PathForm Y →ₗ[ℝ] ℝ}
  {A O U X : Set (ℝ × Y)}

theorem zero_le_dotProduct (a : Fin 3 → ℝ) : 0 ≤ a ⬝ᵥ a :=
  Finset.sum_nonneg fun k _ => mul_self_nonneg (a k)

theorem norm_le_sqrt_dotProduct (a : Fin 3 → ℝ) : ‖a‖ ≤ √(a ⬝ᵥ a) :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k => Real.abs_le_sqrt <| by
    rw [sq]
    exact Finset.single_le_sum (f := fun k => a k * a k) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ k)

private theorem sqrt_dotProduct_le (a : Fin 3 → ℝ) : √(a ⬝ᵥ a) ≤ 2 * ‖a‖ := by
  have h (k : Fin 3) : a k * a k ≤ ‖a‖ ^ 2 := by
    rw [← sq]
    exact sq_le_sq' (abs_le.1 (norm_le_pi_norm a k)).1 (abs_le.1 (norm_le_pi_norm a k)).2
  rw [Real.sqrt_le_left (by positivity), dotProduct, Fin.sum_univ_three]
  nlinarith [h 0, h 1, h 2, norm_nonneg a]

/-- The two-form `dt ∧ v + * v` bounds the others. -/
private theorem isPositiveAt_smul_sub {v η ζ : Fin 3 → ℝ} {C : ℝ}
    (h : ‖η‖ + ‖ζ‖ ≤ C * √(v ⬝ᵥ v)) : IsPositiveAt v ((2 * C) • v - η) ((2 * C) • v - ζ) := by
  have h1 : √(v ⬝ᵥ v) * √(v ⬝ᵥ v) = v ⬝ᵥ v := Real.mul_self_sqrt (zero_le_dotProduct v)
  have h2 := (sqrt_dotProduct_le (ζ - η)).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_le ζ η).trans_eq (add_comm _ _)) two_pos.le)
  have h3 := (sqrt_dotProduct_le (η + ζ)).trans
    (mul_le_mul_of_nonneg_left (norm_add_le η ζ) two_pos.le)
  have h4 : (η + ζ) ⬝ᵥ v ≤ √((η + ζ) ⬝ᵥ (η + ζ)) * √(v ⬝ᵥ v) := by
    simpa only [dotProduct, sq] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (η + ζ) v
  have h5 := Real.sqrt_nonneg (v ⬝ᵥ v)
  have h6 : (2 * C) • v - η - ((2 * C) • v - ζ) = ζ - η := by abel
  have h7 : ((2 * C) • v - η + ((2 * C) • v - ζ)) ⬝ᵥ v =
      4 * C * (v ⬝ᵥ v) - (η + ζ) ⬝ᵥ v := by
    simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  have h8 := mul_le_mul_of_nonneg_right h h5
  rw [mul_assoc, h1] at h8
  rw [IsPositiveAt, h6, h7]
  linarith [mul_le_mul_of_nonneg_right h2 h5, mul_le_mul_of_nonneg_right h3 h5]

variable [IsManifold (𝓡 3) ∞ Y]

omit [IsManifold (𝓡 3) ∞ Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
private theorem closedSupport_cutOff (χ : ℝ → Y → ℝ) (θ : PathForm Y) :
    (cutOff χ θ).closedSupport ⊆ θ.closedSupport :=
  closure_mono (Function.support_subset_iff'.2 fun p hp => by
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 (Function.notMem_support.1 hp)
    simp [cutOff, h1, h2])

/-- **Quadratic forms** near the zeros of the field: if they live where the current vanishes, then
the current vanishes on them. -/
private theorem apply_eq_zero_of_quadratic [CompactSpace Y] (h : IsPositiveCurrent e w T)
    (hw : IsSmoothFunctionFamily w) (hT : VanishesOn w T O) {θ : PathForm Y} (hθ : θ.IsTest)
    (hO : θ.closedSupport ⊆ O)
    (hC : ∃ C, ∀ t y, ‖θ.1 t y‖ + ‖θ.2 t y‖ ≤ C * (w t y ⬝ᵥ w t y)) : T θ = 0 := by
  obtain ⟨C, hC⟩ := hC
  obtain ⟨R, hR⟩ := hθ.exists_eq_zero
  let ρ : ContDiffBump (0 : ℝ) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  let Ω : PathForm Y := (fun t y => ρ t • w t y, fun t y => ρ t • w t y)
  have hρ : IsSmoothFunctionFamily fun (t : ℝ) (_ : Y) => ρ t :=
    ρ.contDiff.contMDiff.comp contMDiff_fst
  have hc (c : ℝ) : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => c := contMDiff_const
  have hΩ : Ω.IsTest := ⟨hρ.smul hw, hρ.smul hw, |R| + 2, fun t ht => by
    have h1 : ρ t = 0 := ρ.zero_of_le_dist (by simpa using ht)
    constructor <;> ext y k <;> simp [Ω, h1]⟩
  have hΩw : Ω.IsBoundedBy w 2 := fun t y => by
    have h1 : ‖ρ t • w t y‖ ≤ √(w t y ⬝ᵥ w t y) := by
      rw [norm_smul, Real.norm_of_nonneg ρ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) ρ.le_one).trans (norm_le_sqrt_dotProduct _)
    exact (add_le_add h1 h1).trans_eq (two_mul _).symm
  have key (ε : ℝ) (hε : 0 < ε) : |T θ| ≤ 4 * |C| * ε * T Ω := by
    let χ (t : ℝ) (y : Y) : ℝ := Real.smoothTransition (w t y ⬝ᵥ w t y / ε ^ 2 - 1)
    have hχ : IsSmoothFunctionFamily χ :=
      (Real.smoothTransition.contDiff.comp (g := Real.smoothTransition)
        (f := fun x => x / ε ^ 2 - 1) (by fun_prop)).contMDiff.comp
          (isSmoothFunctionFamily_dotProduct_self hw)
    have hχ' : IsSmoothFunctionFamily fun t y => 1 - χ t y := contMDiff_const.sub hχ
    have h1 : T θ = T (cutOff (fun t y => 1 - χ t y) θ) := by
      have h1 : θ = cutOff χ θ + cutOff (fun t y => 1 - χ t y) θ := by
        refine Prod.ext ?_ ?_ <;> ext t y k <;> simp [cutOff, sub_mul]
      have h2 : T (cutOff χ θ) = 0 := by
        refine hT _ (hθ.cutOff hχ) ((closedSupport_cutOff χ θ).trans hO)
          ⟨ε ^ 2, by positivity, fun t y ht => ?_⟩
        have h3 : χ t y = 0 := Real.smoothTransition.zero_of_nonpos (by
          rw [sub_nonpos, div_le_one (by positivity)]
          exact ht.le)
        simp [cutOff, h3]
      rw [← zero_add (T (cutOff (fun t y => 1 - χ t y) θ)), ← h2, ← map_add, ← h1]
    have h2 (t : ℝ) (y : Y) : ‖(cutOff (fun t y => 1 - χ t y) θ).1 t y‖ +
        ‖(cutOff (fun t y => 1 - χ t y) θ).2 t y‖ ≤ 2 * |C| * ε * √(w t y ⬝ᵥ w t y) := by
      change ‖(1 - χ t y) • θ.1 t y‖ + ‖(1 - χ t y) • θ.2 t y‖ ≤ _
      have h3 := Real.sqrt_nonneg (w t y ⬝ᵥ w t y)
      rw [norm_smul, norm_smul, ← mul_add]
      rcases le_or_gt (2 * ε ^ 2) (w t y ⬝ᵥ w t y) with h4 | h4
      · have h5 : χ t y = 1 := Real.smoothTransition.one_of_one_le (by
          rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
          linarith)
        rw [h5, sub_self, norm_zero, zero_mul]
        positivity
      · have h5 : √(w t y ⬝ᵥ w t y) ≤ 2 * ε := (Real.sqrt_le_left (by positivity)).2 (by
          nlinarith [sq_nonneg ε])
        have h6 : ‖1 - χ t y‖ ≤ 1 := by
          rw [Real.norm_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _))]
          exact sub_le_self _ (Real.smoothTransition.nonneg _)
        calc _ ≤ ‖θ.1 t y‖ + ‖θ.2 t y‖ := mul_le_of_le_one_left (by positivity) h6
          _ ≤ |C| * (w t y ⬝ᵥ w t y) := (hC t y).trans
            (mul_le_mul_of_nonneg_right (le_abs_self C) (zero_le_dotProduct _))
          _ = |C| * (√(w t y ⬝ᵥ w t y) * √(w t y ⬝ᵥ w t y)) := by
            rw [Real.mul_self_sqrt (zero_le_dotProduct _)]
          _ ≤ |C| * (2 * ε * √(w t y ⬝ᵥ w t y)) := by gcongr
          _ = _ := by ring
    have h3 (s : ℝ) (hs : |s| = 1) : s * T θ ≤ 4 * |C| * ε * T Ω := by
      have h3 := h.nonneg (cutOff (fun _ _ => 4 * |C| * ε) Ω +
        cutOff (fun _ _ => -s) (cutOff (fun t y => 1 - χ t y) θ))
          ((hΩ.cutOff (hc _)).add ((hθ.cutOff hχ').cutOff (hc _)))
          ⟨_, (hΩw.cutOff_mul fun _ _ => le_rfl).add
            (IsBoundedBy.cutOff_mul (fun _ _ => le_rfl) h2)⟩
          fun t y => ?_
      · rw [map_add] at h3
        have h4 : T (cutOff (fun _ _ => 4 * |C| * ε) Ω) = 4 * |C| * ε * T Ω := map_smul T _ Ω
        have h5 : T (cutOff (fun _ _ => -s) (cutOff (fun t y => 1 - χ t y) θ)) = -s * T θ :=
          (map_smul T _ _).trans (congrArg (-s * ·) h1.symm)
        linarith
      · change IsPositiveAt (w t y) ((4 * |C| * ε) • ρ t • w t y + -s • (1 - χ t y) • θ.1 t y)
          ((4 * |C| * ε) • ρ t • w t y + -s • (1 - χ t y) • θ.2 t y)
        rcases le_or_gt |t| (|R| + 1) with ht | ht
        · have h4 : ρ t = 1 := ρ.one_of_mem_closedBall (by simpa using ht)
          have h5 := isPositiveAt_smul_sub (η := s • (1 - χ t y) • θ.1 t y)
            (ζ := s • (1 - χ t y) • θ.2 t y) ((h2 t y).trans_eq' (by
              rw [norm_smul s, norm_smul s, Real.norm_eq_abs, hs, one_mul, one_mul]
              rfl))
          rw [h4, one_smul, neg_smul, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg]
          convert h5 using 3 <;> ring
        · obtain ⟨h4, h5⟩ := hR t (by linarith [le_abs_self R])
          have h6 := isPositiveAt_smul_sub (v := w t y) (η := 0) (ζ := 0)
            (C := 2 * |C| * ε * ρ t) (by
              rw [norm_zero, add_zero]
              have := ρ.nonneg (x := t)
              positivity)
          rw [h4, h5, Pi.zero_apply, smul_zero, smul_zero, add_zero, smul_smul]
          rw [sub_zero] at h6
          convert h6 using 2 <;> ring
    exact abs_le.2 ⟨by linarith [h3 (-1) (by simp)], by linarith [h3 1 (by simp)]⟩
  refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun δ hδ => ?_)
  rw [zero_add]
  refine (key (δ / (4 * |C| * |T Ω| + 1)) (by positivity)).trans ?_
  rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (T Ω))
    (by positivity : 0 ≤ 4 * |C| * δ)]

omit [IsManifold (𝓡 3) ∞ Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
/-- Strictly positive two-forms on a compact set stay positive after small changes. -/
private theorem exists_isPositiveAt_sub_smul {K : Set (ℝ × Y)} (hK : IsCompact K)
    {v η ζ η' ζ' : ℝ × Y → Fin 3 → ℝ} (hv : Continuous v) (hη : Continuous η) (hζ : Continuous ζ)
    (hη' : Continuous η') (hζ' : Continuous ζ')
    (h : ∀ p ∈ K, IsStrictlyPositiveAt (v p) (η p) (ζ p)) :
    ∃ ε > 0, ∀ s : ℝ, |s| ≤ ε → ∀ p ∈ K,
      IsPositiveAt (v p) (η p - s • η' p) (ζ p - s • ζ' p) := by
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ p ∈ K,
      IsPositiveAt (v p) (η p - s • η' p) (ζ p - s • ζ' p) := by
    refine hK.eventually_forall_of_forall_eventually fun p hp => ?_
    let x (q : ℝ × ℝ × Y) : Fin 3 → ℝ := η q.2 - q.1 • η' q.2
    let z (q : ℝ × ℝ × Y) : Fin 3 → ℝ := ζ q.2 - q.1 • ζ' q.2
    have hx : Continuous x := by fun_prop
    have hz : Continuous z := by fun_prop
    have h2 : Continuous fun q => √((x q - z q) ⬝ᵥ (x q - z q)) * √(v q.2 ⬝ᵥ v q.2) :=
      ((hx.sub hz).dotProduct (hx.sub hz)).sqrt.mul
        ((hv.comp continuous_snd).dotProduct (hv.comp continuous_snd)).sqrt
    have h3 : Continuous fun q => (x q + z q) ⬝ᵥ v q.2 :=
      (hx.add hz).dotProduct (hv.comp continuous_snd)
    refine (h2.continuousAt.eventually_lt h3.continuousAt ?_).mono fun q hq => hq.le
    simpa only [x, z, zero_smul, sub_zero, IsStrictlyPositiveAt] using h p hp
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨ε / 2, half_pos hε, fun s hs => h2 ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs]
  linarith only [hs, hε]

/-- Cut-off functions on `ℝ × Y`. -/
private theorem exists_cutoff [CompactSpace Y] [T2Space Y] (hA : IsClosed A) (hU : IsOpen U)
    (hAU : A ⊆ U) : ∃ k : ℝ → Y → ℝ, IsSmoothFunctionFamily k ∧
      (∀ p ∈ A, ∀ᶠ q in 𝓝 p, k q.1 q.2 = 1) ∧ (tsupport fun p : ℝ × Y => k p.1 p.2) ⊆ U ∧
        ∀ t y, k t y ∈ Icc 0 1 := by
  obtain ⟨V, hV, hAV, hVU⟩ := normal_exists_closure_subset hA hU hAU
  obtain ⟨k, hk1, hk0, hkI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ, ℝ).prod (𝓡 3)) (n := (⊤ : ℕ∞)) hA (hV.interior_eq.symm ▸ hAV)
  exact ⟨fun t y => k (t, y), k.contMDiff, fun p hp => hk1.filter_mono (nhds_le_nhdsSet hp),
    (closure_mono (Function.support_subset_iff'.2 fun p hp => hk0 p hp)).trans hVU,
    fun t y => hkI _⟩

/-- The derivative of a one-form near a point. -/
theorem ofOneForm_congr {f f' : ℝ → Y → ℝ}
    {α α' : ℝ → (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {p : ℝ × Y}
    (h : ∀ᶠ q in 𝓝 p, f q.1 q.2 = f' q.1 q.2 ∧ α q.1 q.2 = α' q.1 q.2) :
    (ofOneForm e f α).1 p.1 p.2 = (ofOneForm e f' α').1 p.1 p.2 ∧
      (ofOneForm e f α).2 p.1 p.2 = (ofOneForm e f' α').2 p.1 p.2 := by
  have h1 : ∀ᶠ s in 𝓝 p.1, α s p.2 = α' s p.2 :=
    ((continuousAt_id.prodMk continuousAt_const).eventually h).mono fun s hs => hs.2
  have h2 : ∀ᶠ y in 𝓝 p.2, f p.1 y = f' p.1 y ∧ α p.1 y = α' p.1 y :=
    (continuousAt_const.prodMk continuousAt_id).eventually h
  constructor <;> ext k
  · have h3 : (fun s => formField e (α s) p.2 k) =ᶠ[𝓝 p.1] fun s => formField e (α' s) p.2 k :=
      h1.mono fun s hs => congrArg (fun β => β fun _ => e k p.2) hs
    exact congrArg₂ (· - ·) h3.deriv_eq (frameDeriv_eq_of_eventuallyEq (h2.mono fun y hy => hy.1) k)
  · exact congrArg (fun β => β ![e (k + 1) p.2, e (k + 2) p.2])
      (extDeriv_congr_of_eventuallyEq (h2.mono fun y hy => hy.2))

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The product with a function of the time. -/
private theorem derivWedge_mul {b : ℝ → ℝ} (hb : Differentiable ℝ b) {k f : ℝ → Y → ℝ}
    (hk : IsSmoothFunctionFamily k) (α : ℝ → (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) :
    derivWedge e (fun t y => b t * k t y) f α = cutOff (fun t _ => b t) (derivWedge e k f α) +
      cutOff (fun t y => deriv b t * k t y) (fun t => formField e (α t), 0) := by
  have h1 (t : ℝ) (y : Y) : pathDeriv e none (fun t y => b t * k t y) t y =
      deriv b t * k t y + b t * pathDeriv e none k t y :=
    deriv_fun_mul (hb t) (hk.differentiableAt y t)
  have h2 (t : ℝ) (y : Y) (i : Fin 3) : pathDeriv e (some i) (fun t y => b t * k t y) t y =
      b t * pathDeriv e (some i) k t y :=
    frameDeriv_clm_apply e i (b t • ContinuousLinearMap.id ℝ ℝ)
      ((hk.contMDiff t).mdifferentiableAt (by simp))
  refine Prod.ext ?_ ?_ <;> ext t y i
  · change pathDeriv e none (fun t y => b t * k t y) t y * _ -
      pathDeriv e (some i) (fun t y => b t * k t y) t y * _ = b t * (_ - _) + deriv b t * k t y * _
    rw [h1, h2]
    ring
  · change ((fun i => pathDeriv e (some i) (fun t y => b t * k t y) t y) ⨯₃ formField e (α t) y) i =
      b t * ((fun i => pathDeriv e (some i) k t y) ⨯₃ formField e (α t) y) i +
        deriv b t * k t y * 0
    rw [show (fun i => pathDeriv e (some i) (fun t y => b t * k t y) t y) =
      b t • fun i => pathDeriv e (some i) k t y from funext fun i => h2 t y i, map_smul,
      LinearMap.smul_apply, mul_zero, add_zero]
    rfl

/-- Cut-off functions of the time. -/
private theorem exists_timeCutoff {R : ℝ} (hR : 0 < R) : ∃ χ u v : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
    ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧ (∀ t, χ t ∈ Icc 0 1) ∧ (∀ t, |t| ≤ R → χ t = 1) ∧
      (∀ t, R + 1 ≤ |t| → χ t = 0) ∧ ∀ t, deriv χ t = u t - v t ∧ |u t| ≤ 2 ∧ |v t| ≤ 2 ∧
        (t ∉ Icc (-R - 1) (-R - 1 + 1) → u t = 0) ∧ (t ∉ Icc R (R + 1) → v t = 0) := by
  have hS : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h1 (t : ℝ) : |deriv Real.smoothTransition t| ≤ 2 :=
    (abs_of_nonneg (Real.deriv_smoothTransition_nonneg t)).trans_le
      (Real.deriv_smoothTransition_le_two t)
  have h2 (r t : ℝ) (ht : t ∉ Icc (-r) (-r + 1)) : deriv Real.smoothTransition (t + r) = 0 := by
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · exact Real.deriv_smoothTransition_of_nonpos (by linarith only [ht])
    · exact Real.deriv_smoothTransition_of_one_le (by linarith only [ht])
  have h3 (r t : ℝ) : HasDerivAt (fun t => Real.smoothTransition (t + r))
      (deriv Real.smoothTransition (t + r)) t :=
    ((hS.differentiable (by simp)) (t + r)).hasDerivAt.comp_add_const t r
  have h4 (r : ℝ) : ContDiff ℝ ∞ fun t => deriv Real.smoothTransition (t + r) :=
    (contDiff_infty_iff_deriv.1 hS).2.comp (by fun_prop)
  refine ⟨fun t => Real.smoothTransition (t + (R + 1)) - Real.smoothTransition (t + -R), _, _,
    (hS.comp (by fun_prop)).sub (hS.comp (by fun_prop)), h4 (R + 1), h4 (-R), fun t => ⟨sub_nonneg.2
      (Real.smoothTransition.monotone (by linarith only [hR])), (sub_le_self _
        (Real.smoothTransition.nonneg _)).trans (Real.smoothTransition.le_one _)⟩,
    fun t ht => ?_, fun t ht => ?_,
    fun t => ⟨((h3 (R + 1) t).sub (h3 (-R) t)).deriv, h1 _, h1 _, fun ht => h2 _ _ (by
      rwa [neg_add']), fun ht => h2 _ _ (by rwa [neg_neg])⟩⟩
  · beta_reduce
    rw [Real.smoothTransition.one_of_one_le (by linarith only [(abs_le.1 ht).1]),
      Real.smoothTransition.zero_of_nonpos (by linarith only [(abs_le.1 ht).2]), sub_zero]
  · beta_reduce
    rcases le_abs.1 ht with ht | ht
    · rw [Real.smoothTransition.one_of_one_le (by linarith only [ht, hR]),
        Real.smoothTransition.one_of_one_le (by linarith only [ht]), sub_self]
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith only [ht]),
        Real.smoothTransition.zero_of_nonpos (by linarith only [ht, hR]), sub_self]

private theorem isStrictlyPositiveAt_smul {v η ζ : Fin 3 → ℝ} (h : IsStrictlyPositiveAt v η ζ)
    {c : ℝ} (hc : 0 < c) : IsStrictlyPositiveAt v (c • η) (c • ζ) := by
  rw [IsStrictlyPositiveAt, ← smul_sub, ← smul_add, smul_dotProduct, smul_dotProduct,
    dotProduct_smul, smul_smul, smul_eq_mul, smul_eq_mul, Real.sqrt_mul (mul_self_nonneg c),
    Real.sqrt_mul_self hc.le, mul_assoc]
  exact mul_lt_mul_of_pos_left h hc

/-- Stokes' theorem for a one-form `F dt + B` that is positive where the function `k` is not zero.
-/
private theorem apply_cutOff_eq_zero [CompactSpace Y] (h : IsPositiveCurrent e w T)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hw : IsSmoothFunctionFamily w) (hwD : ∃ D, ∀ t y, w t y ⬝ᵥ w t y ≤ D)
    (hT : VanishesOn w T Aᶜ) {k : ℝ → Y → ℝ} (hk : IsSmoothFunctionFamily k)
    (hk1 : ∀ p ∈ A, ∀ᶠ q in 𝓝 p, k q.1 q.2 = 1) (hkI : ∀ t y, k t y ∈ Icc 0 1) {F : ℝ → Y → ℝ}
    {B : ℝ → (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} (hF : IsSmoothFunctionFamily F)
    (hB : IsSmoothFunctionFamily fun t => formField e (B t))
    (hC : ∃ C, ∀ t y, |F t y| + ‖formField e (B t) y‖ ≤ C * (w t y ⬝ᵥ w t y))
    (hC' : ∃ C, (cutOff k (ofOneForm e F B)).IsBoundedBy w C) {γ : ℝ} (hγ : 0 < γ)
    (hpos : ∀ c, |c| ≤ γ → ∀ t y, k t y ≠ 0 → let θ := ofSlowForm e (fun _ => c) F B
      IsPositiveAt (w t y) (θ.1 t y) (θ.2 t y)) {θ : PathForm Y} (hθ : θ.IsTest)
    (hθw : ∃ C, θ.IsBoundedBy w C) (hθp : ∀ c, |c| ≤ γ → ∀ t y, (t, y) ∈ θ.closedSupport →
      (t, y) ∈ (tsupport fun p : ℝ × Y => k p.1 p.2) → let θ := ofSlowForm e (fun _ => c) F B
        IsStrictlyPositiveAt (w t y) (θ.1 t y) (θ.2 t y)) : T (cutOff k θ) = 0 := by
  obtain ⟨β, hβ, hβ0, hβγ, -, -, Cβ, hCβ⟩ := exists_slowWeight hγ 0
  obtain ⟨R₀, hR₀⟩ := hθ.exists_eq_zero
  obtain ⟨hL1, hL2⟩ := isSmoothFunctionFamily_ofOneForm he hF hB
  have hβ' : ContDiff ℝ ∞ (deriv β) := (contDiff_infty_iff_deriv.1 hβ).2
  have hβt : IsSmoothFunctionFamily fun (t : ℝ) (_ : Y) => β t := hβ.contMDiff.comp contMDiff_fst
  have hβt' : IsSmoothFunctionFamily fun (t : ℝ) (_ : Y) => deriv β t :=
    hβ'.contMDiff.comp contMDiff_fst
  let P : PathForm Y := (fun t => formField e (B t), 0)
  let S : PathForm Y := cutOff (fun t _ => β t) (ofOneForm e F B) + cutOff (fun t _ => deriv β t) P
  have hS1 : IsSmoothFunctionFamily S.1 := (hβt.smul hL1).add (hβt'.smul hB)
  have hS2 : IsSmoothFunctionFamily S.2 := (hβt.smul hL2).add (hβt'.smul contMDiff_const)
  have hS (t : ℝ) (y : Y) : let θ := ofSlowForm e (fun _ => deriv β t / β t) F B
      S.1 t y = β t • θ.1 t y ∧ S.2 t y = β t • θ.2 t y := by
    constructor
    · change β t • (ofOneForm e F B).1 t y + deriv β t • formField e (B t) y =
        β t • ((ofOneForm e F B).1 t y + (deriv β t / β t) • formField e (B t) y)
      rw [smul_add, smul_smul, mul_div_cancel₀ _ (hβ0 t).ne']
    · change β t • (ofOneForm e F B).2 t y + deriv β t • (0 : Fin 3 → ℝ) =
        β t • ((ofOneForm e F B).2 t y + 0)
      rw [smul_zero, add_zero, add_zero]
  have hc (t : ℝ) : |deriv β t / β t| ≤ γ := by
    rw [abs_div, abs_of_pos (hβ0 t), div_le_iff₀ (hβ0 t)]
    exact hβγ t
  obtain ⟨s, hs, hsθ⟩ := exists_isPositiveAt_sub_smul
    (hθ.isCompact_closedSupport.inter_right (isClosed_tsupport fun p : ℝ × Y => k p.1 p.2))
    hw.continuous hS1.continuous hS2.continuous hθ.smooth_fst.continuous hθ.smooth_snd.continuous
    fun p hp => by
      rw [(hS p.1 p.2).1, (hS p.1 p.2).2]
      exact isStrictlyPositiveAt_smul (hθp _ (hc p.1) p.1 p.2 hp.1 hp.2) (hβ0 p.1)
  obtain ⟨K, hK⟩ := h.exists_abs_le
  obtain ⟨C, hC⟩ := hC
  obtain ⟨C', hC'⟩ := hC'
  obtain ⟨D, hD⟩ := hwD
  -- the product with a function of the time with support in a unit interval
  have hPw : P.IsBoundedBy w (|C| * √|D|) := fun t y => by
    have h1 : ‖formField e (B t) y‖ ≤ |C| * (w t y ⬝ᵥ w t y) :=
      (le_add_of_nonneg_left (abs_nonneg _)).trans ((hC t y).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (zero_le_dotProduct _)))
    have h2 : √(w t y ⬝ᵥ w t y) ≤ √|D| := Real.sqrt_le_sqrt ((hD t y).trans (le_abs_self D))
    change ‖formField e (B t) y‖ + ‖(0 : Fin 3 → ℝ)‖ ≤ _
    rw [norm_zero, add_zero, mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left ((Real.mul_self_sqrt
      (zero_le_dotProduct _)).symm.trans_le (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)))
        (abs_nonneg C))
  have hβC (t : ℝ) : β t ≤ |Cβ| := (hCβ t).trans ((mul_le_mul_of_nonneg_right (le_abs_self Cβ)
    (by positivity)).trans (mul_le_of_le_one_right (abs_nonneg _)
      (inv_le_one_of_one_le₀ (by linarith [sq_nonneg t]))))
  have hshort (s ε : ℝ) (q : ℝ → ℝ) (hq : ContDiff ℝ ∞ q) (hq1 : ∀ t, |q t| ≤ ε)
      (hq0 : ∀ t ∉ Icc s (s + 1), q t = 0) :
      |T (cutOff (fun t y => q t * k t y) P)| ≤ K * (ε * (|C| * √|D|)) := by
    have h3 : IsSmoothFunctionFamily fun t y => q t * k t y :=
      (hq.contMDiff.comp contMDiff_fst).mul hk
    refine hK s _ _ ⟨h3.smul hB, h3.smul contMDiff_const, |s| + 2, fun t ht => ?_⟩
      (hPw.cutOff_mul fun t y => ?_) fun t ht => ?_
    · have h4 : t ∉ Icc s (s + 1) := fun h5 => by
        have h6 := abs_sub_abs_le_abs_sub t s
        rw [abs_of_nonneg (sub_nonneg.2 h5.1)] at h6
        linarith only [h6, ht, h5.2]
      constructor <;> ext y k <;> simp [cutOff, hq0 t h4]
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (by
        rw [abs_of_nonneg (hkI t y).1]
        exact (hkI t y).2)).trans (hq1 t)
    · constructor <;> ext y k <;> simp [cutOff, hq0 t ht]
  have key (r : ℝ) (hr : |r| ≤ s) : r * T (cutOff k θ) ≤ 0 := by
    have hR (R : ℝ) (hR : max R₀ 1 ≤ R) :
        r * T (cutOff k θ) ≤ 2 * (K * (2 * |Cβ| / (1 + R ^ 2) * (|C| * √|D|))) := by
      have hR0 : 0 < R := one_pos.trans_le ((le_max_right _ _).trans hR)
      obtain ⟨χ, u, v, hχ, hu, hv, hχ0, hχ1, hχR, huv⟩ := exists_timeCutoff hR0
      have hχt : IsSmoothFunctionFamily fun (t : ℝ) (_ : Y) => χ t :=
        hχ.contMDiff.comp contMDiff_fst
      -- the terms with the derivative of the cut-off function are small
      have hsmall (q : ℝ → ℝ) (t : ℝ) (hq : |q t| ≤ 2) (ht : q t = 0 ∨ R ≤ |t|) :
          |q t * β t| ≤ 2 * |Cβ| / (1 + R ^ 2) := by
        rcases ht with ht | ht
        · rw [ht, zero_mul, abs_zero]
          positivity
        have h1 : R ^ 2 ≤ t ^ 2 := sq_le_sq.2 ((abs_of_pos hR0).trans_le ht)
        have h2 : β t ≤ |Cβ| / (1 + R ^ 2) := (hCβ t).trans (by
          rw [div_eq_mul_inv]
          exact mul_le_mul (le_abs_self _) (inv_anti₀ (by positivity) (by linarith)) (by positivity)
            (abs_nonneg _))
        rw [abs_mul, abs_of_pos (hβ0 t), mul_div_assoc]
        exact mul_le_mul hq h2 (hβ0 t).le two_pos.le
      have h3 := hshort (-R - 1) _ (fun t => u t * β t) (hu.mul hβ) (fun t => hsmall u t
        (huv t).2.1 (by
          by_cases ht : t ∈ Icc (-R - 1) (-R - 1 + 1)
          · exact .inr (le_abs.2 (.inr (by linarith only [ht.2])))
          · exact .inl ((huv t).2.2.2.1 ht))) fun t ht => by rw [(huv t).2.2.2.1 ht, zero_mul]
      have h4 := hshort R _ (fun t => v t * β t) (hv.mul hβ) (fun t => hsmall v t
        (huv t).2.2.1 (by
          by_cases ht : t ∈ Icc R (R + 1)
          · exact .inr (ht.1.trans (le_abs_self t))
          · exact .inl ((huv t).2.2.2.2 ht))) fun t ht => by rw [(huv t).2.2.2.2 ht, zero_mul]
      -- Stokes' theorem
      have h5 : T (cutOff k (cutOff (fun t _ => χ t) S)) +
          (T (cutOff (fun t y => u t * β t * k t y) P) -
            T (cutOff (fun t y => v t * β t * k t y) P)) = 0 := by
        let b (t : ℝ) : ℝ := χ t * β t
        have hb : ContDiff ℝ ∞ b := hχ.mul hβ
        have hb' (t : ℝ) : deriv b t = u t * β t - v t * β t + χ t * deriv β t := by
          rw [← sub_mul, ← (huv t).1]
          exact deriv_fun_mul (hχ.differentiable (by simp) t) (hβ.differentiable (by simp) t)
        have hbt : IsSmoothFunctionFamily fun (t : ℝ) (_ : Y) => b t :=
          hb.contMDiff.comp contMDiff_fst
        have hbk : IsSmoothFunctionFamily fun t y => b t * k t y := hbt.mul hk
        have hbR (t : ℝ) (ht : R + 1 ≤ |t|) : b t = 0 := by simp only [b, hχR t ht, zero_mul]
        let V := cutOff (fun t _ => b t) (derivWedge e k F B)
        obtain ⟨Q, hQ⟩ : ∃ Q, ∀ t y, ‖V.1 t y‖ + ‖V.2 t y‖ ≤ Q * (w t y ⬝ᵥ w t y) := by
          have e1 : Continuous fun (p : ℝ × Y) (i : Option (Fin 3)) => pathDeriv e i k p.1 p.2 :=
            continuous_pi fun i => match i with
              | none => hk.deriv.continuous
              | some i => (hk.frameDeriv he i).continuous
          obtain ⟨Q, hQ⟩ := ((isCompact_Icc (a := -(R + 1)) (b := R + 1)).prod
            (isCompact_univ (X := Y))).exists_bound_of_continuousOn e1.continuousOn
          refine ⟨|Cβ| * (4 * (|Q| * |C|)), fun t y => ?_⟩
          have e2 : 0 ≤ w t y ⬝ᵥ w t y := zero_le_dotProduct _
          change ‖b t • (derivWedge e k F B).1 t y‖ + ‖b t • (derivWedge e k F B).2 t y‖ ≤ _
          rw [norm_smul, norm_smul, ← mul_add, mul_assoc]
          rcases le_or_gt (R + 1) |t| with ht | ht
          · rw [hbR t ht, norm_zero, zero_mul]
            positivity
          refine mul_le_mul ?_ ((norm_derivWedge_le fun i => mul_le_mul
            (((norm_le_pi_norm _ i).trans (hQ (t, y) ⟨abs_le.1 ht.le, trivial⟩)).trans
              (le_abs_self Q)) ((hC t y).trans
              (mul_le_mul_of_nonneg_right (le_abs_self C) e2)) (by positivity)
                (abs_nonneg Q)).trans_eq (by ring)) (by positivity) (abs_nonneg _)
          rw [Real.norm_of_nonneg (mul_nonneg (hχ0 t).1 (hβ0 t).le)]
          exact (mul_le_of_le_one_left (hβ0 t).le (hχ0 t).2).trans (hβC t)
        let F' (t : ℝ) (y : Y) : ℝ := b t * k t y * F t y
        let B' (t : ℝ) (y : Y) : TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ := (b t * k t y) • B t y
        have hF' : IsSmoothFunctionFamily F' := hbk.mul hF
        have hB' : IsSmoothFunctionFamily fun t => formField e (B' t) := hbk.smul hB
        have hbB : ∃ R', ∀ t, R' ≤ |t| → F' t = 0 ∧ B' t = 0 :=
          ⟨R + 1, fun t ht => ⟨by ext y; simp [F', hbR t ht], by ext y; simp [B', hbR t ht]⟩⟩
        have hprod : ofOneForm e F' B' = cutOff (fun t y => b t * k t y) (ofOneForm e F B) +
            (V + cutOff (fun t y => deriv b t * k t y) P) := by
          rw [ofOneForm_smul he hbk hF hB, derivWedge_mul (hb.differentiable (by simp)) hk B]
        have hV0 : T V = 0 := by
          refine apply_eq_zero_of_quadratic h hw hT ?_ (fun p hp hpA => ?_) ⟨Q, hQ⟩
          · have e1 := isTest_ofOneForm he hF' hB' hbB
            have e2 : V = ofOneForm e F' B' +
                (cutOff (fun t y => -(b t * k t y)) (ofOneForm e F B) +
                  cutOff (fun t y => -(deriv b t * k t y)) P) := by
              rw [hprod]
              ext t y <;> simp [cutOff] <;> ring
            have hb'k : IsSmoothFunctionFamily fun t y => -(deriv b t * k t y) :=
              (((contDiff_infty_iff_deriv.1 hb).2.contMDiff.comp contMDiff_fst).mul hk).neg
            rw [e2]
            refine e1.add (IsTest.add ⟨hbk.neg.smul hL1, hbk.neg.smul hL2, R + 1, fun t ht => ?_⟩
              ⟨hb'k.smul hB, hb'k.smul contMDiff_const, R + 2, fun t ht => ?_⟩)
            · constructor <;> ext y i <;> simp [cutOff, hbR t ht]
            · have e3 : deriv b t = 0 := by
                rw [hb', (huv t).2.2.2.1 fun e3 => ?_, (huv t).2.2.2.2 fun e3 => ?_,
                  hχR t (by linarith), zero_mul, zero_mul, sub_zero, add_zero]
                · have e4 := abs_le.2 (⟨by linarith [e3.1], by linarith [e3.2]⟩ :
                    t ∈ Icc (-(R + 1)) (R + 1))
                  linarith
                · have e4 := abs_le.2 (⟨by linarith [e3.1], by linarith [e3.2]⟩ :
                    t ∈ Icc (-(R + 1)) (R + 1))
                  linarith
              constructor <;> ext y i <;> simp [cutOff, e3]
          · refine notMem_tsupport_iff_eventuallyEq.2 ?_ hp
            filter_upwards [eventually_eventually_nhds.2 (hk1 p hpA)] with q hq
            have e1 (i : Option (Fin 3)) : pathDeriv e i k q.1 q.2 = 0 :=
              (pathDeriv_congr (g := fun _ _ => 1) hq i).trans
                (congrFun₂ (pathDeriv_const e 1 i) _ _)
            refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
            · change b q.1 *
                (pathDeriv e none k q.1 q.2 * _ - pathDeriv e (some i) k q.1 q.2 * _) = 0
              rw [e1, e1, zero_mul, zero_mul, sub_zero, mul_zero]
            · change b q.1 * ((fun i => pathDeriv e (some i) k q.1 q.2) ⨯₃ _) i = 0
              rw [show (fun i : Fin 3 => pathDeriv e (some i) k q.1 q.2) = 0 from
                funext fun i => e1 _, map_zero]
              exact mul_zero _
        have hbC (t : ℝ) : |b t| ≤ |Cβ| := by
          rw [abs_of_nonneg (mul_nonneg (hχ0 t).1 (hβ0 t).le)]
          exact (mul_le_of_le_one_left (hβ0 t).le (hχ0 t).2).trans (hβC t)
        have hbkC (t : ℝ) (y : Y) : |b t * k t y| ≤ |Cβ| := by
          rw [abs_mul, abs_of_nonneg (hkI t y).1]
          exact (mul_le_of_le_one_right (abs_nonneg _) (hkI t y).2).trans (hbC t)
        have hVw : V.IsBoundedBy w (|Q| * √|D|) := fun t y => (hQ t y).trans (by
          have e1 : √(w t y ⬝ᵥ w t y) ≤ √|D| := Real.sqrt_le_sqrt ((hD t y).trans (le_abs_self D))
          have e2 := Real.mul_self_sqrt (zero_le_dotProduct (w t y))
          calc _ ≤ |Q| * (√(w t y ⬝ᵥ w t y) * √(w t y ⬝ᵥ w t y)) := by
                rw [e2]
                exact mul_le_mul_of_nonneg_right (le_abs_self Q) (zero_le_dotProduct _)
            _ ≤ |Q| * (√|D| * √(w t y ⬝ᵥ w t y)) := by gcongr
            _ = _ := by ring)
        have hb'C (t : ℝ) (y : Y) : |deriv b t * k t y| ≤ (4 + γ) * |Cβ| := by
          have e1 : |deriv b t| ≤ (4 + γ) * |Cβ| := by
            have e2 : |u t * β t| ≤ 2 * |Cβ| := by
              rw [abs_mul, abs_of_pos (hβ0 t)]
              exact mul_le_mul (huv t).2.1 (hβC t) (hβ0 t).le two_pos.le
            have e3 : |v t * β t| ≤ 2 * |Cβ| := by
              rw [abs_mul, abs_of_pos (hβ0 t)]
              exact mul_le_mul (huv t).2.2.1 (hβC t) (hβ0 t).le two_pos.le
            have e4 : |χ t * deriv β t| ≤ γ * |Cβ| := by
              rw [abs_mul, abs_of_nonneg (hχ0 t).1]
              exact (mul_le_of_le_one_left (abs_nonneg _) (hχ0 t).2).trans ((hβγ t).trans
                (mul_le_mul_of_nonneg_left (hβC t) hγ.le))
            rw [hb']
            exact (abs_add_le _ _).trans (by linarith [abs_sub (u t * β t) (v t * β t)])
          rw [abs_mul, abs_of_nonneg (hkI t y).1]
          exact (mul_le_of_le_one_right (abs_nonneg _) (hkI t y).2).trans e1
        have e1 := h.map_ofOneForm F' B' hF' hB' hbB ⟨|Cβ| * |C|, fun t y => by
          change |b t * k t y * F t y| + ‖(b t * k t y) • formField e (B t) y‖ ≤ _
          rw [abs_mul, norm_smul, Real.norm_eq_abs, ← mul_add]
          exact (mul_le_mul (hbkC t y) ((hC t y).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
            (zero_le_dotProduct _))) (by positivity) (abs_nonneg _)).trans_eq (by ring)⟩
          ⟨_, by
            rw [hprod, show cutOff (fun t y => b t * k t y) (ofOneForm e F B) =
              cutOff (fun t _ => b t) (cutOff k (ofOneForm e F B)) by
                ext t y <;> simp [cutOff, mul_assoc]]
            exact (hC'.cutOff_mul fun t _ => hbC t).add (hVw.add (hPw.cutOff_mul hb'C))⟩
        rw [hprod, map_add, map_add, hV0, zero_add] at e1
        have e2 : cutOff (fun t y => deriv b t * k t y) P =
            cutOff (fun t y => u t * β t * k t y) P - cutOff (fun t y => v t * β t * k t y) P +
              cutOff (fun t y => χ t * deriv β t * k t y) P := by
          simp only [hb']
          ext t y <;> simp [cutOff] <;> ring
        have e3 : cutOff k (cutOff (fun t _ => χ t) S) =
            cutOff (fun t y => b t * k t y) (ofOneForm e F B) +
              cutOff (fun t y => χ t * deriv β t * k t y) P := by
          ext t y <;> simp [cutOff, S, b] <;> ring
        rw [e2, map_add, map_sub] at e1
        rw [e3, map_add]
        linarith only [e1]
      have h6 : 0 ≤ T (cutOff k (cutOff (fun t _ => χ t) S + cutOff (fun _ _ => -r) θ)) := by
        obtain ⟨C₀, hC₀⟩ := hθw
        have hcr : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => -r := contMDiff_const
        have hk1 (t : ℝ) (y : Y) : |k t y| ≤ 1 := (abs_of_nonneg (hkI t y).1).trans_le (hkI t y).2
        have hχ1' (t : ℝ) : |χ t| ≤ 1 := (abs_of_nonneg (hχ0 t).1).trans_le (hχ0 t).2
        have hG : cutOff k (cutOff (fun t _ => χ t) S + cutOff (fun _ _ => -r) θ) =
            cutOff (fun t _ => χ t) (cutOff (fun t _ => β t) (cutOff k (ofOneForm e F B)) +
              cutOff k (cutOff (fun t _ => deriv β t) P)) +
                cutOff k (cutOff (fun _ _ => -r) θ) := by
          ext t y <;> simp [cutOff, S] <;> ring
        refine h.nonneg _ (IsTest.cutOff hk (IsTest.add ⟨hχt.smul hS1, hχt.smul hS2, R + 1,
          fun t ht => ?_⟩ (hθ.cutOff hcr))) ⟨_, by
            rw [hG]
            exact (((hC'.cutOff_mul fun t _ => (abs_of_pos (hβ0 t)).trans_le (hβC t)).add
              ((hPw.cutOff_mul fun t _ => (hβγ t).trans (mul_le_mul_of_nonneg_left (hβC t)
                hγ.le)).cutOff hk1)).cutOff fun t _ => hχ1' t).add
                  ((hC₀.cutOff_mul fun _ _ => le_rfl).cutOff hk1)⟩ fun t y => ?_
        · constructor <;> ext y k <;> simp [cutOff, hχR t ht]
        change IsPositiveAt (w t y) (k t y • (χ t • S.1 t y + -r • θ.1 t y))
          (k t y • (χ t • S.2 t y + -r • θ.2 t y))
        by_cases hky : k t y = 0
        · simp [IsPositiveAt, hky]
        refine IsPositiveAt.smul ?_ (hkI t y).1
        by_cases ht : |t| ≤ R ∧ (t, y) ∈ θ.closedSupport
        · have h7 := hsθ r hr (t, y) ⟨ht.2, subset_tsupport _ hky⟩
          simpa only [hχ1 t ht.1, one_smul, neg_smul, ← sub_eq_add_neg] using h7
        · have h7 : θ.1 t y = 0 ∧ θ.2 t y = 0 := by
            rcases le_or_gt |t| R with h8 | h8
            · exact PathForm.eq_zero_of_notMem_closedSupport (p := (t, y)) fun h9 => ht ⟨h8, h9⟩
            · obtain ⟨h9, h10⟩ := hR₀ t (((le_max_left _ _).trans hR).trans h8.le)
              exact ⟨congrFun h9 y, congrFun h10 y⟩
          rw [h7.1, h7.2, smul_zero, add_zero, add_zero, (hS t y).1, (hS t y).2]
          exact ((hpos _ (hc t) t y hky).smul (hβ0 t).le).smul (hχ0 t).1
      have h7 : T (cutOff k (cutOff (fun _ _ => -r) θ)) = -r * T (cutOff k θ) := by
        rw [← smul_eq_mul, ← map_smul, ← map_smul]
        rfl
      rw [map_add, map_add, h7] at h6
      linarith only [h5, h6, (abs_le.1 h3).1, (abs_le.1 h4).2]
    have h3 : Tendsto (fun R : ℝ => 2 * (K * (2 * |Cβ| / (1 + R ^ 2) * (|C| * √|D|)))) atTop
        (𝓝 (2 * (K * (0 * (|C| * √|D|))))) := by
      refine Tendsto.const_mul _ (Tendsto.const_mul _ (Tendsto.mul_const _ ?_))
      exact tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero))
    exact (ge_of_tendsto h3 ((eventually_ge_atTop (max R₀ 1)).mono hR)).trans_eq (by ring)
  have h1 := key s (abs_of_pos hs).le
  have h2 := key (-s) ((abs_neg s).trans_le (abs_of_pos hs).le)
  exact (mul_eq_zero.1 (le_antisymm h1 (by linarith only [h2]))).resolve_left hs.ne'

/-- **A positive current near a moving set** vanishes where the derivative of a one-form near this
set is positive on complex planes, also after multiplication with slow functions of the time. -/
theorem IsPositiveCurrent.vanishesOn_compl [CompactSpace Y] [T2Space Y]
    (h : IsPositiveCurrent e w T) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hw : IsSmoothFunctionFamily w) (hwD : ∃ D, ∀ t y, w t y ⬝ᵥ w t y ≤ D) (hA : IsClosed A)
    (hU : IsOpen U) (hAU : A ⊆ U) (hT : VanishesOn w T Aᶜ) {f : ℝ → Y → ℝ}
    {α : ℝ → (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => f p.1 p.2) U)
    (hα : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (fun p : ℝ × Y => formField e (α p.1) p.2) U)
    (h1 : ∃ C, ∀ p ∈ U, |f p.1 p.2| + ‖formField e (α p.1) p.2‖ ≤ C * (w p.1 p.2 ⬝ᵥ w p.1 p.2))
    (h2 : ∃ C, ∀ p ∈ U, ‖(ofOneForm e f α).1 p.1 p.2‖ + ‖(ofOneForm e f α).2 p.1 p.2‖ ≤
      C * √(w p.1 p.2 ⬝ᵥ w p.1 p.2)) {γ : ℝ} (hγ : 0 < γ)
    (hpos : ∀ c, |c| ≤ γ → ∀ p ∈ U, let θ := ofSlowForm e (fun _ => c) f α
      IsPositiveAt (w p.1 p.2) (θ.1 p.1 p.2) (θ.2 p.1 p.2) ∧
        (p ∉ X → IsStrictlyPositiveAt (w p.1 p.2) (θ.1 p.1 p.2) (θ.2 p.1 p.2))) :
    VanishesOn w T Xᶜ := by
  rintro θ hθ hsupp ⟨c₀, hc₀, h0⟩
  obtain ⟨k, hk, hk1, hkU, hkI⟩ := exists_cutoff hA hU hAU
  obtain ⟨k₁, hk₁, hk₁1, hk₁U, hk₁I⟩ := exists_cutoff (isClosed_tsupport _) hU hkU
  -- the one-form, cut off
  let F (t : ℝ) (y : Y) : ℝ := k₁ t y * f t y
  let B (t : ℝ) (y : Y) : TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ := k₁ t y • α t y
  have hF : IsSmoothFunctionFamily F := contMDiff_of_tsupport fun p hp =>
    (hk₁ p).mul (hf.contMDiffAt (hU.mem_nhds (hk₁U (tsupport_mul_subset_left hp))))
  have hB : IsSmoothFunctionFamily fun t => formField e (B t) := contMDiff_of_tsupport fun p hp =>
    (hk₁ p).smul (hα.contMDiffAt (hU.mem_nhds (hk₁U (tsupport_smul_subset_left _ _ hp))))
  have hk0 {t : ℝ} {y : Y} (hy : k t y ≠ 0) : (t, y) ∈ tsupport fun p : ℝ × Y => k p.1 p.2 :=
    subset_tsupport (fun p : ℝ × Y => k p.1 p.2) hy
  have hFf {t : ℝ} {y : Y} (hp : (t, y) ∈ tsupport fun p : ℝ × Y => k p.1 p.2) :
      (ofOneForm e F B).1 t y = (ofOneForm e f α).1 t y ∧
        (ofOneForm e F B).2 t y = (ofOneForm e f α).2 t y :=
    ofOneForm_congr (p := (t, y)) ((hk₁1 _ hp).mono fun q hq => by simp [F, B, hq])
  have hFs {t : ℝ} {y : Y} (hp : (t, y) ∈ tsupport fun p : ℝ × Y => k p.1 p.2) (c : ℝ) :
      (ofSlowForm e (fun _ => c) F B).1 t y = (ofSlowForm e (fun _ => c) f α).1 t y ∧
        (ofSlowForm e (fun _ => c) F B).2 t y = (ofSlowForm e (fun _ => c) f α).2 t y := by
    have h3 : B t y = α t y := by simp only [B, (hk₁1 _ hp).self_of_nhds, one_smul]
    exact ⟨congrArg₂ (· + ·) (hFf hp).1 (congrArg (c • ·) (funext fun i =>
      congrArg (fun β => β fun _ => e i y) h3)), congrArg (· + 0) (hFf hp).2⟩
  have h3 : T (cutOff k θ) = 0 := by
    refine apply_cutOff_eq_zero h he hw hwD hT hk hk1 hkI hF hB ?_ ?_ hγ (fun c hc t y hky => ?_) hθ
      (hθ.exists_isBoundedBy hc₀ h0) fun c hc t y hp hpk => ?_
    · obtain ⟨C, hC⟩ := h1
      refine ⟨|C|, fun t y => ?_⟩
      change |k₁ t y * f t y| + ‖k₁ t y • formField e (α t) y‖ ≤ _
      rw [abs_mul, norm_smul, Real.norm_eq_abs, ← mul_add, abs_of_nonneg (hk₁I t y).1]
      by_cases hp : (t, y) ∈ U
      · exact (mul_le_of_le_one_left (by positivity) (hk₁I t y).2).trans ((hC _ hp).trans
          (mul_le_mul_of_nonneg_right (le_abs_self C) (zero_le_dotProduct _)))
      · rw [show k₁ t y = 0 from image_eq_zero_of_notMem_tsupport
          (f := fun p : ℝ × Y => k₁ p.1 p.2) fun h => hp (hk₁U h), zero_mul]
        exact mul_nonneg (abs_nonneg C) (zero_le_dotProduct _)
    · obtain ⟨C, hC⟩ := h2
      refine ⟨|C|, fun t y => ?_⟩
      change ‖k t y • (ofOneForm e F B).1 t y‖ + ‖k t y • (ofOneForm e F B).2 t y‖ ≤ _
      rw [norm_smul, norm_smul, ← mul_add, Real.norm_of_nonneg (hkI t y).1]
      by_cases hky : k t y = 0
      · rw [hky, zero_mul]
        positivity
      · rw [(hFf (hk0 hky)).1, (hFf (hk0 hky)).2]
        exact (mul_le_of_le_one_left (by positivity) (hkI t y).2).trans
          ((hC _ (hkU (hk0 hky))).trans
            (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)))
    · change IsPositiveAt _ ((ofSlowForm e (fun _ => c) F B).1 t y)
        ((ofSlowForm e (fun _ => c) F B).2 t y)
      rw [(hFs (hk0 hky) c).1, (hFs (hk0 hky) c).2]
      exact (hpos c hc (t, y) (hkU (hk0 hky))).1
    · change IsStrictlyPositiveAt _ ((ofSlowForm e (fun _ => c) F B).1 t y)
        ((ofSlowForm e (fun _ => c) F B).2 t y)
      rw [(hFs hpk c).1, (hFs hpk c).2]
      exact (hpos c hc (t, y) (hkU hpk)).2 (hsupp hp)
  have hk' : IsSmoothFunctionFamily fun t y => 1 - k t y := contMDiff_const.sub hk
  have h4 : T (cutOff (fun t y => 1 - k t y) θ) = 0 := by
    refine hT _ (hθ.cutOff hk') (fun p hp hpA => notMem_tsupport_iff_eventuallyEq.2 ?_ hp)
      ⟨c₀, hc₀, fun t y hy => by simp [cutOff, h0 t y hy]⟩
    filter_upwards [hk1 p hpA] with q hq
    simp [cutOff, hq]
  have h5 : θ = cutOff k θ + cutOff (fun t y => 1 - k t y) θ := by
    ext t y <;> simp [cutOff, sub_mul]
  rw [h5, map_add, h3, h4, add_zero]

end SeibergWitten.MovingPath
