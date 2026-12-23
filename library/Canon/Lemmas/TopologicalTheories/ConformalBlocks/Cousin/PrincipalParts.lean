/-
Meromorphic functions with one high pole and bounded growth.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Cousin.Correctors
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Cousin.CutOff
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Cousin.DerivativeBound
import Canon.Lemmas.Manifold.DiscNonseparating
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PrincipalParts

/-!
# Principal parts with geometric bounds

On a compact Riemann surface with points on every component, the principal part `ξ ^ (-k)` at
another point is that of a function with poles of bounded order at the given points, whose values
away from the poles and whose regular part at the point grow at most geometrically in `k`: cut
off, the principal part is `∂̄` of a function up to finitely many correctors, and the energy of
`∂̄` bounds that function.

## Main results

* `FarTopology.ConformalBlocks.exists_principalParts_bound`: the functions with their bounds.
-/

noncomputable section

open Complex MeasureTheory Set Filter Metric RiemannSurface StableMappingClass.Moduli
open scoped Topology ContDiff Manifold

namespace FarTopology.ConformalBlocks

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]

/-- The energy of a form less a combination of finitely many others is at most a fixed multiple
of the sum of their energies. -/
theorem formEnergy_sub_sum_le {ι : Type*} (s : Finset ι) {σ : atlas ℂ X → ℂ → ℂ}
    (hσ : σ ∈ zeroOneForms X) {τ : ι → atlas ℂ X → ℂ → ℂ} (hτ : ∀ i, τ i ∈ zeroOneForms X)
    (a : ι → ℂ) :
    formEnergy (σ - ∑ i ∈ s, a i • τ i) ≤
      2 ^ s.card * (formEnergy σ + 2 * ∑ i ∈ s, ‖a i‖ ^ 2 * formEnergy (τ i)) := by
  classical
  have hnn : ∀ ρ ∈ zeroOneForms X, 0 ≤ formEnergy ρ := fun ρ hρ => by
    have h := integralForm_re_mono (d := fun _ _ => 0) (d' := fun e z => normSq (ρ e z))
      (by simpa using isDensity_normSq_of_mem (zero_mem (zeroOneForms X)))
      (isDensity_normSq_of_mem hρ) fun e z _ => normSq_nonneg _
    simpa [formEnergy, integralForm, Cutoffs.integral] using h
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hS : (σ - ∑ j ∈ s, a j • τ j) ∈ zeroOneForms X :=
      sub_mem hσ (sum_mem fun j _ => Submodule.smul_mem _ _ (hτ j))
    have hsmul : formEnergy (a i • τ i) = ‖a i‖ ^ 2 * formEnergy (τ i) := by
      have he : (fun e z => (normSq ((a i • τ i) e z) : ℂ)) =
          ((‖a i‖ ^ 2 : ℝ) : ℂ) • fun e z => (normSq (τ i e z) : ℂ) := by
        funext e z
        simp [normSq_eq_norm_sq, mul_pow]
      rw [formEnergy, he, integralForm_smul, formEnergy, mul_re, ofReal_re, ofReal_im, zero_mul,
        sub_zero]
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
      show σ - (a i • τ i + ∑ j ∈ s, a j • τ j) = (σ - ∑ j ∈ s, a j • τ j) - a i • τ i by abel]
    refine (formEnergy_sub_le hS (Submodule.smul_mem _ _ (hτ i))).trans ?_
    rw [hsmul, show (2 : ℝ) ^ (s.card + 1) = 2 ^ s.card * 2 from pow_succ 2 _]
    have h1 : (1 : ℝ) ≤ 2 ^ s.card := one_le_pow₀ (by norm_num)
    have h2 := hnn _ (hτ i)
    have h3 : 0 ≤ ‖a i‖ ^ 2 * formEnergy (τ i) := by positivity
    nlinarith [hnn σ hσ, mul_le_mul_of_nonneg_right h1 h3]

/-- **Principal parts with geometric bounds.**  Let the points `x j` meet every component, `ξ` be
a coordinate centred at another point `p`, and `K` be compact without these points.  There are
`n`, `M` and `R` such that for every `k` a function, holomorphic off `p` and the `x j` and with
poles of order at most `n` at the `x j`, is `ξ ^ (-k)` plus a holomorphic part on the disc of
radius `r` at `p`, this part and the values of the function on `K` being at most `M R ^ k`. -/
theorem exists_principalParts_bound {κ : Type*} [Finite κ] {x : κ → X} (hxi : Function.Injective x)
    (hx : ∀ y, ∃ j, x j ∈ connectedComponent y) {p : X} (hpx : ∀ j, x j ≠ p)
    {ξ : OpenPartialHomeomorph X ℂ} (hξ : ξ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    (hps : p ∈ ξ.source) (hξp : ξ p = 0) {r : ℝ} (hr : 0 < r) (hsub : closedBall 0 r ⊆ ξ.target)
    (hfree : ∀ j, x j ∉ ξ.symm '' closedBall 0 r)
    {K : Set X} (hK : IsCompact K) (hKp : p ∉ K) (hKx : ∀ j, x j ∉ K) :
    ∃ (n : ℕ) (M R : ℝ), 0 ≤ M ∧ 1 ≤ R ∧ ∀ k : ℕ, ∃ g : X → ℂ,
      (∀ y, y ≠ p → (∀ j, x j ≠ y) → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g y) ∧
      (∀ j, ∃ h, AnalyticAt ℂ h (chartAt ℂ (x j) (x j)) ∧
        g ∘ (chartAt ℂ (x j)).symm =ᶠ[𝓝[≠] chartAt ℂ (x j) (x j)]
          fun w => ((w - chartAt ℂ (x j) (x j)) ^ n)⁻¹ * h w) ∧
      (∃ h, DiffContOnCl ℂ h (ball 0 r) ∧
        (∀ w ∈ closedBall 0 r, w ≠ 0 → g (ξ.symm w) = (w ^ k)⁻¹ + h w) ∧
        ∀ w ∈ closedBall 0 r, ‖h w‖ ≤ M * R ^ k) ∧
      ∀ y ∈ K, ‖g y‖ ≤ M * R ^ k := by
  classical
  let := Fintype.ofFinite κ
  have := ChartedSpace.locallyConnectedSpace ℂ X
  -- the centres, with small closed discs about them
  let pt : Option κ → X := fun i => i.elim p x
  have hpt : Function.Injective pt := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd h.symm (hpx j)
    · exact absurd h (hpx i)
    · exact congrArg some (hxi h)
  obtain ⟨U, hU, hdisj⟩ := (Set.finite_range pt).t2_separation
  let e : Option κ → atlas ℂ X := fun i => chartMem (pt i)
  let c : Option κ → ℂ := fun i => chartAt ℂ (pt i) (pt i)
  have hct : ∀ i, c i ∈ (e i).1.target := fun i => mem_chart_target ℂ (pt i)
  have hcp : ∀ i, (e i).1.symm (c i) = pt i := fun i =>
    (chartAt ℂ (pt i)).left_inv (mem_chart_source ℂ (pt i))
  set K' : Set X := K ∪ ξ.symm '' sphere 0 r with hK'
  have hK'c : IsCompact K' := hK.union ((isCompact_sphere 0 r).image_of_continuousOn
    (ξ.continuousOn_symm.mono (sphere_subset_closedBall.trans hsub)))
  have hξD : IsClosed (ξ.symm '' closedBall 0 r) :=
    ((isCompact_closedBall 0 r).image_of_continuousOn (ξ.continuousOn_symm.mono hsub)).isClosed
  let O : Option κ → Set X := fun i => U (pt i) ∩ K'ᶜ ∩
    i.elim (ξ.source ∩ ξ ⁻¹' ball 0 r) fun _ => (ξ.symm '' closedBall 0 r)ᶜ
  have hO : ∀ i, O i ∈ 𝓝 (pt i) := by
    intro i
    refine inter_mem (inter_mem ((hU (pt i)).2.mem_nhds (hU (pt i)).1)
      (hK'c.isClosed.isOpen_compl.mem_nhds ?_)) ?_
    · rintro (h | ⟨w, hw, hwe⟩)
      · cases i with
        | none => exact hKp h
        | some j => exact hKx j h
      · cases i with
        | none =>
          rw [mem_sphere, dist_zero_right] at hw
          have hwp : ξ (ξ.symm w) = ξ p := congrArg ξ hwe
          rw [ξ.right_inv (hsub (by simp [hw])), hξp] at hwp
          simp [hwp] at hw
          exact hr.ne hw
        | some j => exact hfree j ⟨w, sphere_subset_closedBall hw, hwe⟩
    · cases i with
      | none =>
        exact (ξ.isOpen_inter_preimage isOpen_ball).mem_nhds
          ⟨hps, show ξ p ∈ ball 0 r by simp [hξp, hr]⟩
      | some j => exact hξD.isOpen_compl.mem_nhds (hfree j)
  have hδ : ∀ i, ∃ δ, 0 < δ ∧ closedBall (c i) δ ⊆ (e i).1.target ∧
      (e i).1.symm '' closedBall (c i) δ ⊆ O i := by
    intro i
    obtain ⟨δ, hδ, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (inter_mem ((e i).1.open_target.mem_nhds (hct i))
        (((e i).1.continuousAt_symm (hct i)).preimage_mem_nhds (by rw [hcp]; exact hO i)))
    exact ⟨δ, hδ, fun w hw => (h hw).1, image_subset_iff.2 fun w hw => (h hw).2⟩
  choose δ hδ hδt hδO using hδ
  let D : Option κ → Set X := fun i => (e i).1.symm '' closedBall (c i) (δ i)
  have hDc : ∀ i, IsCompact (D i) := fun i => (isCompact_closedBall _ _).image_of_continuousOn
    ((e i).1.continuousOn_symm.mono (hδt i))
  have hDdisj : ∀ i j, i ≠ j → Disjoint (D i) (D j) := fun i j hij =>
    Disjoint.mono (fun y hy => (hδO i hy).1.1) (fun y hy => (hδO j hy).1.1)
      (hdisj (mem_range_self i) (mem_range_self j) (hpt.ne hij))
  have hDK : ∀ i, ∀ y ∈ D i, y ∉ K' := fun i y hy => (hδO i hy).1.2
  have hDconn : ∀ i, D i ⊆ connectedComponent (pt i) := fun i =>
    (((convex_closedBall (c i) (δ i)).isPreconnected).image _
      ((e i).1.continuousOn_symm.mono (hδt i))).subset_connectedComponent
      ⟨c i, mem_closedBall_self (hδ i).le, hcp i⟩
  set F : Set X := ⋃ i, D i with hF
  have hFc : IsClosed F := isClosed_iUnion_of_finite fun i => (hDc i).isClosed
  have hKF : ∀ y ∈ K', y ∉ F := fun y hy h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hDK i y hi hy
  have hVc : ∀ z : X, IsPreconnected (connectedComponent z \ F) := by
    intro z
    suffices h : ∀ s : Finset (Option κ),
        IsPreconnected (connectedComponent z \ ⋃ i ∈ s, D i) by simpa [hF] using h Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using isPreconnected_connectedComponent
    | insert i s hi ih =>
      have hsplit : connectedComponent z \ ⋃ j ∈ insert i s, D j =
          (connectedComponent z \ ⋃ j ∈ s, D j) \ D i := by
        ext y
        simp only [Finset.set_biUnion_insert, Set.mem_sdiff, mem_union, not_or]
        tauto
      rw [hsplit]
      by_cases hz : pt i ∈ connectedComponent z
      · have hsub' : D i ⊆ connectedComponent z \ ⋃ j ∈ s, D j := fun y hy =>
          ⟨connectedComponent_eq hz ▸ hDconn i hy, fun h => by
            obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 h
            exact (hDdisj i j fun hij => hi (hij ▸ hj)).le_bot ⟨hy, hyj⟩⟩
        have himg : (fun v : ℂ => (e i).1.symm (c i + (δ i : ℂ) * v)) '' closedBall 0 1 = D i := by
          rw [show (fun v : ℂ => (e i).1.symm (c i + (δ i : ℂ) * v)) =
            (e i).1.symm ∘ fun v : ℂ => c i + (δ i : ℂ) * v from rfl, image_comp]
          congr 1
          ext w
          constructor
          · rintro ⟨v, hv, rfl⟩
            rw [mem_closedBall, dist_zero_right] at hv
            simpa [abs_of_pos (hδ i)] using mul_le_of_le_one_right (hδ i).le hv
          · intro hw
            rw [mem_closedBall, dist_eq_norm] at hw
            refine ⟨(w - c i) / δ i, ?_, ?_⟩
            · simpa [abs_of_pos (hδ i), div_le_one (hδ i)] using hw
            · field_simp [ofReal_ne_zero.2 (hδ i).ne']
              ring
        have hmaps : MapsTo (fun v : ℂ => c i + (δ i : ℂ) * v) (closedBall 0 1)
            (closedBall (c i) (δ i)) := fun v hv => by
          rw [mem_closedBall, dist_zero_right] at hv
          simpa [abs_of_pos (hδ i)] using mul_le_of_le_one_right (hδ i).le hv
        rw [← himg] at hsub' ⊢
        refine Manifold.isPreconnected_sdiff_image_closedBall
          (isOpen_connectedComponent.sdiff
            (isClosed_biUnion_finset fun j _ => (hDc j).isClosed)) ih
          (((e i).1.continuousOn_symm.mono (hδt i)).comp (by fun_prop) hmaps)
          (fun v hv v' hv' hvv => ?_) hsub'
        have := (e i).1.symm.injOn (hδt i (hmaps hv)) (hδt i (hmaps hv')) hvv
        exact mul_left_cancel₀ (ofReal_ne_zero.2 (hδ i).ne') (add_left_cancel this)
      · rwa [sdiff_eq_left.2 (Set.disjoint_left.2 fun y hy hyD => hz ?_)]
        rw [connectedComponent_eq hy.1, ← connectedComponent_eq (hDconn i hyD)]
        exact mem_connectedComponent
  -- cut-off functions and correctors
  choose χ hχd hχs hχ1 using fun i => exists_cutOff (c i) (hδ i)
  obtain ⟨n, hn⟩ := exists_separating_circleIntegrals hx
    (r := fun j => δ (some j) / 4) (fun j => by linarith [hδ (some j)])
    (fun j => (closedBall_subset_closedBall (by linarith [hδ (some j)])).trans (hδt (some j)))
  let P : κ × Fin n → ℂ → ℂ := fun l w => ((w - c (some l.1)) ^ (l.2.1 + 1))⁻¹
  have hP : ∀ l, ∀ w, w ≠ c (some l.1) → AnalyticAt ℂ (P l) w := fun l w hw =>
    ((analyticAt_id.sub analyticAt_const).pow _).inv (pow_ne_zero _ (sub_ne_zero.2 hw))
  have hcut := fun l : κ × Fin n => cutOff_mul (e (some l.1)) (hδ _) (hδt _) (hχd _) (hχs _)
    (hχ1 _) (P := P l) fun w _ hw => hP l w hw
  let φ : κ × Fin n → ℂ → ℂ := fun l w => wirtingerBar (χ (some l.1)) w * P l w
  have hφs : ∀ l, tsupport (φ l) ⊆ (e (some l.1)).1.target := fun l =>
    ((hcut l).2.1.trans (closedBall_subset_closedBall (by linarith [hδ (some l.1)]))).trans (hδt _)
  have hφc : ∀ l, HasCompactSupport (φ l) := fun l =>
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hcut l).2.1
  set τ : κ × Fin n → atlas ℂ X → ℂ → ℂ := fun l => chartForm (e (some l.1)) (φ l) with hτ
  have hτm : ∀ l, τ l ∈ zeroOneForms X := fun l =>
    chartForm_mem _ (hcut l).1 (hφc l) (hφs l)
  have hsep : ∀ θ ∈ holomorphicOneForms X, (∀ l, formPairing (τ l) θ = 0) → θ = 0 := by
    intro θ hθ h0
    refine hn θ hθ fun j i hi => ?_
    have h := h0 (j, ⟨i, hi⟩)
    simp only [hτ] at h
    rw [formPairing_chartForm (φ := φ (j, ⟨i, hi⟩)) _ (hcut (j, ⟨i, hi⟩)).1 (hφc _) (hφs _) hθ] at h
    have hd := hδ (some j)
    have hint := integral_wirtingerBar_mul_of_punctured (χ := χ (some j))
      (g := fun w => P (j, ⟨i, hi⟩) w * θ (e (some j)) w) (c := c (some j))
      (r := δ (some j) / 4) (R := δ (some j)) (by linarith) ((hχd _).of_le (by simp))
      ((hχs _).trans (closedBall_subset_ball (by linarith)))
      (fun w hw => by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball.2 ((mem_closedBall.1 hw).trans_lt
          (by linarith : δ (some j) / 4 < δ (some j) / 2)))] with v hv
        exact hχ1 _ v hv)
      (fun w hw => ((hP (j, ⟨i, hi⟩) w hw.2).differentiableAt.mul
        ((hθ (e (some j)) (e (some j))).1.differentiableAt ((e (some j)).1.open_target.mem_nhds
          (hδt _ (ball_subset_closedBall hw.1))))).differentiableWithinAt)
    simp only [φ, mul_assoc] at h
    rw [h, mul_zero] at hint
    exact neg_eq_zero.1 hint.symm
  obtain ⟨d, θ, hθ, C, hC, hsolve⟩ := exists_dbar_eq_sub_sum hτm hsep
  -- the growth of the principal part
  set e₀ := e none with he₀
  set c₀ := c none with hc₀
  set ψ : ℂ → ℂ := fun w => ξ (e₀.1.symm w) with hψ
  have hball₀ : ∀ w ∈ closedBall c₀ (δ none),
      e₀.1.symm w ∈ ξ.source ∧ ξ (e₀.1.symm w) ∈ ball 0 r := fun w hw =>
    (hδO none ⟨w, hw, rfl⟩).2
  have hψa : ∀ w ∈ closedBall c₀ (δ none), AnalyticAt ℂ ψ w := fun w hw => by
    refine analyticAt_comp_symm e₀ (hδt none hw) ?_
    filter_upwards [ξ.open_source.mem_nhds (hball₀ w hw).1] with y hy
    exact (contMDiffAt_of_mem_maximalAtlas (n := ω) hξ hy).mdifferentiableAt (by simp)
  have hψ0 : ∀ w ∈ closedBall c₀ (δ none), w ≠ c₀ → ψ w ≠ 0 := fun w hw hne h => by
    refine hne (e₀.1.symm.injOn (hδt none hw) (hct none) ?_)
    exact (ξ.injOn (hball₀ w hw).1 hps (h.trans hξp.symm)).trans (hcp none).symm
  set A : Set ℂ := closedBall c₀ (δ none) \ ball c₀ (δ none / 2) with hA
  obtain ⟨B, hB⟩ := ((isCompact_closedBall c₀ (δ none)).diff isOpen_ball :
    IsCompact A).exists_bound_of_continuousOn (f := fun w => (ψ w)⁻¹)
    (fun w hw => ((hψa w hw.1).continuousAt.inv₀ (hψ0 w hw.1 fun h => hw.2
      (h ▸ mem_ball_self (half_pos (hδ none))))).continuousWithinAt)
  set R := max (max 1 r⁻¹) B with hR
  have hR1 : 1 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hRr : r⁻¹ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨M₁, hM₁⟩ := (contDiff_wirtinger (hχd none)).2.continuous.bounded_above_of_compact_support
    (hasCompactSupport_wirtinger ((isCompact_closedBall _ _).of_isClosed_subset
      (isClosed_tsupport _) (hχs none))).2
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  set Q : ℕ → ℂ → ℂ := fun k w => (ψ w ^ k)⁻¹ with hQ
  have hcut₀ := fun k => cutOff_mul e₀ (hδ none) (hδt none) (hχd none) (hχs none) (hχ1 none)
    (P := Q k) fun w hw hne => ((hψa w hw).pow k).inv (pow_ne_zero _ (hψ0 w hw hne))
  let φ₀ : ℕ → ℂ → ℂ := fun k w => wirtingerBar (χ none) w * Q k w
  have hφ₀s : ∀ k, tsupport (φ₀ k) ⊆ closedBall c₀ (δ none) := fun k =>
    (hcut₀ k).2.1.trans (closedBall_subset_closedBall (by linarith [hδ none]))
  have hφ₀c : ∀ k, HasCompactSupport (φ₀ k) := fun k =>
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hcut₀ k).2.1
  have hφ₀b : ∀ k w, ‖φ₀ k w‖ ≤ M₁ * R ^ k := by
    intro k w
    by_cases hw : w ∈ A
    · simp only [φ₀, Q, norm_mul, norm_inv, norm_pow, ← inv_pow]
      refine mul_le_mul (hM₁ w) (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity) hM₁0
      exact (le_of_eq (norm_inv _).symm).trans ((hB w hw).trans (le_max_right _ _))
    · have h0 : φ₀ k w = 0 := by
        by_cases hb : w ∈ ball c₀ (δ none / 2)
        · exact (hcut₀ k).2.2.1 w hb
        · exact image_eq_zero_of_notMem_tsupport fun h => hw ⟨hφ₀s k h, hb⟩
      rw [h0, norm_zero]
      positivity
  set σ : ℕ → atlas ℂ X → ℂ → ℂ := fun k => chartForm e₀ (φ₀ k) with hσ
  have hσm : ∀ k, σ k ∈ zeroOneForms X := fun k =>
    chartForm_mem _ (hcut₀ k).1 (hφ₀c k) ((hφ₀s k).trans (hδt none))
  set P₀ : Fin d → ℝ := fun l => ∫ w in closedBall c₀ (δ none), ‖θ l e₀ w‖ with hP₀
  have hpair : ∀ k l, ‖formPairing (σ k) (θ l)‖ ≤ M₁ * R ^ k * P₀ l := by
    intro k l
    simp only [hσ]
    rw [formPairing_chartForm _ (hcut₀ k).1 (hφ₀c k) ((hφ₀s k).trans (hδt none)) (hθ l),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall c₀ (δ none))
        fun w hw => by
          show φ₀ k w * θ l e₀ w = 0
          rw [image_eq_zero_of_notMem_tsupport fun h => hw (hφ₀s k h), zero_mul],
      hP₀, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ?_ (ae_of_all _ fun w => ?_)
    · exact (((hθ l e₀ e₀).1.continuousOn.mono (hδt none)).norm.const_smul (M₁ * R ^ k)
        ).integrableOn_compact (isCompact_closedBall _ _)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hφ₀b k w) (norm_nonneg _)
  set A₀ := C * ∑ l, M₁ * P₀ l with hA₀
  have hA₀0 : 0 ≤ A₀ := mul_nonneg hC (Finset.sum_nonneg fun l _ =>
    mul_nonneg hM₁0 (integral_nonneg fun _ => norm_nonneg _))
  set E₀ := Real.sqrt (2 ^ Fintype.card (κ × Fin n) *
    (M₁ ^ 2 * volume.real (closedBall c₀ (δ none)) +
      2 * ∑ l, A₀ ^ 2 * |formEnergy (τ l)|)) with hE₀
  -- the bound by derivatives on the parts of the components off the discs
  set N : atlas ℂ X → Set ℂ → ℝ := fun _ S => Real.sqrt (volume.real S) * E₀ with hN
  have hopen : ∀ z : X, IsOpen (connectedComponent z \ F) := fun z =>
    isOpen_connectedComponent.sdiff hFc
  let base : ConnectedComponents X → X := fun C =>
    if h : ∃ z : X, (z : ConnectedComponents X) = C ∧ z ∉ F then h.choose else p
  have hbase : ∀ y ∉ F, base y ∈ connectedComponent y \ F := fun y hy => by
    have h : ∃ z : X, (z : ConnectedComponents X) = y ∧ z ∉ F := ⟨y, rfl, hy⟩
    simp only [base, dif_pos h]
    exact ⟨ConnectedComponents.coe_eq_coe'.1 h.choose_spec.1, h.choose_spec.2⟩
  have hlemma : ∀ z ∈ K', ∃ C', 0 ≤ C' ∧ ∀ g : X → ℂ,
      (∀ e : atlas ℂ X, DifferentiableOn ℂ (g ∘ e.1.symm)
        (e.1.target ∩ e.1.symm ⁻¹' (connectedComponent z \ F))) →
      ∀ B', 0 ≤ B' → (∀ (e : atlas ℂ X) (S : Set ℂ), IsCompact S →
          S ⊆ e.1.target ∩ e.1.symm ⁻¹' (connectedComponent z \ F) →
            ∫ w in S, ‖deriv (g ∘ e.1.symm) w‖ ≤ B' * N e S) →
        ∀ y ∈ K' ∩ connectedComponent z, ‖g y - g (base z)‖ ≤ C' * B' := fun z hz =>
    exists_norm_sub_le_setIntegral_deriv (hopen z) (hVc z) (hbase z (hKF z hz))
      (hK'c.inter_right isClosed_connectedComponent) (fun y hy => ⟨hy.2, hKF y hy.1⟩)
      fun _ _ => by positivity
  -- one bound on all of `K'`
  set PK : Set X → Prop := fun W => ∃ C', 0 ≤ C' ∧ ∀ g : X → ℂ,
    (∀ e : atlas ℂ X, DifferentiableOn ℂ (g ∘ e.1.symm) (e.1.target ∩ e.1.symm ⁻¹' Fᶜ)) →
      ∀ B', 0 ≤ B' → (∀ (e : atlas ℂ X) (S : Set ℂ), IsCompact S →
          S ⊆ e.1.target ∩ e.1.symm ⁻¹' Fᶜ → ∫ w in S, ‖deriv (g ∘ e.1.symm) w‖ ≤ B' * N e S) →
        ∀ y ∈ W, ‖g y - g (base y)‖ ≤ C' * B' with hPK
  obtain ⟨C', hC', hall⟩ : PK K' := by
    refine hK'c.induction_on (p := PK) ⟨0, le_rfl, fun _ _ _ _ _ y hy => hy.elim⟩
      (fun W W' hWW ⟨D', hD0, hD'⟩ => ⟨D', hD0, fun g hg B' hB' hint y hy =>
        hD' g hg B' hB' hint y (hWW hy)⟩)
      (fun W W' ⟨D₁, h1, hD₁⟩ ⟨D₂, h2, hD₂⟩ => ⟨D₁ + D₂, add_nonneg h1 h2,
        fun g hg B' hB' hint y hy => ?_⟩) fun z hz => ?_
    · rcases hy with hy | hy
      · exact (hD₁ g hg B' hB' hint y hy).trans (mul_le_mul_of_nonneg_right (by linarith) hB')
      · exact (hD₂ g hg B' hB' hint y hy).trans (mul_le_mul_of_nonneg_right (by linarith) hB')
    · obtain ⟨D', hD0, hD'⟩ := hlemma z hz
      refine ⟨K' ∩ connectedComponent z, inter_mem_nhdsWithin K'
        (isOpen_connectedComponent.mem_nhds mem_connectedComponent), D', hD0,
        fun g hg B' hB' hint y hy => ?_⟩
      rw [ConnectedComponents.coe_eq_coe'.2 hy.2]
      exact hD' g (fun e' => (hg e').mono fun w hw => ⟨hw.1, hw.2.2⟩) B' hB'
        (fun e' S hS hsub' => hint e' S hS fun w hw => ⟨(hsub' hw).1, (hsub' hw).2.2⟩) y hy
  refine ⟨n, C' + 1, R, by linarith, hR1, fun k => ?_⟩
  have hRk : 0 ≤ R ^ k := by positivity
  -- the function
  obtain ⟨a, u, hu, hdu, ha⟩ := hsolve (σ k) (hσm k)
  have ha' : ∀ l, ‖a l‖ ≤ A₀ * R ^ k := fun l => by
    refine (ha l).trans ?_
    rw [hA₀, mul_assoc, Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      (hpair k i).trans_eq (by ring)) hC
  have hE : Real.sqrt (formEnergy (dbar u)) ≤ E₀ * R ^ k := by
    have hσE : formEnergy (σ k) ≤
        M₁ ^ 2 * volume.real (closedBall c₀ (δ none)) * (R ^ k) ^ 2 := by
      simp only [hσ]
      rw [formEnergy_chartForm _ (hcut₀ k).1 (hφ₀c k) ((hφ₀s k).trans (hδt none)),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall c₀ (δ none))
          fun w hw => by
            show normSq (φ₀ k w) = 0
            rw [image_eq_zero_of_notMem_tsupport fun h => hw (hφ₀s k h), map_zero]]
      refine (setIntegral_mono_on ((continuous_normSq.comp
          (hcut₀ k).1.continuous).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
        (integrableOn_const (isCompact_closedBall _ _).measure_ne_top) measurableSet_closedBall
        (g := fun _ => (M₁ * R ^ k) ^ 2) fun w _ => ?_).trans_eq ?_
      · show normSq (φ₀ k w) ≤ _
        rw [normSq_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) (hφ₀b k w) 2
      · rw [setIntegral_const, smul_eq_mul]
        ring
    have hb : formEnergy (dbar u) ≤ (2 ^ Fintype.card (κ × Fin n) *
        (M₁ ^ 2 * volume.real (closedBall c₀ (δ none)) +
          2 * ∑ l, A₀ ^ 2 * |formEnergy (τ l)|)) * (R ^ k) ^ 2 := by
      rw [hdu]
      refine (formEnergy_sub_sum_le Finset.univ (hσm k) hτm a).trans ?_
      rw [Finset.card_univ, mul_assoc, add_mul, mul_assoc (2 : ℝ), Finset.sum_mul]
      refine mul_le_mul_of_nonneg_left (add_le_add hσE (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun l _ => ?_) (by norm_num))) (by positivity)
      calc ‖a l‖ ^ 2 * formEnergy (τ l) ≤ ‖a l‖ ^ 2 * |formEnergy (τ l)| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ ≤ (A₀ * R ^ k) ^ 2 * |formEnergy (τ l)| := by gcongr; exact ha' l
        _ = _ := by ring
    rw [hE₀]
    refine (Real.sqrt_le_sqrt hb).trans_eq ?_
    rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hRk]
  set q₀ : X → ℂ := e₀.1.source.indicator fun y => χ none (e₀.1 y) * Q k (e₀.1 y) with hq₀
  set q : κ × Fin n → X → ℂ := fun l =>
    (e (some l.1)).1.source.indicator fun y => χ (some l.1) ((e (some l.1)).1 y) *
      P l ((e (some l.1)).1 y) with hq
  set g₀ : X → ℂ := fun y => q₀ y - (∑ l, a l * q l y) - u y with hg₀
  set g : X → ℂ := fun y => g₀ y - g₀ (base y) with hg
  have hq₀0 : ∀ y ∉ D none, q₀ y = 0 := (hcut₀ k).2.2.2.1
  have hq0 : ∀ l, ∀ y ∉ D (some l.1), q l y = 0 := fun l => (hcut l).2.2.2.1
  have hoff : ∀ y ∉ F, g₀ y = -u y := fun y hy => by
    have h1 : ∀ i, y ∉ D i := fun i h => hy (mem_iUnion.2 ⟨i, h⟩)
    simp [g₀, hq₀0 y (h1 none), hq0 _ y (h1 _)]
  -- holomorphic off the centres
  have hfd : ∀ (e' : atlas ℂ X), ∀ z ∈ e'.1.target, (∀ i, e'.1.symm z ≠ pt i) →
      DifferentiableAt ℂ (g₀ ∘ e'.1.symm) z := by
    intro e' z hz hne
    have hS : ∀ s : Finset (κ × Fin n),
        DifferentiableAt ℝ (fun w => ∑ l ∈ s, a l * q l (e'.1.symm w)) z ∧
        wirtingerBar (fun w => ∑ l ∈ s, a l * q l (e'.1.symm w)) z =
          ∑ l ∈ s, a l * τ l e' z := fun s => by
      induction s using Finset.induction_on with
      | empty => simp [(wirtinger_of_differentiableAt (differentiableAt_const (0 : ℂ))).2]
      | insert l s hl ih =>
        simp only [Finset.sum_insert hl]
        obtain ⟨h1, h2⟩ := (hcut l).2.2.2.2.2 e' z hz (by rw [hcp]; exact hne _)
        refine ⟨(h1.const_mul (a l)).add ih.1, ?_⟩
        rw [← ih.2]
        refine ((wirtinger_add (h1.const_mul (a l)) ih.1).2).trans ?_
        rw [show (fun w => a l * (q l ∘ e'.1.symm) w) = fun w => a l * q l (e'.1.symm w) from rfl,
          (wirtinger_const_mul (f := fun w => q l (e'.1.symm w)) (a l) h1).2]
        exact congrArg (fun v => a l * v + _) h2
    obtain ⟨h1, h2⟩ := (hcut₀ k).2.2.2.2.2 e' z hz (by rw [hcp]; exact hne none)
    obtain ⟨h3, h4⟩ := hS Finset.univ
    have h5 := hu.differentiableAt e' hz
    have hd : DifferentiableAt ℝ (g₀ ∘ e'.1.symm) z := (h1.sub h3).sub h5
    refine differentiableAt_of_wirtingerBar_eq_zero hd ?_
    have hue := congrFun (congrFun hdu e') z
    simp only [dbar, indicator_of_mem hz, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hue
    have hsub2 : ∀ {f f' : ℂ → ℂ}, DifferentiableAt ℝ f z → DifferentiableAt ℝ f' z →
        wirtingerBar (fun w => f w - f' w) z = wirtingerBar f z - wirtingerBar f' z :=
      fun hf hf' => by
        simp only [wirtingerBar, fderiv_fun_sub hf hf', sub_apply]
        ring
    rw [show g₀ ∘ e'.1.symm = fun w => ((q₀ ∘ e'.1.symm) w -
        ∑ l, a l * q l (e'.1.symm w)) - (u ∘ e'.1.symm) w from rfl,
      hsub2 (f := fun w => (q₀ ∘ e'.1.symm) w - ∑ l, a l * q l (e'.1.symm w))
        (f' := u ∘ e'.1.symm) (h1.sub h3) h5,
      hsub2 (f := q₀ ∘ e'.1.symm) h1 h3, h2, h4, hue]
    ring
  have hout : ∀ (e' : atlas ℂ X), ∀ z ∈ e'.1.target ∩ e'.1.symm ⁻¹' Fᶜ, ∀ i,
      e'.1.symm z ≠ pt i := fun e' z hz i h =>
    hz.2 (mem_iUnion.2 ⟨i, h ▸ ⟨c i, mem_closedBall_self (hδ i).le, hcp i⟩⟩)
  have hKbound : ∀ y ∈ K', ‖g y‖ ≤ C' * R ^ k := by
    refine hall g₀ (fun e' z hz => (hfd e' z hz.1 (hout e' z hz)).differentiableWithinAt) (R ^ k)
      hRk fun e' S hS hsub' => ?_
    calc ∫ w in S, ‖deriv (g₀ ∘ e'.1.symm) w‖ = ∫ w in S, ‖del u e' w‖ := by
          refine setIntegral_congr_fun hS.measurableSet fun w hw => ?_
          obtain ⟨hwt, hwF⟩ := hsub' hw
          have hev : g₀ ∘ e'.1.symm =ᶠ[𝓝 w] fun v => (-1) * u (e'.1.symm v) := by
            filter_upwards [(e'.1.continuousAt_symm hwt).preimage_mem_nhds
              (hFc.isOpen_compl.mem_nhds hwF)] with v hv
            simp [hoff _ hv]
          have hd := hfd e' w hwt (hout e' w (hsub' hw))
          rw [← (wirtinger_of_differentiableAt hd).1, (wirtinger_congr hev).1,
            (wirtinger_const_mul (f := fun v => u (e'.1.symm v)) (-1)
              (hu.differentiableAt e' hwt)).1, del, indicator_of_mem hwt]
          simp [Function.comp_def]
      _ ≤ Real.sqrt (volume.real S) * Real.sqrt (formEnergy (del u)) :=
          setIntegral_norm_le_sqrt_formEnergy (isDensity_normSq hu).1 e'
            (((contDiffOn_wirtinger e'.1.open_target (hu e')).1.continuousOn).congr
              fun z hz => indicator_of_mem hz _) hS fun w hw => (hsub' hw).1
      _ ≤ Real.sqrt (volume.real S) * (E₀ * R ^ k) := by
          refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hE) (Real.sqrt_nonneg _)
          rw [formEnergy, integralForm_normSq_del_eq hu, formEnergy]
      _ = _ := by simp only [hN]; ring
  have hshift : ∀ y y' : X, y' ∈ connectedComponent y → g₀ (base y') = g₀ (base y) :=
    fun y y' h => by rw [ConnectedComponents.coe_eq_coe'.2 h]
  have hgd : ∀ y, (∀ i, y ≠ pt i) → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g y := by
    intro y hy
    refine MDifferentiableAt.congr_of_eventuallyEq
      (f := fun z => g₀ z - g₀ (base y)) (mdifferentiableAt_of_comp_symm ?_) ?_
    · exact ((hfd (chartMem y) _ (mem_chart_target ℂ y) fun i => by
        rw [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)]; exact hy i).sub_const _)
    · filter_upwards [isOpen_connectedComponent.mem_nhds mem_connectedComponent] with z hz
      simp only [g, hshift y z hz]
  have huball : ∀ i, AnalyticAt ℂ (u ∘ (e i).1.symm) (c i) := by
    intro i
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos (hδ i)) :
      c i ∈ ball (c i) (δ i / 2))] with w hw
    have hwd : w ∈ closedBall (c i) (δ i) :=
      closedBall_subset_closedBall (half_le_self (hδ i).le) (ball_subset_closedBall hw)
    refine differentiableAt_of_wirtingerBar_eq_zero (hu.differentiableAt (e i) (hδt i hwd)) ?_
    have hue := congrFun (congrFun hdu (e i)) w
    simp only [dbar, indicator_of_mem (hδt i hwd), Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hue
    rw [hue]
    have hzero : ∀ (i' : Option κ) (f : ℂ → ℂ), tsupport f ⊆ closedBall (c i') (δ i') →
        (i' = i → f w = 0) → chartForm (e i') f (e i) w = 0 := fun i' f hf h0 => by
      by_cases hi' : i' = i
      · subst hi'
        rw [chartForm_self _ (hf.trans (hδt i'))]
        exact h0 rfl
      · exact chartForm_eq_zero_of_notMem _ _ fun h =>
          (hDdisj i' i hi').le_bot ⟨image_mono hf h, ⟨w, hwd, rfl⟩⟩
    have h1 : σ k (e i) w = 0 := hzero none (φ₀ k) (hφ₀s k) fun h => by
      subst h
      exact (hcut₀ k).2.2.1 w hw
    have h2 : ∀ l, τ l (e i) w = 0 := fun l => hzero (some l.1) (φ l)
      ((hcut l).2.1.trans (closedBall_subset_closedBall (by linarith [hδ (some l.1)])))
      fun h => by
        subst h
        exact (hcut l).2.2.1 w hw
    simp [h1, h2]
  have hnear : ∀ i, ∀ᶠ w in 𝓝 (c i), w ∈ ball (c i) (δ i / 2) ∧
      g ((e i).1.symm w) = g₀ ((e i).1.symm w) - g₀ (base (pt i)) := by
    intro i
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos (hδ i)) :
      c i ∈ ball (c i) (δ i / 2))] with w hw
    refine ⟨hw, ?_⟩
    simp only [g]
    rw [hshift (pt i) _ (hDconn i ⟨w, closedBall_subset_closedBall (half_le_self (hδ i).le)
      (ball_subset_closedBall hw), rfl⟩)]
  refine ⟨g, fun y hyp hyx => hgd y ?_, fun j => ?_, ?_, fun y hy =>
    (hKbound y (Or.inl hy)).trans (mul_le_mul_of_nonneg_right (by linarith) hRk)⟩
  · rintro (_ | j)
    · exact hyp
    · exact fun h => hyx j h.symm
  · -- the poles at the given points
    refine ⟨fun w => -(∑ l : κ × Fin n, if l.1 = j then
        a l * (w - c (some j)) ^ (n - (l.2.1 + 1)) else 0) -
      (w - c (some j)) ^ n * ((u ∘ (e (some j)).1.symm) w + g₀ (base (x j))), ?_, ?_⟩
    · refine AnalyticAt.sub (AnalyticAt.neg (Finset.analyticAt_fun_sum _ fun l _ => ?_))
        (((analyticAt_id.sub analyticAt_const).pow n).mul
          ((huball (some j)).add analyticAt_const))
      split
      · exact analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).pow _)
      · exact analyticAt_const
    · filter_upwards [nhdsWithin_le_nhds (hnear (some j)), self_mem_nhdsWithin] with w hw hwc
      obtain ⟨hw, hwg⟩ := hw
      have hne : w - c (some j) ≠ 0 := sub_ne_zero.2 hwc
      have hwd : w ∈ closedBall (c (some j)) (δ (some j)) := closedBall_subset_closedBall
        (half_le_self (hδ _).le) (ball_subset_closedBall hw)
      have hql : ∀ l : κ × Fin n, q l ((e (some j)).1.symm w) =
          if l.1 = j then P l w else 0 := by
        intro l
        split
        · next h =>
          subst h
          exact (hcut l).2.2.2.2.1 w hw
        · next h =>
          exact hq0 l _ fun hD => (hDdisj (some l.1) (some j) (by simpa using h)).le_bot
            ⟨hD, ⟨w, hwd, rfl⟩⟩
      rw [Function.comp_apply, show (chartAt ℂ (x j)).symm w = (e (some j)).1.symm w from rfl,
        hwg, show chartAt ℂ (x j) (x j) = c (some j) from rfl]
      simp only [g₀, hq₀0 _ fun hD => (hDdisj none (some j) (by simp)).le_bot
        ⟨hD, ⟨w, hwd, rfl⟩⟩, hql, zero_sub, Function.comp_apply]
      rw [show pt (some j) = x j from rfl, mul_sub, mul_neg, Finset.mul_sum,
        ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hne), one_mul, sub_sub]
      refine congrArg₂ (fun A B => -A - B) (Finset.sum_congr rfl fun l _ => ?_) rfl
      split
      · next h =>
        have hl := l.2.2
        have hpow : (w - c (some j)) ^ n =
            (w - c (some j)) ^ (n - (l.2.1 + 1)) * (w - c (some j)) ^ (l.2.1 + 1) := by
          rw [← pow_add, Nat.sub_add_cancel hl]
        simp only [P, h]
        rw [hpow]
        field_simp [pow_ne_zero _ hne]
      · simp
  -- the regular part at `p`
  set s := g₀ (base p) with hs
  set h : ℂ → ℂ := fun w => if w = 0 then -u p - s else g (ξ.symm w) - (w ^ k)⁻¹ with hh
  have hne : ∀ w ∈ closedBall (0 : ℂ) r, w ≠ 0 → ∀ i, ξ.symm w ≠ pt i := by
    rintro w hw hw0 (_ | j) heq
    · exact hw0 (by rw [← ξ.right_inv (hsub hw), heq]; exact hξp)
    · exact hfree j ⟨w, hw, heq⟩
  have hsymm : ∀ w ∈ closedBall (0 : ℂ) r, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ξ.symm w := fun w hw =>
    (((contMDiffOn_symm_of_mem_maximalAtlas hξ).mdifferentiableOn (n := ω) (by simp) w
      (hsub hw)).mdifferentiableAt (ξ.open_target.mem_nhds (hsub hw)))
  have hhd : ∀ w ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ h w := by
    intro w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · have hp0 : ξ.symm 0 = p := by rw [← hξp, ξ.left_inv hps]
      have hup : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u (ξ.symm 0) := by
        rw [hp0]
        exact mdifferentiableAt_of_comp_symm (huball none).differentiableAt
      refine ((((mdifferentiableAt_iff_differentiableAt.1
        (hup.comp (I' := 𝓘(ℂ)) 0 (hsymm 0 hw))).neg).sub_const s)).congr_of_eventuallyEq ?_
      have hev : ∀ᶠ v in 𝓝 (0 : ℂ), ξ.symm v ∈ e₀.1.source ∧
          e₀.1 (ξ.symm v) ∈ ball c₀ (δ none / 2) ∧ v ∈ closedBall (0 : ℂ) r ∧
          v ∈ ξ.target := by
        have hct0 := ξ.continuousAt_symm (hsub hw)
        rw [ContinuousAt, hp0] at hct0
        filter_upwards [hct0.eventually ((e₀.1.isOpen_inter_preimage isOpen_ball).mem_nhds
          ⟨mem_chart_source ℂ p, mem_ball_self (half_pos (hδ none))⟩ :
            e₀.1.source ∩ e₀.1 ⁻¹' ball c₀ (δ none / 2) ∈ 𝓝 p),
          closedBall_mem_nhds (0 : ℂ) hr, ξ.open_target.mem_nhds (hsub hw)] with v hv hvr hvt
        exact ⟨hv.1, hv.2, hvr, hvt⟩
      filter_upwards [hev] with v hv
      obtain ⟨hvs, hvb, hvr, hvt⟩ := hv
      rcases eq_or_ne v 0 with rfl | hv0
      · simp [h, hp0]
      · have hvd : ξ.symm v ∈ D none := ⟨e₀.1 (ξ.symm v), closedBall_subset_closedBall
          (half_le_self (hδ none).le) (ball_subset_closedBall hvb), e₀.1.left_inv hvs⟩
        have hq₀v : q₀ (ξ.symm v) = (v ^ k)⁻¹ := by
          have h1 := (hcut₀ k).2.2.2.2.1 _ hvb
          rw [e₀.1.left_inv hvs] at h1
          rw [hq₀, h1]
          simp [Q, ψ, e₀.1.left_inv hvs, ξ.right_inv hvt]
        have hgv : g (ξ.symm v) = g₀ (ξ.symm v) - s := by
          simp only [g, hs, hshift p _ (hDconn none hvd)]
        have hsum : ∑ l, a l * q l (ξ.symm v) = 0 := Finset.sum_eq_zero fun l _ => by
          rw [hq0 l _ fun hD => (hDdisj (some l.1) none (by simp)).le_bot ⟨hD, hvd⟩, mul_zero]
        simp only [h, if_neg hv0, hgv, g₀, hq₀v, Function.comp_apply, hsum, sub_zero,
          Pi.neg_apply]
        ring
    · refine ((mdifferentiableAt_iff_differentiableAt.1 ((hgd _ (hne w hw hw0)).comp
        (I' := 𝓘(ℂ)) w (hsymm w hw))).sub (((differentiableAt_id).pow k).inv
          (pow_ne_zero _ hw0))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hw0] with v (hv : v ≠ 0)
      simp [h, hv]
  have hcl : DiffContOnCl ℂ h (ball 0 r) := DifferentiableOn.diffContOnCl fun w hw =>
    (hhd w (closure_ball_subset_closedBall hw)).differentiableWithinAt
  refine ⟨h, hcl, fun w hw hw0 => by simp [h, hw0], fun w hw => ?_⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hcl (fun v hv => ?_)
    (by rwa [closure_ball _ hr.ne'])
  rw [frontier_ball _ hr.ne', mem_sphere, dist_zero_right] at hv
  have hv0 : v ≠ 0 := fun h0 => by simp [h0] at hv; exact hr.ne hv
  simp only [h, if_neg hv0]
  calc ‖g (ξ.symm v) - (v ^ k)⁻¹‖ ≤ ‖g (ξ.symm v)‖ + ‖(v ^ k)⁻¹‖ := norm_sub_le _ _
    _ ≤ C' * R ^ k + R ^ k := by
        refine add_le_add (hKbound _ (Or.inr ⟨v, by simp [hv], rfl⟩)) ?_
        rw [norm_inv, norm_pow, hv, ← inv_pow]
        exact pow_le_pow_left₀ (by positivity) hRr k
    _ = (C' + 1) * R ^ k := by ring

end FarTopology.ConformalBlocks

end
