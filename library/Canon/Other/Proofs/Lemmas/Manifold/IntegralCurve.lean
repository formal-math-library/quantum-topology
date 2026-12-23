import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Integral curves on closed manifolds

A continuously differentiable vector field on a compact manifold without boundary has an integral
curve through every point defined for all times, and the integral curves of a smooth field are
smooth.

## Main results

* `exists_uniform_isMIntegralCurveOn`: near every point the curves live for a common time;
* `exists_isMIntegralCurve_of_isCompact`: global integral curves in an invariant compact set;
* `exists_isMIntegralCurve`: global integral curves on a compact boundaryless manifold;
* `IsMIntegralCurve.contMDiff`: integral curves of a smooth field are smooth.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {v : (x : M) → TangentSpace I x}

omit [CompleteSpace E] in
set_option backward.isDefEq.respectTransparency false in
/-- A curve solving the differential equation of a vector field in a chart, and staying in the
interior of the chart, gives an integral curve on the manifold. -/
theorem hasMFDerivAt_extChartAt_symm_comp {x₀ : M} {u : ℝ → E} {t : ℝ}
    (hu : u t ∈ interior (extChartAt I x₀).target)
    (h : HasDerivAt u (tangentCoordChange I ((extChartAt I x₀).symm (u t)) x₀
      ((extChartAt I x₀).symm (u t)) (v ((extChartAt I x₀).symm (u t)))) t) :
    HasMFDerivAt% ((extChartAt I x₀).symm ∘ u) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v ((extChartAt I x₀).symm (u t)))) := by
  set y : M := (extChartAt I x₀).symm (u t)
  have hut : u t ∈ (extChartAt I x₀).target := interior_subset hu
  have hy₀ : y ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hut
  have hy : y ∈ (extChartAt I y).source := mem_extChartAt_source y
  refine ⟨(continuousAt_extChartAt_symm'' hut).comp h.continuousAt,
    HasDerivWithinAt.hasFDerivWithinAt ?_⟩
  simp only [mfld_simps, hasDerivWithinAt_univ]
  change HasDerivAt ((extChartAt I y ∘ (extChartAt I x₀).symm) ∘ u) (v y) t
  rw [← tangentCoordChange_self (I := I) (x := y) (z := y) (v := v y) hy,
    ← tangentCoordChange_comp (x := x₀) ⟨⟨hy, hy₀⟩, hy⟩]
  refine HasFDerivAt.comp_hasDerivAt _ ?_ h
  refine HasFDerivWithinAt.hasFDerivAt (s := range I) ?_ (mem_nhds_iff.2
    ⟨interior (extChartAt I x₀).target,
      interior_subset.trans (extChartAt_target_subset_range _), isOpen_interior, hu⟩)
  rw [← (extChartAt I x₀).right_inv hut]
  exact hasFDerivWithinAt_tangentCoordChange ⟨hy₀, hy⟩

/-- Near each interior point there is a common time during which the integral curves of a
continuously differentiable field exist. -/
theorem exists_uniform_isMIntegralCurveOn {x₀ : M}
    (hv : CMDiffAt 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) x₀) (hx : I.IsInteriorPoint x₀) :
    ∃ U ∈ 𝓝 x₀, ∃ ε > (0 : ℝ), ∀ x ∈ U, ∃ γ : ℝ → M, γ 0 = x ∧
      IsMIntegralCurveOn γ v (Ioo (-ε) ε) := by
  have hint : interior (extChartAt I x₀).target ∈ 𝓝 (extChartAt I x₀ x₀) :=
    isOpen_interior.mem_nhds (I.isInteriorPoint_iff.1 hx)
  rw [contMDiffAt_iff] at hv
  obtain ⟨-, hv⟩ := hv
  obtain ⟨ε₀, hε₀, a, r, L, K, hr, hpl⟩ :=
    IsPicardLindelof.of_contDiffAt_one (hv.contDiffAt (range_mem_nhds_isInteriorPoint hx)).snd
  obtain ⟨α, hα, hαc⟩ := (hpl 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  set p₀ := extChartAt I x₀ x₀
  have hα₀ : α (p₀, 0) = p₀ := (hα p₀ (mem_closedBall_self r.2)).1
  have hmem : closedBall p₀ (r : ℝ) ×ˢ Icc (0 - ε₀) (0 + ε₀) ∈ 𝓝 (p₀, (0 : ℝ)) :=
    prod_mem_nhds (closedBall_mem_nhds _ hr) (Icc_mem_nhds (by linarith) (by linarith))
  have hcont : ContinuousAt α (p₀, 0) := hαc.continuousAt hmem
  have hgood : ∀ᶠ q in 𝓝 (p₀, (0 : ℝ)), α q ∈ interior (extChartAt I x₀).target ∧
      q.1 ∈ closedBall p₀ (r : ℝ) ∧ q.2 ∈ Ioo (0 - ε₀) (0 + ε₀) := by
    refine (hcont.eventually_mem (by rwa [hα₀])).and ?_
    exact prod_mem_nhds (closedBall_mem_nhds _ hr) (Ioo_mem_nhds (by linarith) (by linarith))
  rw [nhds_prod_eq] at hgood
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 hgood
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.1 hpb
  refine ⟨(extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' {p | pa p},
    inter_mem (extChartAt_source_mem_nhds x₀) ((continuousAt_extChartAt x₀).preimage_mem_nhds hpa),
    ε, hε, fun x hx' => ⟨(extChartAt I x₀).symm ∘ fun t => α (extChartAt I x₀ x, t), ?_, ?_⟩⟩
  · have h0 := hab hx'.2 (hεb (y := 0) (by simpa using hε))
    show (extChartAt I x₀).symm (α (extChartAt I x₀ x, 0)) = x
    rw [(hα _ h0.2.1).1]
    exact (extChartAt I x₀).left_inv hx'.1
  · intro t ht
    have hq := hab hx'.2 (hεb (y := t) (by simpa [Real.dist_eq, abs_lt] using ht))
    refine (hasMFDerivAt_extChartAt_symm_comp hq.1 ?_).hasMFDerivWithinAt
    exact ((hα _ hq.2.1).2 t (Ioo_subset_Icc_self hq.2.2)).hasDerivAt
      (Icc_mem_nhds hq.2.2.1 hq.2.2.2)

omit [CompleteSpace E] [IsManifold I 1 M] in
/-- An integral curve on `(-a, a)` continued at both ends by curves that agree with it there. -/
theorem exists_extend_isMIntegralCurveOn {γ γ₁ γ₂ : ℝ → M} {a b : ℝ} (ha : 0 < a)
    (hγ : IsMIntegralCurveOn γ v (Ioo (-a) a)) {c : ℝ} (hc : c < a) (hc0 : 0 ≤ c)
    (h₁ : IsMIntegralCurveOn γ₁ v (Ioo c b)) (he₁ : EqOn γ γ₁ (Ioo c a))
    (h₂ : IsMIntegralCurveOn γ₂ v (Ioo (-b) (-c))) (he₂ : EqOn γ γ₂ (Ioo (-a) (-c))) :
    ∃ δ : ℝ → M, IsMIntegralCurveOn δ v (Ioo (-b) b) ∧ δ 0 = γ 0 ∧
      ∀ t, δ t = γ t ∧ t ∈ Ioo (-a) a ∨ δ t = γ₁ t ∧ a ≤ t ∨ δ t = γ₂ t ∧ t ≤ -a := by
  classical
  let δ : ℝ → M := fun t => if t ∈ Ioo (-a) a then γ t else if 0 < t then γ₁ t else γ₂ t
  have hδ : ∀ t ∈ Ioo (-a) a, δ t = γ t := fun t ht => if_pos ht
  have hδ₁ : ∀ t, c < t → δ t = γ₁ t := fun t ht => by
    by_cases hm : t ∈ Ioo (-a) a
    · exact (hδ t hm).trans (he₁ ⟨ht, hm.2⟩)
    · simp only [δ, if_neg hm, if_pos (hc0.trans_lt ht)]
  have hδ₂ : ∀ t, t < -c → δ t = γ₂ t := fun t ht => by
    by_cases hm : t ∈ Ioo (-a) a
    · exact (hδ t hm).trans (he₂ ⟨hm.1, ht⟩)
    · simp only [δ, if_neg hm, if_neg (show ¬0 < t by linarith)]
  refine ⟨δ, fun t ht => ?_, hδ 0 ⟨by linarith, ha⟩, fun t => ?_⟩
  · refine HasMFDerivAt.hasMFDerivWithinAt ?_
    have hmain : ∀ {σ : ℝ → M} {s : Set ℝ}, IsOpen s → t ∈ s → IsMIntegralCurveOn σ v s →
        (∀ u ∈ s, δ u = σ u) →
        HasMFDerivAt% δ t ((1 : ℝ →L[ℝ] ℝ).smulRight (v (δ t))) := by
      intro σ s hs hts hσ hu
      rw [hu t hts]
      exact ((hσ t hts).hasMFDerivAt (hs.mem_nhds hts)).congr_of_eventuallyEq
        (eventually_of_mem (hs.mem_nhds hts) hu)
    rcases lt_or_ge t a with hta | hta
    · rcases lt_or_ge (-a) t with hta' | hta'
      · exact hmain isOpen_Ioo ⟨hta', hta⟩ hγ hδ
      · exact hmain isOpen_Ioo ⟨ht.1, by linarith⟩ h₂ fun u hu => hδ₂ u hu.2
    · exact hmain isOpen_Ioo ⟨hc.trans_le hta, ht.2⟩ h₁ fun u hu => hδ₁ u hu.1
  · rcases lt_or_ge t a with hta | hta
    · rcases lt_or_ge (-a) t with hta' | hta'
      · exact .inl ⟨hδ t ⟨hta', hta⟩, hta', hta⟩
      · exact .inr (.inr ⟨hδ₂ t (by linarith), hta'⟩)
    · exact .inr (.inl ⟨hδ₁ t (hc.trans_le hta), hta⟩)

/-- In a compact set of interior points which no integral curve leaves, every point lies on an
integral curve defined for all times. -/
theorem exists_isMIntegralCurve_of_isCompact [T2Space M] {K : Set M}
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) (hK : IsCompact K)
    (hint : ∀ x ∈ K, I.IsInteriorPoint x)
    (hinv : ∀ (γ : ℝ → M) (t₀ ε : ℝ), γ t₀ ∈ K →
      IsMIntegralCurveOn γ v (Ioo (t₀ - ε) (t₀ + ε)) →
      ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), γ t ∈ K)
    {x : M} (hx : x ∈ K) :
    ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v ∧ ∀ t, γ t ∈ K := by
  choose! U hU ε hε hγ using fun x₀ : M => fun h : x₀ ∈ K =>
    exists_uniform_isMIntegralCurveOn (hv x₀) (hint x₀ h)
  obtain ⟨s, hsK, hs⟩ := hK.elim_nhds_subcover U hU
  obtain ⟨y₀, hy₀, -⟩ : ∃ y ∈ s, x ∈ U y := by simpa using hs hx
  obtain ⟨e, he, hloc⟩ : ∃ e > 0, ∀ z ∈ K, ∀ t₀ : ℝ, ∃ δ : ℝ → M, δ t₀ = z ∧
      IsMIntegralCurveOn δ v (Ioo (t₀ - e) (t₀ + e)) ∧
      ∀ t ∈ Ioo (t₀ - e) (t₀ + e), δ t ∈ K := by
    refine ⟨s.inf' ⟨y₀, hy₀⟩ ε, (Finset.lt_inf'_iff _).2 fun y hy => hε y (hsK y hy),
      fun z hz t₀ => ?_⟩
    obtain ⟨y, hy, hzy⟩ : ∃ y ∈ s, z ∈ U y := by simpa using hs hz
    obtain ⟨δ, hδ0, hδ⟩ := hγ y (hsK y hy) z hzy
    have hcurve : IsMIntegralCurveOn (δ ∘ (· + -t₀)) v
        (Ioo (t₀ - s.inf' ⟨y₀, hy₀⟩ ε) (t₀ + s.inf' ⟨y₀, hy₀⟩ ε)) := by
      refine (hδ.comp_add (-t₀)).mono fun t ht => ?_
      have := s.inf'_le ε hy
      constructor <;> linarith [ht.1, ht.2]
    exact ⟨δ ∘ (· + -t₀), by simp [hδ0], hcurve, hinv _ t₀ _ (by simpa [hδ0] using hz) hcurve⟩
  have huniq : ∀ {γ γ' : ℝ → M} {p q t₀ : ℝ}, t₀ ∈ Ioo p q → (∀ t ∈ Ioo p q, γ t ∈ K) →
      IsMIntegralCurveOn γ v (Ioo p q) → IsMIntegralCurveOn γ' v (Ioo p q) →
      γ t₀ = γ' t₀ → EqOn γ γ' (Ioo p q) := fun ht₀ hmem h h' heq =>
    isMIntegralCurveOn_Ioo_eqOn_of_contMDiff ht₀ (fun t ht => hint _ (hmem t ht)) hv h h' heq
  have hstep : ∀ n : ℕ, ∃ γ : ℝ → M, γ 0 = x ∧
      IsMIntegralCurveOn γ v (Ioo (-((n + 2) * (e / 2))) ((n + 2) * (e / 2))) ∧
      ∀ t ∈ Ioo (-((n + 2) * (e / 2))) ((n + 2) * (e / 2)), γ t ∈ K := by
    intro n
    induction n with
    | zero =>
      obtain ⟨δ, hδ0, hδ, hδK⟩ := hloc x hx 0
      refine ⟨δ, hδ0, hδ.mono ?_, fun t ht => hδK t ?_⟩
      · intro t ht
        simp only [Nat.cast_zero, zero_add] at ht
        constructor <;> linarith [ht.1, ht.2]
      · simp only [Nat.cast_zero, zero_add] at ht
        constructor <;> linarith [ht.1, ht.2]
    | succ n ih =>
      obtain ⟨γ, hγ0, hγ1, hγK⟩ := ih
      set a := (n + 2 : ℝ) * (e / 2) with hadef
      have hea : e ≤ a := by
        rw [hadef]
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) he.le]
      set p := a - e / 2 with hp
      have hb : ((n + 1 : ℕ) + 2 : ℝ) * (e / 2) = a + e / 2 := by rw [hadef]; push_cast; ring
      obtain ⟨γ₁, h₁0, h₁, h₁K⟩ := hloc (γ p) (hγK p ⟨by linarith, by linarith⟩) p
      obtain ⟨γ₂, h₂0, h₂, h₂K⟩ := hloc (γ (-p)) (hγK (-p) ⟨by linarith, by linarith⟩) (-p)
      obtain ⟨δ, hδ, hδ0, hδt⟩ := exists_extend_isMIntegralCurveOn (γ₁ := γ₁) (γ₂ := γ₂)
        (b := a + e / 2) (c := a - e) (by linarith) hγ1 (by linarith) (by linarith)
        (h₁.mono (Ioo_subset_Ioo (by linarith) (by linarith)))
        (huniq (t₀ := p) ⟨by linarith, by linarith⟩
          (fun t ht => hγK t ⟨by linarith [ht.1], ht.2⟩)
          (hγ1.mono (Ioo_subset_Ioo (by linarith) le_rfl))
          (h₁.mono (Ioo_subset_Ioo (by linarith) (by linarith))) h₁0.symm)
        (h₂.mono (Ioo_subset_Ioo (by linarith) (by linarith)))
        (huniq (t₀ := -p) ⟨by linarith, by linarith⟩
          (fun t ht => hγK t ⟨ht.1, by linarith [ht.2]⟩)
          (hγ1.mono (Ioo_subset_Ioo le_rfl (by linarith)))
          (h₂.mono (Ioo_subset_Ioo (by linarith) (by linarith))) h₂0.symm)
      rw [hb]
      refine ⟨δ, hδ0.trans hγ0, hδ, fun t ht => ?_⟩
      rcases hδt t with ⟨h, hm⟩ | ⟨h, hm⟩ | ⟨h, hm⟩ <;> rw [h]
      · exact hγK t hm
      · exact h₁K t ⟨by linarith, by linarith [ht.2]⟩
      · exact h₂K t ⟨by linarith [ht.1], by linarith⟩
  choose Γ hΓ0 hΓ hΓK using hstep
  have hcmp : ∀ m n : ℕ, m ≤ n →
      EqOn (Γ m) (Γ n) (Ioo (-((m + 2) * (e / 2))) ((m + 2) * (e / 2))) := fun m n hmn => by
    have hle : ((m : ℝ) + 2) * (e / 2) ≤ (n + 2) * (e / 2) := by gcongr
    exact huniq (t₀ := 0) ⟨neg_lt_zero.2 (by positivity), by positivity⟩ (hΓK m) (hΓ m)
      ((hΓ n).mono (Ioo_subset_Ioo (neg_le_neg hle) hle)) ((hΓ0 m).trans (hΓ0 n).symm)
  obtain ⟨N, hN⟩ : ∃ N : ℝ → ℕ, ∀ t, |t| < (N t + 2) * (e / 2) := by
    refine ⟨fun t => ⌈|t| / (e / 2)⌉₊, fun t => ?_⟩
    have := Nat.le_ceil (|t| / (e / 2))
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  refine ⟨fun t => Γ (N t) t, hΓ0 _, fun t => ?_, fun t => hΓK _ t (abs_lt.1 (hN t))⟩
  set m := N t
  have hnear : (fun u => Γ (N u) u) =ᶠ[𝓝 t] Γ m := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.1 (hN t))] with u hu
    rcases le_total (N u) m with h | h
    · exact hcmp _ _ h (abs_lt.1 (hN u))
    · exact (hcmp _ _ h hu).symm
  show HasMFDerivAt% (fun u => Γ (N u) u) t ((1 : ℝ →L[ℝ] ℝ).smulRight (v (Γ (N t) t)))
  exact ((hΓ m t (abs_lt.1 (hN t))).hasMFDerivAt
    (isOpen_Ioo.mem_nhds (abs_lt.1 (hN t)))).congr_of_eventuallyEq hnear

/-- On a compact manifold without boundary every point lies on a global integral curve of a
continuously differentiable vector field. -/
theorem exists_isMIntegralCurve [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) (x : M) :
    ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v := by
  obtain ⟨γ, h0, h, -⟩ := exists_isMIntegralCurve_of_isCompact hv isCompact_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (fun _ _ _ _ _ _ _ => mem_univ _)
    (mem_univ x)
  exact ⟨γ, h0, h⟩

omit [CompleteSpace E] in
/-- The integral curves of a smooth vector field are smooth. -/
theorem _root_.IsMIntegralCurve.contMDiff [IsManifold I ∞ M] {γ : ℝ → M}
    (hv : CMDiff ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) (hγ : IsMIntegralCurve γ v) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := by
  intro t₀
  set x₀ := γ t₀
  set φ := extChartAt I x₀
  have hc : Continuous γ := hγ.continuous
  set O : Set ℝ := γ ⁻¹' φ.source
  have hO : IsOpen O := (isOpen_extChartAt_source x₀).preimage hc
  set V : E → E := fun p => tangentCoordChange I (φ.symm p) x₀ (φ.symm p) (v (φ.symm p))
  have hV : ContDiffOn ℝ ∞ V φ.target := by
    have h1 := (Bundle.Trivialization.contMDiffOn_section_baseSet_iff
      (trivializationAt E (TangentSpace I) x₀)).1 hv.contMDiffOn
    exact ((h1.mono (by simp)).comp (contMDiffOn_extChartAt_symm x₀)
      fun p hp => φ.map_target hp).contDiffOn
  have hder : ∀ t ∈ O, HasDerivAt (φ ∘ γ) (V (φ (γ t))) t := fun t ht => by
    have h := ((hγ.isMIntegralCurveOn univ).hasDerivWithinAt (mem_univ t) ht).hasDerivAt univ_mem
    show HasDerivAt (φ ∘ γ) (tangentCoordChange I (φ.symm (φ (γ t))) x₀ (φ.symm (φ (γ t)))
      (v (φ.symm (φ (γ t))))) t
    rw [φ.left_inv ht]
    exact h
  have hn : ∀ n : ℕ, ContDiffOn ℝ n (φ ∘ γ) O := by
    intro n
    induction n with
    | zero => exact contDiffOn_zero.2 fun t ht => (hder t ht).continuousAt.continuousWithinAt
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen hO]
      refine ⟨fun t ht => (hder t ht).differentiableAt.differentiableWithinAt,
        fun h => absurd h (by exact_mod_cast WithTop.natCast_ne_top n), ?_⟩
      refine ((hV.of_le (mod_cast le_top)).comp ih fun t ht => φ.map_source ht).congr fun t ht => ?_
      exact (hder t ht).deriv
  have hinf : ContDiffOn ℝ ∞ (φ ∘ γ) O := contDiffOn_infty.2 hn
  refine contMDiffAt_iff.2 ⟨hc.continuousAt, ?_⟩
  simpa [φ, x₀, Function.comp_def, chartAt_self_eq] using
    (hinf.contDiffAt (hO.mem_nhds (mem_extChartAt_source x₀))).contDiffWithinAt (s := univ)

end Canon
