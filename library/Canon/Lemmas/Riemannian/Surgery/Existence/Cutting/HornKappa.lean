/-
Kappa solutions at horn points.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.Cutting.HornAssembly
import Canon.Lemmas.Riemannian.Surgery.Existence.Cutting.HornData
import Canon.Lemmas.Riemannian.Surgery.Existence.Cutting.HornOld
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.BaseDistance
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.Distance
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.Extend
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.LimitKappa
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.SliceDistance

/-!
# Kappa solutions at horn points

For fixed constants and a small quality `δ` of the surgery necks, a subsequence of the solutions
rescaled by `h⁻²` at horn points tends to the last slice of a kappa solution.  No point near the
horn points was made a short time before the end, nor a short time before a time back to which the
curvature near them is bounded; so the backward induction runs on a window of fixed length.

* `Riemannian.Surgery.exists_forall_window_not_isNewAt`: old points at the last time.
* `Riemannian.Surgery.exists_horn_kappa_limit`: the limit at `C ≥ 1`.
* `Riemannian.Surgery.exists_necks_at_horns`: necks at the scale of the surgery.

Route: `exists_isKappaSolution_limit`, with the start from `exists_subseq_isBoundedBack_zero`,
the step from `exists_isBoundedBack_extend_of_window` and the bound in slices from
`exists_scal_le_on_slices`.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)
open Global (scal)
open KappaSolutions (IsKappaSolution)

universe u

/-- Where `R` is bounded at bounded distance from the base points, exclusion of new points on
connected sets of bounded curvature about them excludes them on balls. -/
theorem exists_forall_window_not_isNewAt {S : ℕ → Stage.{u}} {H : ∀ k, History (S k)}
    {x : ∀ k, (S k).space.carrier} {Q : ℕ → ℝ}
    (hold : ∃ η > (0 : ℝ), ∀ A K : ℝ, ∀ᶠ k in atTop, ∀ U : Set (S k).space.carrier,
      IsPreconnected U → x k ∈ U → U ⊆ ball ((S k).metric (S k).finish) (x k) (A / √(Q k)) →
      (∀ v ∈ U, scal ((S k).metric (S k).finish) v ≤ K * Q k) →
      ∀ w ∈ U, ∀ s ∈ Ioc ((S k).finish - η / Q k) (S k).finish,
        (H k).ScalLEBack s (fun _ => K * Q k) w → ¬ (H k).IsNewAt s w)
    (hQ : ∀ k, 0 < Q k)
    (hdist : ∀ A : ℝ, ∃ K, ∀ᶠ k in atTop,
      ∀ w ∈ ball ((S k).metric (S k).finish) (x k) (A / √(Q k)),
        scal ((S k).metric (S k).finish) w ≤ K * Q k) :
    ∃ η > (0 : ℝ), ∀ A K : ℝ, ∀ᶠ k in atTop,
      ∀ w ∈ ball ((S k).metric (S k).finish) (x k) (A / √(Q k)),
      ∀ s ∈ Ioc ((S k).finish - η / Q k) (S k).finish,
        (H k).ScalLEBack s (fun _ => K * Q k) w → ¬ (H k).IsNewAt s w := by
  obtain ⟨η, hη, hold⟩ := hold
  refine ⟨η, hη, fun A K => ?_⟩
  obtain ⟨K₀, hK₀⟩ := hdist A
  filter_upwards [hK₀, hold A (max K K₀)] with k hk ho w hw s hs hback
  have hA : 0 < A / √(Q k) := lt_of_not_ge fun hA =>
    not_lt_bot (hw.trans_le (ENNReal.ofReal_of_nonpos hA).le)
  exact ho _ (isPreconnected_ball _ _ _) (mem_ball_self _ _ hA) subset_rfl
    (fun v hv => (hk v hv).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hQ k).le)) w hw s
    hs (hback.mono fun _ _ => mul_le_mul_of_nonneg_right (le_max_left _ _) (hQ k).le)

/-- **The limit at horn points.** For `C ≥ 1` and small `δ` a
subsequence of the solutions rescaled by `h⁻²` at horn points tends to the last slice of a kappa
solution. -/
theorem exists_horn_kappa_limit :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ C ≥ (1 : ℝ), ∀ r > (0 : ℝ), ∃ δ₀ > (0 : ℝ),
      ∀ κ > (0 : ℝ), ∀ (P : ℕ → SurgeryParams) (S : ℕ → Stage.{u}) (H : ∀ k, History (S k))
        (x : ∀ k, (S k).space.carrier),
        (∀ k, (H k).IsBubblingOff (P k)) →
        (∀ k, (P k).ε = ε ∧ (P k).C = C ∧ (P k).r = r ∧ 0 < (P k).δ ∧ (P k).δ ≤ δ₀ ∧
          0 < (P k).h) →
        (∀ k b, (H k).CanonicalBefore (P k) b) → (∀ k, (H k).IsNoncollapsed κ 1) →
        Tendsto (fun k => (P k).h) atTop (𝓝 0) →
        Tendsto (fun k => (P k).Θ * (P k).h ^ 2) atTop atTop →
        Tendsto (fun k => ((P k).h ^ 2)⁻¹ * (S k).finish) atTop atTop →
        (∀ k, scal ((S k).metric (S k).finish) (x k) = ((P k).h ^ 2)⁻¹) →
        (∀ k, IsBetween ((S k).metric (S k).finish) (2 * (r ^ 2)⁻¹) ((P k).Θ / 2)
          ((P k).h ^ 2)⁻¹ (x k)) →
        ∃ (φ : ℕ → ℕ) (X : Type) (_ : MetricSpace X) (_ : ChartedSpace (Space 3) X)
          (_ : IsManifold (𝓡 3) ∞ X) (_ : MeasurableSpace X) (_ : BorelSpace X)
          (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
            (fun y : X => TangentSpace (𝓡 3) y))
          (p : X) (F : ∀ i, X → (S (φ i)).space.carrier),
          StrictMono φ ∧ ProperSpace X ∧ ConnectedSpace X ∧ IsKappaSolution κ g ∧
          (letI : RiemannianBundle (fun y : X => TangentSpace (𝓡 3) y) :=
              ⟨(g 0).toRiemannianMetric⟩
            ∀ a b : X, Manifold.riemannianEDist (𝓡 3) a b = ENNReal.ofReal (dist a b)) ∧
          IsPointedLimit atTop
            (fun i => scaleMetric ((S (φ i)).metric (S (φ i)).finish) ((P (φ i)).h ^ 2)⁻¹)
            (fun i => x (φ i)) (g 0) p F ∧ scal (g 0) p = 1 := by
  obtain ⟨e₀, he₀, B₁, -, η₀, hη₀, hfinish⟩ := exists_not_isNewAt_of_horn.{u}
  obtain ⟨e₁, he₁, η₁, hη₁, hearlier⟩ := exists_not_isNewAt_of_isBoundedBack.{u}
  obtain ⟨e₂, he₂, hnear⟩ := exists_eventually_scal_le_of_no_new_points.{u}
  obtain ⟨e₃, he₃, hstart⟩ := exists_subseq_isBoundedBack_zero.{u}
  obtain ⟨e₄, he₄, hlimit⟩ := exists_isKappaSolution_limit.{u}
  obtain ⟨e₅, he₅, hdist₀⟩ := exists_eventually_scal_le_near_of_no_new_points.{u}
  obtain ⟨e₆, he₆, hdist⟩ := exists_scal_le_on_slices.{u}
  refine ⟨min (min (min e₀ e₁) (min e₂ e₃)) (min e₄ (min e₅ e₆)),
    lt_min (lt_min (lt_min he₀ he₁) (lt_min he₂ he₃)) (lt_min he₄ (lt_min he₅ he₆)),
    fun ε ⟨hε0, hε⟩ C hC r hr => ?_⟩
  simp only [le_min_iff] at hε
  obtain ⟨d₀, hd₀, hfinish⟩ := hfinish ε ⟨hε0, hε.1.1.1⟩ C hC r hr
  obtain ⟨d₁, hd₁, hearlier⟩ := hearlier ε ⟨hε0, hε.1.1.2⟩ C hC r hr
  refine ⟨min d₀ d₁, lt_min hd₀ hd₁,
    fun κ hκ P S H x hH hP hcn hnc h0 hΘ htime hx hbet => ?_⟩
  have hh : ∀ k, 0 < (P k).h := fun k => (hP k).2.2.2.2.2
  have hpar : ∀ k, (P k).ε = ε ∧ (P k).C = C ∧ (P k).r = r := fun k =>
    ⟨(hP k).1, (hP k).2.1, (hP k).2.2.1⟩
  set Q : ℕ → ℝ := fun k => ((P k).h ^ 2)⁻¹ with hQdef
  have hQ0 : ∀ k, 0 < Q k := fun k => inv_pos.2 (pow_pos (hh k) 2)
  have hQ : Tendsto Q atTop atTop := tendsto_inv_sq_atTop hh h0
  have hQh : ∀ k (a : ℝ), a / √(Q k) = a * (P k).h ∧ a / Q k = a * (P k).h ^ 2 := fun k a => by
    simp only [hQdef, Real.sqrt_inv, Real.sqrt_sq (hh k).le, div_inv_eq_mul, and_self]
  have hcan := eventually_forallTimes_isCanonicalAt hpar hcn hQ
  have hrate := eventually_valueBack_rate hH hpar hcn hQ
  have hvol := eventually_forallTimes_isNoncollapsedAt hnc hQ
  have hcan₀ : ∀ A : ℝ, 0 < A → ∀ᶠ k in atTop,
      ∀ z ∈ ball ((S k).metric (S k).finish) (x k) (A / √(Q k)),
        4 * Q k ≤ scal ((S k).metric (S k).finish) z →
          IsCanonicalAt ((S k).metric (S k).finish) ε C z :=
    fun A _ => hcan.mono fun k hk z _ => hk.last (right_mem_Icc.2 (S k).start_lt_finish.le) z
  have hcanw : ∀ A : ℝ, 0 < A → ∀ B : ℝ, 0 < B → ∀ᶠ k in atTop,
      ∀ w ∈ ball ((S k).metric (S k).finish) (x k) (A / √(Q k)), ∀ s,
      (S k).finish - A / Q k ≤ s → s ≤ (S k).finish →
      (H k).ScalLEBack s (fun _ => B * Q k) w →
      (H k).ForallBack (fun S' t y => S'.start < t → ∀ z ∈ ball (S'.metric t) y (A / √(Q k)),
        4 * Q k ≤ scal (S'.metric t) z → IsCanonicalAt (S'.metric t) ε C z) s w :=
    fun A _ B _ => hcan.mono fun k hk w _ s _ _ _ =>
      hk.forallBack (fun _ _ h _ _ z _ => h z) w
  have hcanback : ∀ A : ℝ, 0 < A → ∀ B : ℝ, 0 < B → ∀ᶠ k in atTop, ∀ s,
      (S k).finish - A / Q k ≤ s → s ≤ (S k).finish →
      (H k).ScalLEBack s (fun _ => B * Q k) (x k) →
      (H k).ForallBack (fun S' t y => S'.start < t → ∀ z ∈ ball (S'.metric t) y (A / √(Q k)),
        4 * Q k ≤ scal (S'.metric t) z → IsCanonicalAt (S'.metric t) ε C z) s (x k) :=
    fun A hA B hB => (hcanw A hA B hB).mono fun k hk =>
      hk (x k) (mem_ball_self _ _ (div_pos hA (Real.sqrt_pos.2 (hQ0 k))))
  -- no new points near the horn points shortly before the end
  have hdelta : ∀ k, (P k).ε = ε ∧ (P k).C = C ∧ (P k).r = r ∧ 0 < (P k).δ ∧ (P k).δ ≤ d₀ ∧
      0 < (P k).h := fun k => by
    obtain ⟨a, b, c, d, e, f⟩ := hP k
    exact ⟨a, b, c, d, e.trans (min_le_left _ _), f⟩
  obtain ⟨hold, -⟩ := hfinish P S H x hH hdelta hcn h0 hΘ hx hbet
  have hold' : ∃ η > (0 : ℝ), ∀ A K : ℝ, ∀ᶠ k in atTop, ∀ U : Set (S k).space.carrier,
      IsPreconnected U → x k ∈ U → U ⊆ ball ((S k).metric (S k).finish) (x k) (A / √(Q k)) →
      (∀ v ∈ U, scal ((S k).metric (S k).finish) v ≤ K * Q k) →
      ∀ w ∈ U, ∀ s ∈ Ioc ((S k).finish - η / Q k) (S k).finish,
        (H k).ScalLEBack s (fun _ => K * Q k) w → ¬ (H k).IsNewAt s w := by
    refine ⟨η₀, hη₀, fun A K => (hold A K).mono fun k hk U hU hxU hUA hUK w hw s hs _ => ?_⟩
    rw [(hQh k A).1] at hUA
    rw [(hQh k η₀).2] at hs
    exact hk U hU hxU hUA hUK w hw s hs
  have hbounded := hnear ε C hε0 hε.1.2.1 hC hH hQ0 htime
    ⟨1, Eventually.of_forall fun k => ((hx k).trans (one_mul (Q k)).symm).le⟩ hcan₀ hcanback hold'
  have hwindow := exists_forall_window_not_isNewAt hold' hQ0 hbounded
  -- nor shortly before a time back to which the curvature near them is bounded
  have hnew : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ T, 0 ≤ T → IsBoundedBack H x Q φ T →
      ∀ A K : ℝ, ∀ᶠ k in atTop,
        ∀ w ∈ ball ((S (φ k)).metric (S (φ k)).finish) (x (φ k)) (A / √(Q (φ k))),
        ∀ u ∈ Ioc ((S (φ k)).finish - (T + η₁) / Q (φ k)) ((S (φ k)).finish - T / Q (φ k)),
          (H (φ k)).ScalLEBack u (fun _ => K * Q (φ k)) w → ¬ (H (φ k)).IsNewAt u w :=
    hearlier κ hκ P S H x hH (fun k => by
      obtain ⟨a, b, c, d, e, f⟩ := hP k
      exact ⟨a, b, c, d, e.trans (min_le_right _ _), f⟩) hcn hnc h0 hΘ htime hx hbet
  have hrate' : ∀ A K T : ℝ, ∀ᶠ k in atTop,
      ∀ w ∈ ball ((S k).metric (S k).finish) (x k) (A / √(Q k)),
      ∀ u ∈ Ioo ((S k).finish - T / Q k) (S k).finish,
        (H k).ScalLEBack u (fun _ => K * Q k) w →
        (H k).valueBack (fun S' u z => S'.start < u → 4 * Q k ≤ scal (S'.metric u) z →
          |Global.lap (S'.metric u) (scal (S'.metric u)) z +
            2 * Global.ricNormSq (S'.metric u) z| ≤ C * scal (S'.metric u) z ^ 2) u w :=
    fun _ _ _ => hrate.mono fun k hk w _ u hu hg => hk u hu.2.le w hg.isUnscathed
  -- the start of the induction and the bound in slices
  choose K₀ hK₀ using hdist₀ ε C hε0 hε.2.2.1 hC hH hQ0 htime hcan₀ hcanw hwindow
  choose K hK using hdist ε C hε0 hε.2.2.2 hC (P := P) hQ0 htime hcanw η₁ hη₁ hnew
  have hbase := hstart ε hε.1.2.2 C (zero_le_one.trans hC) hH hQ0 htime hκ hx
    (fun A _ => (hvol A).mono fun k hk z _ =>
      hk.last (right_mem_Icc.2 (S k).start_lt_finish.le) z)
    hcan₀ hrate' hwindow (K := fun B A => K₀ A B) hK₀
  exact hlimit ε hε.2.1 C hH hQ0 htime hκ hx
    (fun A _ B _ => (hvol A).mono fun k hk s _ _ _ =>
      hk.forallBack (fun _ _ h _ z _ => h z) (x k))
    hcanback (K := fun B A => K A B) hK hbase
    (exists_isBoundedBack_extend_of_window hH hQ0 htime (zero_le_one.trans hC) hrate' hη₁ hnew)

/-- **Necks at the scale of the surgery.**  For small `h` and a large ratio of `Θ` and `h⁻²` the
horn points are centres of necks of any quality asked. -/
theorem exists_necks_at_horns :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ κ > (0 : ℝ), ∀ C > (0 : ℝ),
      ∃ r₀ > (0 : ℝ), ∀ r ∈ Ioc 0 r₀,
      ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∀ δ₁ > (0 : ℝ), ∃ D > (0 : ℝ), ∃ h₀ > (0 : ℝ),
      ∀ P : SurgeryParams, P.ε = ε → P.C = C → P.r = r → P.δ = δ → 0 < P.h → P.h ≤ h₀ →
        D * (P.h ^ 2)⁻¹ ≤ P.Θ →
      ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff P → (∀ b, H.CanonicalBefore P b) →
        H.IsNoncollapsed κ 1 →
        S.finish < P.T → (∃ x, scal (S.metric S.finish) x = P.Θ) →
        ∀ x z (Y : Set S.space.carrier), scal (S.metric S.finish) x = (P.h ^ 2)⁻¹ →
          scal (S.metric S.finish) z ≤ 2 * (P.r ^ 2)⁻¹ →
          x ∈ closure (connectedComponentIn
            {y | scal (S.metric S.finish) y < (P.h ^ 2)⁻¹} z) → IsPreconnected Y →
          (∀ z', scal (S.metric S.finish) z' ≤ 2 * (P.r ^ 2)⁻¹ → Disjoint (closure
            (connectedComponentIn {y | scal (S.metric S.finish) y < (P.h ^ 2)⁻¹} z')) Y) →
          (∃ y ∈ Y, P.Θ / 2 ≤ scal (S.metric S.finish) y) → x ∈ closure Y →
          ∃ Q φ, IsNeck (S.metric S.finish) δ₁ Q φ ∧ ∃ y : Space 3, ‖y‖ = 1 ∧ φ y = x := by
  obtain ⟨ε₀, hε₀, hkappa⟩ := exists_horn_kappa_limit
  refine exists_necks_of_horn_limits ⟨ε₀, hε₀, fun ε hε κ hκ C _ =>
    ⟨1, one_pos, fun r hr => ?_⟩⟩
  obtain ⟨δ₀, hδ₀, hkappa⟩ := hkappa ε hε (max C 1) (le_max_right _ _) r hr.1
  refine ⟨δ₀, hδ₀, fun δ hδ P S H x hH hP hcn hnc h0 hΘ htime hx hbet => ?_⟩
  obtain ⟨φ, X, _, _, _, _, _, g, p, F, hφ, _, _, hg, hd, hF, -⟩ := hkappa κ hκ
    (fun k => { P k with C := max C 1 }) S H x (fun k => (hH k).with_C _)
    (fun k => by
      obtain ⟨a, -, c, d, e⟩ := hP k
      exact ⟨a, rfl, c, by rw [d]; exact hδ.1, by rw [d]; exact hδ.2, e⟩)
    (fun k b => (hcn k b).with_C (by rw [(hP k).2.2.1]; exact hr.1)
      (by rw [(hP k).2.1]; exact le_max_left _ _))
    hnc h0 hΘ htime hx hbet
  exact ⟨φ, X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, g, p, F, κ, hφ, hg, hd, hF⟩


end Riemannian.Surgery

end
