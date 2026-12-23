/-
One step of surgery.
-/
import Canon.Lemmas.Riemannian.Global.LocalIsometry
import Canon.Lemmas.Riemannian.Surgery.Existence.Step.CapBounds
import Canon.Lemmas.Riemannian.Surgery.Existence.Step.Components
import Canon.Lemmas.Riemannian.Surgery.Existence.Step.Volume

/-!
# One step of surgery

Let necks of small quality cut a manifold in a part to keep and a part to discard, with scalar
curvature at most half of the threshold on the part kept. The part kept, completed by standard
caps, carries a metric that is pinched at the same time, keeps the non-positive lower bounds of
the scalar curvature and makes a surgery in the sense of `Riemannian.Surgery.IsSurgery`.

* `Riemannian.Surgery.exists_surgery_step`.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter Metric
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian.Surgery

open Coord (Space)
open Global (scal)
open HamiltonIvey (IsPinched IsPinchedIn)

universe u

variable {M B : Type u} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace B] [ChartedSpace (Space 3) B] [IsManifold (𝓡 3) ∞ B]
  {gB : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : B => TangentSpace (𝓡 3) x)}
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}

/-- Scalar curvature and pinching in a parametrisation with a known pullback. -/
theorem scal_eq_and_isPinchedIn_of_pullback_eqOn {ψ : Space 3 → B} {U : Set (Space 3)}
    {G : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} (hU : IsOpen U)
    (hψ : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ ψ U) (heq : EqOn (pullback gB ψ) G U)
    (hG : IsMetricOn G U) {z : Space 3} (hz : z ∈ U) :
    scal gB (ψ z) = Coord.scal G z ∧ ∀ t : ℝ, 0 ≤ t → IsPinchedIn G z t →
      IsPinchedIn (chartMetric gB.inner (chartAt (Space 3) (ψ z)))
        (chartAt (Space 3) (ψ z) (ψ z)) t := by
  have he := chart_mem_atlas (Space 3) (ψ z)
  have hs := mem_chart_source (Space 3) (ψ z)
  obtain ⟨hτ, hp⟩ := pullsBackNear_pullback_of_contMDiffOn gB hU
    (fun x hx => (hψ ⟨x, hx⟩).contMDiffAt.contMDiffWithinAt) hz he hs
  have hp' : PullsBackNear G (chartMetric gB.inner (chartAt (Space 3) (ψ z)))
      (chartAt (Space 3) (ψ z) ∘ ψ) z :=
    (hp.and (hU.mem_nhds hz)).mono fun y hy u v => (heq hy.2) ▸ hy.1 u v
  have hτ3 := hτ.of_le (WithTop.coe_le_coe.2 le_top : ((3 : ℕ∞) : WithTop ℕ∞) ≤ ∞)
  refine ⟨?_, fun t ht h => (HamiltonIvey.isPinchedIn_pullsBack_iff hG
    (isMetricOn_chartMetric gB he) hz ((chartAt (Space 3) (ψ z)).map_source hs) hτ3 hp' ht).1 h⟩
  rw [Global.scal_eq gB he hs]
  exact (Coord.scal_pullback hG (isMetricOn_chartMetric gB he) hz
    ((chartAt (Space 3) (ψ z)).map_source hs) hτ3 hp').symm

/-- An isometry between open sets keeps pinching at a point. -/
theorem isPinchedIn_chartMetric_of_isometry {Φ : OpenPartialHomeomorph B M}
    (hΦ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ Φ.source)
    (hiso : ∀ x ∈ Φ.source, ∀ v w, g.inner (Φ x) (mfderiv (𝓡 3) (𝓡 3) Φ x v)
      (mfderiv (𝓡 3) (𝓡 3) Φ x w) = gB.inner x v w) {x : B} (hx : x ∈ Φ.source) {t : ℝ}
    (ht : 0 ≤ t) (h : IsPinched g t) :
    IsPinchedIn (chartMetric gB.inner (chartAt (Space 3) x)) (chartAt (Space 3) x x) t := by
  obtain ⟨h1, h2, h3⟩ := Global.localIsometry_chart_data hΦ hiso hx
  have hs := mem_chart_source (Space 3) (Φ x)
  have he := chart_mem_atlas (Space 3) (Φ x)
  refine (HamiltonIvey.isPinchedIn_pullsBack_iff
    (isMetricOn_chartMetric gB (chart_mem_atlas _ x)) (isMetricOn_chartMetric g he)
    ((chartAt (Space 3) x).map_source (mem_chart_source _ x)) ?_
    (h2.of_le (WithTop.coe_le_coe.2 le_top)) h3 ht).2 ?_
  · exact h1 ▸ (chartAt (Space 3) (Φ x)).map_source hs
  · exact h1 ▸ h.isPinchedIn he hs

/-- **One step of surgery.** There are radii of gluing `a < b`, a constant `D` and, for each
quality `δ`, a quality `δ₀` of necks such that the following holds. Let `δ'`-necks, `δ' ≤ δ₀`, of
scales within the factor `4/3` of `h⁻²` and with disjoint shells cut a closed manifold with a
pinched metric at time `τ` into the part `K`, with `R ≤ Θ/2`, and the part `D`. Then there are a
closed manifold `B` which completes `K` by caps, one that completes `D`, and a metric on `B`, given by the formula of the
surgered neck in each cap and isometric to the old one elsewhere, that is pinched and keeps the
non-positive lower bounds of `R`; if `K` is not empty, each of its components reaches `R ≤ 2 r⁻²`
and `Θ` is attained, it makes a surgery with every flow that starts from it. -/
theorem exists_surgery_step :
    ∃ a b D : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ ∀ δ : ℝ, 0 < δ →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ δ ∧ ∀ (P : SurgeryParams) (A : Stage.{u}) {ι : Type} [Finite ι]
        (δ' : ℝ) (Q : ι → ℝ) (φ : ι → Space 3 → A.space.carrier) (K K' : Set A.space.carrier),
        P.δ = δ → 0 < P.h → 0 ≤ A.finish → IsPinched (A.metric A.finish) A.finish →
        D * (P.h ^ 2)⁻¹ ≤ P.Θ → 0 < δ' → δ' ≤ δ₀ →
        (∀ i, IsNeck (A.metric A.finish) δ' (Q i) (φ i) ∧ 3 / 4 * (P.h ^ 2)⁻¹ ≤ Q i ∧
          Q i ≤ 4 / 3 * (P.h ^ 2)⁻¹) →
        InjOn (fun p : ι × Space 3 => φ p.1 p.2) (univ ×ˢ shell 3 δ'⁻¹) →
        IsOpen K → IsOpen K' → Disjoint K K' → K ∪ K' = (⋃ i, φ i '' sphere 0 1)ᶜ →
        (∀ i, ∀ z ∈ shell 3 δ'⁻¹, (1 < ‖z‖ → φ i z ∈ K) ∧ (‖z‖ < 1 → φ i z ∈ K')) →
        (∀ x ∈ K, scal (A.metric A.finish) x ≤ P.Θ / 2) →
        ∃ (B : ClosedThree.{u}) (j : B.carrier → A.space.carrier)
          (ψ : ι → Space 3 → B.carrier) (gB : B.Metric),
          IsCapped (Real.exp δ'⁻¹) φ K j ψ ∧
          (∃ (B' : ClosedThree.{u}) (j' : B'.carrier → A.space.carrier)
            (ψ' : ι → Space 3 → B'.carrier), IsCapped (Real.exp δ'⁻¹)
              (fun i x => φ i (EuclideanGeometry.inversion 0 1 x)) K' j' ψ') ∧
          (∀ x ∉ ⋃ i, ψ i '' closedBall 0 1, ∀ v w, (A.metric A.finish).inner (j x)
            (mfderiv (𝓡 3) (𝓡 3) j x v) (mfderiv (𝓡 3) (𝓡 3) j x w) = gB.inner x v w) ∧
          (∀ i, ∀ z ∈ Metric.ball (0 : Space 3) (Real.exp δ'⁻¹), pullback gB (ψ i) z =
            surgeredNeck (A.metric A.finish) a b (Q i) (φ i) z) ∧
          IsPinched gB A.finish ∧
          (∀ κ ≤ 0, (∀ x, κ ≤ scal (A.metric A.finish) x) → ∀ x, κ ≤ scal gB x) ∧
          (∀ x, scal gB x ≤ P.Θ / 2) ∧
          (K.Nonempty → (∃ x, scal (A.metric A.finish) x = P.Θ) →
            (∀ p ∈ K, ∃ q ∈ connectedComponentIn K p,
              scal (A.metric A.finish) q ≤ 2 * (P.r ^ 2)⁻¹) →
            ∃ old : OpenPartialHomeomorph B.carrier A.space.carrier,
              old.source = (⋃ i, ψ i '' closedBall 0 1)ᶜ ∧ ⇑old = j ∧
              ∀ (T : ℝ) (G : ℝ → B.Metric) (hG : IsRicciFlowOn G (Icc A.finish T)),
                G A.finish = gB → IsSurgery P A ⟨B, A.finish, T, G, hG⟩ old) := by
  obtain ⟨a, b, C, ha, hab, hb, hC, hcap⟩ := exists_cap_bounds.{u}
  refine ⟨a, b, 3 * C, ha, hab, hb, fun δ hδ => ?_⟩
  obtain ⟨δc, hδc, hδcδ, hδc2, hlen, hcap⟩ := hcap δ hδ
  obtain ⟨δv, hδv, hvol⟩ := IsCapped.exists_volumeMeasure_add_le ha hab
  refine ⟨min δc δv, lt_min hδc hδv, (min_le_left _ _).trans hδcδ, ?_⟩
  intro P A ι _ δ' Q φ K K' hPδ hh hτ hpin hΘ hδ' hle₀ hneck hinj hK hK' hdisj hun hhalves hKscal
  subst hPδ
  have hle : δ' ≤ δc := hle₀.trans (min_le_left _ _)
  set gA := A.metric A.finish
  have hδ'2 : δ' < 2 := hle.trans_lt hδc2
  have hinv : P.δ⁻¹ ≤ δ'⁻¹ := inv_anti₀ hδ' (hle.trans hδcδ)
  set R := Real.exp δ'⁻¹
  have hR : 1 < R := Real.one_lt_exp_iff.2 (inv_pos.2 hδ')
  obtain ⟨B, B', j, ψ, j', ψ', hB, hB'⟩ := exists_postManifold A.space (inv_pos.2 hδ')
    (fun i => (hneck i).1.isLocalDiffeomorphOn hδ'2) hinj hK hK' hdisj hun
    (fun i z hz => (hhalves i z hz).1) (fun i z hz => (hhalves i z hz).2)
  have hlen := hlen δ' hδ' hle
  obtain ⟨gB, hiso, hcapB⟩ := hB.exists_metric (g := gA) (fun i => (hneck i).1) hδ' hδ'2 ha hab
    hb.le hlen
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hball : ∀ {z : Space 3}, ‖z‖ ≤ 1 → z ∈ Metric.ball (0 : Space 3) R := fun h =>
    mem_ball_zero_iff.2 (h.trans_lt hR)
  -- in a cap
  have hcapx : ∀ i (z : Space 3), ‖z‖ ≤ 1 → 0 ≤ scal gB (ψ i z) ∧
      scal gB (ψ i z) ≤ P.Θ / 2 ∧
      IsPinchedIn (chartMetric gB.inner (chartAt (Space 3) (ψ i z)))
        (chartAt (Space 3) (ψ i z) (ψ i z)) A.finish := fun i z hz => by
    obtain ⟨h1, h2⟩ := scal_eq_and_isPinchedIn_of_pullback_eqOn Metric.isOpen_ball
      (hB.isLocalDiffeomorphOn_cap i) (hcapB i)
      (isMetricOn_surgeredNeck (hneck i).1 hδ'2 ha hab hlen) (hball hz)
    obtain ⟨k0, k1, k2⟩ := (hcap hle (hneck i).1).2 z hz
    refine ⟨h1 ▸ k0, h1 ▸ ?_, h2 _ hτ (k2 _ hτ hpin)⟩
    refine k1.trans ((mul_le_mul_of_nonneg_left (hneck i).2.2 hC0).trans ?_)
    have : 0 ≤ C * (P.h ^ 2)⁻¹ := by positivity
    linarith
  -- away from the caps
  have hold : ∀ x ∉ ⋃ i, ψ i '' closedBall 0 1, scal gB x = scal gA (j x) ∧ j x ∈ K ∧
      IsPinchedIn (chartMetric gB.inner (chartAt (Space 3) x)) (chartAt (Space 3) x x)
        A.finish := fun x hx => by
    have : Nonempty B.carrier := ⟨x⟩
    obtain ⟨old, hs, -, he, hc, -, -⟩ := hB.exists_old hR
    have hiso' : ∀ y ∈ old.source, ∀ v w, gA.inner (old y) (mfderiv (𝓡 3) (𝓡 3) old y v)
        (mfderiv (𝓡 3) (𝓡 3) old y w) = gB.inner y v w := fun y hy => by
      rw [he]
      exact hiso y (by rw [hs] at hy; exact hy)
    have hx' : x ∈ old.source := hs ▸ hx
    refine ⟨(Global.scal_comp_eq hc hiso' hx').trans (congrArg _ (congrFun he x)),
      hB.image_eq ▸ mem_image_of_mem j hx, ?_⟩
    exact isPinchedIn_chartMetric_of_isometry hc hiso' hx' hτ hpin
  have hcases : ∀ x : B.carrier, x ∉ ⋃ i, ψ i '' closedBall 0 1 ∨
      ∃ i z, ‖z‖ ≤ 1 ∧ ψ i z = x := fun x => by
    by_cases h : x ∈ ⋃ i, ψ i '' closedBall 0 1
    · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 h
      exact .inr ⟨i, z, mem_closedBall_zero_iff.1 hz, rfl⟩
    · exact .inl h
  have hhalf : ∀ x, scal gB x ≤ P.Θ / 2 := fun x => by
    rcases hcases x with h | ⟨i, z, hz, rfl⟩
    · rw [(hold x h).1]
      exact hKscal _ (hold x h).2.1
    · exact (hcapx i z hz).2.1
  refine ⟨B, j, ψ, gB, hB, ⟨B', j', ψ', hB'⟩, hiso, hcapB, HamiltonIvey.isPinched_of_chart fun x => ?_,
    fun κ hκ hlow x => ?_, hhalf, fun hKne hΘx hreach => ?_⟩
  · refine ⟨_, chart_mem_atlas _ x, mem_chart_source _ x, ?_⟩
    rcases hcases x with h | ⟨i, z, hz, rfl⟩
    exacts [(hold x h).2.2, (hcapx i z hz).2.2]
  · rcases hcases x with h | ⟨i, z, hz, rfl⟩
    exacts [(hold x h).1 ▸ hlow _, hκ.trans (hcapx i z hz).1]
  · obtain ⟨y, hy⟩ := hKne
    rw [← hB.image_eq] at hy
    obtain ⟨x₀, -, -⟩ := hy
    have : Nonempty B.carrier := ⟨x₀⟩
    obtain ⟨old, hs, -, he, hc, hc', hap⟩ := hB.exists_old hR
    refine ⟨old, hs, he, fun T G hG hG0 => ?_⟩
    have hball' : Metric.ball (0 : Space 3) (Real.exp P.δ⁻¹) ⊆ Metric.ball 0 R :=
      Metric.ball_subset_ball (Real.exp_le_exp.2 hinv)
    refine { time_eq := rfl, exists_scal_eq := hΘx, scal_le_half := (by show ∀ x, scal (G A.finish) x ≤ P.Θ / 2; rw [hG0]; exact hhalf),
             contMDiffOn_old := hc, contMDiffOn_old_symm := hc', isometry := ?_,
             exists_cap := ?_, exists_scal_le := ?_, volume_le := ?_ }
    · show ∀ y ∈ old.source, ∀ v w, gA.inner (old y) _ _ = (G A.finish).inner y v w
      rw [hG0, he]
      exact fun y hy => hiso y (by rw [hs] at hy; exact hy)
    · intro x hx
      show ∃ Q ψ φ, _ ∧ _ ∧ IsSurgeryCap (G A.finish) P.δ Q ψ ∧ _ ∧ _ ∧ IsNeck gA P.δ Q φ ∧ _
      rw [hG0]
      rw [hs, notMem_compl_iff] at hx
      obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
      obtain ⟨hN, hQ1, hQ2⟩ := hneck i
      have hh2 : 0 < (P.h ^ 2)⁻¹ := by positivity
      refine ⟨Q i, ψ i, φ i, by linarith, by linarith, ⟨?_, ?_, fun k hk z hz => ?_⟩, hxi, ?_,
        hN.mono (hle.trans hδcδ), fun z hz hz1 => hap i z hz1 ?_⟩
      · exact fun z hz =>
          (hB.isLocalDiffeomorphOn_cap i ⟨z, hball' hz⟩).contMDiffAt.contMDiffWithinAt
      · exact fun z hz w hw hzw => (Prod.mk.inj (hB.injOn_cap (x₁ := (i, z)) (x₂ := (i, w))
          ⟨trivial, hball' hz⟩ ⟨trivial, hball' hw⟩ hzw)).2
      · have hev : (fun y => Q i • pullback gB (ψ i) y - StandardCap.capCoord y) =ᶠ[𝓝 z]
            fun y => Q i • surgeredNeck gA a b (Q i) (φ i) y - StandardCap.capCoord y :=
          eventually_of_mem (Metric.isOpen_ball.mem_nhds (hball' hz)) fun y hy => by
            simp only [hcapB i y hy]
        rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
        exact (hcap hle hN).1 k hk z hz
      · rw [hs, disjoint_compl_right_iff_subset]
        exact (image_mono Metric.ball_subset_closedBall).trans
          (subset_iUnion (fun i => ψ i '' closedBall (0 : Space 3) 1) i)
      · exact hz.2.trans_le (Real.exp_le_exp.2 hinv)
    · show ∀ x, ∃ y ∈ connectedComponent x, scal (G A.finish) y ≤ 2 * (P.r ^ 2)⁻¹
      rw [hG0]
      intro x
      obtain ⟨p, hp, hcomp⟩ := hB.exists_forall_mem_connectedComponent hR x
      obtain ⟨q, hq, hqr⟩ := hreach p hp
      obtain ⟨y, hyx, hyc, hyq⟩ := hcomp q hq
      refine ⟨y, hyx, ?_⟩
      rw [(hold y hyc).1, hyq]
      exact hqr
    · intro _ _ _ _
      show (Riemannian.volumeMeasure (G A.finish)).real univ ≤
        (Riemannian.volumeMeasure gA).real univ
      rw [hG0]
      have := isFiniteMeasure_volumeMeasure gA
      exact ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) (le_self_add.trans
        (hvol hδ' (hle₀.trans (min_le_right _ _)) hB (fun i => (hneck i).1) hinj
          (fun i z hz hz1 hK' => disjoint_left.1 hdisj hK' ((hhalves i z hz).2 hz1)) hiso hcapB))

end Riemannian.Surgery

end
