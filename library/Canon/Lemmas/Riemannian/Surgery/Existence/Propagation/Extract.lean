/-
Limit flows of blow-ups of bubbling-off solutions.
-/
import Canon.Lemmas.Riemannian.Surgery.Compactness.FlowCompactness
import Canon.Lemmas.Riemannian.Surgery.Compactness.LimitPushforward
import Canon.Lemmas.Riemannian.Surgery.Existence.LimitNonneg
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.Domain
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.LimitBound
import Canon.Lemmas.Riemannian.Geometrisation.DefectHistory
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.OfVolumeRatio

/-!
# The limit flow of a blow-up

Let points at the last times of bubbling-off solutions come with scales `Q` such that `Q` times the
time that has passed tends to infinity, let the balls about them at those times be non-collapsed at
that scale, and let `R` at bounded distance be, for each time `t` of an interval `I ⊆ (-∞, 0]`
without a first time, such as `(-T, 0]` or all of `(-∞, 0]`, at most a multiple of `Q` back to
`t / Q`. Then a subsequence of the rescaled solutions tends to a Ricci flow on `I` of complete
metrics of non-negative curvature; at each time the stages themselves tend to it.

* `Riemannian.IsPointedLimit.exists_image_subset_ball`: compact sets map to bounded distance.
* `Riemannian.Surgery.exists_limitFlow_of_histories`: the limit.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter MeasureTheory
open TopologicalSpace (Opens)
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open SmoothConvergence (TendstoNear)

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian

open Coord (Space)

/-- Along a pointed limit to a complete connected manifold compact sets go to bounded distance from
the base points. -/
theorem IsPointedLimit.exists_image_subset_ball {n : ℕ} {ι : Type*} {H : Type*}
    [TopologicalSpace H] [T2Space H] [PreconnectedSpace H] [ChartedSpace (Space n) H]
    [IsManifold (𝓡 n) ∞ H] {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (Space n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)] {l : Filter ι}
    {g : ∀ i, ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M i => TangentSpace (𝓡 n) x)}
    {x : ∀ i, M i}
    {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : H => TangentSpace (𝓡 n) x)}
    {p : H} {F : ∀ i, H → M i} (hF : IsPointedLimit l g x h p F) (hc : IsComplete h) {K : Set H}
    (hK : IsCompact K) : ∃ R : ℝ, ∀ᶠ i in l, F i '' K ⊆ ball (g i) (x i) R := by
  obtain ⟨m, -, hd⟩ := exists_metricSpace h
  obtain ⟨N, hN⟩ := hK.elim_directed_cover (fun N : ℕ => ball h p N) (fun N => isOpen_ball h p N)
    (fun y _ => by
      obtain ⟨N, hN⟩ := exists_nat_gt (m.dist p y)
      refine mem_iUnion.2 ⟨N, lt_of_eq_of_lt (hd p y) ?_⟩
      exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hN)).2 hN)
    (Monotone.directed_le fun a b hab y hy =>
      lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal (Nat.cast_le.2 hab)))
  refine ⟨2 * N, ?_⟩
  obtain ⟨O, -, hKO, hOc, hev⟩ := hF.eventually_exists_openPartialHomeomorph
    (isCompact_setOf_riemannianEDist_le h hc p N)
  filter_upwards [hev, hF.base, hF.eventually_abs_comapForm_sub_le hOc one_pos]
    with i ⟨Φ, hΦs, hΦF, hΦ⟩ hbase hclose
  rintro _ ⟨y, hy, rfl⟩
  have hle : ∀ z ∈ Φ.source, ∀ v, Global.comapForm (g i) Φ z v v ≤
      (2 : ℝ) ^ 2 * h.inner z v v := fun z hz v => by
    have h1 := (abs_le.1 (hclose z (subset_closure (hΦs ▸ hz)) v)).2
    have h2 : Global.comapForm (g i) Φ z v v = comapForm (F i) (g i) z v v := by rw [hΦF]; rfl
    rw [h2]
    linarith [Global.inner_apply_self_nonneg (h := h) z v]
  have hlt := (riemannianEDist_map_le (R := ENNReal.ofReal N) hΦ zero_le_two hle
    (fun z hz => hΦs.symm ▸ hKO hz.le) (hN hy)).trans_lt
    (ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 two_pos).ne' ENNReal.ofReal_ne_top (hN hy))
  rw [← ENNReal.ofReal_mul zero_le_two, hΦF, hbase] at hlt
  exact hlt

namespace Surgery

universe u

variable {P : ℕ → SurgeryParams} {S : ℕ → Stage.{u}} {H : ∀ k, History (S k)}
  {x : ∀ k, (S k).space.carrier} {Q : ℕ → ℝ} {κ : ℝ} {I : Set ℝ}

/-- A scaled metric has the balls of the radius divided by the square root of the scale. -/
theorem ball_scaleMetric_eq {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
    [IsManifold (𝓡 n) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
    {c : ℝ} (hc : 0 < c) (x : M) (r : ℝ) :
    Riemannian.ball (scaleMetric g c) x r = Riemannian.ball g x (r / √c) := by
  rw [← ball_scaleMetric (g := g) hc x (r / √c), mul_div_cancel₀ _ (Real.sqrt_pos.2 hc).ne']

/-- **The limit flow of a blow-up.** Let `Q k` times the time that has passed tend to infinity,
let balls about the points be non-collapsed at the scale `Q k` at the last times and let `R` at
bounded distance be at most a multiple of `Q k` back to the time `t / Q k`, for each `t` of an
interval `I` without a first time. Then a subsequence of the rescaled solutions tends, through
maps `F i` into domains `U i` of points unscathed for `τ i / Q`, which eventually contain the
balls of every radius `a / √Q`, to a flow on `I` of complete metrics of non-negative curvature,
and at each time the slices `A i t`, reached by `Φ i t`, tend to it. -/
theorem exists_limitFlow_of_histories (hH : ∀ k, (H k).IsBubblingOff (P k))
    (hQ : Tendsto (fun k => Q k * (S k).finish) atTop atTop) (hκ : 0 < κ)
    (hnc : ∀ a : ℝ, 0 < a → ∀ᶠ k in atTop, ∀ z ∈ Riemannian.ball ((S k).metric (S k).finish)
      (x k) (a / √(Q k)), ∀ r, 0 < r → r * √(Q k) ≤ a →
        (S k).IsNoncollapsedAt κ (S k).finish z r)
    (hord : I.OrdConnected) (h0I : (0 : ℝ) ∈ I) (hI : I ⊆ Iic 0)
    (hleft : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (hback : ∀ t ∈ I, ∀ a : ℝ, 0 < a → ∃ K : ℝ, ∀ᶠ k in atTop, ∀ w ∈ Riemannian.ball
      ((S k).metric (S k).finish) (x k) (a / √(Q k)),
      (H k).ScalLEBack ((S k).finish + t / Q k) (fun _ => K * Q k) w) :
    ∃ (φ : ℕ → ℕ) (X : Type) (_ : MetricSpace X) (_ : ChartedSpace (Space 3) X)
      (_ : IsManifold (𝓡 3) ∞ X)
      (gX : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun y : X => TangentSpace (𝓡 3) y))
      (p : X) (F : ∀ i, X → (S (φ i)).space.carrier)
      (U : ∀ i, Opens (S (φ i)).space.carrier) (τ : ℕ → ℝ) (A : ℕ → ℝ → Stage.{u})
      (Φ : ∀ i t, OpenPartialHomeomorph (S (φ i)).space.carrier (A i t).space.carrier),
      StrictMono φ ∧ ProperSpace X ∧ ConnectedSpace X ∧ IsRicciFlowOn gX I ∧
      IsPointedLimit atTop (fun i => scaleMetric ((S (φ i)).metric (S (φ i)).finish) (Q (φ i)))
        (fun i => x (φ i)) (gX 0) p F ∧
      (∀ t ∈ I, IsComplete (gX t) ∧
        KappaSolutions.HasNonnegSectionalCurvature (gX t) ∧
        IsPointedLimit atTop
          (fun i => scaleMetric ((A i t).metric ((S (φ i)).finish + t / Q (φ i))) (Q (φ i)))
          (fun i => Φ i t (x (φ i))) (gX t) p (fun i => Φ i t ∘ F i)) ∧
      (∀ i y, F i y ∈ U i) ∧
      (∀ a : ℝ, ∀ᶠ i in atTop, Riemannian.ball ((S (φ i)).metric (S (φ i)).finish)
        (x (φ i)) (a / √(Q (φ i))) ⊆ U i) ∧
      (∀ t ∈ I, ∀ᶠ i in atTop, -τ i ≤ t) ∧
      ∀ i, x (φ i) ∈ U i ∧ 0 < Q (φ i) ∧ τ i / Q (φ i) ≤ (S (φ i)).finish ∧
        (∀ t ∈ Icc (-τ i) 0, (S (φ i)).finish + t / Q (φ i) ∈ Icc (A i t).start (A i t).finish ∧
          (-τ i < t → (A i t).start < (S (φ i)).finish + t / Q (φ i)) ∧
          ∃ H' : History (A i t), H'.IsBubblingOff (P (φ i)) ∧
            (∀ q : Stage.{u} → ℝ → Prop, (H (φ i)).ForallTimes q → H'.ForallTimes q) ∧
            (∀ q : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop, ∀ z ∈ U i,
              ∀ r < (S (φ i)).finish + t / Q (φ i),
                (H (φ i)).ForallBack q r z → H'.ForallBack q r (Φ i t z)) ∧
            (∀ (B : ℝ → ℝ), ∀ z ∈ U i, ∀ r < (S (φ i)).finish + t / Q (φ i),
              (H (φ i)).ScalLEBack r B z → H'.ScalLEBack r B (Φ i t z)) ∧
            ∀ z ∈ U i, ∀ r < (S (φ i)).finish + t / Q (φ i),
              (H'.IsNewAt r (Φ i t z) → (H (φ i)).IsNewAt r z) ∧
              ∀ B : ℝ → ℝ, (H (φ i)).ScalLEBack ((S (φ i)).finish + t / Q (φ i)) B z →
                H'.ScalLEBack r B (Φ i t z) → (H (φ i)).ScalLEBack r B z) ∧
        ∀ z ∈ U i, ∀ B : ℝ → ℝ,
          (H (φ i)).ScalLEBack ((S (φ i)).finish - τ i / Q (φ i)) B z ↔ ∀ t ∈ Icc (-τ i) 0,
            Global.scal ((A i t).metric ((S (φ i)).finish + t / Q (φ i))) (Φ i t z) ≤
              B ((S (φ i)).finish + t / Q (φ i)) := by
  obtain ⟨k₀, τ, U, hU, hex, hτ⟩ := exists_unscathed_domains hH hQ h0I hleft hback
  have hσ : Tendsto (fun k => k + k₀) atTop atTop := tendsto_add_atTop_nat k₀
  choose G A Φ hG hslice hG0 hval using fun k => (hH (k + k₀)).exists_rescaledFlow (hU k).2.2.1
    (hU k).2.2.2.1 (hU k).2.2.2.2.1 (U k) (hU k).2.2.2.2.2
  have : ∀ k, PreconnectedSpace (U k) := fun k => isPreconnected_iff_preconnectedSpace.1 (hU k).1
  choose m hm hd using fun k => exists_metricSpace (G k 0)
  let _ : ∀ k, MetricSpace (U k) := fun k => (m k).replaceTopology (hm k).symm
  let _ : ∀ k, MeasurableSpace (U k) := fun k => borel _
  have : ∀ k, BorelSpace (U k) := fun k => ⟨rfl⟩
  set x' : ∀ k, U k := fun k => ⟨x (k + k₀), (hU k).2.1⟩
  -- closed balls of the stages are compact
  have hcpt : ∀ k (r : ℝ),
      letI : RiemannianBundle (fun y : (S k).space.carrier => TangentSpace (𝓡 3) y) :=
        ⟨((S k).metric (S k).finish).toRiemannianMetric⟩
      IsCompact {y | Manifold.riemannianEDist (𝓡 3) (x k) y ≤ ENNReal.ofReal r} := fun k r =>
    isCompact_setOf_riemannianEDist_le _ (IsComplete.of_compactSpace _) _ r
  have hclosed : ∀ (k : ℕ) (r : ℝ),
      letI : RiemannianBundle (fun y : (S k).space.carrier => TangentSpace (𝓡 3) y) :=
        ⟨((S k).metric (S k).finish).toRiemannianMetric⟩
      ∀ r', r < r' → 0 < r' → {y | Manifold.riemannianEDist (𝓡 3) (x k) y ≤ ENNReal.ofReal r} ⊆
        Riemannian.ball ((S k).metric (S k).finish) (x k) r' := fun k r r' hr hr' y hy =>
    lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff hr').2 hr)
  have hin : ∀ k p r, Subtype.val '' Riemannian.ball (G k 0) p r ⊆
      Riemannian.ball ((S (k + k₀)).metric (S (k + k₀)).finish) (p : (S (k + k₀)).space.carrier)
        (r / √(Q (k + k₀))) := fun k p r => by
    rw [← ball_scaleMetric_eq _ (hU k).2.2.1]
    exact image_ball_subset_of_isometric (hG0 k) p r
  have hlarge : ∀ M : ℝ, ∀ᶠ k in atTop, M ≤ Q (k + k₀) * (S (k + k₀)).finish := fun M =>
    hσ.eventually (hQ.eventually_ge_atTop M)
  -- a bound back beyond `t` bounds the slices at `t`
  have hread : ∀ k s t, s < t → t ∈ Icc (-τ k) 0 → ∀ K, ∀ z : U k,
      (H (k + k₀)).ScalLEBack ((S (k + k₀)).finish + s / Q (k + k₀)) (fun _ => K * Q (k + k₀)) z →
      Global.scal (G k t) z ≤ K := fun k s t hst ht K z hz => by
    have hQ0 := (hU k).2.2.1
    obtain ⟨hA, -, ⟨H', -, -, -, hs, -⟩, hemb, hsm, hiso, -⟩ := hslice k t ht
    have : Nonempty (U k) := ⟨z⟩
    rw [Global.scal_comp_eq (Φ := hemb.toOpenPartialHomeomorph fun y : U k => Φ k t y)
      hsm.contMDiffOn (fun y _ v w => hiso y v w) (mem_univ _), Global.scal_scaleMetric hQ0,
      inv_mul_le_iff₀ hQ0, mul_comm _ K]
    have hlt := add_lt_add_right (div_lt_div_of_pos_right hst hQ0) (S (k + k₀)).finish
    exact (hs _ z _ hlt hz).scal_le_of_mem hlt.le hA
  obtain ⟨φ, X, iM, iC, iI, gX, p, F, hφ, hprop, hconn, hgX, hc0, hlim, hjoint, -⟩ :=
    exists_limitFlow_of_noncollapsed (g := G) (x := x') (I := I) (t₀ := 0) hord hleft h0I
      (fun b c hbc hsub => (hτ b (hsub (left_mem_Icc.2 hbc.le))).mono fun k hk => (hG k).mono
        (Icc_subset_Icc hk (hI (hsub (right_mem_Icc.2 hbc.le)))) ordConnected_Icc
        (nontrivial_of_mem_mem_ne (left_mem_Icc.2 hbc.le) (right_mem_Icc.2 hbc.le) hbc.ne))
      (fun k y z => (hd k y z).symm)
      (fun j b c hbc hsub => by
        obtain ⟨s, hs, hsb⟩ := hleft b (hsub (left_mem_Icc.2 hbc.le))
        obtain ⟨K, hK⟩ := hback s hs ((j : ℝ) + 2) (by positivity)
        refine ⟨((36 + 6 * Real.exp 4) * max K 1) ^ 2, ?_⟩
        filter_upwards [hex ((j : ℝ) + 2), hσ.eventually hK, hlarge (1 - b),
          hτ b (hsub (left_mem_Icc.2 hbc.le))] with k hexk hKk hlk hτk
        set q := √(Q (k + k₀))
        have hq : 0 < q := Real.sqrt_pos.2 (hU k).2.2.1
        have hsub' := hclosed (k + k₀) (((j : ℝ) + 1) / q) (((j : ℝ) + 2) / q)
          (div_lt_div_of_pos_right (by linarith) hq) (by positivity)
        refine ⟨Subtype.val ⁻¹' _, Topology.IsInducing.subtypeVal.isCompact_preimage'
          (hcpt (k + k₀) (((j : ℝ) + 1) / q)) (by
            rw [Subtype.range_coe]; exact hsub'.trans hexk), fun y hy => ?_, fun t ht y hy => ?_⟩
        · exact ((hin k (x' k) j ⟨y, hy, rfl⟩).trans_le
            (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by linarith) hq.le))).le
        · have htI : t ∈ Icc (-τ k) 0 := ⟨hτk.trans ht.1, hI (hsub ht)⟩
          refine (hslice k t htI).2.2.2.2.2.2 y (max K 1) ?_ ?_
          · nlinarith [le_max_right K 1, ht.1, (hU k).2.2.1,
              mul_div_cancel₀ t (hU k).2.2.1.ne']
          · linarith [hread k s t (hsb.trans_le ht.1) htI K y (hKk _ (hsub' hy)),
              le_max_left K 1, le_max_right K 1])
      (fun j => by
        obtain ⟨K, hK⟩ := hback 0 h0I ((j : ℝ) + 3) (by positivity)
        set c := (36 + 6 * Real.exp 4) * max K 1
        have hc : 0 < c := mul_pos (by positivity) (lt_max_of_lt_right one_pos)
        refine ⟨(c + 1)⁻¹, by positivity, fun s hs => ⟨κ * s ^ 3, mul_pos hκ (pow_pos hs.1 3), ?_⟩⟩
        filter_upwards [hex ((j : ℝ) + 3), hσ.eventually (hnc ((j : ℝ) + 3) (by positivity)),
          hσ.eventually hK, hlarge 0, hlarge 1] with k hexk hnck hKk hl0 hl1 z hz
        have hQ0 := (hU k).2.2.1
        set q := √(Q (k + k₀))
        have hq : 0 < q := Real.sqrt_pos.2 hQ0
        set g := (S (k + k₀)).metric (S (k + k₀)).finish
        let _ : RiemannianBundle (fun y : (S (k + k₀)).space.carrier => TangentSpace (𝓡 3) y) :=
          ⟨g.toRiemannianMetric⟩
        have hs1 : s ≤ 1 := hs.2.trans (inv_le_one_of_one_le₀ (by linarith))
        have hz' : (z : (S (k + k₀)).space.carrier) ∈ Riemannian.ball g (x (k + k₀)) ((j : ℝ) / q) :=
          hin k (x' k) j ⟨z, hz, rfl⟩
        have hsub : ∀ w ∈ Riemannian.ball g (z : (S (k + k₀)).space.carrier) (s / q),
            w ∈ Riemannian.ball g (x (k + k₀)) (((j : ℝ) + 1) / q) := fun w hw => by
          refine Manifold.riemannianEDist_triangle.trans_lt
            ((ENNReal.add_lt_add hz' hw).trans_le ?_)
          rw [← ENNReal.ofReal_add (by positivity) (by linarith [div_pos hs.1 hq])]
          exact ENNReal.ofReal_le_ofReal (by rw [← add_div]; gcongr)
        have hball3 : ∀ {w}, w ∈ Riemannian.ball g (x (k + k₀)) (((j : ℝ) + 1) / q) →
            w ∈ Riemannian.ball g (x (k + k₀)) (((j : ℝ) + 3) / q) := fun hw =>
          lt_of_lt_of_le hw (ENNReal.ofReal_le_ofReal
            (div_le_div_of_nonneg_right (by linarith) hq.le))
        let _ : MeasurableSpace (S (k + k₀)).space.carrier := borel _
        have : BorelSpace (S (k + k₀)).space.carrier := ⟨rfl⟩
        have : SecondCountableTopology (S (k + k₀)).space.carrier :=
          ChartedSpace.secondCountable_of_sigmaCompact (Space 3) _
        have hfin : (S (k + k₀)).finish + 0 / Q (k + k₀) ≤ (S (k + k₀)).finish := by simp
        have hvol := hnck z (lt_of_lt_of_le hz' (ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_right (by linarith) hq.le))) (s / q) (div_pos hs.1 hq)
          (by rw [div_mul_cancel₀ s hq.ne']; linarith [Nat.cast_nonneg (α := ℝ) j]) fun w hw => by
            have hpin := (hH (k + k₀)).isValid.pinched _
              (right_mem_Icc.2 (S (k + k₀)).start_lt_finish.le)
            have hb := hpin.derivSq_zero_le_of_scal_le (Q := max K 1 * Q (k + k₀)) (x := w)
              ((hH (k + k₀)).isValid.start_nonneg.trans (S (k + k₀)).start_lt_finish.le)
              (by nlinarith [le_max_right K 1]) (((hKk w (hball3 (hsub w hw))).scal_le hfin).trans
                (by nlinarith [le_max_left K 1, le_max_right K 1]))
            rw [Global.curvatureNorm_eq_sqrt_derivSq_zero, div_pow, inv_div,
              Real.sq_sqrt hQ0.le]
            refine (Real.sqrt_le_sqrt hb).trans ?_
            rw [Real.sqrt_sq (by positivity), le_div_iff₀ (pow_pos hs.1 2), ← mul_assoc (36 + _)]
            have hcs : c * s ^ 2 ≤ 1 :=
              calc c * s ^ 2 ≤ c * s := by
                    refine mul_le_mul_of_nonneg_left ?_ hc.le
                    nlinarith [hs.1]
                _ ≤ c * (c + 1)⁻¹ := mul_le_mul_of_nonneg_left hs.2 hc.le
                _ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith
            calc c * Q (k + k₀) * s ^ 2 = c * s ^ 2 * Q (k + k₀) := by ring
              _ ≤ Q (k + k₀) := mul_le_of_le_one_left hQ0.le hcs
        rw [volumeMeasure_ball_eq_of_isometric (hG0 k) z (hcpt (k + k₀) (((j : ℝ) + 1) / q))
          ((hclosed (k + k₀) (((j : ℝ) + 1) / q) (((j : ℝ) + 3) / q)
            (div_lt_div_of_pos_right (by linarith) hq) (by positivity)).trans hexk)
          (fun w hw => by
            rw [ball_scaleMetric_eq _ hQ0] at hw
            exact le_of_lt (α := ENNReal) (hsub w hw))]
        rw [ball_scaleMetric_eq _ hQ0, volumeMeasure_scaleMetric hQ0, Measure.smul_apply,
          smul_eq_mul]
        refine le_trans (le_of_eq ?_) (mul_le_mul_right hvol _)
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring)
  have hφ' : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hl0 := hlim 0 h0I hc0
  -- non-negative curvature
  have hnn : ∀ t ∈ I, KappaSolutions.HasNonnegSectionalCurvature (gX t) := by
    intro t ht
    refine hasNonnegSectionalCurvature_of_tendstoNear
      (P := fun a : X => (chartAt (Space 3) a).symm)
      (G := fun i a => chartMetric (comapForm (F i) (G (φ i) t)) (chartAt (Space 3) a))
      (l := atTop) (Q := fun i => Q (φ i + k₀))
      (τ := fun i => (S (φ i + k₀)).finish + t / Q (φ i + k₀))
      (fun a => by simpa only [OpenPartialHomeomorph.symm_symm] using chart_mem_atlas (Space 3) a)
      (iUnion_eq_univ_iff.2 fun y => ⟨y, mem_chart_source _ y⟩) (fun a z hz => ?_)
      (Eventually.of_forall fun i => (hU (φ i)).2.2.1) ?_ (fun a z hz => ?_)
    · obtain ⟨V, hV, hzV, hfV, hgV, hd'⟩ := hjoint ((chartAt (Space 3) a).symm z) t ht
        (chartAt (Space 3) a) (IsManifold.subset_maximalAtlas (chart_mem_atlas _ a))
        ((chartAt (Space 3) a).map_target hz)
      rw [(chartAt (Space 3) a).right_inv hz] at hzV
      have hcomp : Tendsto (fun i : ℕ => (i, t)) atTop (atTop ×ˢ 𝓝[I] t) :=
        tendsto_id.prodMk (tendsto_const_pure.mono_right (pure_le_nhdsWithin ht))
      exact ⟨V, hV, hzV, hcomp.eventually hfV, hgV,
        fun k j hj ε hε => hcomp.eventually (hd' k j hj ε hε)⟩
    · refine tendsto_atTop_mono' atTop (Eventually.of_forall fun i => ?_)
        (tendsto_atTop_add_const_right atTop t ((hQ.comp hσ).comp hφ'))
      simp only [Function.comp_apply]
      nlinarith [(hU (φ i)).2.2.1, mul_div_cancel₀ t (hU (φ i)).2.2.1.ne']
    · set c := chartAt (Space 3) a
      have hw : IsCompact ({c.symm z} : Set X) := isCompact_singleton
      obtain ⟨O, hO, hwO, hOc, hev⟩ := hl0.eventually_exists_openPartialHomeomorph hw
      obtain ⟨R, hR⟩ := hl0.exists_image_subset_ball hc0 hw
      obtain ⟨s, hs, hst⟩ := hleft t ht
      obtain ⟨K, hK⟩ := hback s hs (|R| + 1) (by positivity)
      refine ⟨K, ?_⟩
      filter_upwards [hev, hl0.eventually_bijective_mfderiv hOc, hR,
        hφ'.eventually (hσ.eventually hK), hφ'.eventually (hτ t ht)]
        with i ⟨Ψ, hΨs, hΨF, hΨ⟩ hbij hRi hKi hτi
      have hQ0 := (hU (φ i)).2.2.1
      have htI : t ∈ Icc (-τ (φ i)) 0 := ⟨hτi, hI ht⟩
      obtain ⟨hA, -, ⟨H', hH', -⟩, hemb, hsm, hiso, -⟩ := hslice (φ i) t htI
      set r := (S (φ i + k₀)).finish + t / Q (φ i + k₀)
      set ψ : U (φ i) → (A (φ i) t).space.carrier := fun y => Φ (φ i) t y
      set φc : Space 3 → (A (φ i) t).space.carrier := ψ ∘ F i ∘ c.symm
      set V := c.target ∩ c.symm ⁻¹' O
      have hV : IsOpen V := c.isOpen_inter_preimage_symm hO
      have hzV : z ∈ V := ⟨hz, hwO rfl⟩
      have hFsm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (F i) O := by rw [← hΨF, ← hΨs]; exact hΨ
      have hcs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ c.symm V :=
        (contMDiffOn_chart_symm (H := Space 3) (x := a)).mono inter_subset_left
      have hFc : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (F i ∘ c.symm) V := hFsm.comp hcs fun y hy => hy.2
      have hφc : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φc V := hsm.comp_contMDiffOn hFc
      have hmd : ∀ y ∈ V, mfderiv (𝓡 3) (𝓡 3) φc y =
          (mfderiv (𝓡 3) (𝓡 3) ψ (F i (c.symm y))).comp
            ((mfderiv (𝓡 3) (𝓡 3) (F i) (c.symm y)).comp (mfderiv (𝓡 3) (𝓡 3) c.symm y)) :=
        fun y hy => by
        rw [← mfderiv_comp y ((hFsm.contMDiffAt (hO.mem_nhds hy.2)).mdifferentiableAt (by simp))
          ((hcs.contMDiffAt (hV.mem_nhds hy)).mdifferentiableAt (by simp))]
        exact mfderiv_comp y ((hsm _).mdifferentiableAt (by simp))
          ((hFc.contMDiffAt (hV.mem_nhds hy)).mdifferentiableAt (by simp))
      have hψinj : ∀ y : U (φ i), Function.Injective (mfderiv (𝓡 3) (𝓡 3) ψ y) := fun y =>
        (injective_iff_map_eq_zero _).2 fun v hv => by
          by_contra hne
          have h1 := hiso y v v
          rw [hv] at h1
          exact ((G (φ i) t).pos y v hne).ne' (h1.symm.trans (by simp))
      have hinj : ∀ y ∈ V, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φc y) := fun y hy => by
        rw [hmd y hy]
        exact (hψinj _).comp ((hbij _ (subset_closure hy.2)).1.comp
          ((mdifferentiable_of_mem_atlas (I := 𝓡 3) (chart_mem_atlas _ a)).symm.mfderiv_bijective
            hy.1).1)
      have ht0 : 0 ≤ r := hH'.isValid.start_nonneg.trans hA.1
      refine ⟨pullback ((A (φ i) t).metric r) φc, V, r,
        isMetricOn_pullback_of_injective_mfderiv _ hV hφc hinj, hzV, ⟨ht0, le_rfl⟩,
        (hH'.isValid.pinched r hA).isPinchedIn_pullback ht0 hV hφc hinj hzV, ?_, ?_⟩
      · rw [scal_pullback_of_contMDiffOn _ hV hφc hinj hzV]
        have : Nonempty (U (φ i)) := ⟨x' (φ i)⟩
        set Θ := hemb.toOpenPartialHomeomorph ψ
        have hy : ((F i (c.symm z) : U (φ i)) : (S (φ i + k₀)).space.carrier) ∈
            Riemannian.ball ((S (φ i + k₀)).metric (S (φ i + k₀)).finish) (x (φ i + k₀))
              ((|R| + 1) / √(Q (φ i + k₀))) := by
          exact ball_subset_ball (div_le_div_of_nonneg_right (by linarith [le_abs_self R])
            (Real.sqrt_nonneg _)) (hin _ _ R ⟨_, hRi ⟨_, rfl, rfl⟩, rfl⟩)
        have h1 := hread (φ i) s t hst htI K _ (hKi _ hy)
        rw [Global.scal_comp_eq (Φ := Θ) hsm.contMDiffOn (fun y _ v w => hiso y v w)
          (mem_univ _), Global.scal_scaleMetric hQ0, inv_mul_le_iff₀ hQ0, mul_comm _ K] at h1
        exact h1
      · filter_upwards [hV.mem_nhds hzV] with y hy
        ext u v
        show (G (φ i) t).inner (F i (c.symm y))
            (mfderiv (𝓡 3) (𝓡 3) (F i) (c.symm y) (mfderiv (𝓡 3) (𝓡 3) c.symm y u))
            (mfderiv (𝓡 3) (𝓡 3) (F i) (c.symm y) (mfderiv (𝓡 3) (𝓡 3) c.symm y v)) =
          Q (φ i + k₀) * ((A (φ i) t).metric r).inner (φc y) (mfderiv (𝓡 3) (𝓡 3) φc y u)
            (mfderiv (𝓡 3) (𝓡 3) φc y v)
        rw [← hiso, scaleMetric_inner hQ0, hmd y hy]
        rfl
  have hcomplete : ∀ t ∈ I, IsComplete (gX t) := fun t ht =>
    IsComplete.of_le hc0 fun y v => inner_antitone_of_nonneg hgX hnn y v ht h0I (hI ht)
  refine ⟨fun i => φ i + k₀, X, iM, iC, iI, gX, p, fun i y => F i y, fun i => U (φ i),
    fun i => τ (φ i), fun i => A (φ i), fun i => Φ (φ i),
    fun a b hab => Nat.add_lt_add_right (hφ hab) k₀, hprop,
    hconn, hgX, ?_, fun t ht => ⟨hcomplete t ht, hnn t ht, ?_⟩, fun i y => (F i y).2,
    fun a => hφ'.eventually (hex a), fun t ht => hφ'.eventually (hτ t ht),
    fun i => ⟨(hU _).2.1, (hU _).2.2.1, (hU _).2.2.2.2.1,
      fun t ht => ?_, fun z hz B => ?_⟩⟩
  · exact hl0.comp_isOpenEmbedding
      (fun i => scaleMetric ((S (φ i + k₀)).metric (S (φ i + k₀)).finish) (Q (φ i + k₀)))
      (fun i (y : U (φ i)) => (y : (S (φ i + k₀)).space.carrier)) (Eventually.of_forall fun i =>
        ⟨(U (φ i)).isOpen.isOpenEmbedding_subtypeVal, contMDiff_subtype_val, hG0 (φ i)⟩)
  · exact (hlim t ht (hcomplete t ht)).comp_isOpenEmbedding
      (fun i => scaleMetric ((A (φ i) t).metric ((S (φ i + k₀)).finish + t / Q (φ i + k₀)))
        (Q (φ i + k₀)))
      (fun i (y : U (φ i)) => Φ (φ i) t y) ((hφ'.eventually (hτ t ht)).mono fun i hi =>
        have h := hslice (φ i) t ⟨hi, hI ht⟩
        ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩)
  · obtain ⟨hA, hstart, ⟨H', hH', hp, hq, hs, hrev⟩, -⟩ := hslice (φ i) t ht
    exact ⟨hA, hstart, H', hH', hp, fun q z hz => hq q ⟨z, hz⟩, fun B z hz => hs B ⟨z, hz⟩,
      fun z hz => hrev ⟨z, hz⟩⟩
  · rw [hval (φ i) ⟨z, hz⟩ B]
    refine forall₂_congr fun t ht => ?_
    obtain ⟨-, -, -, hemb, hsm, hiso, -⟩ := hslice (φ i) t ht
    have : Nonempty (U (φ i)) := ⟨⟨z, hz⟩⟩
    rw [Global.scal_comp_eq (Φ := hemb.toOpenPartialHomeomorph fun y : U (φ i) => Φ (φ i) t y)
      hsm.contMDiffOn (fun y _ v w => hiso y v w) (mem_univ _),
      Global.scal_scaleMetric (hU (φ i)).2.2.1, mul_inv_cancel_left₀ (hU (φ i)).2.2.1.ne']
    rfl

end Surgery

end Riemannian
