/-
No new points near horns at earlier times.
-/
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedScalBound
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedRicci
import Canon.Lemmas.Riemannian.Surgery.Existence.Cutting.HornNullPlane
import Canon.Lemmas.Riemannian.Surgery.Existence.Cutting.HornOldFinish
import Canon.Lemmas.Riemannian.Surgery.Existence.NewPoints
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.BackwardInduction
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.Extract
import Canon.Lemmas.Riemannian.Surgery.Existence.Restriction

/-!
# No new points near horns at earlier times

A cap that a surgery has put in keeps, for a short time, a point of Ricci curvature at least a
multiple of `h⁻²` within bounded distance of its points (`exists_young_tip`).  Where the
curvature near horn points is bounded back to a time `T h²` before the end, the rescaled solutions
have a limit flow, and its Ricci tensor has null directions everywhere; so for a time that does
not depend on `T` or the bound, no point near the horn points was made by a surgery before that.

* `Riemannian.Surgery.History.IsNewAt.forallBack_ricci`: the curved points along a trajectory.
* `Riemannian.Surgery.exists_not_isNewAt_of_isBoundedBack`: no new points.

Route: for `T` below the short time `exists_not_isNewAt_of_horn` applies at the last time; for
larger `T` the curved points lie at bounded distance in a slice of the limit flow.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)
open Global (scal)
open KappaSolutions (HasNonnegSectionalCurvature)

universe u

/-- Within `D h` of the point some point has Ricci curvature at least `c h⁻²`. -/
def HasCurvedPointNear (P : SurgeryParams) (c D t : ℝ) (S : Stage.{u}) (y : S.space.carrier) :
    Prop :=
  ∃ p ∈ Riemannian.ball (S.metric t) y (D * P.h), ∀ v : TangentSpace (𝓡 3) p,
    c * (P.h ^ 2)⁻¹ * (S.metric t).inner p v v ≤ ricciTensor (S.metric t) p v v

/-- A point made at the time `s` has, along its trajectory, curved points nearby for the time
`θ h²`. -/
theorem History.IsNewAt.forallBack_ricci {P : SurgeryParams} {θ c D : ℝ}
    (hcaps : ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff P →
      H.CanonicalBefore P S.finish → ∀ s w, H.IsNewAt s w → S.finish - s ≤ θ * P.h ^ 2 →
      HasCurvedPointNear P c D S.finish S w) :
    ∀ {S : Stage.{u}} {H : History S} {s : ℝ} {w : S.space.carrier}, H.IsBubblingOff P →
      (∀ b, H.CanonicalBefore P b) → H.IsNewAt s w →
      H.ForallBack (fun S t y => s < t → t ≤ s + θ * P.h ^ 2 → S.start < t →
        HasCurvedPointNear P c D t S y) s w
  | _, .start _, _, _, _, _, h => h.elim
  | _, .surgery H B old, s, w, hH, hcn, hw => by
    refine ⟨fun t ht hst hage hBt => ?_, fun hlt _ => ?_⟩
    · have htI : t ∈ Ioc B.start B.finish := ⟨hBt, ht.2⟩
      refine hcaps (H := (History.surgery H B old).truncate htI) (hH.truncate htI) ?_ _ _ hw ?_
      · exact (hcn t).truncate (fun _ _ _ h => h) htI
      · show t - s ≤ θ * P.h ^ 2
        linarith
    · obtain ⟨-, -, hw'⟩ := hw.resolve_left fun h => hlt.ne h.1
      exact hw'.forallBack_ricci hcaps hH.1 (fun b => (hcn b).1)

/-- Null directions of the Ricci tensor at horns, for a limit flow of complete slices that is not
flat at the base point. -/
theorem exists_ricciTensor_null_of_limitFlow :
    ∃ ε₀ > 0, ∀ {M : ℕ → Type u}
      [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)] [∀ i, ChartedSpace (Space 3) (M i)]
      [∀ i, IsManifold (𝓡 3) ∞ (M i)]
      {H : Type} [TopologicalSpace H] [T2Space H] [ConnectedSpace H]
      [ChartedSpace (Space 3) H] [IsManifold (𝓡 3) ∞ H]
      {g : ∀ i, ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : M i => TangentSpace (𝓡 3) x)}
      {h : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : H => TangentSpace (𝓡 3) x)}
      {Q a b : ℕ → ℝ} {x : ∀ i, M i} {p : H} {F : ∀ i, H → M i} {ε C τ : ℝ},
      ε ≤ ε₀ → 1 ≤ C → (∀ i, 0 < Q i) → 0 < τ → IsRicciFlowOn h (Icc (-τ) 0) →
      (∀ t ∈ Icc (-τ) 0, HasNonnegSectionalCurvature (h t)) → IsComplete (h 0) →
      0 < scal (h 0) p →
      IsPointedLimit atTop (fun i => scaleMetric (g i) (Q i)) x (h 0) p F →
      (∀ᶠ i in atTop, 0 < a i ∧ (∀ y, a i < scal (g i) y → IsNeckCentre (g i) ε y ∨
        IsCapPoint (g i) ε C y ∨ IsPositiveComponentPoint (g i) C y) ∧
        IsBetween (g i) (a i) (b i) (Q i) (x i)) →
      Tendsto (fun i => a i / Q i) atTop (𝓝 0) → Tendsto (fun i => b i / Q i) atTop atTop →
      ∀ t ∈ Icc (-τ) 0, ∀ y, ∃ w : TangentSpace (𝓡 3) y,
        w ≠ 0 ∧ ricciTensor (h t) y w w = 0 := by
  obtain ⟨ε₁, hε₁, hnull⟩ := exists_ricciTensor_null_of_limit.{u, 0, 0}
  refine ⟨ε₁, hε₁, ?_⟩
  intro M _ _ _ _ H top _ _ _ _ g h Q a b x p F ε C τ hε hC hQ hτ hflow hnn hcomp hp hF hdata ha hb
  obtain ⟨m, hm, hd⟩ := exists_metricSpace (h 0)
  subst hm
  have : ProperSpace H := ⟨fun y R => by
    rcases le_or_gt 0 R with hR | hR
    · convert isCompact_setOf_riemannianEDist_le (h 0) hcomp y R using 1
      ext z
      rw [mem_ofPred_eq, hd, Metric.mem_closedBall, dist_comm]
      exact (ENNReal.ofReal_le_ofReal_iff hR).symm
    · rw [Metric.closedBall_eq_empty.2 hR]
      exact isCompact_empty⟩
  refine hnull hε hC hQ hτ hflow hnn hd (fun z => ?_) hF hdata ha hb
  -- by the strong minimum principle the last slice has positive scalar curvature
  by_contra hz
  have h0 : (0 : ℝ) ∈ Icc (-τ) 0 := right_mem_Icc.2 (by linarith)
  have hR0 : ∀ t ∈ Icc (-τ) 0, ∀ z, 0 ≤ scal (h t) z := fun t ht => (hnn t ht).scal_nonneg
  have hzero : ∀ s ∈ Ico (-τ) 0, scal (h s) p = 0 := fun s hs =>
    le_antisymm (le_of_not_gt fun hs0 => hz (hflow.scal_pos_of_scal_pos hR0
      (Ico_subset_Icc_self hs) hs0 h0 hs.2 z)) (hR0 s (Ico_subset_Icc_self hs) p)
  have hcw : ContinuousWithinAt (fun s => scal (h s) p) (Ico (-τ) 0) 0 :=
    ((hflow.continuousOn_scal.comp (f := fun s => (s, p))
      (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, mem_univ _⟩) 0 h0).mono
      Ico_subset_Icc_self
  have : (𝓝[Ico (-τ) 0] (0 : ℝ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ico (by linarith)]; exact h0)
  exact hp.ne' (tendsto_nhds_unique hcw.tendsto
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs => (hzero s hs).symm)))

/-- **No new points at earlier times.** There are universal `ε₀` and `η` and, for `C` and `r`, `δ₀`
such that along a sequence of horn points with `δ ≤ δ₀`, at the
scale `Q = h⁻²`: where the curvature is bounded back to `T / Q` before the end, eventually no point
at bounded distance was made within the time `η / Q` before that. -/
theorem exists_not_isNewAt_of_isBoundedBack :
    ∃ ε₀ > (0 : ℝ), ∃ η > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ C ≥ (1 : ℝ), ∀ r > (0 : ℝ),
      ∃ δ₀ > (0 : ℝ), ∀ κ > (0 : ℝ), ∀ (P : ℕ → SurgeryParams) (S : ℕ → Stage.{u})
        (H : ∀ k, History (S k)) (x : ∀ k, (S k).space.carrier),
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
        ∀ φ : ℕ → ℕ, StrictMono φ → ∀ T, 0 ≤ T →
          IsBoundedBack H x (fun k => ((P k).h ^ 2)⁻¹) φ T → ∀ A K : ℝ, ∀ᶠ k in atTop,
            ∀ w ∈ Riemannian.ball ((S (φ k)).metric (S (φ k)).finish) (x (φ k))
              (A / √((P (φ k)).h ^ 2)⁻¹),
            ∀ u ∈ Ioc ((S (φ k)).finish - (T + η) / ((P (φ k)).h ^ 2)⁻¹)
              ((S (φ k)).finish - T / ((P (φ k)).h ^ 2)⁻¹),
              (H (φ k)).ScalLEBack u (fun _ => K * ((P (φ k)).h ^ 2)⁻¹) w →
                ¬ (H (φ k)).IsNewAt u w := by
  obtain ⟨ε₁, hε₁, hnull⟩ := exists_ricciTensor_null_of_limitFlow.{u}
  obtain ⟨ε₂, hε₂, B₁, -, η₀, hη₀, hfin⟩ := exists_not_isNewAt_of_horn.{u}
  obtain ⟨θ, hθ, c, hc, D, B₀, hyoung⟩ := exists_young_tip.{u}
  set η := min η₀ θ / 2 with hηdef
  have hη : 0 < η := half_pos (lt_min hη₀ hθ)
  have hηθ : η ≤ θ / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  have hηη₀ : η ≤ η₀ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, η, hη, fun ε hε C hC r hr => ?_⟩
  obtain ⟨δ₁, hδ₁, hfin⟩ := hfin ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩ C hC r hr
  obtain ⟨δ₂, hδ₂, h₀, hh₀, hyoung⟩ := hyoung C r hr
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro κ hκ P S H x hH hP hcn hnc hh0 hΘ htime hx hbet φ hφ T hT hbdd A K
  have hPar : ∀ k, (P k).ε = ε ∧ (P k).C = C ∧ (P k).r = r ∧ 0 < (P k).h := fun k =>
    ⟨(hP k).1, (hP k).2.1, (hP k).2.2.1, (hP k).2.2.2.2.2⟩
  obtain ⟨hfin, -⟩ := hfin P S H x hH (fun k => by
    obtain ⟨a, b, c, d, e, f⟩ := hP k
    exact ⟨a, b, c, d, e.trans (min_le_left _ _), f⟩) hcn hh0 hΘ hx hbet
  have hcaps : ∀ᶠ k in atTop, ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff (P k) →
      H.CanonicalBefore (P k) S.finish → ∀ s w, H.IsNewAt s w →
      S.finish - s ≤ θ * (P k).h ^ 2 → HasCurvedPointNear (P k) c D S.finish S w := by
    filter_upwards [hh0.eventually (ge_mem_nhds hh₀)] with k hk S H hH hcn s w hnew hage
    obtain ⟨-, hPC, hPr, hδ, hδle, hh⟩ := hP k
    obtain ⟨p, U, -, -, hp, hUD, -, hric⟩ := hyoung (P k) hδ (hδle.trans (min_le_right _ _)) hh hk
      (hPC.symm ▸ zero_le_one.trans hC) hPC.le hPr.ge hH hcn s w hnew hage
    exact ⟨p, hUD hp, hric⟩
  set Q : ℕ → ℝ := fun k => ((P k).h ^ 2)⁻¹ with hQdef
  have hQpos : ∀ k, 0 < Q k := fun k => inv_pos.2 (pow_pos (hPar k).2.2.2 2)
  have hQh : ∀ k (a : ℝ), a / √(Q k) = a * (P k).h ∧ a / Q k = a * (P k).h ^ 2 := fun k a => by
    simp only [hQdef, Real.sqrt_inv, Real.sqrt_sq (hPar k).2.2.2.le, div_inv_eq_mul, and_self]
  by_cases hTs : T ≤ η
  · -- at the last time
    obtain ⟨B, hB⟩ := hbdd
    filter_upwards [hB A, hφ.tendsto_atTop.eventually (hfin A B)] with k hk hk' w hw u hu _
    have hk' := hk' (Riemannian.ball ((S (φ k)).metric (S (φ k)).finish) (x (φ k))
      (A / √(Q (φ k))))
    rw [(hQh (φ k) A).1] at hw hk hk'
    refine hk' (isPreconnected_ball _ _ _) ?_ subset_rfl (fun y hy => ?_) w hw u ⟨?_, ?_⟩
    · refine mem_ball_self _ _ (lt_of_not_ge fun hA => ?_)
      exact not_lt_bot (hw.trans_le (ENNReal.ofReal_of_nonpos hA).le)
    · exact (hk y hy).scal_le (sub_le_self _ (div_nonneg hT (hQpos _).le))
    · refine lt_of_le_of_lt (sub_le_sub_left ?_ _) hu.1
      rw [(hQh (φ k) _).2]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    · exact hu.2.trans (sub_le_self _ (div_nonneg hT (hQpos _).le))
  push Not at hTs
  by_contra hcon
  obtain ⟨ψ, hψ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  push Not at hbad
  choose w hw u hu _ hnew using hbad
  set ν := φ ∘ ψ with hνdef
  have hν : Tendsto ν atTop atTop := (hφ.comp hψ).tendsto_atTop
  obtain ⟨B, hB⟩ : IsBoundedBack H x Q ν T :=
    hbdd.comp hψ.tendsto_atTop (Eventually.of_forall fun _ => rfl)
  have hT0 : 0 < T := hη.trans hTs
  -- the limit flow
  obtain ⟨σ, X, _, _, _, gX, p, F, V, τ, Ak, Φ, hσ, -, hconn, hgX, hlim, hslices, hFV, hball,
    hτ, hinfo⟩ := exists_limitFlow_of_histories (P := fun i => P (ν i)) (S := fun i => S (ν i))
      (H := fun i => H (ν i)) (x := fun i => x (ν i)) (Q := fun i => Q (ν i)) (κ := κ)
      (I := Ioc (-T) 0) (fun i => hH (ν i)) (htime.comp hν) hκ
      (fun a ha => by
        filter_upwards [(hh0.comp hν).eventually (gt_mem_nhds (inv_pos.2 (show 0 < a + 1 by
          linarith)))] with i hi z _ ρ hρ hρa
        refine (hnc (ν i)).last (right_mem_Icc.2 (S (ν i)).start_lt_finish.le) z ρ hρ ?_
        have hh := (hPar (ν i)).2.2.2
        have e : √(Q (ν i)) = (P (ν i)).h⁻¹ := by
          rw [hQdef]; simp only [Real.sqrt_inv, Real.sqrt_sq hh.le]
        rw [e, ← div_eq_mul_inv, div_le_iff₀ hh] at hρa
        refine hρa.trans ?_
        rw [Function.comp_apply, inv_eq_one_div, lt_div_iff₀ (by linarith)] at hi
        nlinarith)
      ordConnected_Ioc ⟨by linarith, le_rfl⟩ (fun t ht => ht.2)
      (fun t ht => ⟨(-T + t) / 2, ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩,
        by linarith [ht.1]⟩)
      (fun t ht a _ => ⟨B, (hB a).mono fun i hi z hz => (hi z hz).mono_time (by
        have := div_le_div_of_nonneg_right ht.1.le (hQpos (ν i)).le
        rw [neg_div] at this
        linarith)⟩)
  -- a null direction of the limit at every point
  set T' := T - η / 2 with hT'def
  have hT' : 0 < T' := by linarith
  have htI : -T' ∈ Ioc (-T) 0 := ⟨by linarith, by linarith⟩
  have h0I : (0 : ℝ) ∈ Ioc (-T) 0 := ⟨by linarith, le_rfl⟩
  obtain ⟨hc0, hnn0, -⟩ := hslices 0 h0I
  have hp1 : scal (gX 0) p = 1 := by
    refine tendsto_nhds_unique (hlim.tendsto_scal p) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hlim.base] with i hi
    rw [hi, Global.scal_scaleMetric (hQpos _)]
    show (1 : ℝ) = (Q (ν (σ i)))⁻¹ * scal ((S (ν (σ i))).metric (S (ν (σ i))).finish) (x (ν (σ i)))
    rw [hx]
    exact (inv_mul_cancel₀ (hQpos _).ne').symm
  have hnullv := hnull (M := fun i => (S (ν (σ i))).space.carrier) (a := fun _ => 2 * (r ^ 2)⁻¹)
    (b := fun i => (P (ν (σ i))).Θ / 2) (C := C) (τ := T')
    (hε.2.trans (min_le_left _ _)) hC (fun i => hQpos _) hT'
    (hgX.mono (fun s hs => ⟨by linarith [hs.1], hs.2⟩) ordConnected_Icc
      (nontrivial_of_mem_mem_ne (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
        (by linarith)))
    (fun s hs => (hslices s ⟨by linarith [hs.1], hs.2⟩).2.1) hc0 (hp1 ▸ one_pos) hlim
    (Eventually.of_forall fun i => ⟨by positivity, fun y hy => ?_, hbet _⟩)
    (by
      have h2 := (((hh0.comp hν).comp hσ.tendsto_atTop).pow 2).const_mul (2 * (r ^ 2)⁻¹)
      simpa [hQdef, div_eq_mul_inv] using h2)
    (by
      have h2 := ((hΘ.comp hν).comp hσ.tendsto_atTop).atTop_mul_const (one_half_pos (α := ℝ))
      refine h2.congr fun i => ?_
      simp only [hQdef, Function.comp_apply]
      field_simp)
    (-T') ⟨le_rfl, by linarith⟩
  swap
  · obtain ⟨e1, e2, e3, -⟩ := hPar (ν (σ i))
    have h1 := ((hcn (ν (σ i)) ((S (ν (σ i))).finish + 1)).last
      (right_mem_Icc.2 (S (ν (σ i))).start_lt_finish.le) (by linarith) y (by
        rw [e3]
        linarith [show (0 : ℝ) ≤ (r ^ 2)⁻¹ by positivity]))
    rw [e1, e2] at h1
    exact h1.1
  -- the new points are at bounded distance in the slice, so their curved points are in the image
  obtain ⟨hcT, -, hlimT⟩ := hslices (-T') htI
  obtain ⟨K₀, hK₀, hexh₀⟩ := hlim.exhausts A
  obtain ⟨R₁, hR₁⟩ := hlimT.exists_image_subset_ball hcT hK₀
  obtain ⟨K₁, hK₁, hexh₁⟩ := hlimT.exhausts (max R₁ 0 + max D 0 + 1)
  have hlt := hlimT.eventually_exists_ricciTensor_lt hK₁ (c := c) fun y _ => by
    obtain ⟨v, hv, hv0⟩ := hnullv y
    exact ⟨v, by rw [hv0]; exact mul_pos hc ((gX (-T')).pos y v hv)⟩
  obtain ⟨i, hi₀, hi₁, hi₂, hi₃, hball', hτi, hcapi⟩ :=
    (hexh₀.and (hR₁.and (hexh₁.and (hlt.and ((hball A).and
      ((hτ ((-T + -T') / 2) ⟨by linarith, by linarith⟩).and
        (hν.comp hσ.tendsto_atTop |>.eventually hcaps))))))).exists
  set k := ν (σ i) with hkdef
  obtain ⟨-, hQ0, -, hAt, -⟩ := hinfo i
  obtain ⟨hAmem, hAstart, H', -, -, hback, -⟩ := hAt (-T') ⟨by linarith, by linarith⟩
  set t := (S k).finish + -T' / Q k with ht
  have hwk : w (σ i) ∈ V i := hball' (hw (σ i))
  obtain ⟨hu1, hu2⟩ := hu (σ i)
  have hut : u (σ i) < t := by
    refine hu2.trans_lt ?_
    rw [ht, neg_div, ← sub_eq_add_neg]
    exact sub_lt_sub_left (div_lt_div_of_pos_right (by linarith) (hQpos k)) _
  have hage : t ≤ u (σ i) + θ * (P k).h ^ 2 := by
    have e : θ * (P k).h ^ 2 = θ / Q k := by rw [hQdef]; field_simp
    rw [e, ht]
    have h1 : (S k).finish - (T + η) / Q k < u (σ i) := hu1
    have h2 : -T' / Q k + (T + η) / Q k ≤ θ / Q k := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) (hQpos k).le
    linarith
  obtain ⟨q, hq, hric⟩ := (hback _ _ hwk _ hut
    ((hnew (σ i)).forallBack_ricci hcapi (hH k) (hcn k))).last hut.le hAmem hut hage
      (hAstart (by linarith))
  -- it is at bounded distance in the scaled slice
  set g := (Ak i (-T')).metric t
  have hw0 : w (σ i) ∈ F i '' K₀ := by
    refine hi₀ ?_
    rw [ball_scaleMetric_eq _ (hQpos k)]
    exact hw (σ i)
  obtain ⟨z₀, hz₀, hFz₀⟩ := hw0
  have hd1 : Φ i (-T') (w (σ i)) ∈
      Riemannian.ball (scaleMetric g (Q k)) (Φ i (-T') (x k)) R₁ :=
    hi₁ ⟨z₀, hz₀, congrArg (Φ i (-T')) hFz₀⟩
  have hd2 : q ∈ Riemannian.ball (scaleMetric g (Q k)) (Φ i (-T') (w (σ i))) D := by
    rw [ball_scaleMetric_eq _ (hQpos k), hQdef]
    simp only [Real.sqrt_inv, Real.sqrt_sq (hPar k).2.2.2.le, div_inv_eq_mul]
    exact hq
  have hq1 : q ∈ (fun y => Φ i (-T') (F i y)) '' K₁ := by
    refine hi₂ ?_
    let _ : RiemannianBundle (fun y : (Ak i (-T')).space.carrier => TangentSpace (𝓡 3) y) :=
      ⟨(scaleMetric g (Q k)).toRiemannianMetric⟩
    refine lt_of_le_of_lt Manifold.riemannianEDist_triangle
      ((ENNReal.add_lt_add hd1 hd2).trans_le ?_)
    refine (add_le_add (ENNReal.ofReal_le_ofReal (le_max_left R₁ 0))
      (ENNReal.ofReal_le_ofReal (le_max_left D 0))).trans ?_
    rw [← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨y, hy, rfl⟩ := hq1
  obtain ⟨v, hv⟩ := hi₃ y hy
  have h1 := hric v
  rw [ricciTensor_scaleMetric (hQpos k), scaleMetric_inner (hQpos k)] at hv
  have e : c * ((P k).h ^ 2)⁻¹ * g.inner _ v v = c * (Q k * g.inner _ v v) := by
    rw [hQdef]; ring
  exact lt_irrefl _ ((hv.trans_eq e.symm).trans_le h1)

end Riemannian.Surgery

end
