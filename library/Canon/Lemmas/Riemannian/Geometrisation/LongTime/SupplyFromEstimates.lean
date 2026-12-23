/-
The supply of almost geometric metrics from the estimates on histories.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.HistoryControl
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.Supply
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ThickHistory

/-!
# Almost geometric metrics from the estimates on histories

The constants are chosen in this order: those of parabolic control and of the relative bound of
the curvature depend on the volume ratio and the distance alone, and give radii `c j`, `r̄ j` and
bounds `K j m`; then the level `k` and the horizon are given; then the data `D` of the solutions on
the horizon, which stands for their canonical neighbourhoods, non-collapsing and the like; then the
quality `δ` of surgery is small against all of these; then come the data `E` that depend on the
quality, like the ratio of the threshold to `h⁻²`, and with them the multiple of `h` above which
the relative bound holds; last the scale `h` of surgery is small.

* `Geometrisation.supply_of_estimates`: the first hypothesis of
  `Geometrisation.exists_hasConstantCurvature_of_almostGeometric`.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff
open Riemannian Riemannian.Surgery

set_option maxSynthPendingDepth 3

namespace Geometrisation

universe u

variable {M : Type u} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] {Data Aux : Type*}

private theorem exists_pos_forall_le (f : ℕ → ℝ) (hf : ∀ j, 0 < f j) (k : ℕ) :
    ∃ b > 0, ∀ j ≤ k, b ≤ f j :=
  ⟨(Finset.range (k + 1)).inf' Finset.nonempty_range_add_one f,
    (Finset.lt_inf'_iff _).2 fun i _ => hf i,
    fun _ hj => Finset.inf'_le f (Finset.mem_range.2 (Nat.lt_succ_of_le hj))⟩

/-- **Supply from the estimates.** Let bubbling-off solutions with the property `Base k D` have
parabolic control of the curvature, without caps above a multiple of the scale of surgery
(`hL7`), the relative bound of the curvature on controlled balls above such a multiple (`hL5`) and near points of
bounded curvature at small scales (`hL5'`), and almost hyperbolic balls around thick points at
times of small drop of the volume (`hL9`), all for small quality and scale of surgery, and let
such solutions exist to every horizon with arbitrarily small quality and scale.  Then there are
radii and bounds for which every metric with `R ≥ -6` gives almost geometric ones of every
level. -/
theorem supply_of_estimates (Base : ℕ → Data → Aux → SurgeryParams → ∀ S : Stage.{u}, History S → Prop)
    (hBase : ∀ k D E P, History.IsTruncationStable (Base k D E P))
    (hL7 : ∀ w : ℝ, 0 < w → ∃ rbar τ B θ : ℝ, 0 < rbar ∧ 0 < τ ∧ 0 < θ ∧ ∃ K : ℕ → ℝ,
      ∀ k D, ∃ δ₀ > 0, ∀ E, ∃ h₀ > 0,
      ∀ (P : SurgeryParams) (S : Stage.{u}) (H : History S), 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h →
        P.h ≤ h₀ → H.IsBubblingOff P → Base k D E P S H →
      ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier],
        H.HasCurvatureControl k w rbar τ B K ∧
        ∀ (x : S.space.carrier) (r : ℝ), 0 < r → P.h < θ * r → r ≤ rbar * √S.finish →
          CurvatureMemOn (S.metric S.finish) (Riemannian.ball (S.metric S.finish) x r)
            (Ici (-(r ^ 2)⁻¹)) →
          w * r ^ 3 ≤ (Riemannian.volumeMeasure (S.metric S.finish)).real
            (Riemannian.ball (S.metric S.finish) x r) →
          ∀ z ∈ Riemannian.ball (S.metric S.finish) x (r / 12),
            H.ScalLEBack (S.finish - τ * r ^ 2) (fun _ => B / r ^ 2) z)
    (hL5 : ∀ w A : ℝ, 0 < w → 0 < A → ∃ rbar K₂ : ℝ, 0 < rbar ∧
      ∀ k D, ∃ δ₀ > 0, ∀ E, ∃ h₀ > 0, ∃ θ > 0,
      ∀ (P : SurgeryParams) (S : Stage.{u}) (H : History S), 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h →
        P.h ≤ h₀ → H.IsBubblingOff P → Base k D E P S H →
      ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier]
        (x : S.space.carrier) (r : ℝ), 0 < r → P.h < θ * r → r ≤ rbar * √S.finish →
        (∀ z ∈ Riemannian.ball (S.metric S.finish) x r,
          H.ScalLEBack (S.finish - r ^ 2) (fun _ => (r ^ 2)⁻¹) z) →
        w * r ^ 3 ≤ (Riemannian.volumeMeasure (S.metric S.finish)).real
          (Riemannian.ball (S.metric S.finish) x r) →
        ∀ y ∈ Riemannian.ball (S.metric S.finish) x (A * r),
          Global.scal (S.metric S.finish) y ≤ K₂ / r ^ 2)
    (hL5' : ∀ A : ℝ, 0 < A → ∀ k D, ∃ δ₀ > 0, ∀ E, ∃ ρ rbar K₃ h₀ : ℝ,
      0 < ρ ∧ 0 < rbar ∧ 0 < h₀ ∧
      ∀ (P : SurgeryParams) (S : Stage.{u}) (H : History S), 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h →
        P.h ≤ h₀ → H.IsBubblingOff P → Base k D E P S H →
      ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier]
        (x : S.space.carrier) (r : ℝ), 0 < r → r ≤ ρ → r ≤ rbar * √S.finish →
        Global.scal (S.metric S.finish) x ≤ (r ^ 2)⁻¹ →
        ∀ y ∈ Riemannian.ball (S.metric S.finish) x (A * r),
          Global.scal (S.metric S.finish) y ≤ K₃ / r ^ 2)
    (hL9 : ∀ c : ℕ → ℝ, (∀ j, 0 < c j ∧ c j ≤ 1) → ∀ k, ∃ ε > 0, ∀ D d, 0 < d →
      ∃ δ₀ > 0, ∀ E, ∃ h₀ > 0,
      ∀ (P : SurgeryParams) (S : Stage.{u}) (H : History S), 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h →
        P.h ≤ h₀ → H.IsBubblingOff P → H.CapsNonneg → H.first.HasScalBound d 0 →
        Base k D E P S H → d ≤ ε * S.finish →
        H.volumeAt (S.finish / 2) * (S.finish / 2 + d) ^ (-(3 : ℝ) / 2) -
          S.volume S.finish * (S.finish + d) ^ (-(3 : ℝ) / 2) ≤ ε →
      ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier], ∀ j ≤ k, ∀ x,
        ¬IsThinAt (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹) j x →
        CurvatureMemOn (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹)
          (Riemannian.ball (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹) x (c j))
          (Ici (-(c j ^ 2)⁻¹)) →
        IsHyperbolicNear (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹) k x)
    (hflow : ∀ g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x), (∀ x, -6 ≤ Riemannian.Global.scal g₀ x) →
      ∃ d > 0, ∀ k : ℕ, ∀ T > 0, ∃ D, ∀ δ > 0, ∃ δ₁ ∈ Ioc 0 δ, ∃ E, ∀ h > 0,
      ∃ (P : SurgeryParams) (S : Stage.{u}) (H : History S),
        P.δ = δ₁ ∧ 0 < P.h ∧ P.h ≤ h ∧ S.finish = T ∧ H.IsBubblingOff P ∧
        H.CapsNonneg ∧ H.first.HasScalBound d 0 ∧
        H.first.volume 0 * (4 * d) ^ (-(3 : ℝ) / 2) ≤
          (Riemannian.volumeMeasure g₀).real univ ∧
        Base k D E P S H ∧
        H.ForallTimes fun A _ => ∃ e : M → A.space.carrier, ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧
          Function.Injective e ∧ ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) e x)) :
    ∃ (c rbar : ℕ → ℝ) (K : ℕ → ℕ → ℝ), (∀ j, 0 < c j ∧ c j ≤ 1) ∧ (∀ j, 0 < rbar j) ∧
      ∀ g₀ : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x), (∀ x, -6 ≤ Riemannian.Global.scal g₀ x) →
      ∀ k : ℕ, ∃ g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : M => TangentSpace (𝓡 3) x), (∀ x, -6 ≤ Riemannian.Global.scal g x) ∧
        (Riemannian.volumeMeasure g).real univ ≤
          (Riemannian.volumeMeasure g₀).real univ + 1 / (k + 1) ∧
        IsAlmostGeometric g (fun j => c j ^ 3 / (j + 1)) rbar K k := by
  choose rbar τ B θ₇ hrbar hτ hθ₇ K δ₇ hδ₇ h₇ hh₇ h7 using
    fun j : ℕ => hL7 (1 / (j + 1)) (by positivity)
  -- the radius at which the relative bound is applied to a controlled ball
  set X : ℕ → ℝ := fun j => max (max (B j) (9 * √(K j 0))) 1 with hX
  set a : ℕ → ℝ := fun j => min (1 / 12) (min √(τ j) (√(X j))⁻¹) with hadef
  have hX0 : ∀ j, 0 < X j := fun j => lt_max_of_lt_right one_pos
  have ha0 : ∀ j, 0 < a j := fun j =>
    lt_min (by norm_num) (lt_min (Real.sqrt_pos.2 (hτ j)) (inv_pos.2 (Real.sqrt_pos.2 (hX0 j))))
  have haτ : ∀ j, a j ^ 2 ≤ τ j := fun j =>
    (pow_le_pow_left₀ (ha0 j).le ((min_le_right _ _).trans (min_le_left _ _)) 2).trans_eq
      (Real.sq_sqrt (hτ j).le)
  have haX : ∀ j, ∀ Q ≤ X j, a j ^ 2 * Q ≤ 1 := fun j Q hQ => by
    refine (mul_le_mul_of_nonneg_left hQ (sq_nonneg _)).trans ?_
    have h := pow_le_pow_left₀ (ha0 j).le ((min_le_right _ _).trans (min_le_right _ _) :
      a j ≤ (√(X j))⁻¹) 2
    rw [inv_pow, Real.sq_sqrt (hX0 j).le] at h
    exact (mul_le_mul_of_nonneg_right h (hX0 j).le).trans_eq (inv_mul_cancel₀ (hX0 j).ne')
  choose rbar' K₂ hrbar' δ₅ hδ₅ h₅ hh₅ θ₅ hθ₅ h5 using fun j : ℕ =>
    hL5 (1 / (j + 1)) (2 / a j) (by positivity) (div_pos two_pos (ha0 j))
  -- the multiple of `h` above which neither has caps
  set θ : ℕ → ℕ → Data → Aux → ℝ := fun j k D E => min (θ₇ j) (a j * θ₅ j k D E)
  have hθ : ∀ j k D E, 0 < θ j k D E := fun j k D E =>
    lt_min (hθ₇ j) (mul_pos (ha0 j) (hθ₅ j k D E))
  choose δ' hδ' ρ rσ K₃ h' hρ hrσ hh' h5' using fun j : ℕ =>
    hL5' (2 / a j) (div_pos two_pos (ha0 j))
  obtain ⟨K', hK'⟩ := History.exists_hasLocalControl.{u} (rbar := rbar) (B := B) (K := K) hτ
  -- the bounds on the quality and the scale of surgery at one level
  let hbound : ℕ → ℝ → Data → Aux → ℕ → ℝ := fun k d D E j =>
    min (min (h₇ j k D E) (min (h₅ j k D E) (h' j k D E)))
      (min (θ j k D E * ρ j k D E / a j) (min (θ j k D E * (rσ j k D E * √d) / a j)
        (θ j k D E * √(d / (8 * Real.exp (3 + 8 * max (K₃ j k D E / a j ^ 2) 1))))))
  have hbound0 : ∀ k d D E j, 0 < d → 0 < hbound k d D E j := fun k d D E j hd => by
    have := ha0 j; have := hθ j k D E; have := hρ j k D E; have := hrσ j k D E
    exact lt_min (lt_min (hh₇ j k D E) (lt_min (hh₅ j k D E) (hh' j k D E)))
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  choose δs hδs hδle using fun (k : ℕ) (D : Data) => exists_pos_forall_le
    (fun j => min (δ₇ j k D) (min (δ₅ j k D) (δ' j k D)))
    (fun j => lt_min (hδ₇ j k D) (lt_min (hδ₅ j k D) (hδ' j k D))) k
  have hsmall : ∀ (k : ℕ) (d : ℝ) (D : Data) (E : Aux), ∃ h : ℝ, 0 < h ∧
      (0 < d → ∀ j ≤ k, h ≤ hbound k d D E j) := fun k d D E => by
    rcases le_or_gt d 0 with hd | hd
    · exact ⟨1, one_pos, fun h => absurd h hd.not_gt⟩
    · obtain ⟨h, hh, hhle⟩ := exists_pos_forall_le _ (fun j => hbound0 k d D E j hd) k
      exact ⟨h, hh, fun _ => hhle⟩
  choose hs hhs hle using hsmall
  let Good₀ : ℕ → ℝ → SurgeryParams → ∀ S : Stage.{u}, History S → Prop := fun k d P S H =>
    ∃ D E, 0 < P.δ ∧ P.δ ≤ δs k D ∧ 0 < P.h ∧ P.h ≤ hs k d D E ∧ Base k D E P S H
  obtain ⟨c, hc, hcurv⟩ := exists_thick_scales Good₀ hrbar hrbar' (fun j => ⟨ha0 j, min_le_left _ _⟩)
    haτ (fun j => haX j _ ((le_max_left _ _).trans (le_max_left _ _))) (K₂ := K₂) fun k =>
      ⟨1, one_pos, fun P S H d hd hbo _ _ hg hdt _ _ j hj => by
        obtain ⟨D, E, hδ0, hδ, hh0, hh, hb⟩ := hg
        have hδj := hδle k D j hj
        have hhj := hle k d D E hd j hj
        simp only [hbound, le_min_iff] at hδj hhj
        obtain ⟨⟨hh7, hh5, hh5'⟩, hhρ, hhr, hhσ⟩ := hhj
        obtain ⟨hctrl, hfirst⟩ :=
          (h7 j k D E P S H hδ0 (hδ.trans hδj.1) hh0 (hh.trans hh7) hbo hb)
        have haj := ha0 j
        have hθj := hθ j k D E
        have hσ : ∀ {b : ℝ}, hs k d D E ≤ θ j k D E * b / a j → a j * P.h / θ j k D E ≤ b :=
          fun {b} hb' => by
          rw [div_le_iff₀ hθj, mul_comm b]
          exact (le_div_iff₀' haj).1 (hh.trans hb')
        refine ⟨k, K j, a j * P.h / θ j k D E, K₃ j k D E, hctrl, ?_, fun x r hr hlt hrle hsec hvol =>
          hfirst x r hr ?_ hrle hsec (by rwa [one_div_mul_eq_div]), fun x r hr hlt hrle hback hvol =>
          h5 j k D E P S H hδ0 (hδ.trans hδj.2.1) hh0 (hh.trans hh5) hbo hb x r hr ?_ hrle hback
            (by rwa [one_div_mul_eq_div]), fun x r hr hrle hx =>
          h5' j k D E P S H hδ0 (hδ.trans hδj.2.2) hh0 (hh.trans hh5') hbo hb x r hr
            (hrle.trans (hσ hhρ)) ((hrle.trans (hσ hhr)).trans ?_) hx, ?_⟩
        · linarith [haX j _ ((le_max_right _ _).trans (le_max_left _ _) :
            9 * √(K j 0) ≤ X j)]
        · rw [div_lt_iff₀ hθj, mul_assoc, mul_lt_mul_iff_right₀ haj] at hlt
          linarith [mul_le_mul_of_nonneg_left (min_le_left (θ₇ j) (a j * θ₅ j k D E)) hr.le]
        · rw [div_lt_iff₀ hθj] at hlt
          refine lt_of_mul_lt_mul_left (hlt.trans_le ?_) haj.le
          linarith [mul_le_mul_of_nonneg_left (min_le_right (θ₇ j) (a j * θ₅ j k D E)) hr.le]
        · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (hrσ j k D E).le
        · have h2 := pow_le_pow_left₀ hh0.le (hh.trans hhσ) 2
          rw [mul_pow, Real.sq_sqrt (by positivity), mul_div_assoc',
            le_div_iff₀ (by positivity)] at h2
          rw [div_pow, mul_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left (by linarith : d ≤ S.finish)
            (mul_nonneg (sq_nonneg (a j)) (sq_nonneg (θ j k D E))),
            mul_le_mul_of_nonneg_left h2 (sq_nonneg (a j))]⟩
  choose ε hε hL9' using hL9 c hc
  choose δ₉ hδ₉ h₉ hh₉ h9 using hL9'
  have hlast : ∀ (k : ℕ) (d : ℝ) (D : Data), ∃ δ : ℝ, 0 < δ ∧ δ ≤ δs k D ∧
      ∀ hd : 0 < d, δ ≤ δ₉ k D d hd := fun k d D => by
    rcases le_or_gt d 0 with hd | hd
    · exact ⟨_, hδs k D, le_rfl, fun h => absurd h hd.not_gt⟩
    · exact ⟨_, lt_min (hδs k D) (hδ₉ k D d hd), min_le_left _ _, fun _ => min_le_right _ _⟩
  choose δl hδl hδls hδl9 using hlast
  have hlast : ∀ (k : ℕ) (d : ℝ) (D : Data) (E : Aux), ∃ h : ℝ, 0 < h ∧ h ≤ hs k d D E ∧
      ∀ hd : 0 < d, h ≤ h₉ k D d hd E := fun k d D E => by
    rcases le_or_gt d 0 with hd | hd
    · exact ⟨_, hhs k d D E, le_rfl, fun h => absurd h hd.not_gt⟩
    · exact ⟨_, lt_min (hhs k d D E) (hh₉ k D d hd E), min_le_left _ _, fun _ => min_le_right _ _⟩
  choose hl hhl hhls hhl9 using hlast
  let Good : ℕ → ℝ → SurgeryParams → ∀ S : Stage.{u}, History S → Prop := fun k d P S H =>
    ∃ D E, 0 < P.δ ∧ P.δ ≤ δl k d D ∧ 0 < P.h ∧ P.h ≤ hl k d D E ∧ Base k D E P S H
  have hGood₀ : ∀ {k d P S H}, Good k d P S H → Good₀ k d P S H :=
    fun {k d P S H} ⟨D, E, h1, h2, h3, h4, h5⟩ =>
      ⟨D, E, h1, h2.trans (hδls k d D), h3, h4.trans (hhls k d D E), h5⟩
  have hstable : ∀ k d P, History.IsTruncationStable (Good k d P) := fun k d P =>
    { drop_last := fun H B old ⟨D, E, h1, h2, h3, h4, h5⟩ =>
        ⟨D, E, h1, h2, h3, h4, (hBase k D E P).drop_last H B old h5⟩
      shorten_start := fun S t h h' ⟨D, E, h1, h2, h3, h4, h5⟩ =>
        ⟨D, E, h1, h2, h3, h4, (hBase k D E P).shorten_start S t h h' h5⟩
      shorten_surgery := fun H B old t h h' ⟨D, E, h1, h2, h3, h4, h5⟩ =>
        ⟨D, E, h1, h2, h3, h4, (hBase k D E P).shorten_surgery H B old t h h' h5⟩ }
  refine ⟨c, fun j => rbar j / 3, K', hc, fun j => by linarith [hrbar j],
    supply_almostGeometric hc Good hstable (fun g₀ h6 => ?_) (fun k => ⟨1, one_pos, ?_⟩)
      (fun k => ?_) fun k => ⟨ε k, hε k, ?_⟩⟩
  · obtain ⟨d, hd, h⟩ := hflow g₀ h6
    refine ⟨d, hd, fun k T hT => ?_⟩
    obtain ⟨D, hD⟩ := h k T hT
    obtain ⟨δ₁, hδ₁, E, hE⟩ := hD _ (hδl k d D)
    obtain ⟨P, S, H, h1, h2, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hE _ (hhl k d D E)
    exact ⟨P, S, H, h5, h6, h7, h8, h9,
      ⟨D, E, h1 ▸ hδ₁.1, h1 ▸ hδ₁.2, h2, h4, h10⟩, h11⟩
  · intro P S H d hd hbo _ _ hg hdt _ _
    obtain ⟨D, E, hδ0, hδ, hh0, hh, hb⟩ := hGood₀ hg
    refine hK' hbo hd (by linarith) fun j hj => ?_
    have hδj := hδle k D j hj
    have hhj := hle k d D E hd j hj
    simp only [hbound, le_min_iff] at hδj hhj
    exact (h7 j k D E P S H hδ0 (hδ.trans hδj.1) hh0 (hh.trans hhj.1.1) hbo hb).1
  · obtain ⟨e, he, h⟩ := hcurv k
    exact ⟨e, he, fun P S H d hd hbo hcaps h0 hg => h P S H d hd hbo hcaps h0 (hGood₀ hg)⟩
  · intro P S H d hd hbo hcaps h0 ⟨D, E, hδ0, hδ, hh0, hh, hb⟩
    exact h9 k D d hd E P S H hδ0 (hδ.trans (hδl9 k d D hd)) hh0 (hh.trans (hhl9 k d D E hd))
      hbo hcaps h0 hb

end Geometrisation
