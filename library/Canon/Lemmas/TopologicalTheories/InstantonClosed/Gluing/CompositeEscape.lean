/-
Long solutions through two interpolations of value at most zero lose nothing between them.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyBubbleLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.NoEscape

/-!
# No bubbles and no escape in long composites

Let paths solve the equation of interpolating data about the times `-T n` and that of reversed data
about the times `T n`, with `T n` tending to infinity, and have value at most zero.  Both halves
have drops bounded by the whole and a constant, so near both times a subsequence has limits with
bubbles; between them and the ends lie three settled segments.  The two limits have nonnegative
values and a segment pays for its drop, so the value is zero and nothing is lost: the limits have
no bubbles, and deep inside the three segments the velocity tends to zero.

## Main results

* `FarTopology.InstantonClosed.exists_composite_drop_le`: the drop of the two halves.
* `FarTopology.InstantonClosed.exists_subseq_composite_quiet`: no bubbles and no escape, and
  no negative bound of the values.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] {e e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element}

section Translate

omit [T2Space M] in
/-- Times at which translates are settled, translated, are settled. -/
theorem IsSettled.translate {A : ℕ → ℝ → Form M} {hA : ∀ n t, IsConnection (A n t)}
    {τ a : ℕ → ℝ} {c : SeparationQuotient (GaugeSpace e)}
    (h : IsSettled P π (fun n t => A n (τ n + t)) (fun n _ => hA n _) a c) :
    IsSettled P π A hA (fun n => τ n + a n) c := fun R ε hε => by
  filter_upwards [h R ε hε] with n hn t ht
  have h' := hn (t - τ n) (by rwa [sub_sub])
  simpa only [add_sub_cancel] using h'

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The velocity of a translate is that of the path at the translated time. -/
theorem formVelocity_const_add (A : ℝ → Form M) (c t : ℝ) :
    formVelocity (fun s => A (c + s)) t = formVelocity A (c + t) :=
  funext fun i => funext fun x => deriv_comp_const_add (fun s => A s i x) c t

omit [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- Translates of smooth paths are smooth. -/
theorem isSmoothPath_const_add {A : ℝ → Form M} (hA : IsSmoothPath A) (c : ℝ) :
    IsSmoothPath fun t => A (c + t) := fun i =>
  (hA i).comp ((contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd)

/-- The functional falls along solutions of the flow equation. -/
theorem perturbedChernSimons_le_of_flow {A : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) {s t : ℝ} (hst : s ≤ t)
    (hflow : ∀ r ∈ Icc s t, formVelocity A r = vectorField P π (A r)) :
    perturbedChernSimons P π (A t) ≤ perturbedChernSimons P π (A s) :=
  sub_nonneg.1 (drop_mem_Icc hA hA' hst hflow le_rfl).1

end Translate

variable (H : Homotopy P π P' π') (K : Homotopy P' π' P π)

/-- **The drop of the two halves.**  For a path which solves the equation of the data about `-T`
and that of the reversed data about `T`, with the exponential ends, the drops up to and from the
time zero exceed the whole drop at most by a constant of the data. -/
theorem exists_composite_drop_le : ∃ C : ℝ, ∀ T : ℝ, 4 ≤ T → ∀ (u : ℝ → Form M) (α β : Form M),
    IsSmoothPath u → (∀ t, IsConnection (u t)) → IsConnection α → IsConnection β →
    (∀ t < T - 1, formVelocity u t = matForm (H.frameVelocity (t + T)) (u t) +
      starCurvature (H.frame (t + T)) (u t) + H.gradient (t + T) (u t)) →
    (∀ t > 1 - T, formVelocity u t = matForm (K.frameVelocity (t - T)) (u t) +
      starCurvature (K.frame (t - T)) (u t) + K.gradient (t - T) (u t)) →
    IsExpSmall e (Iic 0) (fun t => ((0 : M → ℍ[ℝ]), u t - α)) →
    IsExpSmall e (Ici 0) (fun t => ((0 : M → ℍ[ℝ]), u t - β)) →
      perturbedChernSimons P π α - perturbedChernSimons P' π' (u 0) ≤
          perturbedChernSimons P π α - perturbedChernSimons P π β + C ∧
        perturbedChernSimons P' π' (u 0) - perturbedChernSimons P π β ≤
          perturbedChernSimons P π α - perturbedChernSimons P π β + C := by
  obtain ⟨K₁, C₁, hK₁, hen₁⟩ := exists_components_energy_le_of_flow H
  obtain ⟨K₂, C₂, hK₂, hen₂⟩ := exists_components_energy_le_of_flow K
  refine ⟨max C₁ C₂, fun T hT u α β hu hu' hα hβ hH hK hul hur => ?_⟩
  have hl : ∀ t < -T, formVelocity u t = vectorField P π (u t) := fun t ht =>
    (hH t (by linarith)).trans (flowField_of_neg H (by linarith) _)
  have hm : ∀ t, 1 - T < t → t < T - 1 → formVelocity u t = vectorField P' π' (u t) :=
    fun t h h' => (hH t h').trans (flowField_of_one_lt H (by linarith) _)
  have hr : ∀ t > T + 1, formVelocity u t = vectorField P π (u t) := fun t ht =>
    (hK t (by linarith)).trans (flowField_of_one_lt K (by linarith) _)
  set CS := perturbedChernSimons P π
  set CS' := perturbedChernSimons P' π'
  -- the ends
  have h1 : CS (u (-T - 1)) ≤ CS α :=
    ge_of_tendsto (tendsto_perturbedChernSimons (P := P) (π := π) (Iic_mem_atBot 0)
      tendsto_abs_atBot_atTop hα hu' hul) (by
        filter_upwards [eventually_le_atBot (-T - 1)] with t ht
        exact perturbedChernSimons_le_of_flow hu hu' ht fun r hr => hl r (by linarith [hr.2]))
  have h4 : CS β ≤ CS (u (T + 2)) :=
    le_of_tendsto (tendsto_perturbedChernSimons (P := P) (π := π) (Ici_mem_atTop 0)
      tendsto_abs_atTop_atTop hβ hu' hur) (by
        filter_upwards [eventually_ge_atTop (T + 2)] with t ht
        exact perturbedChernSimons_le_of_flow hu hu' ht fun r hr' => hr r (by linarith [hr'.1]))
  -- the middle
  have h2 : CS' (u 0) ≤ CS' (u (-T + 2)) :=
    perturbedChernSimons_le_of_flow hu hu' (by linarith) fun r hr =>
      hm r (by linarith [hr.1]) (by linarith [hr.2])
  have h3 : CS' (u (T - 2)) ≤ CS' (u 0) :=
    perturbedChernSimons_le_of_flow hu hu' (by linarith) fun r hr =>
      hm r (by linarith [hr.1]) (by linarith [hr.2])
  -- across the interpolations
  have hH' := hen₁ (fun s => u (-T + s)) (isSmoothPath_const_add hu _) (fun s => hu' _) (-1)
    (by norm_num) 2 one_lt_two fun s hs => by
      rw [formVelocity_const_add, hH _ (by linarith [hs.2]), show -T + s + T = s by ring]
  have hK' := hen₂ (fun s => u (T + s)) (isSmoothPath_const_add hu _) (fun s => hu' _) (-2)
    (by norm_num) 2 one_lt_two fun s hs => by
      rw [formVelocity_const_add, hK _ (by linarith [hs.1]), show T + s - T = s by ring]
  have hH0 := nonneg_of_mul_nonneg_right
    ((setIntegral_nonneg measurableSet_Icc fun s _ => l2Inner_self_nonneg _).trans hH') hK₁
  have hK0 := nonneg_of_mul_nonneg_right
    ((setIntegral_nonneg measurableSet_Icc fun s _ => l2Inner_self_nonneg _).trans hK') hK₂
  simp only [← sub_eq_add_neg] at hH0 hK0
  constructor <;> linarith [le_max_left C₁ C₂, le_max_right C₁ C₂]

variable [ConnectedSpace M]

/-- Paths which eventually solve the equation of interpolating data on each interval, with drops
across the interpolation bounded, have limits with bubbles. -/
theorem exists_isContinuationBubbleLimit_of_drop (H : Homotopy P π P' π')
    (hjet : HasJetBounds P π) (hjet' : HasJetBounds P' π')
    (hjetH : HasFieldJetBounds e (continuationField H))
    (hcross : HasFieldContinuations e (continuationField H))
    (hgap : ∀ γ ∈ criticalSet P π, ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤ C₀ *
        ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun)
    (hgap' : ∀ γ ∈ criticalSet P' π', ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e'.toFun ≤ C₀ *
        ∫ x, pairInner (hessian P' π' γ u) (hessian P' π' γ u) x ∂Manifold.frameVolume e'.toFun)
    {A : ℕ → ℝ → Form M} (hAs : ∀ n, IsSmoothPath (A n)) (hA : ∀ n t, IsConnection (A n t))
    (hflow : ∀ a b : ℝ, ∀ᶠ n in atTop, ∀ t ∈ Icc a b, formVelocity (A n) t =
      matForm (H.frameVelocity t) (A n t) + starCurvature (H.frame t) (A n t) +
        H.gradient t (A n t))
    {E : ℝ} (hE : ∀ a < (0 : ℝ), ∀ b > (1 : ℝ), ∀ᶠ n in atTop,
      perturbedChernSimons P π (A n a) - perturbedChernSimons P' π' (A n b) ≤ E) :
    ∃ (χ : ℕ → ℕ) (p q : Form M) (w : ℝ → Form M) (h : H.IsFlowLine p q w) (S : Finset ℝ)
      (ℓ : ℝ → ℕ), StrictMono χ ∧ p ∈ criticalSet P π ∧ q ∈ criticalSet P' π' ∧
        IsContinuationBubbleLimit H (fun k => A (χ k)) (fun _ => hA _) w h.1 S ℓ := by
  obtain ⟨K₁, C₁, hK₁, hen⟩ := exists_components_energy_le_of_flow H
  refine exists_isContinuationBubbleLimit_of_eventually H hjet hjet' hjetH hcross hgap hgap' hAs hA
    hflow (E' := K₁ * (E + C₁)) fun a b _ => ?_
  filter_upwards [hflow (min a (-1)) (max b 2), hE (min a (-1))
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num)) (max b 2)
    (lt_of_lt_of_le one_lt_two (le_max_right _ _))] with n hn hn'
  have hc := continuous_energy e
    (isSmoothPath_fixedComponents (isSmoothFramePath_homotopy H) (hAs n))
  refine (setIntegral_mono_set hc.integrableOn_Icc (.of_forall fun s => l2Inner_self_nonneg _)
    (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)).eventuallyLE).trans
    ((hen (A n) (hAs n) (hA n) (min a (-1)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
      (max b 2) (lt_of_lt_of_le one_lt_two (le_max_right _ _)) hn).trans ?_)
  exact mul_le_mul_of_nonneg_left (by linarith) hK₁.le

variable [Finite (CriticalClass P π)] [Finite (CriticalClass P' π')] {f f' : Form M → ℝ}

/-- **No bubbles and no escape in long composites.**  If solutions through the two interpolations
have values at most `B₀ ≤ 0` then `B₀` is zero and, given times `s n`, a subsequence has bounded
velocity in bounded windows about both and velocity at most `ε` at those `s n` that lie deep inside
one of the three segments. -/
theorem exists_subseq_composite_quiet
    (hjet : HasJetBounds P π) (hjet' : HasJetBounds P' π')
    (hjetH : HasFieldJetBounds e (continuationField H))
    (hjetK : HasFieldJetBounds e' (continuationField K))
    (hcross : HasContinuations P π) (hcross' : HasContinuations P' π')
    (hcrossH : HasFieldContinuations e (continuationField H))
    (hcrossK : HasFieldContinuations e' (continuationField K))
    (hgap : ∀ γ ∈ criticalSet P π, ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e.toFun ≤ C₀ *
        ∫ x, pairInner (hessian P π γ u) (hessian P π γ u) x ∂Manifold.frameVolume e.toFun)
    (hgap' : ∀ γ ∈ criticalSet P' π', ∃ C₀ > 0, ∀ u, IsSmoothPair u → u.1 = 0 →
      ∫ x, pairInner u u x ∂Manifold.frameVolume e'.toFun ≤ C₀ *
        ∫ x, pairInner (hessian P' π' γ u) (hessian P' π' γ u) x ∂Manifold.frameVolume e'.toFun)
    (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
    (hinv' : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f' (gaugeTransform e' g X) = f' X)
    (hone : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p →
        1 ≤ f p - f q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P π q))
    (hone' : ∀ p ∈ criticalSet P' π', ∀ q ∈ criticalSet P' π', ∀ w, IsFlowLine P' π' p q w →
      perturbedChernSimons P' π' q < perturbedChernSimons P' π' p →
        1 ≤ f' p - f' q + 8 * (perturbedChernSimons P' π' p - perturbedChernSimons P' π' q))
    (hnonneg : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P' π', ∀ w, H.IsFlowLine p q w →
      0 ≤ f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q))
    (hnonneg' : ∀ p ∈ criticalSet P' π', ∀ q ∈ criticalSet P π, ∀ w, K.IsFlowLine p q w →
      0 ≤ f' p - f q + 8 * (perturbedChernSimons P' π' p - perturbedChernSimons P π q))
    {T : ℕ → ℝ} (hT : ∀ n, 4 ≤ T n) (hTtop : Tendsto T atTop atTop) {A : ℕ → ℝ → Form M}
    {α β : ℕ → Form M} (hA : ∀ n, IsSmoothPath (A n)) (hA' : ∀ n t, IsConnection (A n t))
    (hH : ∀ n, ∀ t < T n - 1, formVelocity (A n) t = matForm (H.frameVelocity (t + T n)) (A n t) +
      starCurvature (H.frame (t + T n)) (A n t) + H.gradient (t + T n) (A n t))
    (hK : ∀ n, ∀ t > 1 - T n, formVelocity (A n) t = matForm (K.frameVelocity (t - T n)) (A n t) +
      starCurvature (K.frame (t - T n)) (A n t) + K.gradient (t - T n) (A n t))
    (hleft : ∀ n, IsExpSmall e (Iic 0) (fun t => ((0 : M → ℍ[ℝ]), A n t - α n)))
    (hright : ∀ n, IsExpSmall e (Ici 0) (fun t => ((0 : M → ℍ[ℝ]), A n t - β n)))
    (hα : ∀ n, IsConnection (α n)) (hβ : ∀ n, IsConnection (β n)) {a z : Form M}
    (ha : a ∈ criticalSet P π) (hz : z ∈ criticalSet P π)
    (hαa : ∀ n, GaugeSpace.point (e := e) (α n) (hα n) = GaugeSpace.point a ha.1)
    (hβz : ∀ n, GaugeSpace.point (e := e) (β n) (hβ n) = GaugeSpace.point z hz.1)
    {B₀ : ℝ} (hB₀ : B₀ ≤ 0) (hval : ∀ n, f a - f z +
      8 * (perturbedChernSimons P π (α n) - perturbedChernSimons P π (β n)) ≤ B₀)
    (s : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ B₀ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ R : ℝ, ∃ V : ℝ, ∀ᶠ k in atTop, ∀ t, |t| ≤ R → ∀ i x,
        ‖(starCurvature (H.frame t) (A (φ k) (-T (φ k) + t)) +
            H.gradient t (A (φ k) (-T (φ k) + t))) i x‖ ≤ V ∧
          ‖(starCurvature (K.frame t) (A (φ k) (T (φ k) + t)) +
            K.gradient t (A (φ k) (T (φ k) + t))) i x‖ ≤ V) ∧
      ∀ᶠ k in atTop, ∀ i x,
        (s (φ k) ≤ -T (φ k) - φ k → ‖vectorField P π (A (φ k) (s (φ k))) i x‖ ≤ ε) ∧
        (|s (φ k)| ≤ T (φ k) - φ k → ‖vectorField P' π' (A (φ k) (s (φ k))) i x‖ ≤ ε) ∧
        (T (φ k) + φ k ≤ s (φ k) → ‖vectorField P π (A (φ k) (s (φ k))) i x‖ ≤ ε) := by
  classical
  set CS := perturbedChernSimons P π
  set CS' := perturbedChernSimons P' π'
  -- the equations of the three segments
  have hl : ∀ n, ∀ t < -T n, formVelocity (A n) t = vectorField P π (A n t) := fun n t ht =>
    (hH n t (by linarith [hT n])).trans (flowField_of_neg H (by linarith) _)
  have hm : ∀ n t, 1 - T n < t → t < T n →
      formVelocity (A n) t = vectorField P' π' (A n t) := fun n t h h' =>
    (hK n t h).trans (flowField_of_neg K (by linarith) _)
  have hr : ∀ n, ∀ t > T n + 1, formVelocity (A n) t = vectorField P π (A n t) := fun n t ht =>
    (hK n t (by linarith [hT n])).trans (flowField_of_one_lt K (by linarith) _)
  -- both halves have bounded drop
  obtain ⟨C, hC⟩ := exists_composite_drop_le H K
  set E := (f z - f a + B₀) / 8
  have hE : ∀ n, CS (α n) - CS (β n) ≤ E := fun n => by simp only [E]; linarith [hval n]
  have hlim := fun n => hC (T n) (hT n) (A n) (α n) (β n) (hA n) (hA' n) (hα n) (hβ n) (hH n)
    (hK n) (hleft n) (hright n)
  set B : ℕ → ℝ → Form M := fun n t => A n (-T n + t)
  set D : ℕ → ℝ → Form M := fun n t => A n (T n + t)
  have hB : ∀ a b : ℝ, ∀ᶠ n in atTop, ∀ t ∈ Icc a b, formVelocity (B n) t =
      matForm (H.frameVelocity t) (B n t) + starCurvature (H.frame t) (B n t) +
        H.gradient t (B n t) := fun a b =>
    (hTtop.eventually (eventually_gt_atTop (b + 1))).mono fun n hn t ht => by
      rw [formVelocity_const_add, hH n _ (by linarith [ht.2, hT n]),
        show -T n + t + T n = t by ring]
  have hD : ∀ a b : ℝ, ∀ᶠ n in atTop, ∀ t ∈ Icc a b, formVelocity (D n) t =
      matForm (K.frameVelocity t) (D n t) + starCurvature (K.frame t) (D n t) +
        K.gradient t (D n t) := fun a b =>
    (hTtop.eventually (eventually_gt_atTop (1 - a))).mono fun n hn t ht => by
      rw [formVelocity_const_add, hK n _ (by linarith [ht.1, hT n]),
        show T n + t - T n = t by ring]
  obtain ⟨χ₁, p, q, w, hw, S, ℓ, hχ₁, hp, hq, hlB⟩ := exists_isContinuationBubbleLimit_of_drop H
    hjet hjet' hjetH hcrossH hgap hgap' (A := B) (fun n => isSmoothPath_const_add (hA n) _)
    (fun n t => hA' n _) hB (E := E + C) fun a ha b hb => by
      filter_upwards [hTtop.eventually (eventually_gt_atTop b)] with n hn
      have h1 : CS (B n a) ≤ CS (α n) := ge_of_tendsto (tendsto_perturbedChernSimons (P := P)
        (π := π) (Iic_mem_atBot 0) tendsto_abs_atBot_atTop (hα n) (hA' n) (hleft n)) (by
          filter_upwards [eventually_le_atBot (-T n + a)] with t ht
          exact perturbedChernSimons_le_of_flow (hA n) (hA' n) ht fun r hr =>
            hl n r (by linarith [hr.2]))
      have h2 : CS' (A n 0) ≤ CS' (B n b) := perturbedChernSimons_le_of_flow (hA n) (hA' n)
        (by linarith) fun r hr => hm n r (by linarith [hr.1]) (by linarith [hr.2, hT n])
      linarith [(hlim n).1, hE n]
  obtain ⟨χ₂, q', p', w', hw', S', ℓ', hχ₂, hq', hp', hlD⟩ :=
    exists_isContinuationBubbleLimit_of_drop K hjet' hjet hjetK hcrossK hgap' hgap
      (A := fun n => D (χ₁ n)) (fun n => isSmoothPath_const_add (hA _) _) (fun n t => hA' _ _)
      (fun a b => hχ₁.tendsto_atTop.eventually (hD a b)) (E := E + C) fun a ha b hb => by
        filter_upwards [hχ₁.tendsto_atTop.eventually (hTtop.eventually (eventually_gt_atTop (-a)))]
          with n hn
        have h1 : CS (β (χ₁ n)) ≤ CS (D (χ₁ n) b) := le_of_tendsto (tendsto_perturbedChernSimons
          (P := P) (π := π) (Ici_mem_atTop 0) tendsto_abs_atTop_atTop (hβ _) (hA' _) (hright _)) (by
            filter_upwards [eventually_ge_atTop (T (χ₁ n) + b)] with t ht
            exact perturbedChernSimons_le_of_flow (hA _) (hA' _) ht fun r hr' =>
              hr _ r (by linarith [hr'.1]))
        have h2 : CS' (D (χ₁ n) a) ≤ CS' (A (χ₁ n) 0) := perturbedChernSimons_le_of_flow (hA _)
          (hA' _) (by linarith) fun r hr => hm _ r (by linarith [hr.1, hT (χ₁ n)])
            (by linarith [hr.2])
        linarith [(hlim (χ₁ n)).2, hE (χ₁ n)]
  set χ := χ₁ ∘ χ₂ with hχdef
  have hχ : StrictMono χ := hχ₁.comp hχ₂
  obtain ⟨R, -, hout₀⟩ := hlB.exists_isOuterLimit
  obtain ⟨R', -, hout'⟩ := hlD.exists_isOuterLimit
  have hout := hout₀.comp hχ₂
  set L := ∑ r ∈ S, (ℓ r : ℝ)
  set L' := ∑ r ∈ S', (ℓ' r : ℝ)
  -- settled times
  set G : ℕ → ℝ := fun n => min (T (χ n)) (χ n)
  have hG : Tendsto G atTop atTop := tendsto_atTop.2 fun r =>
    ((hTtop.comp hχ.tendsto_atTop).eventually (eventually_ge_atTop r)).and
      ((tendsto_natCast_atTop_atTop.comp hχ.tendsto_atTop).eventually (eventually_ge_atTop r))
      |>.mono fun n hn => le_min hn.1 hn.2
  obtain ⟨u, hu, huG, hsp, hsq, hmid⟩ := exists_inner_settled (fun n t => hA' _ _) hp.1 hq.1
    (isEndedSolution_of_isFlowLine H hw hq.1) hout hG
  obtain ⟨v, hv, hvG, hsq', hsp', hmid'⟩ := exists_inner_settled (fun n t => hA' _ _) hq'.1 hp'.1
    (isEndedSolution_of_isFlowLine K hw' hp'.1) hout' hG
  obtain ⟨c, hcG, hsa, hca⟩ := exists_settled_atBot (A := fun n => A (χ n)) (fun n => hA' _)
    (fun n => hα _) ha.1 (fun n => hαa _) (fun n => hleft _)
    (fun n => (eventually_lt_atBot (-T (χ n))).mono (hl _))
    fun n => max |s (χ n)| (T (χ n) + χ n)
  obtain ⟨d, hdG, hsz, hdz⟩ := exists_settled_atTop (A := fun n => A (χ n)) (fun n => hA' _)
    (fun n => hβ _) hz.1 (fun n => hβz _) (fun n => hright _)
    (fun n => (eventually_gt_atTop (T (χ n) + 1)).mono (hr _))
    fun n => max |s (χ n)| (T (χ n) + χ n)
  -- the drops
  set x : ℕ → ℝ := fun n => CS (A (χ n) (c n)) - CS (A (χ n) (-T (χ n) + -u n))
  set y : ℕ → ℝ := fun n =>
    CS' (A (χ n) (-T (χ n) + u n)) - CS' (A (χ n) (T (χ n) + -v n))
  set y' : ℕ → ℝ := fun n => CS (A (χ n) (T (χ n) + v n)) - CS (A (χ n) (d n))
  have hin : ∀ᶠ n in atTop, c n ≤ -T (χ n) + -u n ∧ -T (χ n) + u n ≤ T (χ n) + -v n ∧
      T (χ n) + v n ≤ d n := by
    filter_upwards [huG 0, hvG 0] with n hn hn'
    have h1 := min_le_left (T (χ n)) (χ n : ℝ)
    have h2 := min_le_right (T (χ n)) (χ n : ℝ)
    have h3 := le_max_right |s (χ n)| (T (χ n) + χ n)
    have h4 : (0 : ℝ) ≤ n := n.cast_nonneg
    exact ⟨by linarith [hcG n], by linarith, by linarith [hdG n]⟩
  set M₀ := CS p - CS' q + L
  set M₁ := CS' q' - CS p' + L'
  set W := E + 5 - M₀ - M₁
  have hbox : ∀ᶠ n in atTop,
      (x n, y n, y' n) ∈ Icc (0 : ℝ) W ×ˢ (Icc (0 : ℝ) W ×ˢ Icc (0 : ℝ) W) := by
    filter_upwards [hin, hmid.eventually (eventually_ge_nhds (sub_one_lt M₀)),
      hmid'.eventually (eventually_ge_nhds (sub_one_lt M₁)),
      hca.eventually (eventually_le_nhds one_pos),
      hdz.eventually (eventually_ge_nhds (show (-1 : ℝ) < 0 by norm_num))] with n hi h1 h2 h3 h4
    have hx : 0 ≤ x n := sub_nonneg.2 (perturbedChernSimons_le_of_flow (hA _) (hA' _) hi.1
      fun r hr => hl _ r (by linarith [hr.2, hu n]))
    have hy : 0 ≤ y n := sub_nonneg.2 (perturbedChernSimons_le_of_flow (hA _) (hA' _) hi.2.1
      fun r hr => hm _ r (by linarith [hr.1, hu n]) (by linarith [hr.2, hv n]))
    have hy' : 0 ≤ y' n := sub_nonneg.2 (perturbedChernSimons_le_of_flow (hA _) (hA' _) hi.2.2
      fun r hr' => hr _ r (by linarith [hr'.1, hv n]))
    have := hE (χ n)
    simp only [Function.comp_apply, χ] at h1 h2 h3 h4 hx hy hy' this ⊢
    simp only [x, y, y', χ, Function.comp_apply] at hx hy hy' ⊢
    refine ⟨⟨hx, ?_⟩, ⟨hy, ?_⟩, hy', ?_⟩ <;> linarith
  obtain ⟨⟨x₀, y₀, z₀⟩, hmem, θ, hθ, hθlim⟩ :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).tendsto_subseq' hbox.frequently
  obtain ⟨⟨hx0, -⟩, ⟨hy0, -⟩, hz0, -⟩ := hmem
  have hxθ : Tendsto (fun k => x (θ k)) atTop (𝓝 x₀) := (continuous_fst.tendsto _).comp hθlim
  have hyθ : Tendsto (fun k => y (θ k)) atTop (𝓝 y₀) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hθlim
  have hzθ : Tendsto (fun k => y' (θ k)) atTop (𝓝 z₀) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hθlim
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hθ.tendsto_atTop.eventually hin).and
    ((hxθ.eventually (eventually_le_nhds (lt_add_one x₀))).and
      ((hyθ.eventually (eventually_le_nhds (lt_add_one y₀))).and
        (hzθ.eventually (eventually_le_nhds (lt_add_one z₀))))))
  set η : ℕ → ℕ := fun k => θ (N + k)
  have hη : StrictMono η := hθ.comp fun i j h => Nat.add_lt_add_left h N
  have hN' := fun k => hN (N + k) (Nat.le_add_right N k)
  have hsh : StrictMono fun k => N + k := fun i j h => Nat.add_lt_add_left h N
  -- the three segments
  have hsegl := isSegmentSeq_of_solution (P := P) (π := π) (A := fun k => A (χ (η k)))
    (fun k => hA _) (fun k => hA' _) (fun k => (hN' k).1.1)
    fun k t ht => hl _ t (by linarith [ht.2, hu (η k)])
  have hsegm := isSegmentSeq_of_solution (P := P') (π := π') (A := fun k => A (χ (η k)))
    (fun k => hA _) (fun k => hA' _) (fun k => (hN' k).1.2.1)
    fun k t ht => hm _ t (by linarith [ht.1, hu (η k)]) (by linarith [ht.2, hv (η k)])
  have hsegr := isSegmentSeq_of_solution (P := P) (π := π) (A := fun k => A (χ (η k)))
    (fun k => hA _) (fun k => hA' _) (fun k => (hN' k).1.2.2)
    fun k t ht => hr _ t (by linarith [ht.1, hv (η k)])
  have hliml := hasBubbleLimits_segments hjet hcross hgap (A := fun k => A (χ (η k)))
    (fun k => hA _) (fun k => hA' _) (a := fun k => c (η k))
    (b := fun k => -T (χ (η k)) + -u (η k))
    (fun k t ht => hl _ t (by linarith [ht.2, hu (η k)])) (E := x₀ + 1) fun k => (hN' k).2.1
  have hlimm := hasBubbleLimits_segments hjet' hcross' hgap' (A := fun k => A (χ (η k)))
    (fun k => hA _) (fun k => hA' _) (a := fun k => -T (χ (η k)) + u (η k))
    (b := fun k => T (χ (η k)) + -v (η k))
    (fun k t ht => hm _ t (by linarith [ht.1, hu (η k)]) (by linarith [ht.2, hv (η k)]))
    (E := y₀ + 1) fun k => (hN' k).2.2.1
  have hlimr := hasBubbleLimits_segments hjet hcross hgap (A := fun k => A (χ (η k)))
    (fun k => hA _) (fun k => hA' _) (a := fun k => T (χ (η k)) + v (η k))
    (b := fun k => d (η k))
    (fun k t ht => hr _ t (by linarith [ht.1, hv (η k)])) (E := z₀ + 1) fun k => (hN' k).2.2.2
  have hs1 := (IsSettled.translate (A := fun n => A (χ n)) (hA := fun n => hA' _)
    (τ := fun n => -T (χ n)) hsp).comp hη
  have hs2 := (IsSettled.translate (A := fun n => A (χ n)) (hA := fun n => hA' _)
    (τ := fun n => -T (χ n)) hsq).comp hη
  have hs3 := (IsSettled.translate (A := fun n => A (χ n)) (hA := fun n => hA' _)
    (τ := fun n => T (χ n)) hsq').comp hη
  have hs4 := (IsSettled.translate (A := fun n => A (χ n)) (hA := fun n => hA' _)
    (τ := fun n => T (χ n)) hsp').comp hη
  -- the values leave nothing to be lost
  obtain ⟨c₁, hc₁, hc₁'⟩ := exists_pos_mul_le_of_isSettled hinv hone
  obtain ⟨c₂, hc₂, hc₂'⟩ := exists_pos_mul_le_of_isSettled hinv' hone'
  have hx := hxθ.comp hsh.tendsto_atTop
  have hy := hyθ.comp hsh.tendsto_atTop
  have hy' := hzθ.comp hsh.tendsto_atTop
  have i1 := hc₁' hsegl hliml ha hp (hsa.comp hη) hs1 hx
  have i2 := hc₂' hsegm hlimm hq hq' hs2 hs3 hy
  have i3 := hc₁' hsegr hlimr hp' hz hs4 (hsz.comp hη) hy'
  have htot : x₀ + M₀ + y₀ + M₁ + z₀ ≤ E := by
    have h := (((((hxθ.add (hmid.comp hθ.tendsto_atTop)).add hyθ).add
      (hmid'.comp hθ.tendsto_atTop)).add hzθ).sub (hca.comp hθ.tendsto_atTop)).add
      (hdz.comp hθ.tendsto_atTop)
    simp only [sub_zero, add_zero] at h
    refine le_of_tendsto h (.of_forall fun k => ?_)
    have := hE (χ (θ k))
    simp only [x, y, y', Function.comp_apply, χ] at this ⊢
    linarith
  have h1 := hnonneg p hp q hq w hw
  have h2 := hnonneg' q' hq' p' hp' w' hw'
  have hL : 0 ≤ L := Finset.sum_nonneg fun r _ => Nat.cast_nonneg _
  have hL' : 0 ≤ L' := Finset.sum_nonneg fun r _ => Nat.cast_nonneg _
  have hcx := mul_nonneg hc₁.le hx0
  have hcy := mul_nonneg hc₂.le hy0
  have hcz := mul_nonneg hc₁.le hz0
  simp only [M₀, M₁, E, CS, CS'] at htot
  have hB0 : 0 ≤ B₀ := by linarith
  have hx00 : x₀ = 0 := (mul_eq_zero_iff_left hc₁.ne').1 (by linarith)
  have hy00 : y₀ = 0 := (mul_eq_zero_iff_left hc₂.ne').1 (by linarith)
  have hz00 : z₀ = 0 := (mul_eq_zero_iff_left hc₁.ne').1 (by linarith)
  have hempty : ∀ (S : Finset ℝ) (ℓ : ℝ → ℕ), (∀ r ∈ S, 1 ≤ ℓ r) → ∑ r ∈ S, (ℓ r : ℝ) ≤ 0 →
      S = ∅ := fun S ℓ h hs => Finset.eq_empty_of_forall_notMem fun r hr => by
    have h1 : (1 : ℝ) ≤ ℓ r := by exact_mod_cast h r hr
    linarith [Finset.single_le_sum (f := fun r => (ℓ r : ℝ)) (fun _ _ => Nat.cast_nonneg _) hr]
  have hS := hempty S ℓ hlB.one_le (show L ≤ 0 by linarith)
  have hS' := hempty S' ℓ' hlD.one_le (show L' ≤ 0 by linarith)
  refine ⟨hB0, fun k => χ (η k), hχ.comp hη, fun r => ?_, ?_⟩
  · obtain ⟨V, hV⟩ := hlB.velocity (Icc (-r) r) isCompact_Icc (by simp [hS])
    obtain ⟨V', hV'⟩ := hlD.velocity (Icc (-r) r) isCompact_Icc (by simp [hS'])
    refine ⟨max V V', ?_⟩
    filter_upwards [hη.tendsto_atTop.eventually (hχ₂.tendsto_atTop.eventually hV),
      hη.tendsto_atTop.eventually hV'] with k hk hk' t ht i x
    exact ⟨(hk t (abs_le.1 ht) i x).trans (le_max_left _ _),
      (hk' t (abs_le.1 ht) i x).trans (le_max_right _ _)⟩
  -- deep inside the segments
  subst hx00 hy00 hz00
  set σ : ℕ → ℝ := fun k => s (χ (η k))
  have hmarg : ∀ r : ℝ, ∀ᶠ k in atTop,
      c (η k) + r ≤ -max |σ k| (T (χ (η k)) + χ (η k)) ∧
      max |σ k| (T (χ (η k)) + χ (η k)) + r ≤ d (η k) ∧
      u (η k) + r ≤ min (T (χ (η k))) (χ (η k)) ∧
      v (η k) + r ≤ min (T (χ (η k))) (χ (η k)) := fun r => by
    filter_upwards [hη.tendsto_atTop.eventually (huG r), hη.tendsto_atTop.eventually (hvG r),
      hη.tendsto_atTop.eventually
        ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop r)] with k h1 h2 h3
    exact ⟨by linarith [hcG (η k)], by linarith [hdG (η k)], h1, h2⟩
  have e1 := eventually_velocity_le_of_drop_zero hsegl hliml hx
    (τ := fun k => min (σ k) (-T (χ (η k)) - χ (η k)))
    (fun r => (hmarg r).mono fun k hk => by
      rcases min_choice (σ k) (-T (χ (η k)) - χ (η k)) with h | h <;> rw [h] <;>
        linarith [neg_abs_le (σ k), le_max_left |σ k| (T (χ (η k)) + χ (η k)),
          le_max_right |σ k| (T (χ (η k)) + χ (η k)), hk.1])
    (fun r => (hmarg r).mono fun k hk => by
      linarith [min_le_right (σ k) (-T (χ (η k)) - χ (η k)), hk.2.2.1,
        min_le_right (T (χ (η k))) (χ (η k) : ℝ)]) hε
  have e2 := eventually_velocity_le_of_drop_zero hsegm hlimm hy
    (τ := fun k => if |σ k| ≤ T (χ (η k)) - χ (η k) then σ k else 0)
    (fun r => (hmarg r).mono fun k hk => by
      split_ifs with h
      · linarith [(abs_le.1 h).1, hk.2.2.1, min_le_right (T (χ (η k))) (χ (η k) : ℝ)]
      · linarith [hk.2.2.1, min_le_left (T (χ (η k))) (χ (η k) : ℝ)])
    (fun r => (hmarg r).mono fun k hk => by
      split_ifs with h
      · linarith [(abs_le.1 h).2, hk.2.2.2, min_le_right (T (χ (η k))) (χ (η k) : ℝ)]
      · linarith [hk.2.2.2, min_le_left (T (χ (η k))) (χ (η k) : ℝ)]) hε
  have e3 := eventually_velocity_le_of_drop_zero hsegr hlimr hy'
    (τ := fun k => max (σ k) (T (χ (η k)) + χ (η k)))
    (fun r => (hmarg r).mono fun k hk => by
      linarith [le_max_right (σ k) (T (χ (η k)) + χ (η k)), hk.2.2.2,
        min_le_right (T (χ (η k))) (χ (η k) : ℝ)])
    (fun r => (hmarg r).mono fun k hk => by
      rcases max_choice (σ k) (T (χ (η k)) + χ (η k)) with h | h <;> rw [h] <;>
        linarith [le_abs_self (σ k), le_max_left |σ k| (T (χ (η k)) + χ (η k)),
          le_max_right |σ k| (T (χ (η k)) + χ (η k)), hk.2.1]) hε
  filter_upwards [e1, e2, e3] with k h1 h2 h3 i x
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1' := h1 i x
    rwa [min_eq_left h] at h1'
  · have h2' := h2 i x
    rwa [if_pos h] at h2'
  · have h3' := h3 i x
    rwa [max_eq_left h] at h3'

end FarTopology.InstantonClosed

end
