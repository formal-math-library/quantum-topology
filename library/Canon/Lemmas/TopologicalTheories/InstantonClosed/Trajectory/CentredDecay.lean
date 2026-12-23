/-
All derivatives decay about the centres about which the velocity does.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.BrokenLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyNoBreaking

/-!
# Decay about two centres

Let paths leave one connection and have, near each time, all derivatives bounded in some gauge.
If the suprema of their velocities decay exponentially away from two times, all derivatives of the
velocities do so in the given gauge, at a smaller rate, and those of the connections are bounded:
no comparison of gauges is needed, as the bootstrap starts at the common start.  The same holds
for the components along paths of frames from a family with compact parameters, each constant
outside one interval, when one of the times is zero.

## Main results

* `FarTopology.InstantonClosed.exists_jets_decay_of_velocity_le`: decay of all derivatives.
* `FarTopology.InstantonClosed.exists_jets_le_of_moved_family`,
  `FarTopology.InstantonClosed.exists_jets_le_of_moved`: from fixed components to moving ones.
* `FarTopology.InstantonClosed.exists_jets_decay_of_frameFamily`,
  `FarTopology.InstantonClosed.exists_jets_decay_of_fixedComponents`: along paths of frames.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M] {e : OrientedFrame o}

/-- **All derivatives decay about the centres of the velocity.** -/
theorem exists_jets_decay_of_velocity_le {α : Form M} (hα : IsConnection α)
    (B : ℕ → List (Fin 3) → ℝ) {δ : ℝ} (hδ : 0 < δ) (K : ℝ) :
    ∃ (C : ℕ → List (Fin 3) → ℝ) (G : List (Fin 3) → ℝ), ∀ A : ℝ → Form M, IsSmoothPath A →
      (∀ t, IsConnection (A t)) →
      (∀ w i x, Tendsto (fun t => e.iteratedDeriv w (A t i) x) atBot
        (𝓝 (e.iteratedDeriv w (α i) x))) →
      (∀ t, ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ k u i x, ‖e.iteratedDeriv u
        (formVelocity^[k] (fun r => gaugeTransform e h (A r)) s i) x‖ ≤ B k u) →
      ∀ p q, p ≤ q → (∀ t i x, ‖formVelocity A t i x‖ ≤
        K * (Real.exp (-δ * |t - p|) + Real.exp (-δ * |t - q|))) →
      ∀ t i x, (∀ j w, ‖e.iteratedDeriv w (formVelocity^[j + 1] A t i) x‖ ≤
        C j w * (Real.exp (-(δ / 12) * |t - p|) + Real.exp (-(δ / 12) * |t - q|))) ∧
        ∀ w, ‖e.iteratedDeriv w (A t i) x‖ ≤ G w := by
  set δ' := δ / 12 with hδ'def
  have hδ' : 0 < δ' := by positivity
  obtain ⟨V, hV, hV'⟩ := exists_l2Inner_le_sq (M := M) e
  set ι := {a : (ℝ → Form M) × ℝ × ℝ // IsSmoothPath a.1 ∧ (∀ t, IsConnection (a.1 t)) ∧
    (∀ w i x, Tendsto (fun t => e.iteratedDeriv w (a.1 t i) x) atBot
      (𝓝 (e.iteratedDeriv w (α i) x))) ∧
    (∀ t, ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ k u i x, ‖e.iteratedDeriv u
      (formVelocity^[k] (fun r => gaugeTransform e h (a.1 r)) s i) x‖ ≤ B k u) ∧
    a.2.1 ≤ a.2.2 ∧ ∀ t i x, ‖formVelocity a.1 t i x‖ ≤
      K * (Real.exp (-δ * |t - a.2.1|) + Real.exp (-δ * |t - a.2.2|))}
  -- the variation from the start
  have hvar : ∀ (w : List (Fin 3)) (c d : ℝ), 0 < d → ∀ a : ι,
      (∀ t i x, ‖e.iteratedDeriv w (formVelocity a.1.1 t i) x‖ ≤
        c * (Real.exp (-d * |t - a.1.2.1|) + Real.exp (-d * |t - a.1.2.2|))) →
      ∀ t i x, ‖e.iteratedDeriv w (a.1.1 t i) x - e.iteratedDeriv w (α i) x‖ ≤ 16 * c / d := by
    rintro w c d hd ⟨⟨A, p, q⟩, hA, hA', hlim, hwin, hpq, hv⟩ hb t i x
    refine le_of_tendsto ((tendsto_const_nhds.sub (hlim w i x)).norm)
      (Eventually.of_forall fun s => ?_)
    exact norm_sub_le_of_two_centres' hd hpq
      (fun u => hasDerivAt_iteratedDeriv_family e (hA i) w u x) (fun u => hb u i x) s t
  choose Gα hGα using exists_norm_iteratedDeriv_connection_le e hα
  have key := exists_jets_bound_of_step (e := e) (A := fun a : ι => a.1.1) (S := fun _ => univ)
    (E := fun a t => (Real.exp (-δ' * |t - a.1.2.1|) + Real.exp (-δ' * |t - a.1.2.2|)) / 2)
    (R := Gα [] + 16 * K / δ) (fun a t _ i x => ?_) (fun w C => ⟨Gα w + 16 * (C / 2) / δ', ?_⟩)
    fun n R k => ?_
  · choose C hC using key.2
    choose G hG using key.1
    refine ⟨fun j w => C j w / 2, G, fun A hA hA' hlim hwin p q hpq hv t i x => ?_⟩
    exact ⟨fun j w => (hC j w ⟨(A, p, q), hA, hA', hlim, hwin, hpq, hv⟩ t trivial i x).trans_eq
      (by ring), fun w => hG w ⟨(A, p, q), hA, hA', hlim, hwin, hpq, hv⟩ t trivial i x⟩
  · have h := hvar [] K δ hδ a (fun t i x => a.2.2.2.2.2.2 t i x) t i x
    have h' : ‖α i x‖ ≤ Gα [] := hGα [] i x
    linarith [norm_le_norm_add_norm_sub' (a.1.1 t i x) (α i x),
      show ‖a.1.1 t i x - α i x‖ ≤ 16 * K / δ from h]
  · intro a hb t _ i x
    have h := hvar w (C / 2) δ' hδ' a
      (fun s j y => (hb s trivial j y).trans_eq (by ring)) t i x
    linarith [norm_le_norm_add_norm_sub' (e.iteratedDeriv w (a.1.1 t i) x)
      (e.iteratedDeriv w (α i) x), hGα w i x]
  · obtain ⟨C, -, hC⟩ := exists_step_of_windows (M := M) e B n R
      (H := V * (K * Real.exp δ) ^ 2 * 2 ^ 24) (by positivity) k
    refine ⟨C, ?_⟩
    rintro ⟨⟨A, p, q⟩, hA, hA', hlim, hwin, hpq, hv⟩ t - hbd
    have he1 : ∀ r : ℝ, Real.exp (-δ' * |r|) ≤ 1 := fun r =>
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hδ'.le) (abs_nonneg r))
    refine hC A hA hA' t _ (by positivity) (by linarith [he1 (t - p), he1 (t - q)]) (hwin t) hbd
      fun s hs => ?_
    have hK : 0 ≤ K := by
      obtain ⟨x⟩ : Nonempty M := inferInstance
      exact le_of_mul_le_mul_right (by rw [zero_mul]; exact (norm_nonneg _).trans (hv 0 0 x))
        (add_pos (Real.exp_pos (-δ * |0 - p|)) (Real.exp_pos (-δ * |0 - q|)))
    have hshift : ∀ c, Real.exp (-δ * |s - c|) ≤ Real.exp δ * Real.exp (-δ * |t - c|) := fun c => by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [abs_sub_le t s c, abs_le.2 ⟨(show -1 ≤ t - s by linarith [hs.2]),
        (show t - s ≤ 1 by linarith [hs.1])⟩]
    set a₁ := Real.exp (-δ' * |t - p|) with ha₁
    set b₁ := Real.exp (-δ' * |t - q|) with hb₁
    have hpow : ∀ c, Real.exp (-δ * |t - c|) = Real.exp (-δ' * |t - c|) ^ 12 := fun c => by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      rw [hδ'def]
      ring
    have ha0 : 0 ≤ a₁ := (Real.exp_pos _).le
    have hb0 : 0 ≤ b₁ := (Real.exp_pos _).le
    refine (hV' _ (K * Real.exp δ * (a₁ ^ 12 + b₁ ^ 12)) (by positivity) fun i x => ?_).trans ?_
    · refine (hv s i x).trans ?_
      rw [mul_assoc, mul_add (Real.exp δ), ha₁, hb₁, ← hpow, ← hpow]
      exact mul_le_mul_of_nonneg_left (add_le_add (hshift p) (hshift q)) hK
    · have h1 : (a₁ ^ 12 + b₁ ^ 12) ^ 2 ≤ (a₁ + b₁) ^ 24 :=
        (pow_le_pow_left₀ (by positivity) (pow_add_pow_le ha0 hb0 (by norm_num)) 2).trans_eq
          (by rw [← pow_mul])
      calc _ = V * (K * Real.exp δ) ^ 2 * (a₁ ^ 12 + b₁ ^ 12) ^ 2 := by ring
        _ ≤ V * (K * Real.exp δ) ^ 2 * (a₁ + b₁) ^ 24 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by rw [div_pow]; ring

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [ConnectedSpace M] in
/-- **From the fixed components to the moving ones**, uniformly for the paths of frames of a
family with parameters in a compact set. -/
theorem exists_jets_le_of_moved_family {f f' : OrientedFrame o} {G : ℝ → ℝ → OrientedFrame o}
    (hG : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (G p.1.1 p.1.2) p.2 a b)
    {J : Set ℝ} (hJ : IsCompact J) {R₀ : ℝ} (hGl : ∀ r ∈ J, ∀ t < -R₀, G r t = f)
    (hGr : ∀ r ∈ J, ∀ t > R₀, G r t = f') (S : ℕ → List (Fin 3) → ℝ)
    (U : List (Fin 3) → ℝ) (K : ℝ) :
    ∃ C : ℕ → List (Fin 3) → ℝ, ∀ r ∈ J, ∀ (A D : ℝ → Form M) (c t E : ℝ), IsSmoothPath D →
      (∀ᶠ q in 𝓝 t, A q = matForm (pathMatrix e (G r) (q + c)) (D q)) → 0 ≤ E → E ≤ 2 →
      (|t + c| ≤ R₀ + 1 → 1 ≤ K * E) →
      (∀ k v i x, ‖e.iteratedDeriv v (formVelocity^[k + 1] D t i) x‖ ≤ S k v * E) →
      (∀ v i x, ‖e.iteratedDeriv v (D t i) x‖ ≤ U v) →
      ∀ j w i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] A t i) x‖ ≤ C j w * E := by
  choose Kl hKl hKl' using fun w : List (Fin 3) =>
    exists_norm_iteratedDeriv_matForm_le e e (contMDiff_transition e f) w.length
  choose Kr hKr hKr' using fun w : List (Fin 3) =>
    exists_norm_iteratedDeriv_matForm_le e e (contMDiff_transition e f') w.length
  choose Km hKm hKm' using fun p : ℕ × List (Fin 3) =>
    exists_norm_iteratedDeriv_velocity_matForm_le e hJ
      (isCompact_Icc (a := -R₀ - 1) (b := R₀ + 1)) p.2.length (p.1 + 1)
      (fun q => pathMatrix e (G q)) hG
  set W := fun w : List (Fin 3) => (List.finite_length_le (Fin 3) w.length).toFinset
  set S' := fun k (w : List (Fin 3)) => ∑ v ∈ W w, |S k v|
  set U' := fun j (w : List (Fin 3)) => ∑ v ∈ W w, |U v| + ∑ k ∈ Finset.range (j + 1), 2 * S' k w
  refine ⟨fun j w => (Kl w + Kr w) * S' j w + Km (j, w) * U' j w * |K|,
    fun r₀ hr₀ A D c t E hD heq hE hE2 hmid hS hU j w i x => ?_⟩
  -- move the time by `c`
  set A₀ := fun r => A (r + -c)
  set D₀ := fun r => D (r + -c)
  have hD₀ : IsSmoothPath D₀ := fun i =>
    (hD i).comp ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd)
  have hback : t + c + -c = t := by ring
  have hvel : ∀ (Z : ℝ → Form M) k,
      formVelocity^[k] (fun r => Z (r + -c)) (t + c) = formVelocity^[k] Z t := fun Z k => by
    rw [iterate_formVelocity_comp_add]
    exact congrArg (formVelocity^[k] Z) hback
  have heq₀ : ∀ᶠ r in 𝓝 (t + c), A₀ r = matForm (pathMatrix e (G r₀) r) (D₀ r) := by
    have h : Tendsto (fun r => r + -c) (𝓝 (t + c)) (𝓝 t) := by
      simpa only [id_eq, hback] using tendsto_id.add_const (-c) (f := id) (x := 𝓝 (t + c))
    filter_upwards [h.eventually heq] with r hr
    simp only [A₀, D₀, hr, neg_add_cancel_right]
  have hS0 : ∀ k, 0 ≤ S' k w := fun k => Finset.sum_nonneg fun v _ => abs_nonneg _
  have hle : ∀ k, ∀ v : List (Fin 3), v.length ≤ w.length → ∀ a y,
      ‖e.iteratedDeriv v (formVelocity^[k + 1] D₀ (t + c) a) y‖ ≤ S' k w * E :=
    fun k v hv a y => by
      rw [show formVelocity^[k + 1] D₀ (t + c) = formVelocity^[k + 1] D t from hvel D _]
      exact (hS k v a y).trans (mul_le_mul_of_nonneg_right (le_sum_of_length_le (S k) hv) hE)
  have hU0 : 0 ≤ U' j w := add_nonneg (Finset.sum_nonneg fun v _ => abs_nonneg _)
    (Finset.sum_nonneg fun k _ => by linarith [hS0 k])
  rw [← show formVelocity^[j + 1] A₀ (t + c) = formVelocity^[j + 1] A t from hvel A _]
  -- where the frame is constant
  have hout : ∀ (g : OrientedFrame o) (K₁ : ℝ), (∀ᶠ r in 𝓝 (t + c), G r₀ r = g) →
      (∀ b : Form M, (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (b k)) → ∀ (y : M) (R : ℝ),
        (∀ v : List (Fin 3), v.length ≤ w.length → ∀ k, ‖e.iteratedDeriv v (b k) y‖ ≤ R) →
          ∀ u : List (Fin 3), u.length ≤ w.length → ∀ a,
            ‖e.iteratedDeriv u (matForm (e.transition g) b a) y‖ ≤ K₁ * R) →
      ‖e.iteratedDeriv w (formVelocity^[j + 1] A₀ (t + c) i) x‖ ≤ K₁ * S' j w * E := by
    intro g K₁ hev hK₁'
    have hev' : ∀ᶠ r in 𝓝 (t + c), A₀ r = matForm (e.transition g) (D₀ r) := by
      filter_upwards [hev, heq₀] with r hr hr'
      rw [hr', pathMatrix, hr]
    rw [(eventually_formVelocity_iterate_eq hev' (j + 1)).self_of_nhds,
      formVelocity_iterate_matForm _ hD₀, mul_assoc]
    exact hK₁' _ (fun k => contMDiff_slice (isSmoothPath_formVelocity_iterate hD₀ (j + 1) k) _) x _
      (fun v hv a => hle j v hv a x) w le_rfl i
  have hsplit : ∀ {r P Q : ℝ}, r ≤ P * E → P ≤ Q → r ≤ Q * E :=
    fun h h' => h.trans (mul_le_mul_of_nonneg_right h' hE)
  have hKU : 0 ≤ Km (j, w) * U' j w * |K| := by
    have := hKm (j, w)
    positivity
  rcases lt_or_ge (t + c) (-R₀ - 1) with ht | ht
  · exact hsplit (hout f (Kl w)
      ((eventually_lt_nhds (show t + c < -R₀ by linarith)).mono (hGl r₀ hr₀))
      (hKl' w)) (by nlinarith [hKr w, hS0 j])
  rcases le_or_gt (t + c) (R₀ + 1) with ht' | ht'
  · refine hsplit (P := Km (j, w) * U' j w * |K|) ?_ (by nlinarith [hKl w, hKr w, hS0 j])
    rw [(eventually_formVelocity_iterate_eq heq₀ (j + 1)).self_of_nhds]
    refine (hKm' (j, w) r₀ hr₀ _ hD₀ (t + c) ⟨ht, ht'⟩ (U' j w) (fun k hk v hv a y => ?_) w le_rfl
      i x).trans ?_
    · match k with
      | 0 =>
        refine le_add_of_le_of_nonneg (le_trans ?_ (le_sum_of_length_le U hv))
          (Finset.sum_nonneg fun k _ => by linarith [hS0 k])
        rw [show formVelocity^[0] D₀ (t + c) = formVelocity^[0] D t from hvel D 0]
        exact hU v a y
      | k + 1 =>
        exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun v _ => abs_nonneg _)
          (((hle k v hv a y).trans (by nlinarith [hS0 k])).trans (Finset.single_le_sum
            (f := fun k => 2 * S' k w) (fun k _ => by linarith [hS0 k])
            (Finset.mem_range.2 (show k < j + 1 by omega))))
    · rw [mul_assoc]
      exact le_mul_of_one_le_right (mul_nonneg (hKm _) hU0)
        ((hmid (abs_le.2 ⟨by linarith, ht'⟩)).trans
          (mul_le_mul_of_nonneg_right (le_abs_self K) hE))
  · exact hsplit (hout f' (Kr w)
      ((eventually_gt_nhds (show R₀ < t + c by linarith)).mono (hGr r₀ hr₀))
      (hKr' w)) (by nlinarith [hKl w, hS0 j])

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [ConnectedSpace M] in
/-- **From the fixed components to the moving ones.**  Where a path is moved by a translate of
frames constant outside an interval, bounds of all derivatives of the velocities of the fixed
components by multiples of a weight, and bounds of the components themselves, give bounds of the
same kind for the path, if the weight is bounded below inside the interval. -/
theorem exists_jets_le_of_moved {f f' : OrientedFrame o} {G : ℝ → OrientedFrame o}
    (hG : ∀ a b, IsSmoothFamily fun t x => e.transition (G t) x a b) {R₀ : ℝ}
    (hGl : ∀ t < -R₀, G t = f) (hGr : ∀ t > R₀, G t = f') (S : ℕ → List (Fin 3) → ℝ)
    (U : List (Fin 3) → ℝ) (K : ℝ) :
    ∃ C : ℕ → List (Fin 3) → ℝ, ∀ (A D : ℝ → Form M) (c t E : ℝ), IsSmoothPath D →
      (∀ᶠ r in 𝓝 t, A r = matForm (pathMatrix e G (r + c)) (D r)) → 0 ≤ E → E ≤ 2 →
      (|t + c| ≤ R₀ + 1 → 1 ≤ K * E) →
      (∀ k v i x, ‖e.iteratedDeriv v (formVelocity^[k + 1] D t i) x‖ ≤ S k v * E) →
      (∀ v i x, ‖e.iteratedDeriv v (D t i) x‖ ≤ U v) →
      ∀ j w i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] A t i) x‖ ≤ C j w * E := by
  obtain ⟨C, hC⟩ := exists_jets_le_of_moved_family (G := fun _ => G)
    (fun a b => (hG a b).comp (f := fun p : (ℝ × ℝ) × M => (p.1.2, p.2))
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    isCompact_singleton (fun _ _ => hGl) (fun _ _ => hGr) S U K
  exact ⟨C, fun A D => hC 0 rfl A D⟩

variable {e' : OrientedFrame o}

/-- **Along the paths of frames of a family** with parameters in a compact set, each constant
outside one interval, when one centre is zero. -/
theorem exists_jets_decay_of_frameFamily {F : ℝ → ℝ → OrientedFrame o}
    (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
    {J : Set ℝ} (hJ : IsCompact J) {R₀ : ℝ} (hFl : ∀ r ∈ J, ∀ t < -R₀, F r t = e)
    (hFr : ∀ r ∈ J, ∀ t > R₀, F r t = e') {α : Form M} (hα : IsConnection α)
    (B : ℕ → List (Fin 3) → ℝ) {δ : ℝ} (hδ : 0 < δ) (K : ℝ) :
    ∃ C : ℕ → List (Fin 3) → ℝ, ∀ r ∈ J, ∀ A : ℝ → Form M, IsSmoothPath A →
      (∀ t, IsConnection (A t)) →
      IsExpSmall e (Iic 0) (fun t => ((0 : M → ℍ[ℝ]), A t - α)) →
      (∀ t, ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ k u i x, ‖e.iteratedDeriv u
        (formVelocity^[k] (fun q => gaugeTransform e h (fixedComponents e (F r) A q)) s i) x‖ ≤
          B k u) →
      ∀ p q, p ≤ q → (p = 0 ∨ q = 0) →
      (∀ t i x, ‖formVelocity (fixedComponents e (F r) A) t i x‖ ≤
        K * (Real.exp (-δ * |t - p|) + Real.exp (-δ * |t - q|))) →
      ∀ j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] A t i) x‖ ≤
        C j w * (Real.exp (-(δ / 12) * |t - p|) + Real.exp (-(δ / 12) * |t - q|)) := by
  obtain ⟨C, G, hCG⟩ := exists_jets_decay_of_velocity_le (e := e) hα B hδ K
  obtain ⟨C', hC'⟩ := exists_jets_le_of_moved_family hF hJ hFl hFr C G
    (Real.exp (δ / 12 * (R₀ + 1)))
  refine ⟨C', fun r₀ hr₀ A hA hA' hα' hwin p q hpq h0 hv j w t i x => ?_⟩
  have hFs : IsSmoothFramePath e (F r₀) := isSmoothFramePath_of_smooth fun a b =>
    isSmoothFamily_member (F := fun q s y => e.transition (F q s) y a b) (hF a b) r₀
  have hD : IsSmoothPath (fixedComponents e (F r₀) A) := isSmoothPath_fixedComponents hFs hA
  have hstart : ∀ w i x,
      Tendsto (fun t => e.iteratedDeriv w (fixedComponents e (F r₀) A t i) x) atBot
      (𝓝 (e.iteratedDeriv w (α i) x)) := fun w i x =>
    (tendsto_iteratedDeriv_of_isExpSmall (fun t i => (hA' t i).1) hα (S := Iic 0) (s := id)
      (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hα' w i x).congr'
      ((eventually_lt_atBot (-R₀)).mono fun r hr => by
        simp only [id_eq, fixedComponents, symmMatrix, hFl r₀ hr₀ r hr, transition_self_eq_one,
          matForm_one])
  have hj := fun s a y => hCG _ hD (fun r => isConnection_fixedComponents hA' r) hstart hwin p q
    hpq hv s a y
  have he1 : ∀ r : ℝ, Real.exp (-(δ / 12) * |r|) ≤ 1 := fun r => Real.exp_le_one_iff.2
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg r))
  refine hC' r₀ hr₀ A _ 0 t _ hD (.of_forall fun r => by rw [add_zero, fixedComponents_symm])
    (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (by linarith [he1 (t - p), he1 (t - q)])
    (fun ht => ?_) (fun k v a y => (hj t a y).1 k v) (fun v a y => (hj t a y).2 v) j w i x
  rw [add_zero] at ht
  have h1 : 1 ≤ Real.exp (δ / 12 * (R₀ + 1)) * Real.exp (-(δ / 12) * |t|) := by
    rw [← Real.exp_add]
    exact Real.one_le_exp (by nlinarith)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rcases h0 with rfl | rfl
  · simpa only [sub_zero] using le_add_of_nonneg_right (Real.exp_pos _).le
  · simpa only [sub_zero] using le_add_of_nonneg_left (Real.exp_pos _).le

/-- **Along a path of frames** constant outside an interval, when one centre is zero. -/
theorem exists_jets_decay_of_fixedComponents {F : ℝ → OrientedFrame o}
    (hF : IsSmoothFramePath e F) {R₀ : ℝ} (hFl : ∀ t < -R₀, F t = e)
    (hFr : ∀ t > R₀, F t = e') {α : Form M} (hα : IsConnection α)
    (B : ℕ → List (Fin 3) → ℝ) {δ : ℝ} (hδ : 0 < δ) (K : ℝ) :
    ∃ C : ℕ → List (Fin 3) → ℝ, ∀ A : ℝ → Form M, IsSmoothPath A → (∀ t, IsConnection (A t)) →
      IsExpSmall e (Iic 0) (fun t => ((0 : M → ℍ[ℝ]), A t - α)) →
      (∀ t, ∃ h ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ k u i x, ‖e.iteratedDeriv u
        (formVelocity^[k] (fun r => gaugeTransform e h (fixedComponents e F A r)) s i) x‖ ≤
          B k u) →
      ∀ p q, p ≤ q → (p = 0 ∨ q = 0) → (∀ t i x, ‖formVelocity (fixedComponents e F A) t i x‖ ≤
        K * (Real.exp (-δ * |t - p|) + Real.exp (-δ * |t - q|))) →
      ∀ j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] A t i) x‖ ≤
        C j w * (Real.exp (-(δ / 12) * |t - p|) + Real.exp (-(δ / 12) * |t - q|)) := by
  obtain ⟨C, hC⟩ := exists_jets_decay_of_frameFamily (F := fun _ => F)
    (fun a b => (hF.smooth a b).comp (f := fun p : (ℝ × ℝ) × M => (p.1.2, p.2))
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    isCompact_singleton (fun _ _ => hFl) (fun _ _ => hFr) hα B hδ K
  exact ⟨C, fun A => hC 0 rfl A⟩

end FarTopology.InstantonClosed

end
