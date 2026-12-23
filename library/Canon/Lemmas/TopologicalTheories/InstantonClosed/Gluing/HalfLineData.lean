/-
The half-line at one broken solution from glued solutions.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.EndPoints
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HalfLines
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PointMap
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalNear
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.UniformEndDecay

/-!
# The half-line at a broken solution

Glued solutions near the spliced paths of a broken solution, in temporal gauge with a time
component that tends to zero, have far out the classes of the pieces.  If they contain what comes
near the spliced paths and are injective at short distances they make a half-line as asked for in
`exists_halfLines`: another parametrisation of the trajectory moves the length by a constant, and
the gauge to the common end is fixed up to sign.

* `FarTopology.InstantonClosed.eventually_norm_preglue_shift_sub_le`: spliced paths of translated
  pieces.
* `FarTopology.InstantonClosed.exists_halfLine_before`,
  `FarTopology.InstantonClosed.exists_halfLine_after`: the half-lines.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

section Shift

variable {M : Type} {β : Form M} {A A' : ℝ → Form M}

/-- **Spliced paths of translated pieces.**  Pieces translated by `d + c` and `d - c` and spliced
at length `T` are uniformly near the pieces spliced at `T + c` read `d` later, for large `T`. -/
theorem eventually_norm_preglue_shift_sub_le
    (hA : ∀ ε > 0, ∀ᶠ t in atTop, ∀ a x, ‖A t a x - β a x‖ ≤ ε)
    (hA' : ∀ ε > 0, ∀ᶠ t in atBot, ∀ a x, ‖A' t a x - β a x‖ ≤ ε) (c d : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ t a x,
      ‖preglue β (fun s => A (s + (d + c))) (fun s => A' (s + (d - c))) T t a x -
        preglue β A A' (T + c) (t + d) a x‖ ≤ ε := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hA (ε / 2) (half_pos hε))
  obtain ⟨R', hR'⟩ := eventually_atBot.1 (hA' (ε / 2) (half_pos hε))
  filter_upwards [eventually_ge_atTop (max |R| |R'| + |c| + 2 * |d| + 1)] with T hT t a x
  have hsplit : preglue β (fun s => A (s + (d + c))) (fun s => A' (s + (d - c))) T t a x -
      preglue β A A' (T + c) (t + d) a x = (spliceCutOff t - spliceCutOff (t + d)) •
        ((A (t + d + (T + c)) a x - β a x) - (A' (t + d - (T + c)) a x - β a x)) := by
    simp only [preglue, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      show t + T + (d + c) = t + d + (T + c) by ring,
      show t - T + (d - c) = t + d - (T + c) by ring]
    module
  rw [hsplit]
  by_cases hz : spliceCutOff t = spliceCutOff (t + d)
  · simp [hz, hε.le]
  have ht : |t| ≤ 1 + |d| := by
    by_contra h
    push Not at h
    rcases lt_abs.1 h with h' | h'
    · exact hz (by rw [spliceCutOff_of_ge (by linarith [abs_nonneg d]),
        spliceCutOff_of_ge (by linarith [neg_abs_le d])])
    · exact hz (by rw [spliceCutOff_of_le (by linarith [abs_nonneg d]),
        spliceCutOff_of_le (by linarith [le_abs_self d])])
  have hb := abs_le.1 ht
  have h1 := hR (t + d + (T + c)) (by
    linarith [le_max_left |R| |R'|, le_abs_self R, neg_abs_le c, neg_abs_le d]) a x
  have h2 := hR' (t + d - (T + c)) (by
    linarith [le_max_right |R| |R'|, neg_abs_le R', neg_abs_le c, le_abs_self d]) a x
  rw [norm_smul, Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ((norm_sub_le _ _).trans
    (by linarith))
  obtain ⟨u₀, u₁⟩ := spliceCutOff_mem t
  obtain ⟨v₀, v₁⟩ := spliceCutOff_mem (t + d)
  rw [abs_le]
  constructor <;> linarith

end Shift

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e f : OrientedFrame o}

variable [MeasurableSpace M] [BorelSpace M] {e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- A trajectory is bounded. -/
theorem exists_norm_le_flowLine [CompactSpace M] {α β : Form M}
    (hα : IsConnection α) (hβ : IsConnection β) {A : ℝ → Form M}
    (hA : InstantonFloer.Closed.IsFlowLine P π α β A) :
    ∃ R, ∀ t a x, ‖A t a x‖ ≤ R := by
  obtain ⟨δ, hδ, C, hC0, hC⟩ := exists_hasCBound_one_of_isExpSmall hA.2.2.2.1
  obtain ⟨δ', hδ', C', hC0', hC'⟩ := exists_hasCBound_one_of_isExpSmall hA.2.2.2.2
  obtain ⟨Rα, hRα0, hRα⟩ := hα.exists_norm_le
  obtain ⟨Rβ, hRβ0, hRβ⟩ := hβ.exists_norm_le
  refine ⟨|C| + |C'| + (Rα + Rβ), fun t a x => ?_⟩
  rcases le_total t 0 with h | h
  · have h1 := (norm_le_of_hasCBound (hC t h) a x).trans
      ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
        (mul_le_of_le_one_right (abs_nonneg C) (Real.exp_le_one_iff.2 (by
          nlinarith [abs_nonneg t]))))
    simp only [Pi.sub_apply] at h1
    linarith [norm_le_insert' (A t a x) (α a x), h1, hRα a x, abs_nonneg C']
  · have h1 := (norm_le_of_hasCBound (hC' t h) a x).trans
      ((mul_le_mul_of_nonneg_right (le_abs_self C') (Real.exp_pos _).le).trans
        (mul_le_of_le_one_right (abs_nonneg C') (Real.exp_le_one_iff.2 (by
          nlinarith [abs_nonneg t]))))
    simp only [Pi.sub_apply] at h1
    linarith [norm_le_insert' (A t a x) (β a x), h1, hRβ a x, abs_nonneg C]

variable (d : OrientationData P π)

/-- Gauges which carry a representative to one connection differ by a sign, so act equally. -/
theorem gaugeTransform_eq_of_rep_eq {b : IrreducibleCriticalClass P π} {g h : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) (hh : h ∈ gaugeGroup M)
    (heq : gaugeTransform e g (d.rep b) = gaugeTransform e h (d.rep b))
    (F : OrientedFrame o) (X : Form M) : gaugeTransform F g X = gaugeTransform F h X := by
  have hs := star_mem_gaugeGroup hh
  have h' := gaugeTransform_eq_self_of_rep d (mul_mem_gaugeGroup hg hs)
    (by rw [gaugeTransform_mul e hg hs, heq, gaugeTransform_star_gaugeTransform hh]) F X
  rw [gaugeTransform_mul F hg hs] at h'
  conv_rhs => rw [← h']
  simpa using (gaugeTransform_star_gaugeTransform (e := F) hs (gaugeTransform F g X)).symm

/-- **Trajectories of one orbit to one class** are translates with the same gauge at the end. -/
theorem exists_translate_of_orbit_eq [CompactSpace M] [T2Space M]
    {a b : IrreducibleCriticalClass P π} {A L : ℝ → Form M} {h k : M → ℍ[ℝ]}
    (hA : (A, h) ∈ indexOneTrajectories d a b) (hL : (L, k) ∈ indexOneTrajectories d a b)
    (hO : translationOrbit L = translationOrbit A) :
    (∃ r, L = fun t => A (t + r)) ∧
      ∀ (F : OrientedFrame o) X, gaugeTransform F k X = gaugeTransform F h X := by
  obtain ⟨r, hr⟩ : L ∈ translationOrbit A := hO ▸ ⟨0, by simp⟩
  refine ⟨⟨r, hr⟩, gaugeTransform_eq_of_rep_eq d (b := b) hL.1 hA.1 ?_⟩
  have h₁ := isFlowLine_translate hA.2.1 (isConnection_rep d a)
    (isConnection_gaugeTransform e hA.1 (isConnection_rep d b)) r
  rw [← hr] at h₁
  exact (ends_eq_of_isFlowLine hL.2.1 h₁).2

variable [CompactSpace M] [T2Space M] {d} {d' : OrientationData P' π'} {H : Homotopy P π P' π'}
  {a : IrreducibleCriticalClass P π} {c : IrreducibleCriticalClass P' π'}

omit [T2Space M] in
/-- The frames of a homotopy have bounded transition. -/
theorem exists_abs_transition_frame_le :
    ∃ Λ : ℝ, ∀ t a b x, |e.transition (H.frame t) x a b| ≤ Λ := by
  obtain ⟨Λ, -, hΛ⟩ := exists_abs_transition_le (e := e) H.smooth_frame (a₀ := 0) (b₀ := 1)
    (fun t ht => by rw [H.frame_left t ht, H.frame_left 0 le_rfl])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl])
  exact ⟨Λ, hΛ⟩

/-- **The half-line before.**  Let `A` be the trajectory of a broken solution before, let points
`E T` be the transforms to the temporal gauge of paths near `A` spliced to the solution, with time
components tending to zero, continuous in `T`, injective at short distances, containing what comes
near the spliced paths, and reading `σ`.  Then they are a half-line at the broken solution. -/
theorem exists_halfLine_before (p : brokenBefore H d d' a c) (hab : a ≠ p.1.1) {A : ℝ → Form M}
    {h : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d a p.1.1)
    (hO : translationOrbit A = p.1.2.1) (g : moduliSpace H d d' a c → moduliSpace H d d' a c → ℝ)
    (σ : ℤ) {δ T₁ : ℝ} (hδ : 0 < δ) {E : ℝ → moduliSpace H d d' a c}
    (hEc : ContinuousOn E (Ici T₁)) {P₀ : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])}
    (hP : ∀ T t i x, P₀ T (t, x) i = preglue (gaugeTransform e h (d.rep p.1.1)) A
      (fun s => gaugeTransform (H.frame s) h (p.1.2.2 s)) T (t + T) i x)
    {B : ℝ → ℝ → Form M} {γ u : ℝ → ℝ → M → ℍ[ℝ]} {ρ : ℝ → ℝ}
    (hE : ∀ᶠ T in atTop, ∀ t x i,
      (E T).1 (t, x) i = gaugeTransform (H.frame t) (u T t) (B T t) i x)
    (hu : ∀ᶠ T in atTop, IsSmoothFamily (γ T) ∧ (∀ t x, (γ T t x).re = 0) ∧ IsSmoothFamily (u T) ∧
      (∀ t, u T t ∈ gaugeGroup M) ∧
      (∀ t x, HasDerivAt (fun r => u T r x) (-γ T t x * u T t x) t) ∧
      (∀ x, Tendsto (fun t => u T t x) atBot (𝓝 1)) ∧
      ∀ i x, Tendsto (fun t => e.deriv i (u T t) x) atBot (𝓝 0))
    (hγ : ∀ᶠ T in atTop, ∀ t x, ‖γ T t x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (γ T t) x‖ ≤ ρ T * Real.exp (-δ * |t|))
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hBP : ∀ ε > 0, ∀ᶠ T in atTop, ∀ t i x, ‖B T t i x - P₀ T (t, x) i‖ ≤ ε)
    (hshort : ∃ η > 0, ∃ T₂, ∀ T, T₂ ≤ T → ∀ T', T < T' → T' ≤ T + η → E T ≠ E T')
    (hsurj : ∀ (F : ℕ → moduliSpace H d d' a c) (S : ℕ → ℝ), Tendsto S atTop atTop →
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ z, ‖(F n).1 z - P₀ (S n) z‖ ≤ ε) →
      (∃ (B : ℕ → ℝ → Form M) (S' : ℕ → ℝ) (r : ℝ), Tendsto S' atTop atTop ∧
        (∀ n t x i, (F n).1 (t, x) i = B n t i x) ∧
        ∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x, ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x -
          e.iteratedDeriv w (formVelocity^[j] (fun s => preglue (gaugeTransform e h (d.rep p.1.1))
            (fun t => A (t + r)) (fun t => gaugeTransform (H.frame t) h (p.1.2.2 t))
            (S' n) (s + S' n)) t i) x‖ ≤ ε) →
      ∀ T, ∀ᶠ n in atTop, F n ∈ E '' Ioi T)
    (hsign : ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
      σ = 1 ∧ 0 < g (E T) (E T') ∨ σ = -1 ∧ g (E T) (E T') < 0) :
    ∃ (E : ℝ → moduliSpace H d d' a c) (T₀ : ℝ) (A : ℝ → Form M) (h : M → ℍ[ℝ]),
      (A, h) ∈ indexOneTrajectories d a p.1.1 ∧
      translationOrbit A = p.1.2.1 ∧ ContinuousOn E (Ici T₀) ∧ InjOn E (Ici T₀) ∧
      (∀ hp : ∀ t, IsConnection (p.1.2.2 t), ∀ t ≤ 0, Tendsto (fun T => GaugeSpace.point (e := e)
          (pathForm (E T).1 t) (isConnection_pathForm_of_mem H d d' _ (E T).2 t))
        atTop (𝓝 (GaugeSpace.point (p.1.2.2 t) (hp t)))) ∧
      (∀ hA : ∀ t, IsConnection (A t), ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ≤ K, dist
          (GaugeSpace.point (e := e) (pathForm (E T).1 (1 * (t + -(2 * T))))
            (isConnection_pathForm_of_mem H d d' _ (E T).2 _))
          (GaugeSpace.point (A t) (hA t)) ≤ ε) ∧
      (∀ (u : ℕ → moduliSpace H d d' a c) (B : ℕ → ℝ → Form M) (S : ℕ → ℝ) (L : ℝ → Form M)
        (k : M → ℍ[ℝ]), (L, k) ∈ indexOneTrajectories d a p.1.1 →
        translationOrbit L = p.1.2.1 → Tendsto S atTop atTop →
        (∀ n t x i, (u n).1 (t, x) i = B n t i x) →
        (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
          ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x -
            e.iteratedDeriv w (formVelocity^[j] (fun s => preglue (gaugeTransform e k (d.rep p.1.1))
              L (fun t => gaugeTransform (H.frame t) k (p.1.2.2 t)) (S n / 2) (s + S n / 2)) t i)
              x‖ ≤ ε) →
        ∀ T, ∀ᶠ n in atTop, u n ∈ E '' Ioi T) ∧
      ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
        σ = 1 ∧ 0 < g (E T) (E T') ∨ σ = -1 ∧ g (E T) (E T') < 0 := by
  obtain ⟨-, ⟨⟨A', k₀⟩, hk, hA'⟩⟩ := p.2
  have hb := isConnection_rep d p.1.1
  have hηc := isConnection_gaugeTransform e hA.1 hb
  have hq : H.IsFlowLine (d.rep p.1.1) (gaugeTransform e' k₀ (d'.rep c)) p.1.2.2 := by
    rw [← hA']; exact hk.2.1
  have hL₂ := homotopy_isFlowLine_gaugeTransform H hA.1 hb
    (isConnection_gaugeTransform e' hk.1 (isConnection_rep d' c)) hq
  set η := gaugeTransform e h (d.rep p.1.1)
  set L₂ : ℝ → Form M := fun s => gaugeTransform (H.frame s) h (p.1.2.2 s) with hL₂def
  have hAc : ∀ t, IsConnection (A t) := hA.2.1.1
  have hX := fun G (hG : G ∈ moduliSpace H d d' a c) t =>
    isConnection_pathForm_of_mem H d d' G hG t
  obtain ⟨Λ, hΛ⟩ := exists_abs_transition_frame_le (H := H)
  obtain ⟨R, hR⟩ := exists_norm_le_flowLine (isConnection_rep d a) hηc hA.2.1
  have hmov : ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ≤ K, dist
      (GaugeSpace.point (e := e) (pathForm (E T).1 (1 * (t + -2 * T))) (hX _ (E T).2 _))
      (GaugeSpace.point (A t) (hAc t)) ≤ ε := fun K ε hε => by
    filter_upwards [eventually_dist_point_temporal_le (f := e) (S := Iic K)
      (τ := fun T => -2 * T) (B := B) (P := fun T t => pathForm (P₀ T) t)
      (F := fun _ t => H.frame t) (Λ := Λ) hX hδ (fun _ t i k x => hΛ t i k x) hE hu hγ hρ hBP
      (fun η' hη' => (eventually_ge_atTop (K + 1)).mono fun T hT t ht i x => by
        show ‖P₀ T (t + -2 * T, x) i - _‖ ≤ η'
        rw [hP, preglue_of_le η A L₂ T (by linarith [mem_Iic.1 ht]),
          show t + -2 * T + T + T = t by ring, sub_self, norm_zero]
        exact hη'.le)
      ⟨R, fun t _ => hR t⟩ hAc hε] with T hT t ht
    simp only [one_mul]
    exact hT t ht
  obtain ⟨η₁, hη₁, T₂, hT₂⟩ := hshort
  obtain ⟨T₃, hT₃⟩ := exists_injOn_Ici (f := e) hX E 1 (κ := -2) (by norm_num) hη₁ hT₂
    (p := fun t => GaugeSpace.point (e := e) (A t) (hAc t))
    (tendsto_point_flowLine_atBot hA.2.1 (isConnection_rep d a)) (exists_point_ne d hab hA) hmov
  refine ⟨E, max T₁ T₃, A, h, hA, hO, hEc.mono (Ici_subset_Ici.2 (le_max_left _ _)),
    hT₃.mono (Ici_subset_Ici.2 (le_max_right _ _)), fun hp t ht => ?_, fun _ K ε hε => ?_, ?_,
    hsign⟩
  · have hft : H.frame t = e := H.frame_left t ht
    have hpt : GaugeSpace.point (e := e) (L₂ t) (hL₂.1 t) =
        GaugeSpace.point (p.1.2.2 t) (hp t) :=
      (point_congr _ (isConnection_gaugeTransform e hA.1 (hp t))
        (by simp only [hL₂def, hft])).trans (GaugeSpace.point_gaugeTransform (hp t) hA.1)
    rw [← hpt]
    exact tendsto_point_temporal (f := e) (B := B) (P := fun T t => pathForm (P₀ T) t)
      (F := fun _ t => H.frame t) (Λ := Λ) hX hδ (fun _ t i k x => hΛ t i k x) hE hu hγ hρ hBP
      (fun η' hη' => (eventually_ge_atTop (1 - t)).mono fun T hT i x => by
        show ‖P₀ T (t, x) i - _‖ ≤ η'
        rw [hP, preglue_of_ge η A L₂ T (by linarith), add_sub_cancel_right, sub_self, norm_zero]
        exact hη'.le) hL₂.1
  · simpa only [neg_mul] using hmov K ε hε
  intro F B' S L k hL hLO hS hFB hnear T
  obtain ⟨⟨r, hr⟩, hgk⟩ := exists_translate_of_orbit_eq d hA hL (hLO.trans hO.symm)
  simp only [hgk] at hnear
  refine hsurj F (fun n => S n / 2 + r / 2)
    (tendsto_atTop_add_const_right _ _ (hS.atTop_div_const two_pos)) (fun ε hε => ?_)
    ⟨B', fun n => S n / 2, r, hS.atTop_div_const two_pos, hFB, by simpa only [hr] using hnear⟩ T
  filter_upwards [hnear 0 [] (ε / 2) (half_pos hε), (hS.atTop_div_const two_pos).eventually
    (eventually_norm_preglue_shift_sub_le (β := η) (A := A) (A' := L₂)
      (fun _ h => eventually_norm_sub_le_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
        hA.2.1.2.2.2.2 h)
      (fun _ h => eventually_norm_sub_le_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop
        hL₂.2.2.2.1 h) (r / 2) (r / 2) (half_pos hε))] with n hn hn' ⟨t, x⟩
  refine (pi_norm_le_iff_of_nonneg hε.le).2 fun i => ?_
  have h1 := hn t i x
  simp only [Function.iterate_zero, id_eq] at h1
  have h2 := hn' (t + S n / 2) i x
  simp only [add_halves, sub_self, add_zero] at h2
  rw [hr] at h1
  rw [Pi.sub_apply, hFB, hP, show t + (S n / 2 + r / 2) = t + S n / 2 + r / 2 by ring]
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := add_halves ε

/-- **The half-line after.**  Let `A` be the trajectory of a broken solution after and `k` the
gauge at the end of its solution, let points `E T` be the transforms to the temporal gauge of paths
near the solution spliced to the trajectory, with time components tending to zero, continuous in
`T`, injective at short distances, containing what comes near the spliced paths, and reading `σ`.
Then they are a half-line at the broken solution. -/
theorem exists_halfLine_after (p : brokenAfter H d d' a c) (hbc : p.1.1 ≠ c) {A : ℝ → Form M}
    {h k₀ : M → ℍ[ℝ]} (hA : (A, h) ∈ indexOneTrajectories d' p.1.1 c)
    (hk₀ : (p.1.2.1, k₀) ∈ H.indexZeroSolutions d d' a p.1.1)
    (hO : translationOrbit A = p.1.2.2) (g : moduliSpace H d d' a c → moduliSpace H d d' a c → ℝ)
    (σ : ℤ) {δ T₁ : ℝ} (hδ : 0 < δ) {E : ℝ → moduliSpace H d d' a c}
    (hEc : ContinuousOn E (Ici T₁)) {P₀ : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])}
    (hP : ∀ T t i x, P₀ T (t, x) i = preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
      (fun s => gaugeTransform e' k₀ (A s)) T (t - T) i x)
    {B : ℝ → ℝ → Form M} {γ u : ℝ → ℝ → M → ℍ[ℝ]} {ρ : ℝ → ℝ}
    (hE : ∀ᶠ T in atTop, ∀ t x i,
      (E T).1 (t, x) i = gaugeTransform (H.frame t) (u T t) (B T t) i x)
    (hu : ∀ᶠ T in atTop, IsSmoothFamily (γ T) ∧ (∀ t x, (γ T t x).re = 0) ∧ IsSmoothFamily (u T) ∧
      (∀ t, u T t ∈ gaugeGroup M) ∧
      (∀ t x, HasDerivAt (fun r => u T r x) (-γ T t x * u T t x) t) ∧
      (∀ x, Tendsto (fun t => u T t x) atBot (𝓝 1)) ∧
      ∀ i x, Tendsto (fun t => e.deriv i (u T t) x) atBot (𝓝 0))
    (hγ : ∀ᶠ T in atTop, ∀ t x, ‖γ T t x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (γ T t) x‖ ≤ ρ T * Real.exp (-δ * |t|))
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hBP : ∀ ε > 0, ∀ᶠ T in atTop, ∀ t i x, ‖B T t i x - P₀ T (t, x) i‖ ≤ ε)
    (hshort : ∃ η > 0, ∃ T₂, ∀ T, T₂ ≤ T → ∀ T', T < T' → T' ≤ T + η → E T ≠ E T')
    (hsurj : ∀ (F : ℕ → moduliSpace H d d' a c) (S : ℕ → ℝ), Tendsto S atTop atTop →
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ z, ‖(F n).1 z - P₀ (S n) z‖ ≤ ε) →
      (∃ (B : ℕ → ℝ → Form M) (S' : ℕ → ℝ) (r : ℝ), Tendsto S' atTop atTop ∧
        (∀ n t x i, (F n).1 (t, x) i = B n t i x) ∧
        ∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x, ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x -
          e.iteratedDeriv w (formVelocity^[j] (fun s =>
            preglue (gaugeTransform e' k₀ (d'.rep p.1.1)) p.1.2.1
              (fun t => gaugeTransform e' k₀ (A (t + r))) (S' n) (s - S' n)) t i) x‖ ≤ ε) →
      ∀ T, ∀ᶠ n in atTop, F n ∈ E '' Ioi T)
    (hsign : ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
      σ = 1 ∧ 0 < g (E T) (E T') ∨ σ = -1 ∧ g (E T) (E T') < 0) :
    ∃ (E : ℝ → moduliSpace H d d' a c) (T₀ : ℝ) (A : ℝ → Form M) (h : M → ℍ[ℝ]),
      (A, h) ∈ indexOneTrajectories d' p.1.1 c ∧
      translationOrbit A = p.1.2.2 ∧ ContinuousOn E (Ici T₀) ∧ InjOn E (Ici T₀) ∧
      (∀ hp : ∀ t, IsConnection (p.1.2.1 t), ∀ t ≤ 0, Tendsto (fun T => GaugeSpace.point (e := e)
          (pathForm (E T).1 t) (isConnection_pathForm_of_mem H d d' _ (E T).2 t))
        atTop (𝓝 (GaugeSpace.point (p.1.2.1 t) (hp t)))) ∧
      (∀ hp : ∀ t, IsConnection (p.1.2.1 t), ∀ t, 1 ≤ t → Tendsto (fun T =>
          GaugeSpace.point (e := e')
            (pathForm (E T).1 t) (isConnection_pathForm_of_mem H d d' _ (E T).2 t))
        atTop (𝓝 (GaugeSpace.point (p.1.2.1 t) (hp t)))) ∧
      (∀ hA : ∀ t, IsConnection (A t), ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ≤ K, dist
          (GaugeSpace.point (e := e') (pathForm (E T).1 (-1 * (t + -(2 * T))))
            (isConnection_pathForm_of_mem H d d' _ (E T).2 _))
          (GaugeSpace.point (A (-t)) (hA (-t))) ≤ ε) ∧
      (∀ (u : ℕ → moduliSpace H d d' a c) (B : ℕ → ℝ → Form M) (S : ℕ → ℝ) (L : ℝ → Form M)
        (k k' : M → ℍ[ℝ]), (p.1.2.1, k) ∈ H.indexZeroSolutions d d' a p.1.1 →
        (L, k') ∈ indexOneTrajectories d' p.1.1 c → translationOrbit L = p.1.2.2 →
        Tendsto S atTop atTop → (∀ n t x i, (u n).1 (t, x) i = B n t i x) →
        (∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
          ‖e.iteratedDeriv w (formVelocity^[j] (B n) t i) x -
            e.iteratedDeriv w (formVelocity^[j] (fun s =>
              preglue (gaugeTransform e' k (d'.rep p.1.1))
              p.1.2.1 (fun t => gaugeTransform e' k (L t)) (S n / 2) (s - S n / 2)) t i) x‖ ≤ ε) →
        ∀ T, ∀ᶠ n in atTop, u n ∈ E '' Ioi T) ∧
      ∀ᶠ T in atTop, ∀ᶠ T' in 𝓝[>] T,
        σ = 1 ∧ 0 < g (E T) (E T') ∨ σ = -1 ∧ g (E T) (E T') < 0 := by
  have hb := isConnection_rep d' p.1.1
  have hηc := isConnection_gaugeTransform e' hk₀.1 hb
  have hcc := isConnection_gaugeTransform e' hA.1 (isConnection_rep d' c)
  have hA₂ := isFlowLine_gaugeTransform hk₀.1 hb hcc hA.2.1
  set η := gaugeTransform e' k₀ (d'.rep p.1.1)
  set A₂ : ℝ → Form M := fun s => gaugeTransform e' k₀ (A s) with hA₂def
  have hAc : ∀ t, IsConnection (A t) := hA.2.1.1
  have hX := fun G (hG : G ∈ moduliSpace H d d' a c) t =>
    isConnection_pathForm_of_mem H d d' G hG t
  obtain ⟨Λ, hΛ⟩ := exists_abs_transition_frame_le (H := H)
  obtain ⟨R, hR⟩ := exists_norm_le_flowLine hηc
    (isConnection_gaugeTransform e' hk₀.1 hcc) hA₂
  have hpt : ∀ t, GaugeSpace.point (e := e') (A₂ t) (hA₂.1 t) = GaugeSpace.point (A t) (hAc t) :=
    fun t => GaugeSpace.point_gaugeTransform (hAc t) hk₀.1
  have hmov : ∀ K, ∀ ε > 0, ∀ᶠ T in atTop, ∀ t ≤ K, dist
      (GaugeSpace.point (e := e') (pathForm (E T).1 (-1 * (t + -2 * T))) (hX _ (E T).2 _))
      (GaugeSpace.point (A (-t)) (hAc (-t))) ≤ ε := fun K ε hε => by
    filter_upwards [eventually_dist_point_temporal_le (f := e') (S := Ici (-K))
      (τ := fun T => 2 * T) (B := B) (P := fun T t => pathForm (P₀ T) t)
      (F := fun _ t => H.frame t) (Λ := Λ) hX hδ (fun _ t i k x => hΛ t i k x) hE hu hγ hρ hBP
      (fun η' hη' => (eventually_ge_atTop (K + 1)).mono fun T hT t ht i x => by
        show ‖P₀ T (t + 2 * T, x) i - _‖ ≤ η'
        rw [hP, preglue_of_ge η _ A₂ T (by linarith [mem_Ici.1 ht]),
          show t + 2 * T - T - T = t by ring, sub_self, norm_zero]
        exact hη'.le)
      ⟨R, fun t _ => hR t⟩ hA₂.1 hε] with T hT t ht
    have h' := hT (-t) (by simpa using ht)
    rw [hpt] at h'
    simpa only [show (-1 : ℝ) * (t + -2 * T) = -t + 2 * T by ring] using h'
  obtain ⟨η₁, hη₁, T₂, hT₂⟩ := hshort
  obtain ⟨T₃, hT₃⟩ := exists_injOn_Ici (f := e') hX E (-1) (κ := -2) (by norm_num) hη₁ hT₂
    (p := fun t => GaugeSpace.point (e := e') (A (-t)) (hAc (-t)))
    (tendsto_point_flowLine_neg (isConnection_rep d' c) hA.1 hA.2.1)
    (exists_point_neg_ne d' hbc hA) hmov
  refine ⟨E, max T₁ T₃, A, h, hA, hO, hEc.mono (Ici_subset_Ici.2 (le_max_left _ _)),
    hT₃.mono (Ici_subset_Ici.2 (le_max_right _ _)), fun hp t ht => ?_, fun hp t ht => ?_,
    fun _ K ε hε => ?_, ?_, hsign⟩
  · exact tendsto_point_temporal (f := e) (B := B) (P := fun T t => pathForm (P₀ T) t)
      (F := fun _ t => H.frame t) (Λ := Λ) hX hδ (fun _ t i k x => hΛ t i k x) hE hu hγ hρ hBP
      (fun η' hη' => (eventually_ge_atTop (t + 1)).mono fun T hT i x => by
        show ‖P₀ T (t, x) i - _‖ ≤ η'
        rw [hP, preglue_of_le η _ A₂ T (by linarith), sub_add_cancel, sub_self, norm_zero]
        exact hη'.le) hp
  · exact tendsto_point_temporal (f := e') (B := B) (P := fun T t => pathForm (P₀ T) t)
      (F := fun _ t => H.frame t) (Λ := Λ) hX hδ (fun _ t i k x => hΛ t i k x) hE hu hγ hρ hBP
      (fun η' hη' => (eventually_ge_atTop (t + 1)).mono fun T hT i x => by
        show ‖P₀ T (t, x) i - _‖ ≤ η'
        rw [hP, preglue_of_le η _ A₂ T (by linarith), sub_add_cancel, sub_self, norm_zero]
        exact hη'.le) hp
  · simpa only [neg_mul] using hmov K ε hε
  intro F B' S L k k' hk hL hLO hS hFB hnear T
  obtain ⟨⟨r, hr⟩, -⟩ := exists_translate_of_orbit_eq d' hA hL (hLO.trans hO.symm)
  have hgk := gaugeTransform_eq_of_rep_eq d' hk.1 hk₀.1
    (homotopy_ends_eq H hk.2.1 hk₀.2.1).2
  simp only [hgk] at hnear
  refine hsurj F (fun n => S n / 2 + -(r / 2))
    (tendsto_atTop_add_const_right _ _ (hS.atTop_div_const two_pos)) (fun ε hε => ?_)
    ⟨B', fun n => S n / 2, r, hS.atTop_div_const two_pos, hFB, by simpa only [hr] using hnear⟩ T
  filter_upwards [hnear 0 [] (ε / 2) (half_pos hε), (hS.atTop_div_const two_pos).eventually
    (eventually_norm_preglue_shift_sub_le (β := η) (A := p.1.2.1) (A' := A₂)
      (fun _ h => eventually_norm_sub_le_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
        hk₀.2.1.2.2.2.2 h)
      (fun _ h => eventually_norm_sub_le_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop
        hA₂.2.2.2.1 h) (-(r / 2)) (r / 2) (half_pos hε))] with n hn hn' ⟨t, x⟩
  refine (pi_norm_le_iff_of_nonneg hε.le).2 fun i => ?_
  have h1 := hn t i x
  simp only [Function.iterate_zero, id_eq] at h1
  have h2 := hn' (t - S n / 2) i x
  simp only [add_neg_cancel, sub_neg_eq_add, add_halves, add_zero] at h2
  rw [hr] at h1
  rw [Pi.sub_apply, hFB, hP, show t - (S n / 2 + -(r / 2)) = t - S n / 2 + r / 2 by ring]
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := add_halves ε

end FarTopology.InstantonClosed

end
