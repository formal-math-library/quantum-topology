/-
The degrees of labels of monopole Floer theory change little along trajectories.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DegreeExists
import Canon.Lemmas.MonopoleFloer.Lines.NearForms
import Canon.Lemmas.MonopoleFloer.Stable.Functional
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.MovingLimits

/-!
# Bounded degrees

Pairs have labels with degrees.  Along the trajectories for a segment of one-forms with bounded
energy the degree of the label changes by a bounded amount.  For early and late pieces of such
trajectories tend to stationary pairs, and there the functional determines the degree.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_abs_degree_sub_le`
-/

open Filter MeasureTheory MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- A function of finite mass has little mass near early and late times. -/
private theorem tendsto_integral_near {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t) {E : ℝ}
    (hE : ∀ a b, a ≤ b → ∫ t in a..b, f t ≤ E) {l : Filter ℝ} (hl : l = atBot ∨ l = atTop) :
    Tendsto (fun s => ∫ t in (s - 1)..(s + 1), f t) l (𝓝 0) := by
  have hi : Integrable f := by
    refine integrable_of_intervalIntegral_norm_bounded (a := fun n : ℕ => -(n : ℝ))
      (b := fun n : ℕ => (n : ℝ)) E (fun n => (hf.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
      (.of_forall fun n => ?_)
    simp only [Real.norm_of_nonneg (hf0 _)]
    exact hE _ _ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hc (a b : ℝ) : IntervalIntegrable f volume a b := hf.intervalIntegrable a b
  have h0 (s : ℝ) := intervalIntegral.integral_add_adjacent_intervals (hc (s - 1) (s + 1))
    (hc (s + 1) 0)
  obtain rfl | rfl := hl
  · have h1 (c : ℝ) := intervalIntegral_tendsto_integral_Iic 0 hi.integrableOn
      (tendsto_atBot_add_const_right atBot c tendsto_id)
    refine (sub_self (∫ t in Iic 0, f t) ▸ (h1 (-1)).sub (h1 1)).congr fun s => ?_
    exact sub_eq_of_eq_add (h0 s).symm
  · have h1 (c : ℝ) := intervalIntegral_tendsto_integral_Ioi 0 hi.integrableOn
      (tendsto_atTop_add_const_right atTop c tendsto_id)
    refine (sub_self (∫ t in Ioi 0, f t) ▸ (h1 1).sub (h1 (-1))).congr fun s => ?_
    exact intervalIntegral.integral_interval_sub_left (hc _ _) (hc _ _)

section Stationary

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- Slices of trajectories with less and less energy near them tend to a stationary pair. -/
private theorem exists_subseq_isStationary
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {p : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hp : IsTameFamily he u ⊤ fun n _ => p n) {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hq : IsTame he u q)
    (hpq : ∀ x, IsSmoothField x → Tendsto (fun n => fieldNorm e 0 (p n x - q x)) atTop (𝓝 0))
    {z : ℕ → ℝ → MonopoleFloer.Field Y} {s : ℕ → ℝ} {E : ℝ}
    (hz : ∀ n, IsFlowOn he u (fun _ => p n) univ (z n))
    (hE : ∀ n a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E)
    (hs : Tendsto (fun n => ∫ t in (s n - 1)..(s n + 1), fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2)
      atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → Y → ℂ, (∀ n, g n ∈ gaugeGroup Y) ∧ ∃ x,
      IsStationary he u q x ∧ ∀ k, Tendsto
        (fun n => fieldNorm e k (gaugeField he u (g n) (z (φ n) (s (φ n))) - x)) atTop (𝓝 0) := by
  let v (n : ℕ) (t : ℝ) : MonopoleFloer.Field Y := z n (s n + t)
  have hvs (n : ℕ) : v n = fun t => z n (t + s n) := funext fun t => congrArg (z n) (add_comm _ _)
  have hv (n : ℕ) : IsFlowOn he u (fun _ => p n) univ (v n) := by
    rw [hvs]
    exact (hz n).shift (s n)
  obtain ⟨φ, hφ, g, hg, w, hw, hlim⟩ := hp.exists_subseq_isFlowOn_univ hu hu0 (q := fun _ => q)
    (fun z hz => IsSmoothMap.isSmoothFamily hq.smooth hz) (fun _ => hpq) hv (E := E)
    (.of_forall fun n a b hab => by
      simp only [hvs, timeDeriv_shift]
      rw [intervalIntegral.integral_comp_add_right fun t => fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2]
      exact hE n _ _ (by linarith))
  have hv' := MonopoleFloer.isSmoothFamily_timeDeriv hw.1 1
  have h0 : ∫ t in (-1)..1, fieldNorm e 0 (timeDeriv 1 w t) ^ 2 = 0 := by
    exact tendsto_nhds_unique (hlim.tendsto_energy_of_gaugeField he hu hu0 hg
      (τ := fun n => s (φ n)) (fun n => (hz (φ n)).1) hw.1 (mem_univ _) (mem_univ _)
        (by norm_num)) (hs.comp hφ.tendsto_atTop)
  have h1 : fieldNorm e 0 (timeDeriv 1 w 0) = 0 := by
    by_contra h
    exact (intervalIntegral.integral_pos (by norm_num)
      (continuous_fieldNorm_sq he hv' 0).continuousOn (fun _ _ => sq_nonneg _)
        ⟨0, by norm_num, sq_pos_of_ne_zero h⟩).ne' h0
  refine ⟨φ, hφ, g, hg, w 0, ⟨isSmoothField_slice hw.1 0,
    neg_eq_zero.1 ((hw.2 0 (mem_univ _)).symm.trans ?_)⟩, fun k => ?_⟩
  · refine eq_of_fieldNorm_sub_le_zero he (isSmoothField_slice hv' 0)
      ⟨contMDiff_const, contMDiff_const⟩ (k := 0) ?_
    rw [sub_zero]
    exact h1.le
  · simpa using hlim.tendsto_fieldNorm_gaugeField he hu hu0 hg (τ := fun n => s (φ n))
      (fun n => (hz (φ n)).1) hw.1 (mem_univ (0 : ℝ)) (mem_univ 1) (by norm_num)
        ⟨le_rfl, zero_le_one⟩ k

end Stationary

namespace SliceDatum

/-- Along trajectories the functional changes by at most the energy. -/
private theorem abs_functional_sub_le {D : SliceDatum} {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsFlowOn D.isLocalFrameOn D.field (fun _ => D.perturbation) univ z) {a b : ℝ}
    (hab : a ≤ b) : |D.functional (z a) - D.functional (z b)| ≤
      ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 := by
  have he := D.isLocalFrameOn
  have hg : IsSmoothMap (gradient he D.field D.perturbation) := isSmoothMap_gradient
    (SeibergWitten.contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero) D.isTame.smooth
  have hv := MonopoleFloer.isSmoothFamily_timeDeriv hz.1 1
  have h1 (t : ℝ) := D.isGradientOf_functional.hasDerivAt_comp he hg hz.1 t
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun t _ => h1 t)
    ((contDiff_fieldInner he (hg.isSmoothFamily hz.1) hv).continuous.intervalIntegrable _ _)
  rw [abs_sub_comm, ← h2, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ fun t _ => ?_)
    ((continuous_fieldNorm_sq he hv 0).intervalIntegrable _ _)
  have h3 := isSmoothField_slice hv t
  have h4 : gradient he D.field D.perturbation (z t) = 0 - timeDeriv 1 z t := by
    rw [hz.2 t (mem_univ t), zero_sub, neg_neg]
  refine (abs_fieldInner_le he (isSmoothField_apply hg (isSmoothField_slice hz.1 t)) h3).trans_eq ?_
  rw [h4, fieldNorm_sub_comm he ⟨contMDiff_const, contMDiff_const⟩ h3, sub_zero, sq]

variable {D : SliceDatum} {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)}
  (hlab : IsLabelling D.isLocalFrameOn D.field lab)
  (hg : ∀ {g : D.Slice → ℂ}, g ∈ gaugeGroup D.Slice → ∀ {m : GradedLabel A}
    {x : MonopoleFloer.Field D.Slice}, x ∈ lab m → IsSmoothField x → ∀ {k l : ℤ},
    D.HasDegree x k → D.HasDegree (gaugeField D.isLocalFrameOn D.field g x) l →
      gaugeField D.isLocalFrameOn D.field g x ∈ lab ⟨m.label, m.degree + l - k⟩)

include hg in
/-- The degree of the label and the functional change in proportion under gauge transformations. -/
private theorem exists_gaugeField_mem
    {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hq : IsTame D.isLocalFrameOn D.field q) {g : D.Slice → ℂ} (hg' : g ∈ gaugeGroup D.Slice)
    {m : GradedLabel A} {x : MonopoleFloer.Field D.Slice} (hm : x ∈ lab m) (hx : IsSmoothField x) :
    ∃ l, gaugeField D.isLocalFrameOn D.field g x ∈ lab l ∧
      (D.perturb hq).value (gaugeField D.isLocalFrameOn D.field g x) l.degree =
        (D.perturb hq).value x m.degree := by
  obtain ⟨k, hk⟩ := exists_hasFlow (zeroPart_mem_symmOps hx)
  obtain ⟨l, hl, h1⟩ := HasDegree.gaugeField hk hx hg'
  refine ⟨_, hg hg' hm hx hk hl, ?_⟩
  have h2 := functional_perturb_gaugeField_sub hq hx hx hg'
  simp only [value] at h1 ⊢
  push_cast
  linarith

variable {w w' : D.Slice → Fin 3 → ℝ}
  (hw : ∀ t : ℝ, IsTame D.isLocalFrameOn D.field fun _ => (w + t • w', 0))
  (hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
    IsStationary D.isLocalFrameOn D.field (fun _ => (w + t • w', 0)) x →
      (∀ k, ∀ r > 0, ∃ l, ∃ y ∈ lab l, IsSmoothField y ∧ fieldNorm D.frame k (y - x) < r) →
        ∃ l, x ∈ lab l)

include hlab hg hmem in
/-- Slices with labels have bounded values, if there is less and less energy near them. -/
private theorem exists_subseq_tendsto_value {E : ℝ} {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc (0 : ℝ) 1)
    {z : ℕ → ℝ → MonopoleFloer.Field D.Slice}
    (hz : ∀ n, IsFlowOn D.isLocalFrameOn D.field (fun _ _ => (w + t n • w', 0)) univ (z n))
    (hE : ∀ n a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E)
    {s : ℕ → ℝ} (hs : Tendsto (fun n => ∫ t in (s n - 1)..(s n + 1),
      fieldNorm D.frame 0 (timeDeriv 1 (z n) t) ^ 2) atTop (𝓝 0)) {l : ℕ → GradedLabel A}
    (hl : ∀ n, z n (s n) ∈ lab (l n)) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c, Tendsto (fun n =>
      (D.perturb (hw (t (φ n)))).value (z (φ n) (s (φ n))) (l (φ n)).degree) atTop (𝓝 c) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  obtain ⟨t₀, ht₀, χ, hχ, h1⟩ := isCompact_Icc.tendsto_subseq ht
  obtain ⟨Q, hQ⟩ : ∃ Q : TameFamily D.isLocalFrameOn D.field ℝ,
      ∀ r x, Q.map r x = (r • w', 0) := by
    obtain ⟨Q, hQ⟩ := (isTame_add hu hu0 (hw 1) ((hw 0).smul (-1))).exists_tameFamily
    exact ⟨Q, fun r x => by simp [hQ]⟩
  have h2 : Tendsto (fun n => t (χ n) - t₀) atTop (𝓝 0) := sub_self t₀ ▸ h1.sub_const t₀
  have h3 : D.TendsToForm (fun n _ => (w + t (χ n) • w', 0)) (w + t₀ • w') :=
    ⟨ℝ, inferInstance, inferInstance, inferInstance, Q, _, h2, fun n x => by
      rw [hQ, Prod.mk_add_mk, add_assoc, ← add_smul, add_sub_cancel, add_zero]⟩
  obtain ⟨h4, h5⟩ := h3.isTameFamily (hw t₀)
  obtain ⟨ψ, hψ, g, hg', x, hx, h6⟩ := exists_subseq_isStationary hu hu0 h4 (hw t₀) h5
    (fun n => hz (χ n)) (fun n => hE (χ n)) (hs.comp hχ.tendsto_atTop)
  have hzs (n : ℕ) := isSmoothField_slice (hz (χ (ψ n))).1 (s (χ (ψ n)))
  have hys (n : ℕ) := isSmoothField_gaugeField (he := D.isLocalFrameOn)
    (SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field hu hu0) (hg' n) (hzs n)
  choose l' hl' hv using fun n => exists_gaugeField_mem hg (hw (t (χ (ψ n)))) (hg' n)
    (hl (χ (ψ n))) (hzs n)
  -- the limit has a label
  obtain ⟨m, hm⟩ := hmem t₀ ht₀ x hx fun k r hr =>
    ((h6 k).eventually_lt_const hr).exists.elim fun n hn => ⟨_, _, hl' n, hys n, hn⟩
  obtain ⟨k, r, hr, h7⟩ := hlab.exists_forall_mem hm hx.1
  refine ⟨χ ∘ ψ, hχ.comp hψ, (D.perturb (hw t₀)).value x m.degree, ?_⟩
  have h0 : IsSmoothField (0 : MonopoleFloer.Field D.Slice) := ⟨contMDiff_const, contMDiff_const⟩
  have h8 := tendsto_functional_change_sub (D := D.perturb (hw t₀)) (Q := Q)
    (h2.comp hψ.tendsto_atTop) (fun _ => h0) hys h0 hx.1
      (fun k => by simp [fieldNorm_zero_right]) h6
  refine (h8.add_const _).congr' ?_
  filter_upwards [(h6 k).eventually_lt_const hr] with n hn
  have h9 {q q' : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice} (h : q = q')
      (hq : IsTame D.isLocalFrameOn D.field q) (hq' : IsTame D.isLocalFrameOn D.field q') :
      (D.perturb hq).functional = (D.perturb hq').functional := by
    subst h
    rfl
  refine .trans ?_ (hlab.eq_of_mem (hl' n) (h7 _ (hys n) hn) ▸ hv n)
  refine congrArg (fun f : MonopoleFloer.Field D.Slice → ℝ => f (gaugeField D.isLocalFrameOn D.field
    (g n) (z (χ (ψ n)) (s (χ (ψ n))))) - f 0 + 2 * Real.pi ^ 2 * m.degree)
      (h9 (funext fun x => ?_) _ _)
  refine (congrArg (((w + t₀ • w', 0) : MonopoleFloer.Field D.Slice) + ·) (hQ _ x)).trans ?_
  rw [Prod.mk_add_mk, add_assoc, ← add_smul, Function.comp_apply, add_sub_cancel, add_zero]

include hlab hg hw hmem in
/-- **Degrees along trajectories are bounded**, for a segment of one-forms and bounded energy. -/
theorem exists_forall_abs_degree_sub_le (E : ℝ) : ∃ B : ℤ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z,
    IsFlowOn D.isLocalFrameOn D.field (fun _ _ => (w + t • w', 0)) univ z →
      (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 ≤ E) →
        ∀ l m, (∀ᶠ t in atBot, z t ∈ lab l) → (∀ᶠ t in atTop, z t ∈ lab m) →
          |l.degree - m.degree| ≤ B := by
  by_contra! H
  choose t ht z hz hE l m hl hm hB using fun n : ℕ => H n
  have hc (n : ℕ) : Continuous fun t => fieldNorm D.frame 0 (timeDeriv 1 (z n) t) ^ 2 :=
    (continuous_fieldNorm_family D.isLocalFrameOn
      (MonopoleFloer.isSmoothFamily_timeDeriv (hz n).1 1) 0).pow 2
  have h1 (n : ℕ) {l : Filter ℝ} (hl : l = atBot ∨ l = atTop) : ∀ᶠ s in l,
      ∫ t in (s - 1)..(s + 1), fieldNorm D.frame 0 (timeDeriv 1 (z n) t) ^ 2 ≤ 1 / (n + 1 : ℝ) :=
    (tendsto_integral_near (hc n) (fun _ => sq_nonneg _) (hE n) hl).eventually_le_const
      Nat.one_div_pos_of_nat
  choose s hs hsE using fun n => ((hl n).and (h1 n (.inl rfl))).exists
  choose s' hs' hsE' hss using fun n => ((hm n).and ((h1 n (.inr rfl)).and
    (eventually_ge_atTop (s n)))).exists
  have h2 {s : ℕ → ℝ} (h : ∀ n, ∫ t in (s n - 1)..(s n + 1),
      fieldNorm D.frame 0 (timeDeriv 1 (z n) t) ^ 2 ≤ 1 / (n + 1 : ℝ)) : Tendsto (fun n =>
        ∫ t in (s n - 1)..(s n + 1), fieldNorm D.frame 0 (timeDeriv 1 (z n) t) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun n => intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _) h
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ, hφ, c, hc⟩ := exists_subseq_tendsto_value hlab hg hw hmem ht hz hE (h2 hsE) hs
  obtain ⟨ψ, hψ, c', hc'⟩ := exists_subseq_tendsto_value hlab hg hw hmem (fun n => ht (φ n))
    (fun n => hz (φ n)) (fun n => hE (φ n)) ((h2 hsE').comp hφ.tendsto_atTop) fun n => hs' (φ n)
  have h3 := ((hc.comp hψ.tendsto_atTop).sub hc').abs
  have h4 : Tendsto (fun n => 2 * Real.pi ^ 2 * (φ (ψ n) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (hφ.comp hψ).tendsto_atTop).const_mul_atTop (by positivity)
  obtain ⟨n, h5, h6⟩ := ((h3.eventually_le_const (lt_add_one _)).and
    (h4.eventually_gt_atTop (|c - c'| + 1 + E))).exists
  have h7 := (abs_functional_sub_le (D := D.perturb (hw (t (φ (ψ n))))) (hz _)
    (hss (φ (ψ n)))).trans (hE _ _ _ (hss _))
  have h8 : ((φ (ψ n) : ℤ) : ℝ) ≤ |((l (φ (ψ n))).degree : ℝ) - (m (φ (ψ n))).degree| := by
    exact_mod_cast (hB (φ (ψ n))).le
  have h9 := (abs_sub _ _).trans (add_le_add h5 h7)
  simp only [Function.comp_apply, value] at h9
  rw [(by intros; ring : ∀ a a' b c d e : ℝ,
    a - b + c * d - (a' - b + c * e) - (a - a') = c * (d - e)), abs_mul,
    abs_of_nonneg (by positivity)] at h9
  exact ((h6.trans_le (mul_le_mul_of_nonneg_left h8 (by positivity))).trans_le h9).false

end SliceDatum

end FurtherProofs.MonopoleKnot
