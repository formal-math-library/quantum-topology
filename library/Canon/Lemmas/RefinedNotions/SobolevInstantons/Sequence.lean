/-
The instantons of Sobolev class of a cobordism as limits over its orbifold.
-/
import Canon.Lemmas.TopologicalTheories.Excision.ExtendForms
import Canon.Lemmas.RefinedNotions.SobolevInstantons.EquationLimits
import Canon.Lemmas.RefinedNotions.SobolevInstantons.EquationReadings
import Canon.Lemmas.RefinedNotions.SobolevInstantons.RoughForms
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsSolutions

/-!
# Instantons of Sobolev class as limits

Over the orbifold of a cobordism with data of singular instanton homology, a solution `A₀ + u` of
the perturbed equation of anti-self-duality with `u` in `L²₅` is the limit of smooth connections
with compact support, which solve the equation up to errors that tend to zero in square mean.

## Main result

* `RefinedNotions.IsSobolevInstanton.exists_seq`
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Filter MeasureTheory Set InstantonWeb FarTopology.Excision FarTopology.Excision.CobordismData
open GaugeAnalysis (isOneForm_sub)
open FurtherProofs FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace RefinedNotions

variable {L L' : TwistedLink} [Nonempty L.Y] [Nonempty L'.Y] {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → W}
  {right : ℝ × L'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {X : CobordismData a b left right S₄ w₄ φ₄}
  {α : MarkedConnection a.atlas univ L.curve} {β : MarkedConnection b.atlas univ L'.curve}
  {c : MarkedConnection X.atlas univ w₄} {hα : X.leftEnd.IsAsymptotic c α (Iic (-2))}
  {hβ : X.rightEnd.IsAsymptotic c β (Ici 2)} {S : ∀ e, SliceTerm (X.slices α β e).quaternions}
  {δ : ℝ} [LindelofSpace W]

section Forms

variable (m : (X.bifoldEnds hα hβ).Model X.isOriented X.isConvex S δ)

/-- The given connection of the bundle over the orbifold. -/
private theorem read_form_mem (hδ' : δ < 1) : m.read (c.form - m.form) ∈ m.ends.decayingForms := by
  have h1 := isOneForm_sub c.isConnection m.isConnection
  refine ⟨m.isConnection_read h1, (m.isExpSmall_iff h1 one_pos).1 ((BifoldEnds.Model.tendsTo_iff
    (α := X.endForm α β α.form β.form) (fun e t ht => ?_) hδ').1
      ((X.isAsymptotic_withForm_iff hα hβ ⟨c.form, c.isConnection⟩ ⟨α.form, α.isConnection⟩
        ⟨β.form, β.isConnection⟩).1 ⟨hα, hβ⟩))⟩
  have h2 := m.isConstantAfter e t ht
  rcases e with e | e <;> exact h2

/-- Forms with the same limit in the charts, with their first derivatives, over the orbifold. -/
private theorem eventually_orderSize_le {u : FrameOneForm X.atlas} {v v' : ℕ → FrameOneForm X.atlas}
    (hv : ∀ n, c.bundle.IsOneForm (v n)) (hv' : ∀ n, c.bundle.IsOneForm (v' n)) (h : TendsToC1 v u)
    (h' : TendsToC1 v' u) {K : Set (Bifold X.atlas)} (hK : IsCompact K) {r : ℝ≥0} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ x ∈ K, m.bundle.forms.orderSize 1 (m.read (v n - v' n)) x ≤ r := by
  refine hK.induction_on (p := fun s => ∀ᶠ n in atTop, ∀ x ∈ s,
    m.bundle.forms.orderSize 1 (m.read (v n - v' n)) x ≤ r) (.of_forall fun _ _ => False.elim)
    (fun s t hst ht => ht.mono fun n hn x hx => hn x (hst hx)) (fun s t hs ht => ?_) fun x _ => ?_
  · filter_upwards [hs, ht] with n h1 h2 x hx
    exact hx.elim (h1 x) (h2 x)
  · obtain ⟨i, z, hz, rfl⟩ := X.atlas.exists_chart x
    obtain ⟨C, hC⟩ := (m.isReadAt_read hz).exists_orderSize_le
      (fun u => (m.isConnection_read u.2).1) 1
    obtain ⟨K, ⟨hKz, hK⟩, hKC⟩ := (compact_basis_nhds z).mem_iff.1
      (hC.and ((X.atlas.isOpen_domain i).mem_nhds hz))
    refine ⟨X.atlas.chart i '' interior K, mem_nhdsWithin_of_mem_nhds ((X.atlas.isOpen_image i _
      isOpen_interior fun y hy => (hKC (interior_subset hy)).2).mem_nhds
        ⟨z, mem_interior_iff_mem_nhds.2 hKz, rfl⟩), ?_⟩
    have hd (n : ℕ) : c.bundle.IsOneForm (v n - v' n) := (oneForms c.bundle).sub_mem (hv n) (hv' n)
    have h0 := h i K (fun y hy => (hKC hy).2) hK
    have h0' := h' i K (fun y hy => (hKC hy).2) hK
    have h1 := Metric.tendstoUniformlyOn_iff.1 (h0.1.sub h0'.1) (r / (C + 1) / 2) (by positivity)
    have h2 := (Metric.tendstoUniformlyOn_iff (α := Coord 4 →L[ℝ] Fin 4 → End3)).1 (h0.2.sub h0'.2)
      (r / (C + 1) / 2) (by positivity)
    filter_upwards [h1, h2] with n h1 h2
    rintro _ ⟨y, hy, rfl⟩
    refine ((hKC (interior_subset hy)).1 ⟨_, hd n⟩).trans ?_
    have h3 {G : Type} [NormedAddCommGroup G] {f f' g : G} {t : ℝ≥0}
        (h : dist (g - g) (f - f') < t) : ‖f - f'‖ₑ ≤ t := by
      rw [sub_self, dist_zero_left] at h
      exact_mod_cast h.le
    have h4 : ‖iteratedFDeriv ℝ 0 ((v n - v' n) i) y‖ₑ ≤ (r / (C + 1) / 2 : ℝ≥0) := by
      rw [← ofReal_norm, norm_iteratedFDeriv_zero, ofReal_norm]
      exact h3 (h1 y (interior_subset hy))
    have h5 : ‖iteratedFDeriv ℝ 1 ((v n - v' n) i) y‖ₑ ≤ (r / (C + 1) / 2 : ℝ≥0) := by
      have hd' {w : FrameOneForm X.atlas} (hw : c.bundle.IsOneForm w) :
        DifferentiableAt ℝ (w i) y := ((contDiffOn_of_isOneForm hw i).contDiffAt
          ((X.atlas.isOpen_domain i).mem_nhds (hKC (interior_subset hy)).2)).differentiableAt
            (by simp)
      rw [← ofReal_norm, norm_iteratedFDeriv_one, ofReal_norm,
        show (v n - v' n) i = v n i - v' n i from rfl, fderiv_sub (hd' (hv n)) (hd' (hv' n))]
      exact h3 (h2 y (interior_subset hy))
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    refine (mul_le_mul' le_rfl (add_le_add h4 h5)).trans ?_
    rw [← ENNReal.coe_add, ← ENNReal.coe_mul, ENNReal.coe_le_coe, add_halves, ← mul_div_assoc]
    refine (div_le_iff₀ (by positivity)).2 ?_
    rw [mul_comm]
    gcongr
    exact le_self_add

/-- One-forms with compact support over the orbifold. -/
private theorem hasCompactSupport_read {u : FrameOneForm X.atlas} (hu : c.bundle.IsOneForm u)
    (h : IsCompactlySupported u) : HasCompactSupport (m.read u) := by
  obtain ⟨C, hC, hu0⟩ := h
  refine HasCompactSupport.intro hC fun x hx => ?_
  obtain ⟨i, z, rfl, h0⟩ := m.exists_read_eq_zero x
  refine h0 u ?_
  by_cases hz : z ∈ X.atlas.domain i
  · exact hu0 i z hz hx
  · exact hu.2.1 i z hz

variable [MeasurableSpace W] [BorelSpace W]

/-- Forms which tend to zero in `L²₅` do so over compact sets with their first derivatives. -/
private theorem eventually_orderSize_le_of_formSize {v : ℕ → m.ends.decayingForms}
    (h : Tendsto (fun n => m.ends.formSize 5 (v n)) atTop (𝓝 0)) {K : Set (Bifold X.atlas)}
    (hK : IsCompact K) {r : ℝ≥0} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ x ∈ K, m.bundle.forms.orderSize 1 (v n).1 x ≤ r := by
  obtain ⟨C, hC⟩ := m.bundle.forms.exists_orderSize_le_eLpNorm hK (K' := univ) (by simp) 1
  rw [finrank_euclideanSpace_fin, Measure.restrict_univ] at hC
  have h1 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) (ENNReal.tendsto_ofReal h)
    (.inr ENNReal.coe_ne_top)
  rw [ENNReal.ofReal_zero, mul_zero] at h1
  filter_upwards [ENNReal.tendsto_nhds_zero.1 h1 r (by simpa using hr)] with n hn x hx
  refine (hC _ (v n).2.1.1 x hx).trans (Eq.trans_le ?_ hn)
  exact congrArg _ (ENNReal.ofReal_toReal (eLpNorm_orderSize_ne_top m.ends 5 (v n).2.2)).symm

end Forms

/-- **Instantons of Sobolev class** over the orbifold are limits in `L²₅` of smooth connections with
compact support, which solve the equation up to errors that tend to zero in square mean. -/
theorem IsSobolevInstanton.exists_seq [MeasurableSpace W] [BorelSpace W] (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (m : (X.bifoldEnds hα hβ).Model X.isOriented X.isConvex S δ)
    {P : FurtherProofs.Orbifold.Perturbation m.bundle} (hP : m.IsTermOf P.toFun (X.endTerm α β))
    {B : FrameOneForm X.atlas} (hB : IsSobolevInstanton X α β c B) :
    ∃ v : ℕ → Bifold X.atlas → FormSpace, (∀ n, m.bundle.IsConnection (v n)) ∧
      (∀ n, HasCompactSupport (v n)) ∧
      Tendsto (fun p : ℕ × ℕ =>
        eLpNorm (m.bundle.forms.orderSize 5 (v p.1 - v p.2)) 2 m.frame.volume) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (P.equation (v n)) 2 m.frame.volume) atTop (𝓝 0) ∧
      ∀ᵐ x ∂m.frame.volume, Tendsto (fun n => v n x) atTop (𝓝 (m.read (B - m.form) x)) := by
  obtain ⟨⟨φ, hφ, hu⟩, φ', hφ', hu', hφ0⟩ := hB
  have hC (n : ℕ) := m.isConnection_read (hφ n).1
  have hφu : TendsToC1 φ (B - c.form) := fun i C hC hc => SobolevLimits.tendstoUniformlyOn
    (X.atlas.isOpen_domain i) (fun n => contDiffOn_of_isOneForm (hφ n).1 i) (fun z _ => hu.1 i z)
      (hu.2.1 i) hC hc
  set w : m.ends.decayingForms := ⟨_, read_form_mem m hδ'⟩
  set r : ℕ → m.ends.decayingForms := fun n => ⟨m.read (φ n), hC n,
    exists_orderSize_le_exp_of_hasCompactSupport m.ends (hC n).1
      (hasCompactSupport_read m (hφ n).1 (hφ n).2)⟩
  obtain ⟨v, hv, -, hvw⟩ := QuaternionBundle.Ends.exists_tendsto_forms w
  have h0 (p : ℕ × ℕ) :=
    eLpNorm_orderSize_ne_top m.ends 5 (v p.1 + r p.1 - (v p.2 + r p.2)).2.2
  -- the norm of order five
  have h1 : Tendsto (fun p : ℕ × ℕ => m.ends.formSize 5 (v p.1 + r p.1 - (v p.2 + r p.2))) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun p : ℕ × ℕ => m.ends.formSize 5 (r p.1 - r p.2)) atTop (𝓝 0) :=
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (tendsto_eLpNorm_read_sub hδ m (fun n => (hφ n).1) hu)).congr fun _ => rfl
    rw [← prod_atTop_atTop_eq] at h1 ⊢
    have h2 := (((hvw 5).comp tendsto_fst).add ((hvw 5).comp tendsto_snd)).add h1
    rw [add_zero, add_zero] at h2
    refine squeeze_zero (fun _ => apply_nonneg _ _) (fun p => ?_) h2
    rw [show v p.1 + r p.1 - (v p.2 + r p.2) = v p.1 - w - (v p.2 - w) + (r p.1 - r p.2) by abel]
    exact (map_add_le_add _ _ _).trans (add_le_add_left (map_sub_le_add _ _ _) _)
  have h2 : CauchySeq fun n => m.ends.formJet (v n + r n) := by
    refine cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero (fun _ => dist_nonneg) (fun p => ?_)
      (by simpa using h1.const_mul 2))
    rw [dist_eq_norm, ← map_sub]
    exact (QuaternionBundle.Ends.norm_formJet_le _).trans (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (h0 p) (eLpNorm_mono_enorm fun _ =>
        MetricBundle.orderSize_le_orderSize (by norm_num))) zero_le_two)
  -- the limit at each point
  have h3 (u : FrameOneForm X.atlas) : m.read (c.form + u - m.form) = w.1 + m.read u :=
    (congrArg m.read (add_sub_right_comm _ _ _)).trans (map_add m.readMap _ _)
  have h4 (x : Bifold X.atlas) : Tendsto (fun n => (v n).1 x) atTop (𝓝 (w.1 x)) := by
    refine tendsto_iff_edist_tendsto_0.2 (ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_)
    obtain ⟨ε', hε', hε''⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    filter_upwards [eventually_orderSize_le_of_formSize m (hvw 5) isCompact_singleton
      (ENNReal.coe_pos.1 hε')] with n hn
    rw [edist_eq_enorm_sub]
    exact ((m.bundle.forms.enorm_le_orderSize 1 (v n - w).1 x).trans (hn x rfl)).trans hε''.le
  have h5 {ψ : ℕ → FrameOneForm X.atlas} (h : TendsToC1 ψ (B - c.form)) (x : Bifold X.atlas) :=
    tendsto_read m (fun i z hz => h.tendsto hz) x
  -- the equation at each point
  have h6 (x : Bifold X.atlas) :
      Tendsto (fun n => P.equation (v n + r n : m.ends.decayingForms).1 x) atTop (𝓝 0) := by
    have hd (n : ℕ) := m.isConnection_read ((oneForms c.bundle).sub_mem (hφ n).1 (hφ' n))
    obtain ⟨K, hK⟩ := ((h5 hu' x).const_add (w.1 x)).norm.bddAbove_range
    have h6 := tendsto_equation_sub (P := P) (A := fun n => w.1 + m.read (φ' n))
      (a := fun n => (v n - w).1 + m.read (φ n - φ' n))
      (fun n => w.2.1.add (m.isConnection_read (hφ' n))) (fun n => (v n - w).2.1.add (hd n))
      (fun n => hK ⟨n, rfl⟩) fun L hL s hs => by
        filter_upwards [eventually_orderSize_le_of_formSize m (hvw 5) hL (half_pos hs),
          eventually_orderSize_le m (fun n => (hφ n).1) hφ' hφu hu' hL (half_pos hs)]
          with n h6 h7 y hy
        refine (MetricBundle.orderSize_add_le 1 (v n - w).2.1.1 (hd n).1 y).trans
          ((add_le_add (h6 y hy) (h7 y hy)).trans_eq ?_)
        rw [← ENNReal.coe_add, add_halves]
    obtain ⟨i, z, C, hC⟩ := exists_enorm_equation_le hδ hδ'.le m hP x
    have h7 : Tendsto (fun n => P.equation (w.1 + m.read (φ' n)) x) atTop (𝓝 0) := by
      refine tendsto_zero_iff_enorm_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds ?_ (fun _ => zero_le) fun n => h3 (φ' n) ▸ hC (φ' n) (hφ' n))
      have h8 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞))
        (tendsto_zero_iff_enorm_tendsto_zero.1 (hφ0 i z)) (.inr ENNReal.coe_ne_top)
      rwa [mul_zero] at h8
    refine (add_zero (0 : FormSpace) ▸ h6.add h7).congr fun n => ?_
    rw [sub_add_cancel, m.read_sub]
    refine congrArg (P.equation · x) ?_
    show w.1 + m.read (φ' n) + (((v n).1 - w.1) + (m.read (φ n) - m.read (φ' n))) =
      (v n).1 + m.read (φ n)
    abel
  refine ⟨fun n => (v n + r n).1, fun n => (v n + r n).2.1, fun n => (hv n).add
    (hasCompactSupport_read m (hφ n).1 (hφ n).2), ?_,
      tendsto_eLpNorm_equation m.ends P h2 (.of_forall h6), .of_forall fun x => ?_⟩
  · exact (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal h1).congr fun p =>
      ENNReal.ofReal_toReal (h0 p)
  · have h7 := (h4 x).add (h5 hφu x)
    rwa [← Pi.add_apply, ← h3, add_sub_cancel] at h7

end RefinedNotions
