/-
The limits of converging paths at their ends.
-/
import Canon.Lemmas.MonopoleFloer.Push.NearbyLines
import Canon.Lemmas.MonopoleFloer.Push.PairsBelow
import Canon.Lemmas.MonopoleFloer.Push.PathSequences
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The ends of converging paths

Let paths on the blow-up converge, uniformly in the time and up to gauge transformations.  If they
have limits at one end then these limits converge, up to gauge transformations.  Those of the two
ends differ by exponentials.

## Main results

* `MonopoleFloer.TendsToPath.exists_gauge_tendsToPair`: the limits at the ends.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_tendsto_ends`: the ends of flow lines.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter FurtherProofs.MonopoleKnot SmoothConvergence
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {c c' c'' : BlownUp Y} {m : ℕ} {r r' : ℝ}

include he in
/-- Points near a common point are near each other. -/
private theorem IsNear.trans (hc : IsSmoothField (c.form, c.spinor))
    (hc' : IsSmoothField (c'.form, c'.spinor)) (hc'' : IsSmoothField (c''.form, c''.spinor))
    (h : IsNear e m r c c') (h' : IsNear e m r' c' c'') : IsNear e m (r + r') c c'' := by
  refine ⟨?_, ?_⟩
  · have h1 := fieldNorm_add_le he m (x := (c''.form - c'.form, c''.spinor - c'.spinor))
      (y := (c'.form - c.form, c'.spinor - c.spinor)) ⟨hc''.1.sub hc'.1, hc''.2.sub hc'.2⟩
      ⟨hc'.1.sub hc.1, hc'.2.sub hc.2⟩
    rw [Prod.mk_add_mk, sub_add_sub_cancel, sub_add_sub_cancel] at h1
    linarith [h.1, h'.1]
  · have h1 := abs_sub_le c''.radius c'.radius c.radius
    linarith [h.2, h'.2]

variable [T2Space Y] (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- **The limits of converging paths** converge, up to gauge transformations which differ by
exponentials at the two ends. -/
theorem TendsToPath.exists_gauge_tendsToPair {γ : ℝ → BlownUp Y} {γ' : ℕ → ℝ → BlownUp Y}
    (h : TendsToPath he u γ' γ) (hγ : ∀ t, IsConfiguration e (γ t))
    (hγ' : ∀ᶠ n in atTop, ∀ t, IsConfiguration e (γ' n t)) :
    ∃ k : ℕ → Y → ℂ, (∀ n, k n ∈ gaugeGroup Y) ∧ ∀ {l : Filter ℝ} {c : BlownUp Y}
      {c' : ℕ → BlownUp Y}, l = atBot ∨ l = atTop → IsConfiguration e c → TendsToPoint e l γ c →
      (∀ᶠ n in atTop, IsConfiguration e (c' n) ∧ TendsToPoint e l (γ' n) (c' n)) →
        ∃ f : ℕ → Y → ℝ, (∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f n)) ∧
          TendsToPair e (fun n => (c' n).gauge he u fun y =>
            k n y * Complex.exp (f n y * Complex.I)) c := by
  classical
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨g, g', θ, θ', hg, hθ, hθ', hnear⟩ := h
  refine ⟨fun n => if g' n ∈ gaugeGroup Y then fun y => g' n y * (g y)⁻¹ else fun _ => 1,
    fun n => ?_, fun {l c c'} hl hc hcγ hc' => ?_⟩
  · beta_reduce
    split_ifs with h
    exacts [mul_mem_gaugeGroup h (inv_mem_gaugeGroup hg), const_mem_gaugeGroup norm_one]
  have hE {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      (fun y => Complex.exp (f y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup hf 1
  have hsm {p : BlownUp Y} (hp : IsSmoothField (p.form, p.spinor)) {k : Y → ℂ}
      (hk : k ∈ gaugeGroup Y) : IsSmoothField ((p.gauge he u k).form, (p.gauge he u k).spinor) :=
    isSmoothField_gaugeField hn hk hp
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, Tendsto t atTop l := by
    rcases hl with rfl | rfl
    exacts [exists_seq_tendsto _, exists_seq_tendsto _]
  -- the gauge transformations converge at these times
  have hlim {γ : ℝ → BlownUp Y} {θ : ℝ → Y → ℝ} (hθ : IsCoulombGauge he u γ θ) {g : Y → ℂ}
      (hg : g ∈ gaugeGroup Y) : ∃ θ₀ : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ₀ ∧
        ∀ {p : ℕ → BlownUp Y} {p₀ : BlownUp Y}, TendsToPair e p p₀ →
          (∀ i, IsSmoothField ((p i).form, (p i).spinor)) → IsSmoothField (p₀.form, p₀.spinor) →
            TendsToPair e (fun i => (p i).gauge he u fun y => g y *
              Complex.exp (θ (t i) y * Complex.I)) (p₀.gauge he u fun y =>
                g y * Complex.exp (θ₀ y * Complex.I)) := by
    obtain ⟨θ₀, h0, h1, -⟩ := hθ.exists_tendsSmoothly hl
    have hs (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (θ t) :=
      hθ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
    refine ⟨θ₀, h0, fun {p p₀} hp hps hp₀ => ?_⟩
    have h2 := (hp.gauge_of_isSupClose (he := he) hu hu0 hps hp₀ (fun i => hE (hs (t i))) (hE h0)
      (isSupClose_exp he (fun i => hs (t i)) h0 fun j =>
        ((tendsSmoothly_iff_isSupClose he hs h0).1 h1 j).comp ht)).gauge (he := he) hu hu0
          (.of_forall fun i => hsm (hps i) (hE (hs _))) (hsm hp₀ (hE h0)) hg
    simp only [gauge_gauge_point hu0 hg (hE (hs _)), gauge_gauge_point hu0 hg (hE h0)] at h2
    simpa only [mul_comm (g _)] using h2
  let X := {f : Y → ℝ // ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f}
  let G (n : ℕ) (f : X) : Y → ℂ := fun y =>
    (if g' n ∈ gaugeGroup Y then fun y => g' n y * (g y)⁻¹ else fun _ => 1) y *
      Complex.exp (f.1 y * Complex.I)
  have key (m : ℕ) {r : ℝ} (hr : 0 < r) :
      ∀ᶠ n in atTop, ∃ f : X, IsNear e m r c ((c' n).gauge he u (G n f)) := by
    obtain ⟨θ₀, hθ₀, h0⟩ := hlim hθ hg
    have hk₀ := mul_mem_gaugeGroup hg (hE hθ₀)
    set k₀ := fun y => g y * Complex.exp (θ₀ y * Complex.I)
    let z : BlownUp Y := ⟨0, 0, 0⟩
    have hz : IsSmoothField (z.form, z.spinor) := ⟨contMDiff_const, contMDiff_const⟩
    obtain ⟨C, hC0, hC⟩ := exists_fieldNorm_turnField_le (he := he) hu hu0 m
      (fieldNorm e m (gaugeField he u k₀ 0) + 1)
    have hs : 0 < r / (2 * (C + 1) + 1) := by positivity
    set s := r / (2 * (C + 1) + 1) with hsr
    filter_upwards [hθ', hγ', hc', hnear m s hs] with n ⟨hg', hθ'⟩ hγ' ⟨hcn, hcn'⟩ h1
    obtain ⟨θ₁, hθ₁, h2⟩ := hlim hθ' hg'
    have hk₁ := mul_mem_gaugeGroup hg' (hE hθ₁)
    have hθt (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (θ t) :=
      hθ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
    have hθt' (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (θ' n t) :=
      hθ'.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
    have h3 := (h2 (hcn'.tendsToPair he hγ' hcn ht) (fun i => (hγ' _).1) hcn.1).eventually_isNear
      (he := he) (tendsToPair_const (he := he) (hsm hcn.1 hk₁))
        (fun i => hsm (hγ' _).1 (mul_mem_gaugeGroup hg' (hE (hθt' _)))) (fun _ => hsm hcn.1 hk₁)
          (hsm hcn.1 hk₁) m hs
    have h4 := (tendsToPair_const (he := he) hc.1).eventually_isNear (he := he)
      (hcγ.tendsToPair he hγ hc ht) (fun _ => hc.1) (fun _ => (hγ _).1) hc.1 m hs
    have h5 := ((h0 (tendsToPair_const (he := he) hz) (fun _ => hz) hz).tendsto_fieldNorm
      m).eventually_lt_const one_pos
    obtain ⟨i, h3, h4, h5⟩ := (h3.and (h4.and h5)).exists
    obtain ⟨α, h6⟩ := (h1 (t i)).2
    have hα : (fun y => Complex.exp ((θ (t i) y + α : ℝ) * Complex.I)) ∈ gaugeGroup Y :=
      hE ((hθt _).add contMDiff_const)
    have hA := mul_mem_gaugeGroup hg hα
    simp only [Complex.ofReal_add] at hA
    have h7 := IsNear.trans (he := he) (hsm (hγ _).1 hA)
      (hsm (hγ' _).1 (mul_mem_gaugeGroup hg' (hE (hθt' _)))) (hsm hcn.1 hk₁) h6 h3
    have hA' := inv_mem_gaugeGroup hA
    have h8 := h7.gauge (he := he) ((hγ _).gauge hn hA hu0) (hcn.gauge hn hk₁ hu0) hC0
      (hC _ hA' (gaugeField he u (fun y => g y * Complex.exp ((θ (t i) y + α) * Complex.I)) 0)
        (isSmoothField_gaugeField hn hA ⟨contMDiff_const, contMDiff_const⟩) ?_ ?_)
    rw [gauge_inv_gauge hu0 hA, gauge_gauge_point hu0 hA' hk₁] at h8
    · refine ⟨⟨fun y => θ₁ y - (θ (t i) y + α), hθ₁.sub ((hθt _).add contMDiff_const)⟩, ?_⟩
      have h9 := IsNear.trans (he := he) hc.1 (hγ _).1
        (hsm hcn.1 (mul_mem_gaugeGroup hk₁ hA')) h4 h8
      have h10 : s + (C + 1) * (s + s) = r := by
        rw [hsr]
        field_simp
        ring
      have h11 : (fun y => g' n y * Complex.exp (θ₁ y * Complex.I) *
          (g y * Complex.exp ((θ (t i) y + α) * Complex.I))⁻¹) =
            G n ⟨fun y => θ₁ y - (θ (t i) y + α), hθ₁.sub ((hθt _).add contMDiff_const)⟩ := by
        funext y
        simp only [G, if_pos hg', Complex.ofReal_sub, Complex.ofReal_add, sub_mul, Complex.exp_sub,
          mul_inv, div_eq_mul_inv]
        exact mul_mul_mul_comm _ _ _ _
      rw [← h11]
      exact h10 ▸ h9
    · -- constant gauge transformations fix the connection zero
      have h9 : gaugeField he u (fun _ => Complex.exp (α * Complex.I)) 0 = (0 : Field Y) :=
        Prod.ext (funext₂ fun _ _ => by simp [gaugeField, frameDeriv_fun_const])
          (funext fun _ => by simp [gaugeField, SeibergWitten.spinorSMul])
      have h10 := gaugeField_gaugeField (he := he) hu0 (mul_mem_gaugeGroup hg (hE (hθt (t i))))
        (const_mem_gaugeGroup (Complex.norm_exp_ofReal_mul_I α)) 0
      rw [h9] at h10
      have h11 := fieldNorm_add_le he m (isSmoothField_gaugeField hn hk₀ hz)
        (isSmoothField_sub (isSmoothField_gaugeField hn hA hz) (isSmoothField_gaugeField hn hk₀ hz))
      rw [add_sub_cancel] at h11
      refine h11.trans (add_le_add_right (le_of_eq_of_le (congrArg (fieldNorm e m) ?_) h5.le) _)
      refine congrArg (· - gaugeField he u k₀ 0) (Eq.trans ?_ h10.symm)
      refine congrArg (fun g => gaugeField he u g 0) (funext fun y => ?_)
      rw [add_mul, Complex.exp_add]
      ring
    · rw [gaugeField_inv_gaugeField hu0 hA, fieldNorm_zero_field he]
      exact add_nonneg (Real.sqrt_nonneg _) zero_le_one
  have : Nonempty X := ⟨⟨0, contMDiff_const⟩⟩
  obtain ⟨f, hf⟩ := exists_forall_eventually (X := X)
    (A := fun m n f => IsNear e m (1 / ((m : ℝ) + 1)) c ((c' n).gauge he u (G n f)))
    (fun {m m' n a} hm h => ⟨(fieldNorm_mono hm _).trans_lt (h.1.trans_le (by gcongr)),
      h.2.trans_le (by gcongr)⟩) fun m => key m Nat.one_div_pos_of_nat
  have h1 (m : ℕ) {r : ℝ} (hr : 0 < r) :
      ∀ᶠ n in atTop, IsNear e m r c ((c' n).gauge he u (G n (f n))) := by
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hr
    refine (hf (max m M)).mono fun n h => ⟨(fieldNorm_mono (le_max_left m M) _).trans_lt
      (h.1.trans ?_), h.2.trans ?_⟩
    all_goals exact (one_div_le_one_div_of_le (by positivity) (by simp)).trans_lt hM
  refine ⟨fun n => f n, fun n => (f n).2, fun m => ?_, ?_⟩
  · exact Metric.tendsto_nhds.2 fun r hr => (h1 m hr).mono fun n h => by
      simpa [Real.dist_eq, abs_of_nonneg, fieldNorm] using h.1
  · exact Metric.tendsto_nhds.2 fun r hr => (h1 0 hr).mono fun n h => h.2

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

open MonopoleFloer

/-- **The ends of converging flow lines** converge, up to gauge transformations which differ by
exponentials. -/
theorem exists_tendsto_ends {D : SliceDatum} {x y : MonopoleFloer.Field D.Slice}
    {z : ℝ → MonopoleFloer.Field D.Slice}
    (hx : IsMonopole D.isLocalFrameOn D.field D.perturbation x)
    (hy : IsMonopole D.isLocalFrameOn D.field D.perturbation y)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z)
    {q : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hq : ∀ n, IsTame D.isLocalFrameOn D.field (q n)) {x' y' : ℕ → MonopoleFloer.Field D.Slice}
    {z' : ℕ → ℝ → MonopoleFloer.Field D.Slice}
    (h' : ∀ᶠ n in atTop, IsMonopole D.isLocalFrameOn D.field (q n) (x' n) ∧
      IsMonopole D.isLocalFrameOn D.field (q n) (y' n) ∧
        IsFlowLine D.isLocalFrameOn D.field (q n) (x' n) (y' n) (z' n))
    (h : MonopoleFloer.TendsToPath D.isLocalFrameOn D.field (fun n t => blowUp D.frame (z' n t))
      fun t => blowUp D.frame (z t)) :
    ∃ g : ℕ → D.Slice → ℂ, (∀ n, g n ∈ gaugeGroup D.Slice) ∧
      ∃ f : ℕ → D.Slice → ℝ, (∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f n)) ∧
        ∀ k, Tendsto (fun n => fieldNorm D.frame k
            (gaugeField D.isLocalFrameOn D.field (g n) (x' n) - x)) atTop (𝓝 0) ∧
          Tendsto (fun n => fieldNorm D.frame k (gaugeField D.isLocalFrameOn D.field
            (fun p => g n p * Complex.exp (f n p * Complex.I)) (y' n) - y)) atTop (𝓝 0) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have he := D.isLocalFrameOn
  have hn := contMDiff_direction he D.field hu hu0
  have hs := isSmoothField_slice hz.smooth
  have h0 := hz.spinor_ne_zero hu hu0 D.isTame hx.spinor_ne_zero
  have hs' : ∀ᶠ n in atTop, ∀ t, IsSmoothField (z' n t) ∧ (z' n t).2 ≠ 0 :=
    h'.mono fun n hn t => ⟨isSmoothField_slice hn.2.2.smooth t,
      hn.2.2.spinor_ne_zero hu hu0 (hq n) hn.1.spinor_ne_zero t⟩
  obtain ⟨g, hg, hlim⟩ := h.exists_gauge_tendsToPair hu hu0
    (fun t => (isConfiguration_blowUp he (hs t) (h0 t)).1)
      (hs'.mono fun n hn t => (isConfiguration_blowUp he (hn t).1 (hn t).2).1)
  have hE {f : D.Slice → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (n : ℕ) :
      (fun p => g n p * Complex.exp (f p * Complex.I)) ∈ gaugeGroup D.Slice := by
    simpa only [one_mul] using mul_mem_gaugeGroup (hg n) (exp_mem_gaugeGroup hf 1)
  have key {l : Filter ℝ} (hl : l = atBot ∨ l = atTop) {x : MonopoleFloer.Field D.Slice}
      (hx : IsMonopole D.isLocalFrameOn D.field D.perturbation x) (hzx : TendsToField D.frame l z x)
      {x' : ℕ → MonopoleFloer.Field D.Slice}
      (hx' : ∀ᶠ n in atTop, IsMonopole D.isLocalFrameOn D.field (q n) (x' n) ∧
        TendsToField D.frame l (z' n) (x' n)) :
      ∃ f : ℕ → D.Slice → ℝ, (∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f n)) ∧ ∀ k,
        Tendsto (fun n => fieldNorm D.frame k (gaugeField D.isLocalFrameOn D.field
          (fun p => g n p * Complex.exp (f n p * Complex.I)) (x' n) - x)) atTop (𝓝 0) := by
    have : l.IsCountablyGenerated := by rcases hl with rfl | rfl <;> infer_instance
    have h1 := (isConfiguration_blowUp he hx.smooth hx.spinor_ne_zero).1
    obtain ⟨f, hf, h2⟩ := hlim hl h1
      (tendsToPoint_blowUp he hs hx.smooth hx.spinor_ne_zero hzx) ((hx'.and hs').mono fun n hn =>
        ⟨(isConfiguration_blowUp he hn.1.1.smooth hn.1.1.spinor_ne_zero).1, tendsToPoint_blowUp he
          (fun t => (hn.2 t).1) hn.1.1.smooth hn.1.1.spinor_ne_zero hn.1.2⟩)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hx'
    have h3 (n : ℕ) := (hN (n + N) (Nat.le_add_left N n)).1
    refine ⟨f, hf, fun k => (tendsto_add_atTop_iff_nat N).1 ?_⟩
    have h4 := (h2.comp (tendsto_add_atTop_nat N)).tendsto_fieldNorm_blowDown he
      (fun n => isSmoothField_gaugeField hn (hE (hf _) _)
        (isConfiguration_blowUp he (h3 n).smooth (h3 n).spinor_ne_zero).1.1) h1.1 k
    simpa only [blowDown_gauge, blowDown_blowUp he hx.smooth hx.spinor_ne_zero,
      fun n => blowDown_blowUp he (h3 n).smooth (h3 n).spinor_ne_zero] using h4
  obtain ⟨f, hf, h1⟩ := key (.inl rfl) hx hz.tendsto_atBot
    (h'.mono fun n hn => ⟨hn.1, hn.2.2.tendsto_atBot⟩)
  obtain ⟨f', hf', h2⟩ := key (.inr rfl) hy hz.tendsto_atTop
    (h'.mono fun n hn => ⟨hn.2.1, hn.2.2.tendsto_atTop⟩)
  refine ⟨_, fun n => hE (hf n) n, fun n p => f' n p - f n p, fun n => (hf' n).sub (hf n),
    fun k => ⟨h1 k, ?_⟩⟩
  have h3 (n : ℕ) (p : D.Slice) : g n p * Complex.exp (f n p * Complex.I) *
      Complex.exp ((f' n p - f n p : ℝ) * Complex.I) =
        g n p * Complex.exp (f' n p * Complex.I) := by
    rw [mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_sub_cancel]
  simpa only [h3] using h2 k

end FurtherProofs.MonopoleKnot.SliceDatum
