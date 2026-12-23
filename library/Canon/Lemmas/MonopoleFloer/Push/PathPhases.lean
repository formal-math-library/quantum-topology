/-
Slow phases between converging trajectories.
-/
import Canon.Lemmas.MonopoleFloer.Limits.IntervalTrajectories
import Canon.Lemmas.MonopoleFloer.Push.ConstantPhases
import Canon.Lemmas.MonopoleFloer.Push.VelocityLimits

/-!
# Slow phases between converging trajectories

If trajectories for different perturbations tend to a trajectory, and their gradients converge at
converging points, then they are near it uniformly in the time after gauge transformations which
depend slowly on the time.  Each of these is a fixed gauge transformation times a phase `exp (i ζ)`.
The perturbations may differ by smaller and smaller hills.

## Main results

* `MonopoleFloer.TendsToPath.exists_slow_phase`: the phases.
* `FurtherProofs.MonopoleKnot.SliceDatum.Push.exists_slow_phase`: the phases near hills.
-/

open scoped ContDiff Topology
open Set Filter Manifold MonopoleFloer
open FarTopology.InstantonClosed (contMDiff_slice contMDiff_timeDeriv)
open FurtherProofs.MonopoleKnot
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {q' : ℕ → Field Y → Field Y}

/-- **Slow phases.**  Trajectories which tend to a trajectory are near it after gauge
transformations which depend slowly on the time. -/
theorem TendsToPath.exists_slow_phase
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (hq' : ∀ n, IsTame he u (q' n))
    (hqq' : ∀ {n : ℕ → ℕ} {c : ℕ → BlownUp Y} {c₀ : BlownUp Y}, Tendsto n atTop atTop →
      TendsToPair e c c₀ → (∀ i, IsConfiguration e (c i)) → IsConfiguration e c₀ →
        Tendsto (fun i => fieldNorm e 0 (gradientPair he u (q' (n i)) (c i) -
          gradientPair he u q c₀)) atTop (𝓝 0))
    {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} {γ' : ℕ → ℝ → BlownUp Y}
    (hγ : IsTrajectory he u q a b γ)
    (hγ' : ∀ᶠ n in atTop, IsTrajectoryOn he u (fun _ => q' n) univ (γ' n))
    (h : TendsToPath he u γ' γ) :
    ∃ (G : ℕ → Y → ℂ) (ζ : ℕ → ℝ → Y → ℝ),
      (∀ n, G n ∈ gaugeGroup Y ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => ζ n p.1 p.2) ∧
      ∀ m r, 0 < r → ∀ᶠ n in atTop, ∀ t,
        fieldNorm e m (fun y _ => deriv (fun s => ζ n s y) t, 0) < r ∧
        IsNear e m r (γ t) ((γ' n t).gauge he u fun y =>
          G n y * Complex.exp (ζ n t y * Complex.I)) := by
  have hn := contMDiff_direction he u hu hu0
  have hexp {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      (fun y => Complex.exp (f y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup hf 1
  obtain ⟨g, g', θ, θ', hg, hθ, hθ', hnear⟩ := h
  let E (n : ℕ) : Prop := IsTrajectoryOn he u (fun _ => q' n) univ (γ' n) ∧
    g' n ∈ gaugeGroup Y ∧ IsCoulombGauge he u (fun t => (γ' n t).gauge he u (g' n)) (θ' n)
  have hE : ∀ᶠ n in atTop, E n := hγ'.and hθ'
  let h (n : ℕ) (t : ℝ) (y : Y) : ℝ := θ' n t y - θ t y
  have hh {n : ℕ} (hn : E n) :
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => h n p.1 p.2 :=
    hn.2.2.contMDiff.sub hθ.contMDiff
  have hht {n : ℕ} (hn : E n) (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (h n t) :=
    (hh hn).comp (contMDiff_const.prodMk contMDiff_id)
  have hcst (α : ℝ) : (fun _ => Complex.exp (α * Complex.I)) ∈ gaugeGroup Y :=
    const_mem_gaugeGroup (Complex.norm_exp_ofReal_mul_I α)
  let w (n : ℕ) (t : ℝ) : BlownUp Y := (γ' n t).gauge he u fun y => g' n y * (g y)⁻¹
  have hG {n : ℕ} (hn : E n) : (fun y => g' n y * (g y)⁻¹) ∈ gaugeGroup Y :=
    mul_mem_gaugeGroup hn.2.1 (inv_mem_gaugeGroup hg)
  have hw {n : ℕ} (hn : E n) : IsTrajectoryOn he u (fun _ => q' n) univ (w n) := by
    obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
    exact hn.1.gauge hu hu0 (fun _ => hq' n) (hG hn)
  let p (n : ℕ) (t : ℝ) : BlownUp Y := (w n t).gauge he u fun y => Complex.exp (h n t y * Complex.I)
  have hp (n : ℕ) (hn' : E n) (t : ℝ) : IsConfiguration e (p n t) :=
    ((hw hn').isConfiguration t).gauge hn (hexp (hht hn' t)) hu0
  let F (n : ℕ) (t : ℝ) : ℂ := spinorProduct he u (γ t).spinor (p n t).spinor
  have hF (n : ℕ) (hn' : E n) : ContDiff ℝ ∞ (F n) := by
    have h1 : IsSmoothFamily fun t => ((p n t).form, (p n t).spinor) := isSmoothFamily_gaugeField
      he hu hu0 (hw hn').isSmoothTangentPath.1 (G := fun t y => Complex.exp (h n t y * Complex.I))
        ((show ContDiff ℝ ∞ fun t : ℝ => Complex.exp (t * Complex.I) from
          (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp).comp_contMDiff (hh hn'))
            fun t y => Complex.norm_exp_ofReal_mul_I _
    exact contDiff_spinorProduct hu hu0 hγ.1.1 h1
  obtain ⟨a, ha, ha1, ha2⟩ := exists_constant_phase hu hu0 hγ hE hp (F := F) (fun _ _ => rfl) hF
    fun n t c hn' hnE hc hγc => by
      obtain ⟨φ, α, hφ, h1⟩ := exists_subseq_gauge hu hu0 hγ hg hθ
        (fun m r hr => (hnear m r hr).mono fun n h t => (h t).2) hn'
          (fun i => ⟨(hnE i).1.isConfiguration, (hnE i).2.1, fun t =>
            (hnE i).2.2.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)⟩) hc hγc
      let p' (i : ℕ) (s : ℝ) : BlownUp Y := (w (n (φ i)) s).gauge he u
        fun y => Complex.exp ((h (n (φ i)) s y - α i : ℝ) * Complex.I)
      have h2 (i : ℕ) (s : ℝ) : (p (n (φ i)) s).gauge he u (fun _ =>
          Complex.exp ((-α i : ℝ) * Complex.I)) = p' i s := by
        rw [gauge_gauge_point hu0 (hcst _) (hexp (hht (hnE (φ i)) s))]
        refine congrArg (fun g => (w (n (φ i)) s).gauge he u g)
          (funext fun y => ?_)
        rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← sub_eq_add_neg]
      have hα (i : ℕ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y =>
          h (n (φ i)) p.1 p.2 - α i := (hh (hnE (φ i))).sub contMDiff_const
      have hαt (i : ℕ) (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => h (n (φ i)) t y - α i :=
        (hα i).comp (contMDiff_const.prodMk contMDiff_id)
      have h3 : TendsToPair e (fun i => p' i (t (φ i))) c := by
        refine Eq.mp (congrArg (fun p => TendsToPair e p c) (funext fun i => ?_)) h1
        refine Eq.trans (congrArg (fun g => (γ' (n (φ i)) (t (φ i))).gauge he u g)
          (funext fun y => ?_)) (gauge_gauge_point hu0 (hexp (hαt i _)) (hG (hnE (φ i))) _).symm
        simp only [h]
        push_cast
        rfl
      refine ⟨φ, fun i => -α i, hφ, by simpa only [h2] using h3, ?_⟩
      choose b hb using fun i => exists_hasDerivAt_spinorProduct hu hu0 hq (hq' (n (φ i))) hγ.1
        (hw (hnE (φ i))).isSmoothTangentPath (hα i) (hγ.2.2.1 (t (φ i)))
          ((hw (hnE (φ i))).tangentTimeDeriv_eq _ (mem_univ _)) (p := p' i) fun _ => rfl
      have hγc' := hγc.comp hφ.tendsto_atTop
      have hp' (i : ℕ) : IsConfiguration e (p' i (t (φ i))) :=
        ((hw (hnE (φ i))).isConfiguration _).gauge hn (hexp (hαt i _)) hu0
      have h4 := hγc'.tendsto_gradientPair_of_isTame hu hu0 hq (fun i => hγ.2.1 _) hc 0
      have h5 := hqq' (hn'.tendsto_atTop.comp hφ.tendsto_atTop) h3 hp' hc
      have h6 (i : ℕ) (s : ℝ) :
          spinorProduct he u (γ s).spinor (p' i s).spinor =
            Complex.exp ((-α i : ℝ) * Complex.I) * F (n (φ i)) s := by
        rw [← h2]
        exact spinorProduct_spinorSMul hu hu0 (hγ.2.1 _).1.2 (hp _ (hnE (φ i)) s).1.2 _
      refine (tendsto_im_div_spinorProduct (he := he) hu hu0 hγc' h3
        (fun i => hγ.2.1 _) hp' hc
        (fun i => isSmoothField_gradientPair hu hu0 hq (hγ.2.1 _).1)
        (fun i => isSmoothField_gradientPair hu hu0 (hq' (n (φ i))) (hp' i).1)
        (isSmoothField_gradientPair hu hu0 hq hc.1) h4 h5
        (f := fun i y => deriv (fun s => h (n (φ i)) s y - α i) (t (φ i)))
        (fun i => contMDiff_slice (contMDiff_timeDeriv (F := fun s y => h (n (φ i)) s y - α i)
          (hα i)) (t (φ i))) (tendsto_fieldNorm_zero fun r hr => ?_) b).congr fun i => ?_
      · filter_upwards [(hn'.tendsto_atTop.comp hφ.tendsto_atTop).eventually (hnear 2 r hr)]
          with i hi
        simp only [deriv_sub_const]
        exact (hi (t (φ i))).1.le
      · have h7 := hb i
        simp only [h6] at h7
        have h8 := (((hF _ (hnE (φ i))).differentiable (by simp) (t (φ i))).hasDerivAt.const_mul
          (Complex.exp ((-α i : ℝ) * Complex.I))).unique h7
        rw [h6, ← h8, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
  -- the phases for the good data
  classical
  refine ⟨fun n => if E n then fun y => g' n y * (g y)⁻¹ else fun _ => 1,
    fun n => if E n then fun t y => h n t y + a n t else fun _ _ => 0, fun n => ?_,
    fun m r hr => ?_⟩
  · by_cases hn' : E n
    · simp only [if_pos hn']
      exact ⟨hG hn', (hh hn').add ((ha n).contMDiff.comp contMDiff_fst)⟩
    · simp only [if_neg hn']
      exact ⟨const_mem_gaugeGroup norm_one, contMDiff_const⟩
  · have h1 : IsSmoothField ((fun _ _ => 1, 0) : Field Y) :=
      ⟨contMDiff_const, contMDiff_const⟩
    set N := fieldNorm e m (fun _ _ => 1, 0)
    have hN : 0 ≤ N := Real.sqrt_nonneg _
    filter_upwards [hE, hnear m (r / 2) (half_pos hr), ha1 (r / 2 / (N + 1)) (by positivity),
      ha2 m r hr] with n hn' h2 h3 h4 t
    simp only [if_pos hn']
    constructor
    · have h5 : ((fun y _ => deriv (fun s => h n s y + a n s) t, 0) :
          Field Y) = (fun y _ => deriv (fun s => θ' n s y - θ s y) t, 0) +
            deriv (a n) t • (fun _ _ => 1, 0) := by
        refine Prod.ext (funext fun y => funext fun _ => ?_) (by simp)
        have h6 : ContDiff ℝ ∞ fun s => h n s y :=
          ((hh hn').comp (contMDiff_id.prodMk contMDiff_const)).contDiff
        refine (deriv_add (h6.differentiable (by simp) t)
          ((ha n).differentiable (by simp) t)).trans ?_
        simp [h]
      rw [h5]
      refine (fieldNorm_add_le he m ?_ (isSmoothField_smul h1 _)).trans_lt ?_
      · exact ⟨contMDiff_pi_space.2 fun _ => contMDiff_slice (contMDiff_timeDeriv (hh hn')) t,
          contMDiff_const⟩
      · rw [fieldNorm_smul he m h1]
        have h6 : |deriv (a n) t| * N ≤ r / 2 := (mul_le_mul_of_nonneg_right (h3 t).le hN).trans
          ((mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans_eq
            (div_mul_cancel₀ _ (by positivity : N + 1 ≠ 0)))
        linarith [(h2 t).1]
    · refine Eq.mp (congrArg (IsNear e m r (γ t)) ?_) (h4 t)
      rw [gauge_gauge_point hu0 (hcst _) (hexp (hht hn' t)), gauge_gauge_point hu0
        (mul_mem_gaugeGroup (hexp (hht hn' t)) (hcst _)) (hG hn')]
      refine congrArg (fun g => (γ' n t).gauge he u g) (funext fun y => ?_)
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ}

/-- **Slow phases.**  Trajectories which tend to a trajectory are near it after gauge
transformations which depend slowly on the time. -/
theorem Push.exists_slow_phase (hk : D.IsHillFor 0 k) (P : D.Push p σ k)
    {a b : D.BlownUpClass} {x y : ∀ n, (P.datum n).BlownUpClass} {γ : ℝ → BlownUp D.Slice}
    {γ' : ℕ → ℝ → BlownUp D.Slice} (hγ : IsTrajectory _ _ _ a b γ)
    (hγ' : ∀ᶠ n in atTop, IsTrajectory _ _ _ (x n) (y n) (γ' n))
    (h : MonopoleFloer.TendsToPath D.isLocalFrameOn D.field γ' γ) :
    ∃ (G : ℕ → D.Slice → ℂ) (ζ : ℕ → ℝ → D.Slice → ℝ),
      (∀ n, G n ∈ gaugeGroup D.Slice ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × D.Slice => ζ n p.1 p.2) ∧
      ∀ m r, 0 < r → ∀ᶠ n in atTop, ∀ t,
        fieldNorm D.frame m (fun y _ => deriv (fun s => ζ n s y) t, 0) < r ∧
        MonopoleFloer.IsNear D.frame m r (γ t) ((γ' n t).gauge D.isLocalFrameOn D.field fun y =>
          G n y * Complex.exp (ζ n t y * Complex.I)) :=
  h.exists_slow_phase D.contMDiff_field D.field_ne_zero D.isTame P.isTame
    (fun hn hc hc' hc₀ => P.tendsto_gradientPair hk hn hc hc' hc₀ 0) hγ
      (hγ'.mono fun _ h => ⟨h.1, h.2.1, fun t _ => h.2.2.1 t⟩)

end FurtherProofs.MonopoleKnot.SliceDatum
