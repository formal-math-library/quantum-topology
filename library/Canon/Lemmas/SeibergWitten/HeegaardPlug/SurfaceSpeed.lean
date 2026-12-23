import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldsBetween
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SmallerMotion
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripAngle
import Canon.Lemmas.SeibergWitten.VortexEnd.SheetPlanes

/-!
# The speed of rigid surfaces

The field of a rigid surface moves slowly if the handles of the aligned field are small, and it is
bounded by a number that does not depend on them. So for large multiples of the field the value of
monopoles rises by a small multiple of the square of the factor only.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.exactForm_smul`,
  `SeibergWitten.HeegaardPlug.IsMovingField.exactForm_smul_lineMap`: the one-forms.
* `SeibergWitten.HeegaardPlug.IsAligning.holds_integral_le`
-/

open FarTopology.InstantonClosed.Cylinder (integrable_exp_neg_abs_time)
open Filter HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The square mean of a form that is small everywhere. -/
private theorem fieldNorm_zero_le {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {ξ : M → Fin 3 → ℝ} {r : ℝ}
    (h : ∀ y, ‖ξ y‖ ≤ r) (hr : 0 ≤ r) :
    fieldNorm e 0 (ξ, 0) ≤ 2 * √((frameVolume e).real univ) * r := by
  have := isFiniteMeasure_frameVolume he
  have h0 : 0 ≤ fieldNorm e 0 (ξ, 0) := Real.sqrt_nonneg _
  refine (sq_le_sq₀ h0 (by positivity)).1 ?_
  rw [fieldNorm_zero_sq, mul_pow, mul_pow, Real.sq_sqrt measureReal_nonneg]
  refine (integral_mono_of_nonneg (.of_forall fun y => ?_) (integrable_const (4 * r ^ 2))
    (.of_forall fun y => ?_)).trans_eq ?_
  · exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  · have h1 (i : Fin 3) : ξ y i ^ 2 ≤ r ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm (ξ y) i).trans (h y)) 2
    simp only [Pi.zero_apply, norm_zero, Fin.sum_univ_three]
    linarith [h1 0, h1 1, h1 2, sq_nonneg r]
  · rw [integral_const, smul_eq_mul]
    ring

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w : ℝ}

/-- The curl of a combination of two one-forms. -/
private theorem exactForm_smul_add {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {ξ ζ : M → Fin 3 → ℝ}
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ) (hζ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ζ) (r s : ℝ) :
    exactForm he (fun x => r • ξ x + s • ζ x) = r • exactForm he ξ + s • exactForm he ζ := by
  refine funext₂ fun y k => ?_
  have h := LargeField.frameCurl_fun_sum_smul (he := he) (y := y) .univ ![r, s] (a := ![ξ, ζ])
    (fun i _ => by
      fin_cases i
      exacts [hξ.mdifferentiableAt (by simp), hζ.mdifferentiableAt (by simp)]) k
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  exact h

/-- **The curl** of multiples of the one-form of an exact field, in the opposite frame. -/
theorem ExactField.exactForm_smul (G : ExactField o) {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (heG : ∀ k x, e k x = -G.frame k x) (r : ℝ) :
    exactForm he (r • formField e G.form) = r • G.field := by
  have h1 : exactForm he (formField e G.form) = G.field :=
    funext₂ fun y k => frameCurl_eq_of_extDeriv_apply G.isSmoothForm (fun y a b => by
      have h (a : Fin 3 → ℝ) : ∑ k, a k • e k y = ∑ k, (-a) k • G.frame k y := by simp [heG]
      rw [h, h, G.extDeriv_apply]
      simp) k y
  have h2 := contMDiff_formField he G.isSmoothForm
  have h3 := exactForm_smul_add he h2 h2 r 0
  simp only [h1, zero_smul, add_zero] at h3
  exact h3

section

variable {F : ℝ → ExactField o} {A : Set M} {G G' : ExactField o} (hF : IsMovingField F A G G')
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (heG : ∀ k x, e k x = -G.frame k x) (r R t : ℝ)
include hF heG

/-- **The curl** of multiples of the one-forms between a stopped one-form and that at late times. -/
theorem IsMovingField.exactForm_smul_lineMap (s : ℝ) :
    exactForm he (r • AffineMap.lineMap (formField e G'.form) (stoppedForm e F G G' R t) s) =
      r • AffineMap.lineMap G'.field (stoppedField F G G' R t) s := by
  have h1 := G'.exactForm_smul he (fun k x => by rw [heG, hF.frame_end_eq]) 1
  rw [one_smul, one_smul] at h1
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, smul_add, smul_add, smul_smul,
    smul_smul, smul_smul, smul_smul, ← hF.exactForm_stoppedForm he heG, ← h1]
  exact exactForm_smul_add he (contMDiff_formField he G'.isSmoothForm)
    ((hF.isSmoothFunctionFamily_stoppedForm heG R).contMDiff t) _ _

/-- **The curl** of multiples of the stopped one-forms. -/
theorem IsMovingField.exactForm_smul_stoppedForm :
    exactForm he (r • stoppedForm e F G G' R t) = r • stoppedField F G G' R t := by
  simpa only [AffineMap.lineMap_apply_one] using hF.exactForm_smul_lineMap he heG r R t 1

end

/-- The values of the fields that follow a disc. -/
private theorem AlignedField.IsGuided.norm_field_le {thin : Set (S × ℝ)} {d : ℝ}
    {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B K κ ℓ η D s : ℝ}
    {N : AlignedField F A H P ν ε δ μ B} {q : ℂ → SymmetricProductSpace S g} {G : ℝ → ExactField o}
    {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
    (h : N.IsGuided K κ ℓ η q G ξ V) (hB : H.core < B) (hD : 1 ≤ D)
    (hH : ∀ p ∈ closedBall 0 H.core, ‖H.field p‖ ≤ D)
    (hG : ∀ j, ∀ p ∈ N.strip η j, ((G s).field (N.line j p) - N.field (N.line j p)) ⬝ᵥ
      ((G s).field (N.line j p) - N.field (N.line j p)) ≤ 1 / 16) (x : M) :
    ‖(G s).field x‖ ≤ D + 1 := by
  have h1 : ‖N.field x‖ ≤ D := by
    by_cases hx : ∃ j, x ∈ N.handle j '' closedBall 0 H.core
    · obtain ⟨j, p, hp, rfl⟩ := hx
      rw [(N.isScaled j).field_apply p (closedBall_subset_ball hB hp), norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hH p hp)
      cases j <;> simp [zeroSign]
    · push Not at hx
      exact (VortexEnd.norm_le_one_of_dotProduct_self_le (N.dotProduct_self x hx).le).trans hD
  have h2 : ‖(G s).field x - N.field x‖ ≤ 1 := by
    set U : Set M := {x | ∃ j, ∃ p ∈ N.strip η j, N.line j p = x}
    by_cases hx : x ∈ closure U
    · refine closure_minimal (t := {x | ‖(G s).field x - N.field x‖ ≤ 1}) ?_ (isClosed_le
        ((G s).contMDiff.continuous.sub N.contMDiff.continuous).norm continuous_const) hx
      rintro _ ⟨j, p, hp, rfl⟩
      exact VortexEnd.norm_le_one_of_dotProduct_self_le ((hG j p hp).trans (by norm_num))
    · rw [ExactField.field_eq_of_eventually (G := N.toExactField) ?_
        fun k => by rw [h.frame_eq s], sub_self, norm_zero]
      · exact zero_le_one
      · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        exact h.form_eq s y fun j p hp _ hpy => hy (subset_closure ⟨j, p, hp, hpy⟩)
  linarith [norm_le_norm_add_norm_sub' ((G s).field x) (N.field x)]

variable {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **The value of monopoles hardly rises** along the one-forms of a rigid surface, and along those
between them and the late ones. -/
theorem IsAligning.holds_integral_lineMap_le (hA : IsAligning F w A P ν ε δ δ₀) (hw : 0 < w)
    {κ ℓ : ℝ} (hκ : 0 < κ) (C₁ : ℕ → ℝ) (K : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ) {β : ℕ → ℝ}
    (hβ : ∀ n, 0 < β n) :
    HoldsForFineFields F w A P ν ε δ fun {n d H _ _} η N => N.HasSmallVolume →
      ∀ (q : ℂ → SymmetricProductSpace S g) (u : (y : M) → TangentSpace (𝓡 3) y)
        (G₁ G₂ : ExactField o) (x : SymmetricProductSpace S g) (k m i : ℕ) (δ₁ η₁ : ℝ)
        (σ₀ : Option ℂ)
        (R : N.RigidSurface (K d H.stretch H.radius) κ ℓ C₁ η q u G₁ G₂ x k m i δ₁ η₁ σ₀),
        ∀ (f : Fin 3 → (y : M) → TangentSpace (𝓡 3) y)
          (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ),
          (∀ k y, f k y = -N.frame k y) → ∀ C, ∀ᶠ r in atTop, ∀ s ∈ Icc (0 : ℝ) 1,
          let ξ t := r • AffineMap.lineMap (formField f G₂.form)
            (stoppedForm f R.field G₁ G₂ (Real.log r ^ 2) (-t)) s
          let v t := fieldNorm f 0 (timeDeriv 1 (fun t => (ξ t, 0)) t)
          ∫ t, v t * (3 * v t + fieldNorm f 0 (exactForm hf (ξ t), 0) + C) ≤ β n * r ^ 2 := by
  refine .of_isFlat ⟨0, 0, 1, one_pos, fun l d H a₀ a₁ b₁ _ _ _ _ _ => ?_⟩
  filter_upwards [hA.eventually_le] with n hn
  refine .of_forall fun α H' _ _ => ?_
  filter_upwards [eventually_gt_atTop H'.core] with B hB
  obtain ⟨η₁, hη₁, h1⟩ := AlignedField.exists_dotProduct_sub_le (F n) (A n) H' (ε n) B hw
    ⟨hA.pos_right n, hn⟩ hA.isSqueeze
  filter_upwards [Ioc_mem_nhdsGT hη₁] with η hη
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3))
    H'.core).exists_bound_of_continuousOn H'.contMDiff.continuous.continuousOn
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ t : ℝ, Real.exp (-κ * |t|) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = 2 * √((frameVolume (F n).frame).real univ + 1) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = V * ((1 + 2 / κ) * |K d H'.stretch H'.radius|) := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := hV ▸ by positivity
  have ha0 : 0 ≤ a := ha ▸ by positivity
  have h2 : Tendsto (fun μ => a * μ * (3 * (a * μ) + V * (max D 1 + 1) + 1) * J) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [h1 η hη, h2.eventually_lt_const (hβ n), self_mem_nhdsWithin] with μ h1 h2 hμ N _
    hN q u G₁ G₂ x k m i δ₁ η₁ σ₀ R f hf hfN C
  replace hμ : 0 < μ := hμ
  filter_upwards [eventually_ge_atTop (max 1 |C|)] with r hr s hs ξ v
  have hr0 : 0 < r := zero_lt_one.trans_le ((le_max_left _ _).trans hr)
  have hfG (k : Fin 3) (y : M) : f k y = -G₁.frame k y := by
    rw [hfN, ← R.isMovingField.frame_eq 0, R.isGuided.frame_eq]
  have hlog : 0 ≤ Real.log r ^ 2 := sq_nonneg _
  have h3 : 2 * √((frameVolume f).real univ) ≤ V := by
    obtain rfl : f = fun k y => -N.frame k y := funext₂ hfN
    rw [FurtherProofs.PropertyP.frameVolume_neg_frame N.isFrame, hV]
    have := isFiniteMeasure_frameVolume (F n).isFrame
    have h3 : frameVolume N.frame univ ≤ frameVolume (F n).frame univ + 1 := by
      have h4 := BorelSpace.measurable_eq (α := M)
      subst h4
      exact hN
    replace h3 := ENNReal.toReal_mono (by finiteness) h3
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_one] at h3
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h3) zero_le_two
  have h4 (t : ℝ) : v t ≤ a * μ * r * Real.exp (-κ * |t|) := by
    have h5 : timeDeriv 1 (fun t => (ξ t, 0)) t = (fun y => deriv (fun s => ξ s y) t, 0) := by
      refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
      · exact congrFun iteratedDeriv_one t
      · exact (congrFun iteratedDeriv_one t).trans (deriv_const t _)
    have h6 (y : M) : ‖deriv (fun s => ξ s y) t‖ ≤
        r * ((1 + 2 / κ) * (|K d H'.stretch H'.radius| * μ) * Real.exp (-κ * |t|)) := by
      have h7 := R.isMovingField.norm_deriv_stoppedForm_le hfG hκ
        (x := y) (K := |K d H'.stretch H'.radius| * μ) (fun s => ?_) hlog (-t)
      · have h8 : deriv (fun t => ξ t y) t = (r * s) • -deriv (fun t =>
            stoppedForm f R.field G₁ G₂ (Real.log r ^ 2) t y) (-t) := by
          have h9 (t : ℝ) : ξ t y = (r * (1 - s)) • formField f G₂.form y +
              (r * s) • stoppedForm f R.field G₁ G₂ (Real.log r ^ 2) (-t) y := by
            simp only [ξ, AffineMap.lineMap_apply_module, Pi.smul_apply, Pi.add_apply]
            module
          simp only [h9, deriv_const_add, ← deriv_comp_neg]
          exact deriv_const_smul_field (r * s) _
        rw [h8, norm_smul, norm_neg, norm_mul, Real.norm_of_nonneg hr0.le,
          Real.norm_of_nonneg hs.1, mul_assoc]
        rw [abs_neg] at h7
        exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) hs.2).trans h7)
          hr0.le
      · rw [← R.isMovingField.frame_eq 0, R.isGuided.frame_eq]
        refine (R.norm_deriv_le s y).trans ?_
        gcongr
        exact le_abs_self _
    rw [show v t = _ from congrArg (fieldNorm f 0) h5]
    refine (fieldNorm_zero_le hf h6 (by positivity)).trans ((mul_le_mul_of_nonneg_right h3
      (by positivity)).trans_eq ?_)
    rw [ha]
    ring
  have h5 (t : ℝ) : fieldNorm f 0 (exactForm hf (ξ t), 0) ≤ V * (r * (max D 1 + 1)) := by
    have h6 (y : M) : ‖exactForm hf (ξ t) y‖ ≤ r * (max D 1 + 1) := by
      rw [R.isMovingField.exactForm_smul_lineMap hf hfG, Pi.smul_apply, norm_smul,
        Real.norm_of_nonneg hr0.le]
      refine mul_le_mul_of_nonneg_left ?_ hr0.le
      have h8 := R.isMovingField.lineMap_mem (K := closedBall 0 (max D 1 + 1))
        (convex_closedBall _ _) isClosed_closedBall (x := y) (fun s => ?_) hlog hs (-t)
      · simpa using h8
      · rw [mem_closedBall_zero_iff]
        exact R.isGuided.norm_field_le hB (le_max_right _ _)
          (fun p hp => (hD p hp).trans (le_max_left _ _))
          (fun j p hp => h1 N _ κ ℓ q _ _ _ R.isGuided j s p hp) y
    exact (fieldNorm_zero_le hf h6 (by positivity)).trans
      (mul_le_mul_of_nonneg_right h3 (by positivity))
  by_cases hi : Integrable fun t => v t * (3 * v t + fieldNorm f 0 (exactForm hf (ξ t), 0) + C)
  · refine (integral_mono hi ((integrable_exp_neg_abs_time hκ).const_mul
      (a * μ * r * (r * (3 * (a * μ) + V * (max D 1 + 1) + 1)))) fun t => ?_).trans ?_
    · have h6 : 3 * v t + fieldNorm f 0 (exactForm hf (ξ t), 0) + C ≤
          r * (3 * (a * μ) + V * (max D 1 + 1) + 1) := by
        have h7 : v t ≤ a * μ * r := (h4 t).trans (mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])))
        linarith [h5 t, (le_abs_self C).trans ((le_max_right _ _).trans hr)]
      calc _ ≤ v t * (r * (3 * (a * μ) + V * (max D 1 + 1) + 1)) :=
            mul_le_mul_of_nonneg_left h6 (Real.sqrt_nonneg _)
        _ ≤ a * μ * r * Real.exp (-κ * |t|) * (r * (3 * (a * μ) + V * (max D 1 + 1) + 1)) :=
            mul_le_mul_of_nonneg_right (h4 t) (by positivity)
        _ = _ := by ring
    · rw [integral_const_mul, ← hJ]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h2.le (sq_nonneg r))
      ring
  · rw [integral_undef hi]
    exact mul_nonneg (hβ n).le (sq_nonneg r)

/-- **The value of monopoles hardly rises** along the one-forms of a rigid surface. -/
theorem IsAligning.holds_integral_le (hA : IsAligning F w A P ν ε δ δ₀) (hw : 0 < w) {κ ℓ : ℝ}
    (hκ : 0 < κ) (C₁ : ℕ → ℝ) (K : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ) {β : ℕ → ℝ} (hβ : ∀ n, 0 < β n) :
    HoldsForFineFields F w A P ν ε δ fun {n d H _ _} η N => N.HasSmallVolume →
      ∀ (q : ℂ → SymmetricProductSpace S g) (u : (y : M) → TangentSpace (𝓡 3) y)
        (G₁ G₂ : ExactField o) (x : SymmetricProductSpace S g) (k m i : ℕ) (δ₁ η₁ : ℝ)
        (R : N.RigidSurface (K d H.stretch H.radius) κ ℓ C₁ η q u G₁ G₂ x k m i δ₁ η₁),
        ∀ (f : Fin 3 → (y : M) → TangentSpace (𝓡 3) y)
          (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ),
          (∀ k y, f k y = -N.frame k y) → ∀ C, ∀ᶠ r in atTop,
          let ξ t y := r • stoppedForm f R.field G₁ G₂ (Real.log r ^ 2) (-t) y
          let v t := fieldNorm f 0 (timeDeriv 1 (fun t => (ξ t, 0)) t)
          ∫ t, v t * (3 * v t + fieldNorm f 0 (exactForm hf (ξ t), 0) + C) ≤ β n * r ^ 2 :=
  (hA.holds_integral_lineMap_le hw hκ C₁ K hβ).mono
    fun η N _ h hN q u G₁ G₂ x k m i δ₁ η₁ R f hf hfN C =>
      (h hN q u G₁ G₂ x k m i δ₁ η₁ _ R f hf hfN C).mono fun r h => by
        have h1 := h 1 ⟨zero_le_one, le_rfl⟩
        simp only [AffineMap.lineMap_apply_one] at h1
        exact h1

end SeibergWitten.HeegaardPlug
