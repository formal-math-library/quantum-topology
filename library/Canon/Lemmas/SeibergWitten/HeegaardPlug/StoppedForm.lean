/-
The one-forms of exact fields that change in time, stopped at late times.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HolomorphicBoxes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OfficialPath
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.PersistentZeros

/-!
# The one-forms of stopped fields

A moving field that is stopped at late times has a one-form which is smooth and as slow as the one
of the moving field. We use the opposite frame, for the opposite orientation of the manifold.

## Main definition

* `SeibergWitten.HeegaardPlug.stoppedForm`: the one-form of a stopped field.

## Main results

* `SeibergWitten.HeegaardPlug.stoppedForm_of_abs_le`,
  `SeibergWitten.HeegaardPlug.stoppedForm_of_le`,
  `SeibergWitten.HeegaardPlug.deriv_stoppedForm_of_lt`: before and after it is stopped.
* `SeibergWitten.HeegaardPlug.IsMovingField.exactForm_stoppedForm`: its curl is the field.
* `SeibergWitten.HeegaardPlug.IsMovingField.norm_deriv_stoppedForm_le`: its velocity.
* `SeibergWitten.HeegaardPlug.IsMovingField.exists_isMotion`,
  `SeibergWitten.HeegaardPlug.IsMovingField.exists_isMotion_of_isMotion`: stopped fields move in a
  small set.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexEnd SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The one-form of the moving field `F` in the frame `e`, stopped after the time `R`: there it
becomes that of `G'`, and before `-R` it is that of `G`. -/
def stoppedForm (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) (F : ℝ → ExactField o)
    (G G' : ExactField o) (R t : ℝ) (x : M) : Fin 3 → ℝ :=
  formField e (F t).form x +
    Real.smoothTransition (-t - R) • (formField e G.form x - formField e (F t).form x) +
    Real.smoothTransition (t - R) • (formField e G'.form x - formField e (F t).form x)

/-- The one-form in the opposite frame. -/
theorem stoppedForm_opposite {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    {G : ExactField o} (heG : ∀ k x, e k x = -G.frame k x) (F : ℝ → ExactField o)
    (G' : ExactField o) (R t : ℝ) (x : M) :
    stoppedForm e F G G' R t x = -stoppedForm G.frame F G G' R t x := by
  have h (E : ExactField o) : formField e E.form x = -formField G.frame E.form x := by
    funext k
    simp only [formField, heG, Pi.neg_apply]
    simpa using (E.form x).map_smul_univ (fun _ => (-1 : ℝ)) fun _ => G.frame k x
  simp only [stoppedForm, h]
  module

/-- Before it is stopped, the one-form is that of the moving field. -/
theorem stoppedForm_of_abs_le {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {G : ExactField o}
    (heG : ∀ k x, e k x = -G.frame k x) (F : ℝ → ExactField o) (G' : ExactField o) {R t : ℝ}
    (ht : |t| ≤ R) (x : M) : stoppedForm e F G G' R t x = -formField G.frame (F t).form x := by
  rw [stoppedForm_opposite heG, stoppedForm,
    Real.smoothTransition.zero_of_nonpos (by linarith [neg_le_abs t]),
    Real.smoothTransition.zero_of_nonpos (by linarith [le_abs_self t])]
  simp

/-- After it is stopped, the one-form is that of the late field, and before minus this time it is
that of the early field. -/
theorem stoppedForm_of_le {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {F : ℝ → ExactField o}
    {G G' : ExactField o} {R t : ℝ} (hR : 0 ≤ R) (ht : R + 1 ≤ t) :
    stoppedForm e F G G' R (-t) = formField e G.form ∧
      stoppedForm e F G G' R t = formField e G'.form := by
  have h1 := Real.smoothTransition.one_of_one_le (x := t - R) (by linarith)
  have h2 := Real.smoothTransition.zero_of_nonpos (x := -t - R) (by linarith)
  constructor <;> funext x <;> simp [stoppedForm, h1, h2]

/-- After it is stopped, the one-form does not move. -/
theorem deriv_stoppedForm_of_lt (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) (F : ℝ → ExactField o)
    (G G' : ExactField o) {R t : ℝ} (hR : 0 ≤ R) (ht : R + 1 < |t|) (x : M) :
    deriv (fun t => stoppedForm e F G G' R t x) t = 0 := by
  rcases lt_abs.1 ht with h | h
  · rw [EventuallyEq.deriv_eq (f := fun _ => formField e G'.form x), deriv_const]
    filter_upwards [lt_mem_nhds h] with s hs using congrFun (stoppedForm_of_le hR hs.le).2 x
  · rw [EventuallyEq.deriv_eq (f := fun _ => formField e G.form x), deriv_const]
    filter_upwards [gt_mem_nhds (lt_neg.1 h)] with s hs
    simpa using congrFun (stoppedForm_of_le (e := e) (F := F) (G := G) (G' := G') hR
      (le_neg_of_le_neg hs.le)).1 x

/-- A slow path which becomes constant at both ends is still slow. -/
private theorem norm_deriv_switch_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} {a a' : V} {K κ R : ℝ} (hκ : 0 < κ) (hR : 0 ≤ R) (hf : Differentiable ℝ f)
    (h : ∀ s, ‖deriv f s‖ ≤ K * Real.exp (-κ * |s|)) (ha : Tendsto f atBot (𝓝 a))
    (ha' : Tendsto f atTop (𝓝 a')) (t : ℝ) :
    ‖deriv (fun t => f t + Real.smoothTransition (-t - R) • (a - f t) +
      Real.smoothTransition (t - R) • (a' - f t)) t‖ ≤ (1 + 2 / κ) * K * Real.exp (-κ * |t|) := by
  have hσ (r : ℝ) : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition r) r :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero r).hasDerivAt
  have hσ0 {r : ℝ} (hr : r ≤ 0) : deriv Real.smoothTransition r = 0 :=
    IsLocalMin.deriv_eq_zero (.of_forall fun s => (Real.smoothTransition.zero_of_nonpos hr).trans_le
      (Real.smoothTransition.nonneg s))
  have h1 := ((hf t).hasDerivAt.add (((hσ (-t - R)).comp t ((hasDerivAt_neg t).sub_const R)).smul
    ((hf t).hasDerivAt.const_sub a))).add (((hσ (t - R)).comp_sub_const t R).smul
      ((hf t).hasDerivAt.const_sub a'))
  have hend {g : ℝ → V} {b : V} (hg : Differentiable ℝ g)
      (h : ∀ s, ‖deriv g s‖ ≤ K * Real.exp (-κ * |s|)) (hb : Tendsto g atTop (𝓝 b)) {s : ℝ}
      (hs : 0 ≤ s) (r : ℝ) : ‖deriv Real.smoothTransition r • (b - g s)‖ ≤
        2 * (K / κ * Real.exp (-(κ * |s|))) := by
    rw [norm_smul, Real.norm_of_nonneg Real.smoothTransition.monotone.deriv_nonneg,
      abs_of_nonneg hs]
    refine mul_le_mul (Real.deriv_smoothTransition_le_two _) ?_ (norm_nonneg _) zero_le_two
    refine norm_le_of_norm_deriv_le_exp (f := fun s => b - g s) hκ (hg.const_sub b) (fun s hs => ?_)
      (by simpa using hb.const_sub b) hs
    rw [deriv_const_sub, norm_neg]
    simpa [abs_of_nonneg hs] using h s
  have h2 : ‖deriv Real.smoothTransition (t - R) • (a' - f t) -
      deriv Real.smoothTransition (-t - R) • (a - f t)‖ ≤ 2 * (K / κ * Real.exp (-(κ * |t|))) := by
    rcases le_total 0 t with ht | ht
    · rw [hσ0 (by linarith : -t - R ≤ 0), zero_smul, sub_zero]
      exact hend hf h ha' ht _
    · rw [hσ0 (by linarith : t - R ≤ 0), zero_smul, zero_sub, norm_neg]
      simpa using hend (hf.comp differentiable_neg) (fun s => by
        simpa [Function.comp_def, deriv_comp_neg] using h (-s)) (ha.comp tendsto_neg_atTop_atBot)
          (neg_nonneg.2 ht) (-t - R)
  have h3 : ‖(1 - Real.smoothTransition (-t - R) - Real.smoothTransition (t - R)) • deriv f t‖ ≤
      K * Real.exp (-κ * |t|) := by
    rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨?_, ?_⟩)).trans (h t)
    · linarith [Real.smoothTransition.le_one (-t - R), Real.smoothTransition.le_one (t - R)]
    · linarith [Real.smoothTransition.nonneg (-t - R), Real.smoothTransition.nonneg (t - R)]
  refine (congrArg norm (h1.deriv.trans ?_)).trans_le
    (((norm_add_le _ _).trans (add_le_add h3 h2)).trans_eq ?_)
  · simp only [Function.comp_apply]
    module
  · rw [neg_mul]
    ring

variable {F : ℝ → ExactField o} {A : Set M} {G G' : ExactField o}
  (hF : IsMovingField F A G G') {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (heG : ∀ k x, e k x = -G.frame k x)
include hF heG

/-- **The curl** of the stopped one-forms is the stopped field. -/
theorem IsMovingField.exactForm_stoppedForm (R t : ℝ) :
    exactForm he (stoppedForm e F G G' R t) = stoppedField F G G' R t := by
  have hs (E : ExactField o) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (formField e E.form) :=
    contMDiff_formField he E.isSmoothForm
  have hα {E : ExactField o} (hE : E.frame = G.frame) (k : Fin 3) (x : M) :
      frameCurl he (fun i y => formField e E.form y i) k x = E.field x k := by
    refine frameCurl_eq_of_extDeriv_apply E.isSmoothForm (fun y a b => ?_) k x
    have h1 (a : Fin 3 → ℝ) : ∑ k, a k • e k y = ∑ k, (-a) k • E.frame k y := by
      simp [heG, hE]
    rw [h1, h1, E.extDeriv_apply]
    simp
  funext x k
  have hsub {E : ExactField o} (hE : E.frame = G.frame) :
      frameCurl he (fun i y => (formField e E.form y - formField e (F t).form y) i) k x =
        E.field x k - (F t).field x k := by
    have h := frameCurl_add_mul (he := he) (hs E) (hs (F t)) (-1) k x
    simp only [neg_one_mul, ← sub_eq_add_neg, hα hE, hα (hF.frame_eq t)] at h
    exact h
  have h1 (E : ExactField o) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y =>
      formField e E.form y - formField e (F t).form y := (hs E).sub (hs (F t))
  have h2 (c : ℝ) := (hs (F t)).add
    ((c • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp (h1 G))
  exact (frameCurl_add_mul (h2 (Real.smoothTransition (-t - R))) (h1 G')
    (Real.smoothTransition (t - R)) k x).trans (congrArg₂ (fun a b => a + _ * b)
      ((frameCurl_add_mul (hs (F t)) (h1 G) _ k x).trans (congrArg₂ (fun a b => a + _ * b)
        (hα (hF.frame_eq t) k x) (hsub rfl))) (hsub hF.frame_end_eq))

/-- The stopped one-forms are smooth. -/
theorem IsMovingField.isSmoothFunctionFamily_stoppedForm (R : ℝ) :
    IsSmoothFunctionFamily (stoppedForm e F G G' R) := by
  have h1 (E : ExactField o) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × M =>
      formField G.frame E.form p.2 - formField G.frame (F p.1).form p.2 :=
    ((contMDiff_formField G.isFrame E.isSmoothForm).comp contMDiff_snd).sub hF.contMDiff_form
  have h2 {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (E : ExactField o) :=
    ((Real.smoothTransition.contDiff.comp hc).contMDiff.comp contMDiff_fst).smul (h1 E)
  exact (((hF.contMDiff_form.add (h2 (contDiff_neg.sub contDiff_const) G)).add
    (h2 (contDiff_id.sub contDiff_const) G')).neg).congr
      fun p => stoppedForm_opposite heG F G' R p.1 p.2

/-- **The stopped one-forms** are as slow as the moving field. -/
theorem IsMovingField.norm_deriv_stoppedForm_le {K κ : ℝ} (hκ : 0 < κ) {x : M}
    (hK : ∀ s, ‖deriv (fun s => formField G.frame (F s).form x) s‖ ≤ K * Real.exp (-κ * |s|))
    {R : ℝ} (hR : 0 ≤ R) (t : ℝ) : ‖deriv (fun t => stoppedForm e F G G' R t x) t‖ ≤
      (1 + 2 / κ) * K * Real.exp (-κ * |t|) := by
  simp only [stoppedForm_opposite heG, deriv.fun_neg, norm_neg]
  have hend {α : M → Fin 3 → ℝ} {β : ℝ → M → Fin 3 → ℝ}
      (h : HasEnd G.frame (fun x => imQ (α x)) fun t x => imQ (β t x)) :
      Tendsto (fun t => β t x) atTop (𝓝 (α x)) := by
    have h1 (v : Fin 3 → ℝ) : imVecCLM (imQ v) = v := imVec_imQ v
    simpa only [Function.comp_def, h1] using
      (imVecCLM.continuous.tendsto _).comp (h.tendstoUniformly.tendsto_at x)
  refine norm_deriv_switch_le hκ hR (fun t => (differentiableAt_and_mdifferentiableAt
    (hF.contMDiff_form.mdifferentiableAt (x := (t, x)) (by simp))).1) hK ?_ ?_ t
  · simpa [Function.comp_def] using (hend hF.hasEnd_neg).comp tendsto_neg_atBot_atTop
  · exact hend hF.hasEnd

section Motion

variable [T2Space M] [CompactSpace M] {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)}
  {T L : ℝ} {F₀ : PlugField o ι a b c thin T L} (hA : IsClosed A)
include hA

/-- Stopped fields move in a small set if their late end is the field of the plug off this set. -/
private theorem IsMovingField.exists_isMotion_of_eq
    (h₁ : ∀ k, ∀ x ∉ A, e k x = -F₀.frame k x) (h₂ : ∀ x ∉ A, G.field x = F₀.field x) :
    ∃ κ, ∀ R ≥ 0, F₀.IsMotion A e κ fun t => stoppedField F G G' R (-t) := by
  obtain ⟨κ, hκ⟩ := hF.exists_derivSize_stoppedField_le 2
  obtain rfl : e = fun k x => -G.frame k x := funext₂ heG
  refine ⟨κ, fun R hR => ⟨(hκ R).1.comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk
    contMDiff_snd), ⟨R + 1, fun t => ?_⟩, fun t x => (derivSize_comp_neg 2 _ t x).trans_le
      ((hκ R).2 _ x), h₁, fun t x hx => ?_⟩⟩
  · rcases le_total t (-(R + 1)) with ht | ht
    · rw [min_eq_right (by linarith), max_eq_left ht, neg_neg, (stoppedField_of_le hR le_rfl).2,
        (stoppedField_of_le hR (by linarith : R + 1 ≤ -t)).2]
    · rcases le_total t (R + 1) with ht' | ht'
      · rw [min_eq_right ht', max_eq_right ht]
      · rw [min_eq_left ht', max_eq_right (by linarith), (stoppedField_of_le hR le_rfl).1,
          (stoppedField_of_le hR ht').1]
  · refine hF.stoppedField_mem (convex_singleton _) isClosed_singleton (fun s => ?_) hR (-t)
    rw [mem_singleton_iff, ← h₂ x hx]
    refine ExactField.field_eq_of_eventually ?_ fun k => by rw [hF.frame_eq]
    filter_upwards [hA.isOpen_compl.mem_nhds hx] with y hy
    exact hF.form_eq s y hy

/-- **Stopped fields** move in a small set. -/
theorem IsMovingField.exists_isMotion
    (h : ∀ x ∉ A, G.form x = F₀.form x ∧ ∀ k, G.frame k x = F₀.frame k x) :
    ∃ κ, ∀ R ≥ 0, F₀.IsMotion A e κ fun t => stoppedField F G G' R (-t) :=
  hF.exists_isMotion_of_eq heG hA (fun k x hx => by rw [heG, (h x hx).2]) fun x hx =>
    ExactField.field_eq_of_eventually (G := F₀.toExactField)
      (mem_of_superset (hA.isOpen_compl.mem_nhds hx) fun y hy => (h y hy).1) (h x hx).2

/-- **Stopped fields** move in a small set if their late end does so. -/
theorem IsMovingField.exists_isMotion_of_isMotion {κ₀ : ℝ}
    (h : F₀.IsMotion A e κ₀ fun _ => G.field) :
    ∃ κ, ∀ R ≥ 0, F₀.IsMotion A e κ fun t => stoppedField F G G' R (-t) :=
  hF.exists_isMotion_of_eq heG hA h.frame_eq (h.eq_field 0)

end Motion

end SeibergWitten.HeegaardPlug
