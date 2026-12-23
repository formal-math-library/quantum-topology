/-
Trivialisations of the trivial bundle over the strip that keep diagonal ends.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.ReframePotential
import Canon.Lemmas.Links5.ModelEnds
import Canon.Lemmas.Links5.TurnSystem

/-!
# Trivialisations and turns

A trivialisation of the trivial bundle over the strip that is fixed on the edges and constant in
time, and that carries one operator with diagonal ends to another, turns each coordinate a number of
times at constant speed.

## Main definitions

* `Links5.turnTrivialisation φ`: the trivialisation that turns the coordinates with the speeds `φ`.

## Main results

* `Links5.exists_eq_turn_of_deriv`: the equation of such a trivialisation at an end.
* `Links5.exists_eq_turn`: every trivialisation that carries an operator with diagonal ends to
  another one is of this kind.
-/

open scoped ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace Links5

variable {d : ℕ}

/-- The trivialisation `exp (-i φ k s)` in the coordinate `k`. -/
def turnTrivialisation (φ : Fin d → ℝ) (s : ℝ) : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ) :=
  ContinuousLinearEquiv.piCongrRight fun k => ContinuousLinearEquiv.smulLeft
    (Units.mk0 (Complex.exp (((-φ) k : ℂ) * Complex.I * s)) (Complex.exp_ne_zero _))

/-- The trivialisation applied. -/
theorem turnTrivialisation_apply (φ : Fin d → ℝ) (s : ℝ) (v : Fin d → ℂ) :
    turnTrivialisation φ s v = TR.endRotation (-φ) s v :=
  rfl

/-- The inverse of the trivialisation applied. -/
theorem turnTrivialisation_symm_apply (φ : Fin d → ℝ) (s : ℝ) (v : Fin d → ℂ) :
    (turnTrivialisation φ s).symm v = TR.endRotation φ s v := by
  rw [ContinuousLinearEquiv.symm_apply_eq, turnTrivialisation_apply, endRotation_neg_comp]

/-- Sections in this trivialisation are the rotated ones. -/
theorem turnSection_turnTrivialisation (φ : Fin d → ℝ) :
    Published5.turnSection (turnTrivialisation φ) = rotateSection φ :=
  rfl

/-- Sections in the inverse trivialisation are those rotated back. -/
theorem turnSection_turnTrivialisation_symm (φ : Fin d → ℝ) :
    Published5.turnSection (fun s => (turnTrivialisation φ s).symm) = rotateSection (-φ) :=
  funext fun ξ => funext fun p => by
    show (turnTrivialisation φ p.1).symm (ξ p) = TR.endRotation (- -φ) p.1 (ξ p)
    rw [turnTrivialisation_symm_apply, neg_neg]

/-- Full turns are trivialisations that are fixed on the edges. -/
theorem isTrivialisation_turn (m : Fin d → ℤ) :
    Published5.IsTrivialisation (turnTrivialisation (halfSpeed (m + m))) := by
  refine ⟨?_, ?_, ?_⟩
  · have h : (fun s => (turnTrivialisation (halfSpeed (m + m)) s : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))) =
        fun s : ℝ => ∑ k, Complex.exp (((-halfSpeed (m + m)) k : ℂ) * Complex.I * s) •
          (ContinuousLinearMap.single ℂ (fun _ => ℂ) k).comp (ContinuousLinearMap.proj k) := by
      funext s
      refine ContinuousLinearMap.ext fun v => funext fun i => ?_
      show _ = (∑ k, _ : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) v i
      simp [turnTrivialisation_apply, Pi.single_apply]
    rw [h]
    exact (ContDiff.sum fun k _ => ContDiff.smul_const
      (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp _).contDiffOn
  · refine ContinuousLinearEquiv.ext (funext fun v => ?_)
    rw [turnTrivialisation_apply, TR.endRotation_zero]
    rfl
  · refine ContinuousLinearEquiv.ext (funext fun v => funext fun k => ?_)
    rw [turnTrivialisation_apply]
    show Complex.exp _ * v k = v k
    rw [show (((-halfSpeed (m + m)) k : ℝ) : ℂ) * Complex.I * (1 : ℝ) =
        (-m k : ℤ) * (2 * Real.pi * Complex.I) by
          simp only [halfSpeed, Pi.neg_apply, Pi.add_apply]
          push_cast
          ring, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- The trivialisation `u` as a function of `s` with values in the real linear maps. -/
def realField (u : ℝ → (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ)) (s : ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (u s : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)).restrictScalars ℝ

/-- A trivialisation is smooth as a field of real linear maps. -/
theorem contDiffOn_realField {u : ℝ → (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ)}
    (hu : Published5.IsTrivialisation u) : ContDiffOn ℝ ∞ (realField u) (Icc 0 1) :=
  (ContinuousLinearMap.restrictScalarsL ℂ (Fin d → ℂ) (Fin d → ℂ) ℝ ℝ).contDiff.comp_contDiffOn hu.1

/-- The derivatives on the strip of a field that depends on `s` alone. -/
theorem fderivWithin_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : ℝ → F}
    (hU : DifferentiableOn ℝ U (Icc 0 1)) {p : ℝ × ℝ} (hp : p ∈ strip) :
    fderivWithin ℝ (fun q : ℝ × ℝ => U q.1) strip p (1, 0) = derivWithin U (Icc 0 1) p.1 ∧
      fderivWithin ℝ (fun q : ℝ × ℝ => U q.1) strip p (0, 1) = 0 := by
  have h := HasFDerivWithinAt.comp (f := Prod.fst) (s := strip) p (hU p.1 hp.1).hasFDerivWithinAt
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).hasFDerivWithinAt fun q hq => hq.1
  have := h.fderivWithin (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) p hp)
  rw [show fderivWithin ℝ (fun q : ℝ × ℝ => U q.1) strip p = _ from this]
  exact ⟨by simp [fderivWithin_derivWithin], by simp⟩

variable {a b a' b' : Fin d → ℝ} {B B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {u : ℝ → (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ)}

/-- The potentials of two operators that a trivialisation carries to each other. -/
theorem deriv_add_comp_eq (hB : IsPotential a b B) (hB' : IsPotential a' b' B')
    (hu : Published5.IsTrivialisation u)
    (h : ∀ ξ ∈ stripSections d, modelOperator B' (Published5.turnSection u ξ) =
      Published5.turnSection u (modelOperator B ξ)) {p : ℝ × ℝ} (hp : p ∈ strip) :
    derivWithin (realField u) (Icc 0 1) p.1 + (B' p).comp (realField u p.1) =
      (realField u p.1).comp (B p) := by
  have hU := contDiffOn_realField hu
  have hd := hU.differentiableOn (by simp)
  have hG : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => realField u q.1) strip :=
    hU.comp contDiff_fst.contDiffOn fun q hq => hq.1
  refine eqOn_of_apply_sections (B := fun q => derivWithin (realField u) (Icc 0 1) q.1 +
    (B' q).comp (realField u q.1)) (B' := fun q => (realField u q.1).comp (B q)) ?_ ?_
    (fun ξ hξ q hq => ?_) hp
  · exact ((hU.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)).comp
      continuousOn_fst fun q hq => hq.1).add (hB'.contDiffOn.continuousOn.clm_comp hG.continuousOn)
  · exact hG.continuousOn.clm_comp hB.contDiffOn.continuousOn
  · have hq' : UniqueDiffWithinAt ℝ strip q :=
      ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) q hq
    have hd' := fderivWithin_clm_apply hq' ((hG q hq).differentiableWithinAt (by simp))
      ((hξ.1.2.1 q hq).differentiableWithinAt (by simp))
    have hs : fieldOperator (fun _ => Gauge.mulI d) B' (fun q => realField u q.1 (ξ q)) q =
      realField u q.1 (fieldOperator (fun _ => Gauge.mulI d) B ξ q) := congrFun (h ξ hξ) q
    have hI : ∀ v, realField u q.1 (Complex.I • v) = Complex.I • realField u q.1 v :=
      (u q.1).map_smul Complex.I
    simp only [fieldOperator, if_pos hq, hd', add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, (fderivWithin_fst hd hq).1, (fderivWithin_fst hd hq).2,
      zero_apply, add_zero, Gauge.mulI_apply, map_add, hI] at hs ⊢
    rw [← sub_eq_zero] at hs ⊢
    rw [← hs]
    abel

/-- The relation of two potentials that a trivialisation carries to each other, at an end. -/
theorem deriv_add_comp_diagI (hB : IsPotential a b B) (hB' : IsPotential a' b' B')
    (hu : Published5.IsTrivialisation u)
    (h : ∀ ξ ∈ stripSections d, modelOperator B' (Published5.turnSection u ξ) =
      Published5.turnSection u (modelOperator B ξ)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {e e' : Fin d → ℝ} {σ : ℤˣ} (he : ConvergesAtEnd B (fun _ => diagI e) σ)
    (he' : ConvergesAtEnd B' (fun _ => diagI e') σ) :
    derivWithin (realField u) (Icc 0 1) s + (diagI e').comp (realField u s) =
      (realField u s).comp (diagI e) := by
  have h1 := ((continuous_id.clm_comp (continuous_const (y := realField u s))).tendsto _).comp
    (tendsto_of_convergesAtEnd he' hs)
  have h2 := (((continuous_const (y := realField u s)).clm_comp continuous_id).tendsto _).comp
    (tendsto_of_convergesAtEnd he hs)
  refine tendsto_nhds_unique (h1.const_add (derivWithin (realField u) (Icc 0 1) s)) (h2.congr
    fun t => ?_)
  exact (deriv_add_comp_eq hB hB' hu h (p := (s, ((σ : ℤ) : ℝ) * t)) ⟨hs, mem_univ _⟩).symm

/-- **The equation at an end.**  A path of linear maps that begins and ends with the identity and
carries one diagonal end to another turns the coordinates at constant speeds. -/
theorem exists_eq_turn_of_deriv {U : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hU : DifferentiableOn ℝ U (Icc 0 1)) (h0 : U 0 = 1) (h1 : U 1 = 1)
    (h : ∀ s ∈ Icc (0 : ℝ) 1,
      derivWithin U (Icc 0 1) s + (diagI a').comp (U s) = (U s).comp (diagI a)) :
    ∃ m : Fin d → ℤ, a' = a + halfSpeed (m + m) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, U s = TR.endRotation (-halfSpeed (m + m)) s := by
  have hW : ∀ s ∈ Icc (0 : ℝ) 1, U s = TR.endRotation (a - a') s := by
    let W : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun s =>
      (TR.endRotation a' s).comp ((U s).comp (TR.endRotation (-a) s))
    have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt W 0 (Icc 0 1) s := fun s hs => by
      have h' := (TR.hasDerivAt_endRotation a' s).hasDerivWithinAt.clm_comp
        ((hU s hs).hasDerivWithinAt.clm_comp
          (TR.hasDerivAt_endRotation (-a) s).hasDerivWithinAt (s := Icc 0 1))
      refine h'.congr_deriv (ContinuousLinearMap.ext fun v => ?_)
      have e := congrArg (fun L => TR.endRotation a' s (L (TR.endRotation (-a) s v))) (h s hs)
      have hn : TR.endRotation (-a) s (diagI (-a) v) = -diagI a (TR.endRotation (-a) s v) := by
        rw [endRotation_diagI, diagI_neg, neg_apply]
      simp only [add_apply, ContinuousLinearMap.comp_apply, map_add] at e ⊢
      rw [show CR.diagTerm (fun k _ => a' k) (0, 0) = diagI a' from rfl,
        show CR.diagTerm (fun k _ => (-a) k) (0, 0) = diagI (-a) from rfl, hn, map_neg, map_neg,
        ← e]
      simp
    have hc := constant_of_derivWithin_zero (f := W) (a := 0) (b := 1)
      (fun s hs => (hd s hs).differentiableWithinAt) fun s hs =>
        (hd s (Ico_subset_Icc_self hs)).derivWithin (uniqueDiffOn_Icc zero_lt_one s
          (Ico_subset_Icc_self hs))
    intro s hs
    refine ContinuousLinearMap.ext fun v => ?_
    have e := congrArg (fun L => TR.endRotation (-a') s (L (TR.endRotation a s v))) (hc s hs)
    simp only [W, ContinuousLinearMap.comp_apply, endRotation_neg_comp, h0, TR.endRotation_zero,
      one_apply_eq_self] at e
    rw [e, endRotation_comp, neg_add_eq_sub]
  have hn : ∀ k, ∃ n : ℤ, a' k - a k = 2 * n * Real.pi := fun k => by
    have e := congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => L 1 k)
      ((hW 1 ⟨zero_le_one, le_rfl⟩).symm.trans h1)
    simp only [TR.endRotation_apply, one_apply_eq_self, Pi.one_apply, mul_one, Complex.ofReal_one]
      at e
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 e
    refine ⟨-n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    push_cast
    linarith
  choose m hm using hn
  have ha : a' = a + halfSpeed (m + m) := funext fun k => by
    have := hm k
    simp only [halfSpeed, Pi.add_apply]
    push_cast
    linarith
  exact ⟨m, ha, fun s hs => by rw [hW s hs, ha, sub_add_cancel_left]⟩

/-- **A trivialisation between operators with diagonal ends turns the coordinates** at constant
speeds. -/
theorem exists_eq_turn (hB : IsPotential a b B) (hB' : IsPotential a' b' B')
    (hu : Published5.IsTrivialisation u)
    (h : ∀ ξ ∈ stripSections d, modelOperator B' (Published5.turnSection u ξ) =
      Published5.turnSection u (modelOperator B ξ)) :
    ∃ m : Fin d → ℤ, a' = a + halfSpeed (m + m) ∧ b' = b + halfSpeed (m + m) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, realField u s = TR.endRotation (-halfSpeed (m + m)) s) ∧
      EqOn B' (rotatePotential (halfSpeed (m + m)) B) strip := by
  have hl := fun s hs => deriv_add_comp_diagI hB hB' hu h (s := s) hs hB.left hB'.left
  have hr := fun s hs => deriv_add_comp_diagI hB hB' hu h (s := s) hs hB.right hB'.right
  have h0 : realField u 0 = 1 := by
    rw [realField, hu.2.1]
    rfl
  have h1 : realField u 1 = 1 := by
    rw [realField, hu.2.2]
    rfl
  obtain ⟨m, ha, hW⟩ := exists_eq_turn_of_deriv ((contDiffOn_realField hu).differentiableOn
    (by simp)) h0 h1 hl
  refine ⟨m, ha, ?_, hW, fun p hp => ContinuousLinearMap.ext fun v => ?_⟩
  · have e := hl 0 ⟨le_rfl, zero_le_one⟩
    have e' := hr 0 ⟨le_rfl, zero_le_one⟩
    rw [h0, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
      at e e'
    rw [ha, diagI_add] at e
    refine diagI_injective ?_
    rw [diagI_add]
    linear_combination (norm := module) e' - e
  · have e := congrArg (fun L => L (TR.endRotation (halfSpeed (m + m)) p.1 v))
      (deriv_add_comp_eq hB hB' hu h hp)
    have e' := congrArg (fun L => L (TR.endRotation (halfSpeed (m + m)) p.1 v)) (hl p.1 hp.1)
    simp only [add_apply, ContinuousLinearMap.comp_apply, hW _ hp.1, endRotation_neg_comp, ha,
      diagI_add, endRotation_diagI] at e e'
    simp only [rotatePotential, add_apply, ContinuousLinearMap.comp_apply]
    linear_combination (norm := module) e - e'

end Links5
