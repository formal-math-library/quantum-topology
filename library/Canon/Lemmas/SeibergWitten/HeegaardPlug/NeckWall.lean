/-
The walls behind the edges in the necks of the handles, along lines that do not move.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeWall
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedEdges
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckForm
import Mathlib.Analysis.Calculus.LogDeriv

/-!
# Walls in the necks

Behind an edge the coefficients of the wall depend on the lines. If the lines do not move, then in a
neck the wall is the logarithmic derivative of the component of the field along the neck. There is
no wall in the first and in the last part of the neck, where the lines are straight, and the mean of
the wall in the neck is zero. Between the neck and the page the wall only depends on the change of
the quarter turns.

## Main definition

* `SeibergWitten.HeegaardPlug.neckDensity`: the component of the field along the neck.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.still_eq`: **the wall behind an edge that does
  not move.**
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.neck_eq`: **the wall in the neck.**
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.line_eq`: **the wall between neck and page.**
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.neck_still`: the mean of the wall in the neck.
-/

open Complex HeegaardFloer Manifold MeasureTheory Set SymmetricProductSpace Topology
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- In the first and in the last part of a neck the lines are straight. -/
theorem neckCurve_eventuallyEq {d t : ℝ} (hd : 2 < d) (ht : t < 1 ∨ d - 1 < t) (x : ℝ) :
    neckCurve d x =ᶠ[𝓝 t] fun _ => if t < 1 then 0 else x := by
  have hd' : 0 < d - 2 := by linarith
  split_ifs with h
  · filter_upwards [gt_mem_nhds h] with s hs
    rw [neckCurve, Real.smoothTransition.zero_of_nonpos, zero_mul]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd'.le
  · filter_upwards [lt_mem_nhds (ht.resolve_left h)] with s hs
    rw [neckCurve, Real.smoothTransition.one_of_one_le, one_mul]
    rw [one_le_div hd']
    linarith

/-- The component of the field along the neck, if it follows the lines of `neckCurve d x`. -/
def neckDensity (d x t : ℝ) : ℝ := (√(1 + deriv (neckCurve d x) t ^ 2))⁻¹

theorem neckDensity_pos (d x t : ℝ) : 0 < neckDensity d x t := by
  unfold neckDensity
  positivity

theorem contDiff_neckDensity (d x : ℝ) : ContDiff ℝ ∞ (neckDensity d x) :=
  ((contDiff_const.add ((contDiff_deriv_neckCurve d x).pow 2)).sqrt fun t => by positivity).inv
    fun t => by positivity

theorem neckDensity_eventuallyEq {d t : ℝ} (hd : 2 < d) (ht : t < 1 ∨ d - 1 < t) (x : ℝ) :
    neckDensity d x =ᶠ[𝓝 t] fun _ => 1 := by
  filter_upwards [(neckCurve_eventuallyEq hd ht x).eventuallyEq_nhds] with s hs
  simp [neckDensity, hs.deriv_eq]

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

namespace AlignedField

/-- In the neck the quarter turns do not change. -/
theorem turn_eventuallyEq (hμ : 0 < μ) {j : Fin g ⊕ Fin g} {p : ℂ × ℝ}
    (ht : N.delay j - μ * d < p.2) : N.turn j =ᶠ[𝓝 p] fun _ => μ ^ 2 * I := by
  filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds ht] with q hq
  have hq : N.delay j - μ * d < q.2 := hq
  have h1 := N.lt_delay j
  rw [turn, stripTurn, if_neg (by linarith), height, neckHeight, H.stretch_eq_one, one_pow,
    mul_one, ofReal_pow]
  rw [div_le_iff₀ hμ]
  linarith

variable {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g} {G : ℝ → ExactField o}
  {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}

/-- The lines that do not move, and the field along them in the neck. -/
private theorem IsGuided.field_still (h : N.IsGuided K κ ℓ η q G ξ V) (hμ : 0 < μ)
    {j : Fin g ⊕ Fin g} {x : ℝ} (hξ : ∀ p, ξ j p = (N.guide j fun _ => x).curve (0, p.2))
    {p : ℝ × ℝ} (hp : p.2 ∈ Ioo (N.delay j - μ * d) (N.delay j)) :
    let t := (N.delay j - p.2) / μ
    ξ j p = neckCurve d x t ∧ fderiv ℝ (ξ j) p (1, 0) = 0 ∧
      turnSq (N.turn j (ξ j p, p.2)) (V j (p.1, ξ j p, p.2)) = 1 ∧
      V j (p.1, ξ j p, p.2) =
        neckDensity d x t • (((-(deriv (neckCurve d x) t / μ) : ℝ) : ℂ), (1 : ℝ)) := by
  intro t
  obtain ⟨β, hβ⟩ : ∃ β, β = -(deriv (neckCurve d x) t / μ) := ⟨_, rfl⟩
  have h0 := N.lt_delay j
  have h1 : HasDerivAt (fun t => neckCurve d x ((N.delay j - t) / μ)) β p.2 :=
    (((contDiff_neckCurve d x).differentiable (by simp) _).hasDerivAt.comp p.2
      (((hasDerivAt_id p.2).const_sub _).div_const μ)).congr_deriv (by rw [hβ, id]; ring)
  have hsnd : HasFDerivAt (fun x : ℝ × ℝ => x.2) (.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have h2 : ξ j =ᶠ[𝓝 p] fun y => (neckCurve d x ((N.delay j - y.2) / μ) : ℂ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hp.1] with y hy
    have hy : N.delay j - μ * d < y.2 := hy
    have h4 := Real.smoothTransition.zero_of_nonpos (x := 2 - 16 * y.2 / μ) <| by
      rw [sub_nonpos, le_div_iff₀ hμ]
      linarith
    simp [hξ, guide, edgeGuide, edgeCurve, h4, neckCurve]
  have h3 (a : ℝ × ℝ) : fderiv ℝ (ξ j) p a = (β * a.2 : ℝ) :=
    congrArg (fun B : ℝ × ℝ →L[ℝ] ℂ => B a) ((ofRealCLM.hasFDerivAt.comp p
      (HasDerivAt.comp_hasFDerivAt (h₂ := fun t => neckCurve d x ((N.delay j - t) / μ)) p h1
        hsnd)).congr_of_eventuallyEq h2).fderiv
  have h4 : p.2 ∈ Ioo 0 (N.delay j) := ⟨by linarith [hp.1], hp.2⟩
  have h5 := (h.isGuide j).turnSq_eq_one p.1 p.2 h4
  obtain ⟨k, hk, h6⟩ := (h.isGuide j).exists_smul_eq p.1 p.2 h4
  refine ⟨h2.self_of_nhds, by simp [h3], h5, ?_⟩
  have h7 : V j (p.1, ξ j p, p.2) = k⁻¹ • ((β : ℂ), (1 : ℝ)) := by
    rw [eq_inv_smul_iff₀ hk.ne']
    refine h6.trans ?_
    simp [h3, quarterTurn]
  have h8 : k⁻¹ ^ 2 * (1 + deriv (neckCurve d x) t ^ 2) = 1 := by
    have h9 := (turn_eventuallyEq hμ (show N.delay j - μ * d < (ξ j p, p.2).2 from
      hp.1)).self_of_nhds
    change turnSq (N.turn j (ξ j p, p.2)) (V j (p.1, ξ j p, p.2)) = 1 at h5
    rw [h9, h7, turnSq_smul, ← ofReal_pow, turnSq_mul_I (pow_ne_zero 2 hμ.ne'), hβ] at h5
    refine Eq.trans ?_ h5
    congr 1
    simp
    field_simp
    ring
  have h9 : (√(1 + deriv (neckCurve d x) t ^ 2))⁻¹ = k⁻¹ := by
    rw [eq_inv_of_mul_eq_one_right h8, Real.sqrt_inv, Real.sqrt_sq (inv_nonneg.2 hk.le), inv_inv]
  rw [h7, ← hβ, neckDensity, h9]

/-- The line that does not move, and the field along it. -/
private theorem IsGuided.guide_still (h : N.IsGuided K κ ℓ η q G ξ V) (hμ : 0 < μ)
    {j : Fin g ⊕ Fin g} {x : ℝ} (hξ : ∀ p, ξ j p = (N.guide j fun _ => x).curve (0, p.2))
    {p : ℝ × ℝ} (hp : p.2 < N.delay j) (hd : 2 < d ∨ N.delay j - μ * d < p.2) :
    let V₁ (x : ℝ × ℂ × ℝ) : ℂ × ℝ := if x.2.2 ≤ 0 then (0, 1)
      else (√(turnSq (N.turn j x.2) (V j x)))⁻¹ • V j x
    let t := (N.delay j - p.2) / μ
    ξ j p = neckCurve d x t ∧ (guideField (ξ j) V₁ p).2 = neckDensity d x t ∧
      ∀ σ : ℝ, guideFrame σ (N.turn j) (ξ j) V₁ p =
        turnFrame (guideTurn (N.turn j) (ξ j) p) ∘L graphFrame (neckDensity d x t) 0 := by
  intro V₁ t
  suffices h1 : ξ j p = neckCurve d x t ∧ (guideField (ξ j) V₁ p).2 = neckDensity d x t ∧
      fderiv ℝ (ξ j) p (1, 0) = 0 ∧ (guidePart (N.turn j) (ξ j) V₁ p).im = 0 by
    obtain ⟨h1, h2, h3, h4⟩ := h1
    refine ⟨h1, h2, fun σ => ?_⟩
    rw [guideFrame, guideSpeed, h3, map_zero, h2]
    simp [graphShear, h4]
  have h0 := N.lt_delay j
  rcases lt_or_ge (N.delay j - μ * d) p.2 with hp' | hp'
  · -- in the neck
    obtain ⟨h1, h2, h3, h4⟩ := h.field_still hμ hξ ⟨hp', hp⟩
    have h5 : ¬ p.2 ≤ 0 := by linarith
    have h6 : guideField (ξ j) V₁ p = neckDensity d x t •
        (((-(deriv (neckCurve d x) t / μ) : ℝ) : ℂ), (1 : ℝ)) := by
      simp only [guideField, V₁, if_neg h5]
      rw [h3, h4]
      simp [t]
    have h7 : guideTurn (N.turn j) (ξ j) p = (μ ^ 2 : ℝ) * I := by
      rw [ofReal_pow]
      exact (turn_eventuallyEq (p := (ξ j p, p.2)) hμ hp').self_of_nhds
    refine ⟨h1, by simp [h6], h2, ?_⟩
    rw [guidePart, h6, h7, turnCoord_apply]
    simp
  -- between the neck and the page
  replace hd := hd.resolve_right hp'.not_gt
  have ht : d ≤ t := (le_div_iff₀ hμ).2 (by linarith)
  have ht' : t < 1 ∨ d - 1 < t := .inr (by linarith)
  have h1 : ξ j =ᶠ[𝓝 p] fun _ => (x : ℂ) := by
    have h1 : p.2 < N.delay j - μ * (d - 1) := by linarith
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h1] with q hq
    have hq : q.2 < N.delay j - μ * (d - 1) := hq
    have h2 : 1 ≤ ((N.delay j - q.2) / μ - 1) / (d - 2) := by
      rw [one_le_div (by linarith), le_sub_iff_add_le, le_div_iff₀ hμ]
      linarith
    simp [hξ, guide, edgeGuide, edgeCurve, Real.smoothTransition.one_of_one_le h2]
  have h2 : fderiv ℝ (ξ j) p = 0 := by rw [h1.fderiv_eq, fderiv_fun_const, Pi.zero_apply]
  have h3 : guideField (ξ j) V₁ p = (0, 1) := by
    by_cases hp0 : p.2 ≤ 0
    · simp [guideField, V₁, hp0]
    have h4 : p.2 ∈ Ioo 0 (N.delay j) := ⟨not_le.1 hp0, hp⟩
    have h5 := (h.isGuide j).turnSq_eq_one p.1 p.2 h4
    obtain ⟨k, hk, h6⟩ := (h.isGuide j).exists_smul_eq p.1 p.2 h4
    have h7 : V j (p.1, ξ j p, p.2) = k⁻¹ • ((0 : ℂ), (1 : ℝ)) := by
      rw [eq_inv_smul_iff₀ hk.ne']
      refine h6.trans ?_
      simp [h2, quarterTurn]
    change turnSq (N.turn j (ξ j p, p.2)) (V j (p.1, ξ j p, p.2)) = 1 at h5
    have h8 : k = 1 ∨ k = -1 := by
      rw [h7, turnSq_smul] at h5
      simpa [turnSq, quarterTurn] using h5
    simp only [guideField, V₁, if_neg hp0]
    rw [h5, h7, h8.resolve_right (by linarith)]
    simp
  refine ⟨?_, ?_, by simp [h2], by simp [guidePart, h3]⟩
  · rw [h1.self_of_nhds, (neckCurve_eventuallyEq hd ht' x).self_of_nhds, if_neg (by linarith)]
  · rw [h3, (neckDensity_eventuallyEq hd ht' x).self_of_nhds]

/-- **The wall behind an edge that does not move**, and the frame along the line: they only depend
on the line and on its density. -/
theorem IsGuided.still_eq (h : N.IsGuided K κ ℓ η q G ξ V) (hμ : 0 < μ) (hd : 2 < d)
    {j : Fin g ⊕ Fin g} {x : ℝ} (hξ : ∀ p, ξ j p = (N.guide j fun _ => x).curve (0, p.2)) {c₁ : ℝ}
    {z : ℂ} (hz : 0 < (N.delay j + c₁ * z.re) / μ) :
    let V₁ (x : ℝ × ℂ × ℝ) : ℂ × ℝ := if x.2.2 ≤ 0 then (0, 1)
      else (√(turnSq (N.turn j x.2) (V j x)))⁻¹ • V j x
    let y (t : ℝ) : ℝ := neckCurve d x ((N.delay j - t) / μ)
    let f (t : ℝ) : ℝ := neckDensity d x ((N.delay j - t) / μ)
    let t := -c₁ * z.re
    ξ j (edgeTime c₁ z) = y t ∧
      edgeMass c₁ d μ (N.delay j) (N.turn j) (ξ j) V₁ z =
        edgeMass c₁ d μ (N.delay j) (N.turn j) (fun q => y q.2) (fun q => (0, f q.2.2)) z ∧
      edgeShear c₁ (N.turn j) (ξ j) z = edgeShear c₁ (N.turn j) (fun q => y q.2) z ∧ ∀ b : ℂ,
        guideFrame (zeroSign j) (N.turn j) (ξ j) V₁ (edgeTime c₁ z) b =
          turnFrame (N.turn j (y t, t)) (b.re / f t + b.im * I) := by
  intro V₁ y f t
  have h1 (z : ℂ) (hz : 0 < (N.delay j + c₁ * z.re) / μ) :=
    h.guide_still hμ hξ (p := edgeTime c₁ z) (by
      have := (div_pos_iff_of_pos_right hμ).1 hz
      simp only [edgeTime]
      linarith) (.inl hd)
  obtain ⟨h2, h3, h4⟩ := h1 z hz
  have h5 : (fun z => (guideField (ξ j) V₁ (edgeTime c₁ z)).2) =ᶠ[𝓝 z]
      fun z => f (edgeTime c₁ z).2 := by
    have h6 : Continuous fun z : ℂ => (N.delay j + c₁ * z.re) / μ := by fun_prop
    filter_upwards [(isOpen_Ioi.preimage h6).mem_nhds hz] with w hw using (h1 w hw).2.1
  refine ⟨h2, ?_, ?_, fun b => ?_⟩
  · rw [edgeMass, edgeMass, h2, h5.fderiv_eq, h3]
    rfl
  · rw [edgeShear, edgeShear, h2]
  · rw [h4, ContinuousLinearMap.comp_apply, graphFrame_apply, add_zero, guideTurn, h2,
      div_eq_mul_inv]
    rfl

/-- **The wall in the neck**, behind an edge that does not move. -/
theorem IsGuided.neck_eq (h : N.IsGuided K κ ℓ η q G ξ V) (hμ : 0 < μ) {j : Fin g ⊕ Fin g} {x : ℝ}
    (hξ : ∀ p, ξ j p = (N.guide j fun _ => x).curve (0, p.2)) {c₁ : ℝ} {z : ℂ}
    (hz : (N.delay j + c₁ * z.re) / μ ∈ Ioo 0 d) :
    let V₁ (x : ℝ × ℂ × ℝ) : ℂ × ℝ := if x.2.2 ≤ 0 then (0, 1)
      else (√(turnSq (N.turn j x.2) (V j x)))⁻¹ • V j x
    let t := (N.delay j + c₁ * z.re) / μ
    ξ j (edgeTime c₁ z) = neckCurve d x t ∧
      edgeMass c₁ d μ (N.delay j) (N.turn j) (ξ j) V₁ z = c₁ / μ * logDeriv (neckDensity d x) t ∧
      edgeShear c₁ (N.turn j) (ξ j) z = 0 ∧ ∀ b : ℂ,
        guideFrame (zeroSign j) (N.turn j) (ξ j) V₁ (edgeTime c₁ z) b =
          b.re / (μ * neckDensity d x t) + μ * b.im * I := by
  intro V₁ t
  have hT (z : ℂ) : (N.delay j - (edgeTime c₁ z).2) / μ = (N.delay j + c₁ * z.re) / μ := by
    simp [edgeTime]
  have h1 (z : ℂ) (hz : (N.delay j + c₁ * z.re) / μ ∈ Ioo 0 d) :
      (edgeTime c₁ z).2 ∈ Ioo (N.delay j - μ * d) (N.delay j) := by
    obtain ⟨h1, h2⟩ := hz
    rw [lt_div_iff₀ hμ] at h1
    rw [div_lt_iff₀ hμ] at h2
    constructor <;> simp only [edgeTime] <;> linarith
  have h2 (z : ℂ) (hz : (N.delay j + c₁ * z.re) / μ ∈ Ioo 0 d) :=
    hT z ▸ h.guide_still hμ hξ (h1 z hz).2 (.inr (h1 z hz).1)
  obtain ⟨h3, h4, h5⟩ := h2 z hz
  have h6 := turn_eventuallyEq (p := (ξ j (edgeTime c₁ z), (edgeTime c₁ z).2)) hμ (h1 z hz).1
  have h7 : stripRate (N.turn j) (ξ j (edgeTime c₁ z), (edgeTime c₁ z).2) = 0 := by
    rw [stripRate, h6.fderiv_eq]
    simp [turnRate]
  refine ⟨h3, ?_, by simp [edgeShear, h7], fun b => ?_⟩
  · have h8 : (fun z => (guideField (ξ j) V₁ (edgeTime c₁ z)).2) =ᶠ[𝓝 z]
        fun z => neckDensity d x ((N.delay j + c₁ * z.re) / μ) := by
      have h8 : Continuous fun z : ℂ => (N.delay j + c₁ * z.re) / μ := by fun_prop
      filter_upwards [(isOpen_Ioo.preimage h8).mem_nhds hz] with w hw using (h2 w hw).2.1
    have h9 : HasFDerivAt (fun z : ℂ => (N.delay j + c₁ * z.re) / μ) ((c₁ / μ) • reCLM) z := by
      refine (((c₁ / μ) • reCLM).hasFDerivAt.const_add (N.delay j / μ)).congr_of_eventuallyEq
        (.of_forall fun y => ?_)
      simp
      ring
    have h10 : fderiv ℝ (fun z => neckDensity d x ((N.delay j + c₁ * z.re) / μ)) z = _ :=
      (((contDiff_neckDensity d x).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z
        h9).fderiv
    have h11 : ((edgeTime c₁ z).2 - N.delay j) / μ + d + 1 = d + 1 - t := by
      simp only [t, ← hT]
      ring
    rw [edgeMass, h7, h8.fderiv_eq, h4, h10, h11,
      Real.smoothTransition.one_of_one_le (by linarith [hz.2]), logDeriv_apply]
    simp [t]
    ring
  · have h8 : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ.ne'
    have h9 : guideTurn (N.turn j) (ξ j) (edgeTime c₁ z) = (μ ^ 2 : ℝ) * I := by
      rw [ofReal_pow]
      exact h6.self_of_nhds
    have h10 : √((μ ^ 2 : ℝ) * I : ℂ).im = μ := by
      rw [im_ofReal_mul, I_im, mul_one, Real.sqrt_sq hμ.le]
    rw [h5, h9, ContinuousLinearMap.comp_apply, turnFrame_apply, h10]
    simp [graphFrame_apply, t]
    field_simp

/-- **The wall between the neck and the page**, behind an edge that does not move. -/
theorem IsGuided.line_eq (h : N.IsGuided K κ ℓ η q G ξ V) (hμ : 0 < μ) (hd : 2 < d)
    {j : Fin g ⊕ Fin g} {x : ℝ} (hξ : ∀ p, ξ j p = (N.guide j fun _ => x).curve (0, p.2)) {c₁ : ℝ}
    {z : ℂ} (hz : d - 1 < (N.delay j + c₁ * z.re) / μ) :
    let V₁ (x : ℝ × ℂ × ℝ) : ℂ × ℝ := if x.2.2 ≤ 0 then (0, 1)
      else (√(turnSq (N.turn j x.2) (V j x)))⁻¹ • V j x
    let p : ℂ × ℝ := (x, -c₁ * z.re)
    ξ j (edgeTime c₁ z) = x ∧
      edgeMass c₁ d μ (N.delay j) (N.turn j) (ξ j) V₁ z =
        -(c₁ / 2) * (stripRate (N.turn j) p).im ∧
      edgeShear c₁ (N.turn j) (ξ j) z = -(c₁ / 2) * (stripRate (N.turn j) p).re ∧
      guideFrame (zeroSign j) (N.turn j) (ξ j) V₁ (edgeTime c₁ z) = turnFrame (N.turn j p) := by
  intro V₁ p
  obtain ⟨h1, h2, h3, h4⟩ := h.still_eq hμ hd hξ ((by linarith : (0 : ℝ) < d - 1).trans hz)
  have h5 (w : ℂ) (hw : d - 1 < (N.delay j + c₁ * w.re) / μ) :
      neckCurve d x ((N.delay j - -c₁ * w.re) / μ) = x ∧
        neckDensity d x ((N.delay j - -c₁ * w.re) / μ) = 1 := by
    rw [show N.delay j - -c₁ * w.re = N.delay j + c₁ * w.re by ring,
      (neckCurve_eventuallyEq hd (.inr hw) x).self_of_nhds,
      if_neg ((by linarith : 1 < d - 1).trans hw).not_gt,
      (neckDensity_eventuallyEq hd (.inr hw) x).self_of_nhds]
    exact ⟨rfl, rfl⟩
  have h6 : (fun w : ℂ => neckDensity d x ((N.delay j - -c₁ * w.re) / μ)) =ᶠ[𝓝 z] fun _ => 1 := by
    have h7 : Continuous fun z : ℂ => (N.delay j + c₁ * z.re) / μ := by fun_prop
    filter_upwards [(isOpen_Ioi.preimage h7).mem_nhds hz] with w hw using (h5 w hw).2
  simp only [h5 z hz] at h1 h4
  refine ⟨h1, h2.trans ?_, h3.trans ?_, ?_⟩
  · simp only [edgeMass, guideField, edgeTime]
    rw [h6.fderiv_eq, (h5 z hz).1]
    simp [p]
  · simp only [edgeShear, edgeTime, (h5 z hz).1, p]
  · ext1 b
    refine (h4 b).trans ?_
    rw [ofReal_one, div_one, re_add_im]

/-- **The mean of the wall in the neck** is zero, behind an edge that does not move. There is no
wall in the first and in the last part. -/
theorem IsGuided.neck_still (h : N.IsGuided K κ ℓ η q G ξ V) (hμ : 0 < μ) (hd : 2 < d)
    {j : Fin g ⊕ Fin g} {x : ℝ}
    (hξ : ∀ p, ξ j p = (N.guide j fun _ => x).curve (0, p.2)) {c₁ : ℝ} (hc₁ : 0 < c₁) :
    let V₁ (x : ℝ × ℂ × ℝ) : ℂ × ℝ := if x.2.2 ≤ 0 then (0, 1)
      else (√(turnSq (N.turn j x.2) (V j x)))⁻¹ • V j x
    let m := edgeMass c₁ d μ (N.delay j) (N.turn j) (ξ j) V₁
    (∀ z : ℂ, let t : ℝ := (N.delay j + c₁ * z.re) / μ
      t ∈ Ioo 0 1 ∪ Ioo (d - 1) d → ξ j (edgeTime c₁ z) = (if t < 1 then 0 else x : ℝ) ∧ m z = 0 ∧
        edgeShear c₁ (N.turn j) (ξ j) z = 0 ∧ ∀ b : ℂ,
          guideFrame (zeroSign j) (N.turn j) (ξ j) V₁ (edgeTime c₁ z) b =
            b.re / μ + μ * b.im * I) ∧
    ∀ s : ℝ, ∫ t in 0..d, m ((μ * t - N.delay j) / c₁ + s * I) = 0 := by
  intro V₁ m
  constructor
  · intro z t ht
    have ht' : t < 1 ∨ d - 1 < t := ht.imp (fun h => h.2) fun h => h.1
    have ht0 : t ∈ Ioo 0 d := by
      rcases ht with ht | ht
      exacts [⟨ht.1, by linarith [ht.2]⟩, ⟨by linarith [ht.1], ht.2⟩]
    have h2 := neckDensity_eventuallyEq hd ht' x
    obtain ⟨h3, h4, h5, h6⟩ := h.neck_eq hμ hξ ht0
    refine ⟨h3.trans (congrArg _ (neckCurve_eventuallyEq hd ht' x).self_of_nhds), h4.trans ?_, h5,
      fun b => (h6 b).trans ?_⟩
    · rw [logDeriv_apply, h2.deriv_eq]
      simp
    · rw [h2.self_of_nhds, ofReal_one, mul_one]
  · intro s
    have h1 : ∀ t ∈ Ioo 0 d, m ((μ * t - N.delay j) / c₁ + s * I) =
        c₁ / μ * logDeriv (neckDensity d x) t := fun t ht => by
      have h2 : (N.delay j + c₁ * ((μ * t - N.delay j) / c₁ + s * I : ℂ).re) / μ = t := by
        have h3 : ((μ * t - N.delay j) / c₁ + s * I : ℂ).re = (μ * t - N.delay j) / c₁ := by
          rw [← ofReal_mul, ← ofReal_sub, ← ofReal_div]
          simp
        rw [h3]
        field_simp
        ring
      exact (h.neck_eq hμ hξ (h2.symm ▸ ht)).2.1.trans (by rw [h2])
    rw [intervalIntegral.integral_congr_Ioo_of_le (by linarith) h1,
      intervalIntegral.integral_const_mul]
    have h2 := contDiff_neckDensity d x
    have h3 (t : ℝ) := (neckDensity_pos d x t).ne'
    have h4 : Continuous (logDeriv (neckDensity d x)) :=
      (contDiff_infty_iff_deriv.1 h2).2.continuous.div₀ h2.continuous h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := logDeriv (neckDensity d x))
        (fun t _ => (h2.differentiable (by simp) t).hasDerivAt.log (h3 t))
        (h4.intervalIntegrable _ _), (neckDensity_eventuallyEq hd (.inl one_pos) x).self_of_nhds,
      (neckDensity_eventuallyEq hd (.inr (by linarith)) x).self_of_nhds, sub_self, mul_zero]

end AlignedField

end SeibergWitten.HeegaardPlug
