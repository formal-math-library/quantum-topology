import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.LineLoops

/-!
# Loops fall apart into vertical lines

A loop of the pole about a link is followed up to a time and closed up from there near the pole or
along a vertical ray, whichever is clear. Two such closings differ by a vertical line off the
link, so that they are forgotten together where the lines are. ## Main definitions

* `SphereTurn.lasso`, `Link.IsClosing`, `Link.IsClosingRule`, `Link.IsClear`.

## Main results

* `ClarkMorrisonWalker.eventually_isForgotten_lasso_iff`;
* `ClarkMorrisonWalker.isForgotten_lasso_up_iff_down`,
  `ClarkMorrisonWalker.isForgotten_lasso_cap_iff`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology Real
open Real (smoothTransition sin cos)

namespace Canon

open SphereTurn SphereIsotopy

namespace SphereTurn

/-- The number cut off below `0` and above `1`. -/
def stopped (x : ℝ) : ℝ := max 0 (min x 1)

theorem stopped_mem (x : ℝ) : stopped x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem continuous_stopped : Continuous stopped :=
  continuous_const.max (continuous_id.min continuous_const)

theorem stopped_of_le {x : ℝ} (h : x ≤ 0) : stopped x = 0 :=
  max_eq_left ((min_le_left _ _).trans h)

theorem stopped_of_ge {x : ℝ} (h : 1 ≤ x) : stopped x = 1 := by simp [stopped, h]

theorem stopped_of_mem {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) : stopped x = x := by
  simp [stopped, h.1, h.2]

/-- The loop followed up to the time `s`, and the closing from there. -/
def lasso (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (s : ℝ) (C : ℝ → EuclideanSpace ℝ (Fin 4)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  if τ ≤ 1 / 2 then γ (2 * τ * s) else C (2 * τ - 1)

/-- The closing along the segment to the pole. -/
def capClosing (x : EuclideanSpace ℝ (Fin 4)) (ρ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  unitVector ((1 - ρ) • x + ρ • pole)

/-- The closing along the vertical line through the point to its end at the angle `e`. -/
def vertClosing (e : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (ρ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  vertPoint (horizPart x) ((1 - ρ) * vertAngle x + ρ * e)

theorem continuous_unitVector {E : Type*} [TopologicalSpace E]
    {f : E → EuclideanSpace ℝ (Fin 4)} (hf : Continuous f) (h : ∀ x, f x ≠ 0) :
    Continuous fun x => unitVector (f x) :=
  (hf.norm.inv₀ fun x => norm_ne_zero_iff.2 (h x)).smul hf

theorem horizPart_toSphereThree (p : EuclideanSpace ℝ (Fin 3)) :
    horizPart (toSphereThree p).1 = (p 0, p 1) := by
  have h0 := (sqLength_add_one_pos p).ne'
  have h3 : 1 - (toSphereThree p).1 3 = 2 / (sqLength p + 1) := by
    simp [toSphereThree, SphereThree.mk']
    field_simp
    ring
  rw [horizPart, h3]
  ext <;> simp [toSphereThree, SphereThree.mk'] <;> field_simp

theorem vertPoint_apply_three (q : ℝ × ℝ) (θ : ℝ) :
    vertPoint q θ 3 = 1 - 2 * sin θ ^ 2 / ((q.1 ^ 2 + q.2 ^ 2) * sin θ ^ 2 + 1) := by
  have h := Real.sin_sq_add_cos_sq θ
  have hd : (0 : ℝ) < (q.1 ^ 2 + q.2 ^ 2) * sin θ ^ 2 + 1 := by positivity
  have e : sqLength (vertVector q θ) + sin θ ^ 2 = (q.1 ^ 2 + q.2 ^ 2) * sin θ ^ 2 + 1 := by
    simp [sqLength, vertVector]
    linear_combination h
  simp only [vertPoint, homPoint, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]
  rw [e, show sqLength (vertVector q θ) - sin θ ^ 2 =
    (q.1 ^ 2 + q.2 ^ 2) * sin θ ^ 2 + 1 - 2 * sin θ ^ 2 by linarith]
  field_simp

/-- On a vertical line the height in the sphere falls as the sine of the angle rises. -/
theorem vertPoint_apply_three_le (q : ℝ × ℝ) {θ φ : ℝ} (h : sin θ ^ 2 ≤ sin φ ^ 2) :
    vertPoint q φ 3 ≤ vertPoint q θ 3 := by
  rw [vertPoint_apply_three, vertPoint_apply_three, sub_le_sub_iff_left,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem le_unitVector_apply_three {v : EuclideanSpace ℝ (Fin 4)} (h : ‖v‖ ≤ 1) (h0 : 0 < v 3) :
    v 3 ≤ unitVector v 3 := by
  have hv : 0 < ‖v‖ := norm_pos_iff.2 fun e => by simp [e] at h0
  simp only [unitVector, PiLp.smul_apply, smul_eq_mul]
  exact le_mul_of_one_le_left h0.le ((one_le_inv₀ hv).2 h)

theorem lt_unitVector_combination_apply_three {x y : EuclideanSpace ℝ (Fin 4)} {ρ c : ℝ}
    (hρ : ρ ∈ Icc (0 : ℝ) 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hc : 0 ≤ c) (h : c < x 3)
    (h' : c < y 3) : c < unitVector ((1 - ρ) • x + ρ • y) 3 := by
  have hv : c < ((1 - ρ) • x + ρ • y) 3 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases hρ.1.lt_or_eq with h0 | rfl
    · nlinarith [hρ.2, mul_lt_mul_of_pos_left h' h0]
    · simpa
  refine hv.trans_le (le_unitVector_apply_three ?_ (hc.trans_lt hv))
  refine mem_closedBall_zero_iff.1 (convex_closedBall _ _ (mem_closedBall_zero_iff.2 hx)
    (mem_closedBall_zero_iff.2 hy) (sub_nonneg.2 hρ.2) hρ.1 (sub_add_cancel 1 ρ))

theorem combination_ne_zero {x y : EuclideanSpace ℝ (Fin 4)} {ρ : ℝ}
    (hρ : ρ ∈ Icc (0 : ℝ) 1) (h : 0 < x 3) (h' : 0 < y 3) : (1 - ρ) • x + ρ • y ≠ 0 := fun e => by
  have := congrArg (fun v => v 3) e
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at this
  rcases hρ.1.lt_or_eq with h0 | rfl
  · nlinarith [hρ.2, mul_pos h0 h']
  · linarith

end SphereTurn

namespace Link

/-- A continuous path from `x` to the pole off the link. -/
structure IsClosing (A : Link) (x : EuclideanSpace ℝ (Fin 4))
    (C : ℝ → EuclideanSpace ℝ (Fin 4)) : Prop where
  continuous : Continuous C
  norm_eq : ∀ ρ, ‖C ρ‖ = 1
  eq_start : C 0 = x
  eq_of_one_le : ∀ ρ, 1 ≤ ρ → C ρ = pole
  ne_curve : ∀ i ρ t, A.toSphereLink.curve i t ≠ C ρ

variable {A : Link} {γ : ℝ → EuclideanSpace ℝ (Fin 4)}

theorem IsLoopOff.lasso (hγ : A.IsLoopOff γ) {s : ℝ} (hs : 0 ≤ s)
    {C : ℝ → EuclideanSpace ℝ (Fin 4)} (hC : A.IsClosing (γ s) C) :
    A.IsLoopOff (SphereTurn.lasso γ s C) where
  continuous := Continuous.if_le (hγ.continuous.comp
      ((continuous_const.mul continuous_id).mul continuous_const))
    (hC.continuous.comp ((continuous_const.mul continuous_id).sub continuous_const))
    continuous_id continuous_const fun τ hτ => by
      rw [show τ = 1 / 2 from hτ]
      norm_num [hC.eq_start]
  norm_eq τ := by
    unfold SphereTurn.lasso
    split
    exacts [hγ.norm_eq _, hC.norm_eq _]
  eq_of_nonpos τ hτ := by
    rw [SphereTurn.lasso, if_pos (by linarith), hγ.eq_of_nonpos _ (by nlinarith)]
  eq_of_one_le τ hτ := by
    rw [SphereTurn.lasso, if_neg (by linarith), hC.eq_of_one_le _ (by linarith)]
  ne_curve i τ t := by
    unfold SphereTurn.lasso
    split
    exacts [hγ.ne_curve i _ t, hC.ne_curve i _ t]

/-- The link is at most as high as `c` in the sphere. -/
theorem exists_height_bound (A : Link) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ i t, A.toSphereLink.curve i t 3 ≤ c := by
  have hK : IsCompact (insert (0 : EuclideanSpace ℝ (Fin 4))
      (⋃ i, range (A.toSphereLink.curve i))) := (isCompact_iUnion fun i =>
    (A.toSphereLink.periodic i).compact_of_continuous one_ne_zero
      (A.toSphereLink.smooth i).continuous).insert _
  obtain ⟨m, hm, hmax⟩ := hK.exists_isMaxOn (insert_nonempty _ _)
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.continuousOn
  refine ⟨m 3, by simpa using hmax (mem_insert _ _), ?_, fun i t =>
    hmax (mem_insert_of_mem _ (mem_iUnion.2 ⟨i, t, rfl⟩))⟩
  rcases hm with rfl | hm
  · simp
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hm
  have hn := A.toSphereLink.norm_curve i t
  exact lt_of_le_of_ne ((le_abs_self _).trans ((PiLp.norm_apply_le _ 3).trans hn.le))
    (apply_three_ne_one hn (A.avoidsPole_toSphereLink i t))

/-- A way of closing up is clear at a point. -/
def IsClear (A : Link) (D : Set (EuclideanSpace ℝ (Fin 4)))
    (C : EuclideanSpace ℝ (Fin 4) → ℝ → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 4)) : Prop :=
  x ∈ D ∧ ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ i t, A.toSphereLink.curve i t ≠ C x ρ

/-- A way of closing up, given continuously on an open set. -/
structure IsClosingRule (D : Set (EuclideanSpace ℝ (Fin 4)))
    (C : EuclideanSpace ℝ (Fin 4) → ℝ → EuclideanSpace ℝ (Fin 4)) : Prop where
  isOpen : IsOpen D
  continuousOn : ContinuousOn (uncurry C) (D ×ˢ Icc (0 : ℝ) 1)
  norm_eq : ∀ x ∈ D, ‖x‖ = 1 → ∀ ρ ∈ Icc (0 : ℝ) 1, ‖C x ρ‖ = 1
  eq_start : ∀ x ∈ D, ‖x‖ = 1 → C x 0 = x
  eq_end : ∀ x ∈ D, ‖x‖ = 1 → C x 1 = pole

variable {D : Set (EuclideanSpace ℝ (Fin 4))}
  {C : EuclideanSpace ℝ (Fin 4) → ℝ → EuclideanSpace ℝ (Fin 4)}

theorem IsClear.isClosing (hC : IsClosingRule D C) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : A.IsClear D C x) (hn : ‖x‖ = 1) : A.IsClosing x fun ρ => C x (stopped ρ) where
  continuous := (hC.continuousOn.comp_continuous (continuous_const.prodMk continuous_stopped)
    fun ρ => ⟨hx.1, stopped_mem ρ⟩ :)
  norm_eq ρ := hC.norm_eq x hx.1 hn _ (stopped_mem ρ)
  eq_start := by rw [stopped_of_le le_rfl, hC.eq_start x hx.1 hn]
  eq_of_one_le ρ hρ := by rw [stopped_of_ge hρ, hC.eq_end x hx.1 hn]
  ne_curve i ρ t := hx.2 _ (stopped_mem ρ) i t

theorem IsClear.eventually (hC : IsClosingRule D C) (hγ : Continuous γ) {s₀ : ℝ}
    (h : A.IsClear D C (γ s₀)) : ∀ᶠ s in 𝓝 s₀, A.IsClear D C (γ s) := by
  have hB : IsClosed (⋃ i, range (A.toSphereLink.curve i)) := isClosed_iUnion_of_finite fun i =>
    ((A.toSphereLink.periodic i).compact_of_continuous one_ne_zero
      (A.toSphereLink.smooth i).continuous).isClosed
  have hD : ∀ᶠ s in 𝓝 s₀, γ s ∈ D := hγ.continuousAt.eventually (hC.isOpen.mem_nhds h.1)
  have hev : ∀ᶠ s in 𝓝 s₀, ∀ ρ ∈ Icc (0 : ℝ) 1,
      C (γ s) (stopped ρ) ∉ ⋃ i, range (A.toSphereLink.curve i) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun ρ hρ => ?_
    have hm : Continuous fun z : ℝ × ℝ => (γ z.1, stopped z.2) :=
      (hγ.comp continuous_fst).prodMk (continuous_stopped.comp continuous_snd)
    have hc : ContinuousAt (fun z : ℝ × ℝ => C (γ z.1) (stopped z.2)) (s₀, ρ) :=
      (hC.continuousOn.comp (s := γ ∘ Prod.fst ⁻¹' D) hm.continuousOn fun z hz =>
        ⟨hz, stopped_mem _⟩).continuousAt
          ((hC.isOpen.preimage (hγ.comp continuous_fst)).mem_nhds h.1)
    have hne : C (γ s₀) (stopped ρ) ∈ (⋃ i, range (A.toSphereLink.curve i))ᶜ := fun hm => by
      obtain ⟨i, t, e⟩ := mem_iUnion.1 hm
      exact h.2 _ (stopped_mem ρ) i t e
    exact hc.eventually (hB.isOpen_compl.mem_nhds hne)
  filter_upwards [hD, hev] with s hs hs' using
    ⟨hs, fun ρ hρ i t e => hs' ρ hρ (mem_iUnion.2 ⟨i, t, by rwa [stopped_of_mem hρ]⟩)⟩

end Link

namespace SphereTurn

theorem isClosingRule_vertClosing {e : ℝ} (he : sin e = 0) :
    Link.IsClosingRule {x | x 3 ≠ 1} (vertClosing e) where
  isOpen := isOpen_ne_fun (EuclideanSpace.proj (𝕜 := ℝ) 3).continuous continuous_const
  continuousOn := fun z hz => by
    have h₁ := (continuousAt_horizPart hz.1).comp (continuous_fst.continuousAt (x := z))
    have h₂ := (continuousAt_vertAngle hz.1).comp (continuous_fst.continuousAt (x := z))
    exact ((contDiff_vertPoint.continuous.continuousAt).comp (h₁.prodMk
      (((continuousAt_const.sub continuous_snd.continuousAt).mul h₂).add
        (continuous_snd.continuousAt.mul continuousAt_const)))).continuousWithinAt
  norm_eq _ _ _ _ _ := norm_vertPoint _ _
  eq_start x hx hn := by
    simp [vertClosing, vertPoint_horizPart hn fun e => hx (by simp [e, pole])]
  eq_end x _ _ := by simp [vertClosing, vertPoint_of_sin_eq_zero, he]

theorem isClosingRule_capClosing {c : ℝ} (hc : 0 ≤ c) :
    Link.IsClosingRule {x | c < x 3} capClosing where
  isOpen := isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 3).continuous
  continuousOn := fun z hz => by
    have hv : (1 - z.2) • z.1 + z.2 • pole ≠ 0 :=
      combination_ne_zero hz.2 (hc.trans_lt hz.1) (by simp [pole])
    have hcv : ContinuousAt (fun z : EuclideanSpace ℝ (Fin 4) × ℝ =>
        (1 - z.2) • z.1 + z.2 • pole) z := by fun_prop
    exact ((hcv.norm.inv₀ (norm_ne_zero_iff.2 hv)).smul hcv).continuousWithinAt
  norm_eq x hx _ ρ hρ := norm_unitVector (combination_ne_zero hρ (hc.trans_lt hx) (by simp [pole]))
  eq_start x _ hn := by simp [capClosing, unitVector_of_norm_eq_one hn]
  eq_end x _ _ := by simp [capClosing, unitVector_of_norm_eq_one norm_pole]

end SphereTurn

namespace ClarkMorrisonWalker

variable {R : Type} [CommRing R] {u : Rˣ}
  {hsq : ∀ X : DrawnDiagram, IsSquareZero R u X.diagram}
  {cls : ∀ X Y : DrawnDiagram, (X.link ⟶ Y.link) →
    (X.disorientedKh (hsq X) ⟶ Y.disorientedKh (hsq Y))}
  {A : Link} {γ : ℝ → EuclideanSpace ℝ (Fin 4)}

/-- A loop run at twice the speed is forgotten when the loop is. -/
theorem isForgotten_double_iff (hγ : A.IsLoopOff γ) :
    IsForgotten cls A (fun τ => γ (2 * τ)) ↔ IsForgotten cls A γ := by
  have key := isForgotten_iff_of_family (cls := cls) (A := A)
    (Γ := fun x τ => γ ((1 + x) * τ))
    (hγ.continuous.comp ((continuous_const.add continuous_fst).mul continuous_snd))
    fun x hx => ⟨hγ.continuous.comp (continuous_const.mul continuous_id), fun _ => hγ.norm_eq _,
      fun τ hτ => hγ.eq_of_nonpos _ (by nlinarith [hx.1]),
      fun τ hτ => hγ.eq_of_one_le _ (by nlinarith [hx.1]), fun i τ t => hγ.ne_curve i _ t⟩
  simp only [add_zero, one_mul] at key
  norm_num at key
  exact key.symm

/-- Lassos with closings that vary continuously are forgotten together. -/
theorem isForgotten_lasso_iff (hγ : A.IsLoopOff γ) {S : ℝ → ℝ}
    {K : ℝ → ℝ → EuclideanSpace ℝ (Fin 4)} (hS : Continuous S) (hS0 : ∀ x, 0 ≤ S x)
    (hK : Continuous (uncurry K)) (h : ∀ x, A.IsClosing (γ (S x)) (K x)) :
    IsForgotten cls A (lasso γ (S 0) (K 0)) ↔ IsForgotten cls A (lasso γ (S 1) (K 1)) := by
  refine isForgotten_iff_of_family (Γ := fun x => lasso γ (S x) (K x)) ?_
    fun x _ => hγ.lasso (hS0 x) (h x)
  refine Continuous.if_le
    (hγ.continuous.comp ((continuous_const.mul continuous_snd).mul (hS.comp continuous_fst)))
    (hK.comp (continuous_fst.prodMk ((continuous_const.mul continuous_snd).sub continuous_const)))
    continuous_snd continuous_const fun z hz => ?_
  simp only [hz]
  norm_num [(h z.1).eq_start]

/-- Whether a lasso with a clear closing is forgotten does not change at nearby times. -/
theorem eventually_isForgotten_lasso_iff (hγ : A.IsLoopOff γ)
    {D : Set (EuclideanSpace ℝ (Fin 4))}
    {C : EuclideanSpace ℝ (Fin 4) → ℝ → EuclideanSpace ℝ (Fin 4)}
    (hC : Link.IsClosingRule D C) {s₀ : ℝ} (hs₀ : 0 ≤ s₀) (h : A.IsClear D C (γ s₀)) :
    ∀ᶠ s in 𝓝 s₀, 0 ≤ s → A.IsClear D C (γ s) ∧
      (IsForgotten cls A (lasso γ s fun ρ => C (γ s) (stopped ρ)) ↔
        IsForgotten cls A (lasso γ s₀ fun ρ => C (γ s₀) (stopped ρ))) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h.eventually hC hγ.continuous)
  filter_upwards [Metric.ball_mem_nhds s₀ hε] with s hs hs0
  let S : ℝ → ℝ := fun x => (1 - stopped x) * s₀ + stopped x * s
  have hSm : ∀ x, S x ∈ Metric.ball s₀ ε := fun x =>
    convex_ball s₀ ε (Metric.mem_ball_self hε) hs (sub_nonneg.2 (stopped_mem x).2)
      (stopped_mem x).1 (sub_add_cancel _ _)
  have hSc : Continuous S := ((continuous_const.sub continuous_stopped).mul continuous_const).add
    (continuous_stopped.mul continuous_const)
  have key := isForgotten_lasso_iff (cls := cls) hγ hSc
    (fun x => add_nonneg (mul_nonneg (sub_nonneg.2 (stopped_mem x).2) hs₀)
      (mul_nonneg (stopped_mem x).1 hs0))
    (K := fun x ρ => C (γ (S x)) (stopped ρ))
    (hC.continuousOn.comp_continuous ((hγ.continuous.comp (hSc.comp continuous_fst)).prodMk
      (continuous_stopped.comp continuous_snd)) fun z => ⟨(hball _ (hSm z.1)).1, stopped_mem _⟩ :)
    fun x => (hball _ (hSm x)).isClosing hC (hγ.norm_eq _)
  refine ⟨hball s hs, ?_⟩
  simpa [S, stopped_of_le le_rfl, stopped_of_ge le_rfl] using key.symm

/-- Closings up and down differ by the line, which is forgotten. -/
theorem isForgotten_lasso_up_iff_down (hF : IsMovieFunctor hsq cls)
    (hlines : ∀ q, (∀ i t, A.shadow i t ≠ q) → IsForgotten cls A (lineLoop q))
    (hγ : A.IsLoopOff γ) {s : ℝ} (hs : 0 ≤ s)
    (hu : A.IsClear {x | x 3 ≠ 1} (vertClosing 0) (γ s))
    (hd : A.IsClear {x | x 3 ≠ 1} (vertClosing π) (γ s)) :
    IsForgotten cls A (lasso γ s fun ρ => vertClosing 0 (γ s) (stopped ρ)) ↔
      IsForgotten cls A (lasso γ s fun ρ => vertClosing π (γ s) (stopped ρ)) := by
  set x := γ s
  set q := horizPart x with hqdef
  set θ := vertAngle x with hθdef
  have hθ := vertAngle_mem x
  rw [← hθdef] at hθ
  -- the line is clear
  have hoff : ∀ i t, A.shadow i t ≠ q := fun i t e => by
    have hθ' := vertAngle_mem (A.toSphereLink.curve i t)
    set φ := vertAngle (A.toSphereLink.curve i t) with hφdef
    have hpt : vertPoint q φ = A.toSphereLink.curve i t := by
      rw [← e, show A.shadow i t = horizPart (A.toSphereLink.curve i t) from
        (horizPart_toSphereThree (A.curve i t)).symm]
      exact vertPoint_horizPart (A.toSphereLink.norm_curve i t) (A.avoidsPole_toSphereLink i t)
    rcases le_total φ θ with hle | hle
    · refine hu.2 (1 - φ / θ) ⟨sub_nonneg.2 ((div_le_one hθ.1).2 hle), sub_le_self _
        (div_nonneg hθ'.1.le hθ.1.le)⟩ i t ?_
      rw [vertClosing, ← hqdef, ← hθdef, mul_zero, add_zero, sub_sub_cancel,
        div_mul_cancel₀ _ hθ.1.ne', hpt]
    · have hπ : 0 < π - θ := sub_pos.2 hθ.2
      refine hd.2 ((φ - θ) / (π - θ)) ⟨div_nonneg (sub_nonneg.2 hle) hπ.le,
        (div_le_one hπ).2 (by linarith [hθ'.2])⟩ i t ?_
      rw [vertClosing, ← hqdef, ← hθdef, show (1 - (φ - θ) / (π - θ)) * θ +
        (φ - θ) / (π - θ) * π = φ by field_simp; ring, hpt]
  have hru := isClosingRule_vertClosing Real.sin_zero
  have hrd := isClosingRule_vertClosing Real.sin_pi
  have hup := hγ.lasso hs (hu.isClosing hru (hγ.norm_eq s))
  have hℓ := Link.isLoopOff_of_isPolePath (Link.isPolePath_lineLoop hoff)
  rw [← isForgotten_join_iff hF hup hℓ (hlines q hoff),
    ← isForgotten_double_iff (hγ.lasso hs (hd.isClosing hrd (hγ.norm_eq s)))]
  let α : ℝ → ℝ := fun τ =>
    if τ ≤ 1 / 2 then (1 - stopped (4 * τ - 1)) * θ else π * smoothTransition (2 * τ - 1)
  let β : ℝ → ℝ := fun τ => (1 - stopped (4 * τ - 1)) * θ + stopped (4 * τ - 1) * π
  have hst : Continuous fun τ : ℝ => stopped (4 * τ - 1) :=
    continuous_stopped.comp ((continuous_const.mul continuous_id).sub continuous_const)
  have hα : Continuous α := Continuous.if_le ((continuous_const.sub hst).mul continuous_const)
    (continuous_const.mul (smoothTransition.continuous.comp
      ((continuous_const.mul continuous_id).sub continuous_const))) continuous_id continuous_const
    fun τ hτ => by
      rw [show τ = 1 / 2 from hτ, show 4 * (1 / 2 : ℝ) - 1 = 1 by norm_num,
        show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num, stopped_of_ge le_rfl, smoothTransition.zero]
      ring
  have hβ : Continuous β := ((continuous_const.sub hst).mul continuous_const).add
    (hst.mul continuous_const)
  have hstart : α (1 / 4) = θ ∧ β (1 / 4) = θ := by norm_num [α, β, stopped_of_le]
  have hend : ∀ τ, 1 ≤ τ → α τ = π ∧ β τ = π := fun τ hτ => by
    simp only [α, β, if_neg (show ¬τ ≤ 1 / 2 by linarith),
      stopped_of_ge (show 1 ≤ 4 * τ - 1 by linarith),
      smoothTransition.one_of_one_le (show 1 ≤ 2 * τ - 1 by linarith)]
    constructor <;> ring
  let Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 4) := fun v τ =>
    if τ ≤ 1 / 4 then γ (4 * τ * s) else vertPoint q ((1 - v) * α τ + v * β τ)
  have hx : vertPoint q θ = x :=
    vertPoint_horizPart (hγ.norm_eq s) fun e => hu.1 (by simp [e, pole])
  have hv : Continuous fun φ => vertPoint q φ :=
    (contDiff_vertPoint.continuous.comp ((continuous_const (y := q)).prodMk continuous_id) :)
  have hΓc : Continuous (uncurry Γ) := Continuous.if_le
    (hγ.continuous.comp ((continuous_const.mul continuous_snd).mul continuous_const))
    (hv.comp (((continuous_const.sub continuous_fst).mul (hα.comp continuous_snd)).add
      (continuous_fst.mul (hβ.comp continuous_snd))))
    continuous_snd continuous_const fun z hz => by
      simp only [hz, hstart.1, hstart.2]
      rw [show (1 - z.1) * θ + z.1 * θ = θ by ring, hx]
      norm_num [x]
  have key := isForgotten_iff_of_family (cls := cls) (A := A) hΓc fun v _ => by
    refine ⟨hΓc.comp ((continuous_const (y := v)).prodMk continuous_id), fun τ => ?_,
      fun τ hτ => ?_,
      fun τ hτ => ?_, fun i τ t => ?_⟩
    · simp only [Γ]
      split
      exacts [hγ.norm_eq _, norm_vertPoint _ _]
    · simp only [Γ, if_pos (show τ ≤ 1 / 4 by linarith)]
      exact hγ.eq_of_nonpos _ (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs)
    · simp only [Γ, if_neg (show ¬τ ≤ 1 / 4 by linarith), (hend τ hτ).1, (hend τ hτ).2]
      exact vertPoint_of_sin_eq_zero (by rw [show (1 - v) * π + v * π = π by ring, Real.sin_pi])
    · simp only [Γ]
      split
      exacts [hγ.ne_curve i _ t, toSphereThree_ne_vertPoint (hoff i t) _]
  refine Iff.trans (iff_of_eq (congrArg _ ?_)) (key.trans (iff_of_eq (congrArg _ ?_)))
  · funext τ
    simp only [joinLoops, lasso, Γ, α, sub_zero, one_mul, zero_mul, add_zero, vertClosing, lineLoop]
    split_ifs <;> first | linarith | (congr 1 <;> (try simp only [θ, x]) <;> ring_nf)
  · funext τ
    simp only [lasso, Γ, β, sub_self, one_mul, zero_mul, zero_add, vertClosing]
    split_ifs <;> first | linarith | (congr 1; (try simp only [θ, x]); ring_nf)

/-- The closings near the pole and along a ray that stays near it differ by a homotopy. -/
theorem isForgotten_lasso_cap_iff (hγ : A.IsLoopOff γ) {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ i t, A.toSphereLink.curve i t 3 ≤ c) {s : ℝ} (hs : 0 ≤ s) (hcap : c < γ s 3)
    (hp : γ s 3 ≠ 1) {e : ℝ} (he : sin e = 0)
    (hmono : ∀ ρ ∈ Icc (0 : ℝ) 1, sin ((1 - ρ) * vertAngle (γ s) + ρ * e) ^ 2 ≤
      sin (vertAngle (γ s)) ^ 2) :
    A.IsClear {x | x 3 ≠ 1} (vertClosing e) (γ s) ∧
      (IsForgotten cls A (lasso γ s fun ρ => capClosing (γ s) (stopped ρ)) ↔
        IsForgotten cls A (lasso γ s fun ρ => vertClosing e (γ s) (stopped ρ))) := by
  set x := γ s
  have hx : x ≠ pole := fun e => hp (by simp [e, pole])
  have hn : ‖x‖ = 1 := hγ.norm_eq s
  have hpole : c < pole 3 := hcap.trans_le (by
    simpa [pole] using (le_abs_self _).trans ((PiLp.norm_apply_le x 3).trans hn.le))
  have hv : ∀ ρ ∈ Icc (0 : ℝ) 1, c < vertClosing e x ρ 3 := fun ρ hρ => by
    refine hcap.trans_le ?_
    conv_lhs => rw [← vertPoint_horizPart hn hx]
    exact vertPoint_apply_three_le _ (hmono ρ hρ)
  have hcap' : ∀ ρ ∈ Icc (0 : ℝ) 1, c < capClosing x ρ 3 := fun ρ hρ =>
    lt_unitVector_combination_apply_three hρ hn.le norm_pole.le hc hcap hpole
  have hru := isClosingRule_vertClosing he
  have hrc := isClosingRule_capClosing hc
  have hcl : A.IsClear {x | x 3 ≠ 1} (vertClosing e) x :=
    ⟨hp, fun ρ hρ i t h => (hA i t).not_gt (h ▸ hv ρ hρ)⟩
  have hcc : A.IsClear {x | c < x 3} capClosing x :=
    ⟨hcap, fun ρ hρ i t h => (hA i t).not_gt (h ▸ hcap' ρ hρ)⟩
  refine ⟨hcl, ?_⟩
  have k₁ := hcc.isClosing hrc hn
  have k₂ := hcl.isClosing hru hn
  let K : ℝ → ℝ → EuclideanSpace ℝ (Fin 4) := fun v ρ => unitVector
    ((1 - stopped v) • capClosing x (stopped ρ) + stopped v • vertClosing e x (stopped ρ))
  have hne : ∀ v ρ, (1 - stopped v) • capClosing x (stopped ρ) +
      stopped v • vertClosing e x (stopped ρ) ≠ 0 := fun v ρ =>
    combination_ne_zero (stopped_mem v) (hc.trans_lt (hcap' _ (stopped_mem ρ)))
      (hc.trans_lt (hv _ (stopped_mem ρ)))
  have hKc : Continuous (uncurry K) := by
    have hst : Continuous fun z : ℝ × ℝ => stopped z.1 := continuous_stopped.comp continuous_fst
    have hcont := (((continuous_const (y := (1 : ℝ))).sub hst).smul
      (k₁.continuous.comp continuous_snd)).add
      (hst.smul (k₂.continuous.comp continuous_snd))
    exact continuous_unitVector hcont fun z => hne z.1 z.2
  have key := isForgotten_lasso_iff (cls := cls) hγ (S := fun _ => s) continuous_const
    (fun _ => hs) hKc fun v => ⟨(hKc.comp ((continuous_const (y := v)).prodMk continuous_id) :),
      fun ρ => norm_unitVector (hne v ρ), ?_, fun ρ hρ => ?_, fun i ρ t h => ?_⟩
  · simpa [K, stopped_of_le le_rfl, stopped_of_ge le_rfl, unitVector_of_norm_eq_one,
      k₁.norm_eq, k₂.norm_eq] using key
  · simp only [K]
    rw [k₁.eq_start, k₂.eq_start, ← add_smul, sub_add_cancel, one_smul,
      unitVector_of_norm_eq_one hn]
  · simp only [K]
    rw [k₁.eq_of_one_le ρ hρ, k₂.eq_of_one_le ρ hρ, ← add_smul, sub_add_cancel, one_smul,
      unitVector_of_norm_eq_one norm_pole]
  · exact (hA i t).not_gt (h ▸ lt_unitVector_combination_apply_three (stopped_mem v)
      (k₁.norm_eq ρ).le (k₂.norm_eq ρ).le hc (hcap' _ (stopped_mem ρ)) (hv _ (stopped_mem ρ)))

end ClarkMorrisonWalker

end Canon

end
