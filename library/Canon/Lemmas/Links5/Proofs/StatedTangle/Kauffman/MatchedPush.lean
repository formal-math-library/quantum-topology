/-
Systems of bands which run along each other are made transverse to the boundary together.
-/
import Canon.Lemmas.Links5.Proofs.StatedTangle.Class
import Canon.Lemmas.Links5.Proofs.StatedTangle.Inner
import Canon.Lemmas.Skein.Wall.EndAffine

/-!
# Matched pushes

Finitely many systems of bands which run along each other outside a compact part `K` of the
interior have the same ends.  One inward push of the surface makes all of them transverse to the
boundary, and the pushed systems have the same framed cores outside `K`: the time of the push is
a function of the distance from the end, which is measured in units of the velocity at the end and
so is the same for all systems.

## Main definitions

* `Links5.coreSupport c a`: the framed points of the cores of the bands `c`, `a`.

## Main results

* `Links5.exists_transverse_of_runsAlong`: the matched push.
-/

noncomputable section

open Set Function Filter Skein Skein.MarkedBridge Manifold
open Canon.Skein (FramedPoint arcVelocity endTime thickeningModel)
open Skein.KRel (IsTangleGerm RunsAlongAt bandClamp bandClamp_mem_Icc clampArc coreDom core)
open scoped Manifold ContDiff Topology

namespace Links5

/-! ### The time of the push -/

/-- A smooth function of the distance from an end, with derivative `1` at `0`, which vanishes from
the distance `η` on. -/
def endProfile (η y : ℝ) : ℝ := y * Real.smoothTransition (1 - y / η)

theorem contDiff_endProfile (η : ℝ) : ContDiff ℝ ∞ (endProfile η) :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem endProfile_nonneg (η : ℝ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ endProfile η y :=
  mul_nonneg hy (Real.smoothTransition.nonneg _)

theorem endProfile_of_le {η y : ℝ} (hη : 0 < η) (hy : η ≤ y) : endProfile η y = 0 := by
  rw [endProfile, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ((one_le_div hη).2 hy)),
    mul_zero]

@[simp] theorem endProfile_zero (η : ℝ) : endProfile η 0 = 0 := zero_mul _

theorem hasDerivAt_endProfile (η : ℝ) : HasDerivAt (endProfile η) 1 0 := by
  have h : DifferentiableAt ℝ (fun y : ℝ => Real.smoothTransition (1 - y / η)) 0 :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero |>.comp
      (by fun_prop : Differentiable ℝ fun y : ℝ => 1 - y / η) 0
  have h1 : HasDerivAt (endProfile η) _ 0 := (hasDerivAt_id (0 : ℝ)).mul h.hasDerivAt
  simpa using h1

variable {η : ℝ} {ν : Bool → ℝ}

/-- The time of the push at the parameter `t` of an arc with the speeds `ν` at its ends. -/
def endTimer (η : ℝ) (ν : Bool → ℝ) (t : ℝ) : ℝ :=
  endProfile η (ν false * t) + endProfile η (ν true * (1 - t))

theorem contDiff_endTimer (η : ℝ) (ν : Bool → ℝ) : ContDiff ℝ ∞ (endTimer η ν) :=
  ((contDiff_endProfile η).comp (by fun_prop)).add ((contDiff_endProfile η).comp (by fun_prop))

theorem endTimer_nonneg (hν : ∀ e, 0 ≤ ν e) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ endTimer η ν t :=
  add_nonneg (endProfile_nonneg η (mul_nonneg (hν _) ht.1))
    (endProfile_nonneg η (mul_nonneg (hν _) (sub_nonneg.2 ht.2)))

/-- The time near an end as a function of the distance from it. -/
theorem endTimer_cond (hη : 0 < η) (hν : ∀ e, 2 * η ≤ ν e) {e : Bool} {τ : ℝ} (h : ν e * τ ≤ η) :
    endTimer η ν (cond e (1 - τ) τ) = endProfile η (ν e * τ) := by
  have h1 : τ ≤ 1 / 2 := by
    have := hν e
    by_contra! hτ
    nlinarith
  have h2 : ∀ e', η ≤ ν e' * (1 - τ) := fun e' => by nlinarith [hν e']
  cases e
  · simp [endTimer, endProfile_of_le hη (h2 true)]
  · simp [endTimer, endProfile_of_le hη (h2 false)]

theorem endTimer_endTime (hη : 0 < η) (hν : ∀ e, 2 * η ≤ ν e) (e : Bool) :
    endTimer η ν (endTime e) = 0 := by
  have h := endTimer_cond hη hν (e := e) (τ := 0) (by simpa using hη.le)
  rw [mul_zero, endProfile_zero] at h
  rw [← h]
  cases e <;> simp [endTime]

theorem deriv_endTimer_ne_zero (hη : 0 < η) (hν : ∀ e, 2 * η ≤ ν e) (e : Bool) :
    deriv (endTimer η ν) (endTime e) ≠ 0 := by
  have hpos : 0 < ν e := by linarith [hν e]
  have hc : ContinuousAt (fun τ : ℝ => ν e * τ) 0 := by fun_prop
  have hev : (fun τ => endTimer η ν (cond e (1 - τ) τ)) =ᶠ[𝓝 0] fun τ => endProfile η (ν e * τ) :=
    (hc.eventually (eventually_le_nhds (by simpa using hη))).mono fun τ h => endTimer_cond hη hν h
  have hd : HasDerivAt (fun τ => endProfile η (ν e * τ)) (1 * (ν e * 1)) 0 :=
    HasDerivAt.comp (h₂ := endProfile η) (0 : ℝ) (by simpa using hasDerivAt_endProfile η)
      ((hasDerivAt_id (0 : ℝ)).const_mul (ν e))
  have h1 := (hd.congr_of_eventuallyEq hev).deriv
  have hD : DifferentiableAt ℝ (endTimer η ν) (endTime e) :=
    (contDiff_endTimer η ν).differentiable (by simp) _
  intro h0
  cases e
  · rw [show (fun τ => endTimer η ν (cond false (1 - τ) τ)) = endTimer η ν from rfl] at h1
    rw [show endTime false = 0 from rfl, h1] at h0
    simp [hpos.ne'] at h0
  · have h2 : HasDerivAt (fun τ : ℝ => endTimer η ν (1 - τ)) (deriv (endTimer η ν) 1 * -1) 0 :=
      HasDerivAt.comp (h₂ := endTimer η ν) (0 : ℝ) (by simpa [endTime] using hD.hasDerivAt)
        ((hasDerivAt_id (0 : ℝ)).const_sub 1)
    rw [show (fun τ => endTimer η ν (cond true (1 - τ) τ)) = fun τ => endTimer η ν (1 - τ) from rfl,
      h2.deriv, show (1 : ℝ) = endTime true from rfl, h0] at h1
    simp [endTime, hpos.ne] at h1

/-- The parameters near the ends of an arc, where it is pushed. -/
def endWindow (η : ℝ) (ν : Bool → ℝ) : Set ℝ :=
  ⋃ e : Bool, (fun τ : ℝ => cond e (1 - τ) τ) '' Icc 0 (η / ν e)

theorem isCompact_endWindow (η : ℝ) (ν : Bool → ℝ) : IsCompact (endWindow η ν) :=
  isCompact_iUnion fun e => isCompact_Icc.image (by
    cases e <;> simp only [cond_true, cond_false] <;> fun_prop)

theorem mem_endWindow (hν : ∀ e, 0 < ν e) {t : ℝ} :
    t ∈ endWindow η ν ↔ ∃ e τ, 0 ≤ τ ∧ ν e * τ ≤ η ∧ cond e (1 - τ) τ = t := by
  simp only [endWindow, mem_iUnion, mem_image, mem_Icc, le_div_iff₀' (hν _), and_assoc]

/-- The push is at rest away from the ends. -/
theorem endTimer_of_notMem (hη : 0 < η) (hν : ∀ e, 0 < ν e) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : t ∉ endWindow η ν) : endTimer η ν t = 0 := by
  simp only [mem_endWindow hν, not_exists, not_and] at h
  have h0 : η ≤ ν false * t := le_of_lt (not_le.1 fun h0 => h false t ht.1 h0 rfl)
  have h1 : η ≤ ν true * (1 - t) := le_of_lt (not_le.1 fun h1 =>
    h true (1 - t) (sub_nonneg.2 ht.2) h1 (by simp))
  rw [endTimer, endProfile_of_le hη h0, endProfile_of_le hη h1, add_zero]

/-! ### The speed at an end -/

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The speed of the core of a band at the end `e`, in the chart at its point. -/
def endSpeed (b : ℝ × ℝ → F × ℝ) (e : Bool) : ℝ := ‖arcVelocity (fun t => b (t, 0)) (endTime e)‖

/-- The speed of an arc at an end, from the distance to this end as a parameter. -/
theorem norm_arcVelocity_cond {γ : ℝ → F × ℝ} {e : Bool} {r : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) thickeningModel γ (Icc 0 1) (endTime e))
    (hr : r ∈ Icc (0 : ℝ) 1) :
    ‖arcVelocity (fun u => γ (cond e (1 - r * u) (r * u))) 0‖ =
      r * ‖arcVelocity γ (endTime e)‖ := by
  have hm : ∀ u ∈ Icc (0 : ℝ) 1, r * u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨mul_nonneg hr.1 hu.1, mul_le_one₀ hr.2 hu.1 hu.2⟩
  have hd : HasDerivAt (fun u : ℝ => r * u) r 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul r
  cases e
  · have h := arcVelocity_comp_param (γ := γ) (κ := fun u => r * u) (t := 0)
      (by simpa [endTime] using hγ) hd
      hm (by simp)
    rw [show (fun u => γ (cond false (1 - r * u) (r * u))) = fun u => γ (r * u) from rfl, h,
      norm_smul, Real.norm_of_nonneg hr.1, mul_zero]
    rfl
  · have h := arcVelocity_comp_param (γ := γ) (κ := fun u => 1 - r * u) (t := 0)
      (by simpa [endTime] using hγ) (hd.const_sub 1)
      (fun u hu => ⟨sub_nonneg.2 (hm u hu).2, sub_le_self _ (hm u hu).1⟩) (by simp)
    rw [show (fun u => γ (cond true (1 - r * u) (r * u))) = fun u => γ (1 - r * u) from rfl, h,
      norm_smul, norm_neg, Real.norm_of_nonneg hr.1, mul_zero, sub_zero]
    rfl

/-- Bands which agree near an end, up to a change of the distance from it, have proportional
speeds. -/
theorem endSpeed_eq {b b' : ℝ × ℝ → F × ℝ} {e e' : Bool} {v η : ℝ}
    (hb : MDifferentiableWithinAt 𝓘(ℝ) thickeningModel (fun t => b (t, 0)) (Icc 0 1) (endTime e))
    (hb' : MDifferentiableWithinAt 𝓘(ℝ) thickeningModel (fun t => b' (t, 0)) (Icc 0 1) (endTime e'))
    (hv : 0 < v) (hη : 0 < η) (h1 : η ≤ 1) (h2 : v * η ≤ 1)
    (h : ∀ τ ∈ Icc (0 : ℝ) η, b (cond e (1 - τ) τ, 0) = b' (cond e' (1 - v * τ) (v * τ), 0)) :
    endSpeed b e = v * endSpeed b' e' := by
  have h3 := norm_arcVelocity_cond hb ⟨hη.le, h1⟩
  have h4 := norm_arcVelocity_cond hb' ⟨(mul_pos hv hη).le, h2⟩
  have he : EqOn (fun u => b (cond e (1 - η * u) (η * u), 0))
      (fun u => b' (cond e' (1 - v * η * u) (v * η * u), 0)) (Icc 0 1) := fun u hu => by
    simpa [mul_assoc] using h (η * u) ⟨mul_nonneg hη.le hu.1, mul_le_of_le_one_right hη.le hu.2⟩
  have h5 : arcVelocity (fun u => b (cond e (1 - η * u) (η * u), 0)) 0 =
      arcVelocity (fun u => b' (cond e' (1 - v * η * u) (v * η * u), 0)) 0 := by
    show mfderivWithin 𝓘(ℝ) thickeningModel _ (Icc 0 1) 0 (1 : ℝ) = _
    rw [mfderivWithin_congr he (he (by simp))]
    rfl
  rw [h5, h4] at h3
  refine mul_left_cancel₀ hη.ne' (h3.symm.trans ?_)
  rw [endSpeed]
  ring

/-! ### Framed cores -/

/-- Bands which agree near their cores have the same framed cores. -/
theorem coreFrame_congr {b b' : ℝ × ℝ → F × ℝ} {t t' : ℝ}
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), b (t, s) = b' (t', s)) : coreFrame b t = coreFrame b' t' :=
  Bundle.TotalSpace.ext h.self_of_nhds (heq_of_eq (congrArg
    (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ => L 1) (EventuallyEq.mfderiv_eq h)))

/-- The framed points of the cores of the bands `c`, `a`. -/
def coreSupport {n m : ℕ} (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ) :
    Set (FramedPoint F) :=
  (⋃ i, range (coreFrame (c i))) ∪ ⋃ j, coreFrame (a j) '' Icc 0 1

theorem mem_coreSupport {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    {x : FramedPoint F} : x ∈ coreSupport c a ↔
      ∃ y, ∃ s ∈ coreDom (n := n) (m := m) y, coreFrame (Sum.elim c a y) s = x := by
  simp [coreSupport, Sum.exists]

/-! ### Ends of systems of bands -/

variable {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
  {c' : Fin n' → ℝ × ℝ → F × ℝ} {a' : Fin m' → ℝ × ℝ → F × ℝ} {K : Set (F × ℝ)}

/-- The point of an arc at the distance `τ` from the end `e`. -/
theorem cond_mem_Icc (e : Bool) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    cond e (1 - τ) τ ∈ Icc (0 : ℝ) 1 := by
  cases e
  exacts [hτ, ⟨sub_nonneg.2 hτ.2, sub_le_self _ hτ.1⟩]

theorem contMDiffOn_arc_core (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) (j : Fin m) :
    ContMDiffOn 𝓘(ℝ) thickeningModel ∞ (fun t => a j (t, 0)) (Icc 0 1) :=
  (h.1.2.1 j).comp (f := fun t : ℝ => (t, (0 : ℝ)))
    (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn fun t ht => ⟨ht, by simp⟩

theorem endSpeed_pos (h : IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) (j : Fin m) (e : Bool) :
    0 < endSpeed (a j) e := by
  have ht := Canon.Skein.endTime_mem e
  refine norm_pos_iff.2 fun h0 => ?_
  have h1 := arcVelocity_core ht ((h.contMDiffOn j).mdifferentiableOn (by simp) _ ⟨ht, mem_univ _⟩)
  rw [h0] at h1
  let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ := mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel
    (a j) (Icc (0 : ℝ) 1 ×ˢ univ) (endTime e, 0)
  have hD : Injective D := h.injective_mfderivWithin j _ ht
  simpa using hD (a₁ := (1, 0)) (a₂ := 0) (h1.symm.trans (map_zero D).symm)

theorem endSpeed_clampArc (a : Fin m → ℝ × ℝ → F × ℝ) (j : Fin m) :
    endSpeed (clampArc a j) = endSpeed (a j) :=
  funext fun e => by simp only [endSpeed, KRel.clampArc_zero]

/-- Near its ends an arc which runs along a system of bands is an arc of this system, at the same
distance from the end in units of the speed there. -/
theorem exists_matched_end [T2Space F] (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (h' : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c' a') (hK : IsClosed K)
    (hKb : ∀ x ∈ K, x.1 ∉ (𝓡∂ 2).boundary F)
    (hrun : ∀ x, ∀ s ∈ coreDom (n := n) (m := m) x, core c a x s ∉ K →
      (core c a x s).1 ∉ (𝓡∂ 2).boundary F → RunsAlongAt c a c' a' x s) (j : Fin m) (e : Bool) :
    ∃ δ > 0, ∀ τ ∈ Icc (0 : ℝ) δ, ∃ (j' : Fin m') (e' : Bool) (τ' : ℝ), τ' ∈ Icc (0 : ℝ) 1 ∧
      endSpeed (a' j') e' * τ' = endSpeed (a j) e * τ ∧
        ∀ t ∈ Icc (-1 : ℝ) 1, a j (cond e (1 - τ) τ, t) = a' j' (cond e' (1 - τ') τ', t) := by
  obtain ⟨j', e', v, δ, hv, hδ, h1, h2, heq⟩ := KRel.exists_end_affine_of_runsAlongAt h'.1 h.1 hK
    hKb hrun j e
  have hs := endSpeed_eq
    ((contMDiffOn_arc_core h j).mdifferentiableOn (by simp) _ (Canon.Skein.endTime_mem e))
    ((contMDiffOn_arc_core h' j').mdifferentiableOn (by simp) _ (Canon.Skein.endTime_mem e'))
    hv hδ h1 h2 fun τ hτ => heq τ hτ 0 (by simp)
  refine ⟨δ, hδ, fun τ hτ => ⟨j', e', v * τ, ⟨mul_nonneg hv.le hτ.1,
    (mul_le_mul_of_nonneg_left hτ.2 hv.le).trans h2⟩, ?_, heq τ hτ⟩⟩
  rw [hs]
  ring

/-- An arc is off a closed part of the interior near its ends. -/
theorem exists_end_notMem (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) (hK : IsClosed K)
    (hKb : ∀ x ∈ K, x.1 ∉ (𝓡∂ 2).boundary F) (j : Fin m) (e : Bool) :
    ∃ δ > 0, ∀ τ ∈ Icc (0 : ℝ) δ, τ ≤ 1 ∧ a j (cond e (1 - τ) τ, 0) ∉ K := by
  have hc : ContinuousOn (fun τ : ℝ => a j (cond e (1 - τ) τ, 0)) (Icc 0 1) :=
    (contMDiffOn_arc_core h j).continuousOn.comp
      (by cases e <;> simp only [cond_true, cond_false] <;> fun_prop) fun τ hτ => cond_mem_Icc e hτ
  have h0 : a j (cond e (1 - 0) 0, 0) ∉ K := fun hk => hKb _ hk <| by
    have ht : cond e (1 - (0 : ℝ)) 0 = 0 ∨ cond e (1 - (0 : ℝ)) 0 = 1 := by cases e <;> simp
    exact mem_boundary_thickening.1
      ((h.1.2.2.2.2.1 j _ ⟨cond_mem_Icc e (by simp), by simp⟩).2 ht)
  obtain ⟨δ, hδ, h⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (inter_mem
    (((hc 0 (by simp)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one))
      (hK.isOpen_compl.mem_nhds h0)) (Icc_mem_nhdsGE (zero_lt_one' ℝ)))
  exact ⟨δ, hδ, fun τ hτ => ⟨(h hτ).2.2, (h hτ).1⟩⟩

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] in
theorem timedPush_congr {Ψ : EuclideanHalfSpace 1 × F → F} {T T' : ℝ × ℝ → ℝ}
    {g g' : ℝ × ℝ → F × ℝ} {p p' : ℝ × ℝ} (hT : T p = T' p') (hg : g p = g' p') :
    timedPush Ψ T g p = timedPush Ψ T' g' p' := by
  rw [timedPush, timedPush, hT, hg]

/-- Short pushes keep a compact part of the core of a band off a closed set. -/
theorem eventually_timedPush_notMem {V : Set F} {Ψ : EuclideanHalfSpace 1 × F → F}
    (hΨ : IsInwardPush 2 V Ψ) {g : ℝ × ℝ → F × ℝ}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g (Icc (0 : ℝ) 1 ×ˢ univ)) {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ) (h0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ τ t) (hK : IsClosed K) {W : Set ℝ}
    (hW : IsCompact W) (hW1 : W ⊆ Icc 0 1) (hWK : ∀ t ∈ W, g (t, 0) ∉ K) :
    ∀ᶠ x in 𝓝 (0 : ℝ), ∀ t ∈ W, timedPush Ψ (fun p => x ^ 2 * τ p.1) g (t, 0) ∉ K := by
  have hT : ContDiff ℝ ∞ fun z : ℝ × ℝ => z.1 ^ 2 * τ z.2 :=
    (contDiff_fst.pow 2).mul (hτ.comp contDiff_snd)
  have hg' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (fun z : ℝ × ℝ => g (z.2, 0))
      (univ ×ˢ Icc (0 : ℝ) 1) :=
    hg.comp (contDiff_snd.prodMk contDiff_const).contMDiff.contMDiffOn
      fun z hz => ⟨hz.2, mem_univ _⟩
  have hc := (contMDiffOn_timedPush hΨ.contMDiff (T := fun (z : ℝ × ℝ) p => z.1 ^ 2 * τ p.1)
    (q := fun z => (z.2, 0)) (g := fun _ => g) hT.contDiffOn
    (fun z hz => mul_nonneg (sq_nonneg _) (h0 _ hz.2)) hg').continuousOn
  obtain ⟨O, hO, hOK⟩ := continuousOn_iff'.1 hc Kᶜ hK.isOpen_compl
  obtain ⟨u, v, hu, -, h0u, hWv, huv⟩ := generalized_tube_lemma (s := {(0 : ℝ)})
    isCompact_singleton hW hO (by
      rintro ⟨_, t⟩ ⟨rfl, ht⟩
      refine (hOK.subset (show ((0 : ℝ), t) ∈ _ from ⟨?_, mem_univ _, hW1 ht⟩)).1
      show timedPush Ψ _ _ _ ∉ K
      rw [timedPush_of_eq_zero hΨ.zero _ (by simp)]
      exact hWK t ht)
  filter_upwards [hu.mem_nhds (h0u rfl)] with x hx t ht
  exact (hOK.superset (show (x, t) ∈ _ from ⟨huv ⟨hx, hWv ht⟩, mem_univ _, hW1 ht⟩)).1

/-! ### The matched push -/

variable [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]

/-- **The matched push.**  Finitely many systems of bands which run along each other outside a
compact part `K` of the interior are joined to systems transverse to the boundary, which have the
same framed cores outside `K` and do not change in `K`.  The cores keep their heights. -/
theorem exists_transverse_of_runsAlong {ι : Type*} [Finite ι] {n m : ι → ℕ}
    {c : ∀ k, Fin (n k) → ℝ × ℝ → F × ℝ} {a : ∀ k, Fin (m k) → ℝ × ℝ → F × ℝ}
    (hp : ∀ k, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (c k) (a k)) {K : Set (F × ℝ)}
    (hK : IsCompact K) (hKi : ∀ x ∈ K, (𝓡∂ 2).IsInteriorPoint x.1)
    (hrun : ∀ k l x, ∀ s ∈ coreDom (n := n k) (m := m k) x, core (c k) (a k) x s ∉ K →
      (core (c k) (a k) x s).1 ∉ (𝓡∂ 2).boundary F → RunsAlongAt (c k) (a k) (c l) (a l) x s) :
    ∃ a' : ∀ k, Fin (m k) → ℝ × ℝ → F × ℝ,
      (∀ k, IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) (c k) (a' k)) ∧
      (∀ k, AreJoined (c k) (c k) (clampArc (a k)) (a' k)) ∧
      (∀ k j b, (arcVelocity (fun t => a' k j (t, 0)) (endTime b)).1 0 ≠ 0) ∧
      (∀ k j b, a' k j (endTime b, 0) = a k j (endTime b, 0)) ∧
      (∀ k l, ∀ x ∈ coreSupport (c k) (a' k), x.proj ∉ K → x ∈ coreSupport (c l) (a' l)) ∧
      (∀ k, ∀ x : FramedPoint F, x.proj ∈ K →
        (x ∈ coreSupport (c k) (a' k) ↔ x ∈ coreSupport (c k) (a k))) ∧
      ∀ k j t, (a' k j (t, 0)).2 = (a k j (t, 0)).2 := by
  have hg := fun k => (hp k).isTangleGerm_clampArc
  have hKb : ∀ x ∈ K, x.1 ∉ (𝓡∂ 2).boundary F := fun x hx hb =>
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hKi x hx) hb
  let ν : ∀ k, Fin (m k) → Bool → ℝ := fun k j => endSpeed (a k j)
  have hν0 : ∀ k j e, 0 < ν k j e := fun k j e =>
    (endSpeed_pos (hg k) j e).trans_eq (congrFun (endSpeed_clampArc (a k) j) e)
  choose δ₁ hδ₁ hwin using fun k l => exists_matched_end (hp k) (hp l) hK.isClosed hKb (hrun k l)
  choose δ₂ hδ₂ hoff using fun k => exists_end_notMem (hp k) hK.isClosed hKb
  obtain ⟨η, hη, h2, h3, h4⟩ : ∃ η > 0, (∀ k j e, 2 * η ≤ ν k j e) ∧
      (∀ k l j e, η ≤ ν k j e * δ₁ k l j e) ∧ ∀ k j e, η ≤ ν k j e * δ₂ k j e := by
    have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    have h2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), (∀ k j e, η ≤ ν k j e / 2) ∧
        (∀ k l j e, η ≤ ν k j e * δ₁ k l j e) ∧ ∀ k j e, η ≤ ν k j e * δ₂ k j e := by
      refine nhdsWithin_le_nhds (Eventually.and ?_ (Eventually.and ?_ ?_)) <;>
        simp only [eventually_all]
      exacts [fun k j e => eventually_le_nhds (half_pos (hν0 k j e)),
        fun k l j e => eventually_le_nhds (mul_pos (hν0 k j e) (hδ₁ k l j e)),
        fun k j e => eventually_le_nhds (mul_pos (hν0 k j e) (hδ₂ k j e))]
    obtain ⟨η, hη, h3, h4⟩ := (h1.and h2).exists
    exact ⟨η, hη, fun k j e => by linarith [h3 k j e], h4⟩
  have hT0 : ∀ k j, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ endTimer η (ν k j) t := fun k j t ht =>
    endTimer_nonneg (fun e => (hν0 k j e).le) ht
  have hTe : ∀ k j t, t = 0 ∨ t = 1 → endTimer η (ν k j) t = 0 := by
    rintro k j _ (rfl | rfl)
    exacts [endTimer_endTime hη (h2 k j) false, endTimer_endTime hη (h2 k j) true]
  have hW1 : ∀ k j, endWindow η (ν k j) ⊆ Icc 0 1 := fun k j t ht => by
    obtain ⟨e, τ, h0, hle, rfl⟩ := (mem_endWindow (hν0 k j)).1 ht
    exact cond_mem_Icc e ⟨h0, (hoff k j e τ
      ⟨h0, le_of_mul_le_mul_left (hle.trans (h4 k j e)) (hν0 k j e)⟩).1⟩
  -- the push
  obtain ⟨V, Ψ, -, hV, hΨ⟩ := exists_isInwardPush_of_isCompact (n := 2) (finite_range
    fun p : Σ k, Fin (m k) × Bool => (a p.1 p.2.1 (endTime p.2.2, 0)).1).isCompact
  choose κ hκ hfam using fun k => exists_pos_forall_isTangleGermFamily_push
    (hg k).isTangleGermFamily_const hΨ (τ := fun j p => p.1 ^ 2 * endTimer η (ν k j) p.2)
    (fun j => (contDiff_fst.pow 2).mul ((contDiff_endTimer η _).comp contDiff_snd))
    (fun j u t ht => mul_nonneg (sq_nonneg _) (hT0 k j t ht))
    fun j u t ht => by simp only [hTe k j t ht, mul_zero]
  have hWK : ∀ k j, ∀ t ∈ endWindow η (ν k j), a k j (t, 0) ∉ K := fun k j t ht => by
    obtain ⟨e, τ, h0, hle, rfl⟩ := (mem_endWindow (hν0 k j)).1 ht
    exact (hoff k j e τ ⟨h0, le_of_mul_le_mul_left (hle.trans (h4 k j e)) (hν0 k j e)⟩).2
  obtain ⟨ε, hε, hεκ, hεK⟩ : ∃ ε > 0, (∀ k, ε ≤ κ k) ∧ ∀ k j, ∀ t ∈ endWindow η (ν k j),
      timedPush Ψ (fun p => ε ^ 2 * endTimer η (ν k j) p.1) (clampArc (a k) j) (t, 0) ∉ K := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    refine (h1.and (nhdsWithin_le_nhds ((eventually_all.2 fun k => eventually_le_nhds (hκ k)).and
      (eventually_all.2 fun k => eventually_all.2 fun j => ?_)))).exists
    refine eventually_timedPush_notMem hΨ ((hg k).contMDiffOn j) (contDiff_endTimer η _) (hT0 k j)
      hK.isClosed (isCompact_endWindow _ _) (hW1 k j) fun t ht => ?_
    rw [KRel.clampArc_zero]
    exact hWK k j t ht
  let P : ∀ k, Fin (m k) → ℝ × ℝ → F × ℝ := fun k j =>
    timedPush Ψ (fun p => ε ^ 2 * endTimer η (ν k j) p.1) (clampArc (a k) j)
  have hP0 : ∀ k j, ∀ t ∈ Icc (0 : ℝ) 1, t ∉ endWindow η (ν k j) → ∀ s,
      P k j (t, s) = clampArc (a k) j (t, s) := fun k j t ht hW s =>
    timedPush_of_eq_zero hΨ.zero _ (by
      simp only [endTimer_of_notMem hη (hν0 k j) ht hW, mul_zero])
  have hfP : ∀ k j, ∀ t ∈ Icc (0 : ℝ) 1, t ∉ endWindow η (ν k j) →
      coreFrame (P k j) t = coreFrame (a k j) t := fun k j t ht hW =>
    (coreFrame_congr (.of_forall (hP0 k j t ht hW))).trans (congrFun (coreFrame_clampArc (a k) j) t)
  have hP1 : ∀ k, (fun j => timedPush Ψ (fun p => ε ^ 2 * ((1 : ℝ) ^ 2 * endTimer η (ν k j) p.1))
      (clampArc (a k) j)) = P k := fun k => by simp only [one_pow, one_mul]; rfl
  -- the pushes are matched
  have hmatch : ∀ k l j, ∀ t ∈ endWindow η (ν k j), ∃ j', ∃ t' ∈ endWindow η (ν l j'),
      (∀ s, P k j (t, s) = P l j' (t', s)) ∧ a k j (t, 0) = a l j' (t', 0) := by
    intro k l j t ht
    obtain ⟨e, τ, h0, hle, rfl⟩ := (mem_endWindow (hν0 k j)).1 ht
    obtain ⟨j', e', τ', hτ', hs, h⟩ := hwin k l j e τ
      ⟨h0, le_of_mul_le_mul_left (hle.trans (h3 k l j e)) (hν0 k j e)⟩
    refine ⟨j', _, (mem_endWindow (hν0 l j')).2 ⟨e', τ', hτ'.1, hs.trans_le hle, rfl⟩,
      fun s => ?_, h 0 (by simp)⟩
    have hT : endTimer η (ν l j') (cond e' (1 - τ') τ') =
        endTimer η (ν k j) (cond e (1 - τ) τ) := by
      rw [endTimer_cond hη (h2 l j') (hs.trans_le hle), endTimer_cond hη (h2 k j) hle, hs]
    exact timedPush_congr (congrArg (ε ^ 2 * ·) hT.symm) (h _ (bandClamp_mem_Icc s))
  -- the bands which are not pushed
  have hrest : ∀ k l y, ∀ s ∈ coreDom (n := n k) (m := m k) y, core (c k) (a k) y s ∉ K →
      (core (c k) (a k) y s).1 ∉ (𝓡∂ 2).boundary F →
      (∀ j, ∀ t ∈ endWindow η (ν k j), core (c k) (a k) y s ≠ a k j (t, 0)) →
      ∃ y', ∃ s' ∈ coreDom (n := n l) (m := m l) y',
        coreFrame (Sum.elim (c l) (P l) y') s' = coreFrame (Sum.elim (c k) (a k) y) s := by
    intro k l y s hs hsK hsb hne
    obtain ⟨y', s', hs', w, -, hev⟩ := hrun k l y s hs hsK hsb
    have heq : ∀ t ∈ Icc (-1 : ℝ) 1,
        Sum.elim (c l) (a l) y' (s', t) = Sum.elim (c k) (a k) y (s, t) := by
      simpa using hev.self_of_nhds
    have hf : coreFrame (Sum.elim (c l) (a l) y') s' = coreFrame (Sum.elim (c k) (a k) y) s :=
      coreFrame_congr (mem_of_superset (Icc_mem_nhds (by simp) (by simp)) heq)
    refine ⟨y', s', interior_subset hs', hf ▸ ?_⟩
    rcases y' with i' | j'
    · rfl
    · refine hfP l j' s' (interior_subset hs') fun hW => ?_
      obtain ⟨j, t, ht, -, h⟩ := hmatch l k j' s' hW
      refine hne j t ht (Eq.trans ?_ h)
      rcases y with i | i <;> exact (heq 0 (by simp)).symm
  have hfam' := fun k => hfam k ε ((abs_of_pos hε).trans_le (hεκ k))
  refine ⟨P, fun k => ?_, fun k => ⟨_, _, hfam' k, rfl, ?_, rfl, hP1 k⟩, fun k j b => ?_,
    fun k j b => ?_, fun k l x hx hxK => ?_, fun k x hxK => ?_,
    fun k j t => (congrArg Prod.snd (KRel.clampArc_zero (a k) j t) :)⟩
  · rw [← hP1 k]
    exact (hfam' k).isTangleGerm (u := 1) (by simp)
  · funext j p
    exact timedPush_of_eq_zero hΨ.zero _ (by simp)
  · refine arcVelocity_push_ne_zero hΨ ((hg k).contMDiffOn j)
      (τ := fun t => ε ^ 2 * endTimer η (ν k j) t) (contDiff_const.mul (contDiff_endTimer η _))
      (fun t ht => mul_nonneg (sq_nonneg _) (hT0 k j t ht)) (mem_boundary_thickening.1
        (((hg k).mem_boundary_iff j _ (Canon.Skein.endTime_mem b) 0).2
          (by cases b <;> simp [endTime]))) ?_ (.inr ⟨hV ⟨⟨k, j, b⟩, by simp⟩, ?_⟩)
    · simp only [endTimer_endTime hη (h2 k j), mul_zero]
    · rw [deriv_const_mul _ ((contDiff_endTimer η _).differentiable (by simp) _)]
      exact mul_ne_zero (pow_ne_zero 2 hε.ne') (deriv_endTimer_ne_zero hη (h2 k j) b)
  · refine (timedPush_of_eq_zero hΨ.zero _ ?_).trans (KRel.clampArc_zero _ _ _)
    simp only [endTimer_endTime hη (h2 k j), mul_zero]
  · obtain ⟨y, s, hs, rfl⟩ := mem_coreSupport.1 hx
    rw [mem_coreSupport]
    rcases y with i | j
    · exact hrest k l (.inl i) s hs hxK (fun hb =>
        ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
          (isInteriorPoint_fst ((hg k).closed.2.2.2.2 i s)) hb) fun j t ht h =>
        (hg k).closed_ne_arc i s j t (hW1 k j ht) (h.trans (KRel.clampArc_zero _ _ _).symm)
    by_cases hsW : s ∈ endWindow η (ν k j)
    · obtain ⟨j', t', ht', h, -⟩ := hmatch k l j s hsW
      exact ⟨.inr j', t', hW1 l j' ht', (coreFrame_congr (.of_forall h)).symm⟩
    · have h := hfP k j s hs hsW
      have hb : (a k j (s, 0)).1 ∉ (𝓡∂ 2).boundary F := fun hb => hsW <| by
        rcases ((hp k).1.2.2.2.2.1 j (s, 0) ⟨hs, by simp⟩).1 (mem_boundary_thickening.2 hb)
          with h0 | h1
        · exact (mem_endWindow (hν0 k j)).2 ⟨false, 0, le_rfl, by simpa using hη.le, h0.symm⟩
        · exact (mem_endWindow (hν0 k j)).2 ⟨true, 0, le_rfl, by simpa using hη.le, by
            simpa using h1.symm⟩
      obtain ⟨y', s', hs', e⟩ := hrest k l (.inr j) s hs
        (fun hk => hxK ((congrArg (·.proj) h).symm ▸ hk)) hb fun j' t ht e => by
          obtain ⟨rfl, rfl⟩ := (hg k).arc_injective j j' s hs t (hW1 k j' ht) (by
            rwa [KRel.clampArc_zero, KRel.clampArc_zero])
          exact hsW ht
      exact ⟨y', s', hs', e.trans h.symm⟩
  · rw [mem_coreSupport, mem_coreSupport]
    refine exists_congr fun y => exists_congr fun s => and_congr_right fun hs => ?_
    rcases y with i | j
    · rfl
    by_cases hsW : s ∈ endWindow η (ν k j)
    · refine iff_of_false ?_ ?_
      · rintro rfl
        exact hεK k j s hsW hxK
      · rintro rfl
        exact hWK k j s hsW hxK
    · exact Eq.congr_left (hfP k j s hs hsW)

end Links5
