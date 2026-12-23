import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Normal.ModelCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.Meridian

/-!
# The discs of the ellipses while the first one is lifted

For a lift `h` the six curves of the standard Y-graph become the leaves and the edges of three
discs. The disc of an ellipse meets the leaf of that ellipse once. Apart from this the disc of the
next ellipse misses everything once the first one is lifted off, the disc of the third meets
only the next ellipse, and that of the first meets neither of the other leaves.

## Main definitions

* `Canon.YGraphModel.stateDisc`: the discs.
* `Canon.YGraphModel.stateCurve`: the six curves.
* `Canon.YGraphModel.piercedDisc`: the discs centred where their leaves pierce them.

## Main results

* `Canon.YGraphModel.range_stateCurve_zero`: without a lift these are the standard curves.
* `Canon.YGraphModel.stateDisc_notMem_leaf`, `Canon.YGraphModel.stateDisc_notMem_ring`.
-/

noncomputable section

open Set Function Metric Real
open scoped ContDiff

namespace Canon.YGraphModel

private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The point with the coordinates `a, b, c` in the `j`-th cyclic order. -/
def placed : Fin 3 → ℝ → ℝ → ℝ → V
  | 0, a, b, c => !₂[a, b, c]
  | 1, a, b, c => !₂[c, a, b]
  | 2, a, b, c => !₂[b, c, a]

/-- Only the first ellipse is lifted. -/
def lift (h : ℝ) (j : Fin 3) : ℝ := if j = 0 then h else 0

/-- The disc of an ellipse in a state of the lift. -/
def stateDisc (h : ℝ) (j : Fin 3) (z : ℂ) : V :=
  placed j (2 * z.re) z.im (lift h j * profile z.re)

/-- A leaf as a map of the unit circle. -/
def leafPoint (j : Fin 3) (z : ℂ) : V := placed j (2 + z.re / 2) 0 (z.im / 2)

/-- The six curves in a state of the lift, the next ellipse run as in
`Canon.YGraphModel.nextEllipse`. -/
def stateCurve (h : ℝ) : Bool × Fin 3 → ℝ → V
  | (false, j), t => stateDisc h j (rimPoint (if j = 0 then t else 1 / 4 - t))
  | (true, j), t => leafPoint j (rimPoint t)

/-- The coordinates of a point of the unit circle. -/
theorem rimPoint_re_im (t : ℝ) :
    (rimPoint t).re = cos (2 * π * t) ∧ (rimPoint t).im = sin (2 * π * t) := by
  rw [rimPoint_eq, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  exact ⟨rfl, rfl⟩

private theorem re_sq_add_im_sq_le {z : ℂ} (hz : ‖z‖ ≤ 1) : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
  have h := sq_le_sq' (by linarith [norm_nonneg z]) hz
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  linarith

private theorem re_sq_add_im_sq {z : ℂ} (hz : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  have h := congrArg (fun r : ℝ => r ^ 2) hz
  simp only [one_pow, Complex.sq_norm, Complex.normSq_apply] at h
  linarith

private theorem lifted_mem {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) (j : Fin 3) (u : ℝ) :
    lift h j * profile u ∈ Icc (0 : ℝ) 1 := by
  have hp := profile_mem u
  unfold lift
  split_ifs
  · exact ⟨mul_nonneg hh.1 hp.1, mul_le_one₀ hh.2 hp.1 hp.2⟩
  · simp

/-- Without a lift the first curve is the first ellipse. -/
theorem stateCurve_first (h t : ℝ) : stateCurve h (false, 0) t = liftedEllipse h t := by
  obtain ⟨e₁, e₂⟩ := rimPoint_re_im t
  ext i
  fin_cases i <;> simp [stateCurve, stateDisc, placed, liftedEllipse, lift, e₁, e₂]

/-- The next curve is the next ellipse. -/
theorem stateCurve_next (h t : ℝ) : stateCurve h (false, 1) t = nextEllipse t := by
  obtain ⟨e₁, e₂⟩ := rimPoint_re_im (1 / 4 - t)
  have hs : 2 * π * (1 / 4 - t) = π / 2 - 2 * π * t := by ring
  rw [hs, cos_pi_div_two_sub] at e₁
  rw [hs, sin_pi_div_two_sub] at e₂
  ext i
  fin_cases i <;> simp [stateCurve, stateDisc, placed, nextEllipse, lift] <;>
    simp only [one_div] at e₁ e₂ <;> simp [e₁, e₂]

/-- The discs are smooth in the lift and the point. -/
theorem contDiff_stateDisc (j : Fin 3) :
    ContDiff ℝ ∞ fun q : ℝ × ℂ => stateDisc q.1 j q.2 := by
  have hre : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have hl : ContDiff ℝ ∞ fun q : ℝ × ℂ => lift q.1 j * profile q.2.re := by
    unfold lift
    split_ifs
    · exact contDiff_fst.mul (contDiff_profile.comp hre)
    · exact contDiff_const.mul (contDiff_profile.comp hre)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases j <;> fin_cases i <;> simp [stateDisc, placed] <;>
    first | exact hl | exact contDiff_const.mul hre | exact him

/-- The curves are smooth in the lift and the parameter. -/
theorem contDiff_stateCurve (c : Bool × Fin 3) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => stateCurve q.1 c q.2 := by
  obtain ⟨_ | _, j⟩ := c
  · refine (contDiff_stateDisc j).comp (contDiff_fst.prodMk (contDiff_rimPoint.comp ?_))
    split_ifs
    exacts [contDiff_snd, contDiff_const.sub contDiff_snd]
  · have hr := contDiff_rimPoint.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := ∞))
    have hre := (Complex.reCLM.contDiff.comp hr)
    have him := (Complex.imCLM.contDiff.comp hr)
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases j <;> fin_cases i <;> simp [stateCurve, leafPoint, placed] <;>
      first
      | exact contDiff_const
      | exact contDiff_const.add (hre.div_const 2)
      | exact him.div_const 2

/-- In one state a disc is smooth. -/
theorem contDiff_stateDisc_apply (h : ℝ) (j : Fin 3) : ContDiff ℝ ∞ (stateDisc h j) :=
  (contDiff_stateDisc j).comp (contDiff_const.prodMk contDiff_id)

/-- In one state a curve is smooth. -/
theorem contDiff_stateCurve_apply (h : ℝ) (c : Bool × Fin 3) : ContDiff ℝ ∞ (stateCurve h c) :=
  (contDiff_stateCurve c).comp (contDiff_const.prodMk contDiff_id)

/-- The curves have period one. -/
theorem periodic_stateCurve (h : ℝ) (c : Bool × Fin 3) : Periodic (stateCurve h c) 1 := fun t => by
  obtain ⟨_ | _, j⟩ := c
  · simp only [stateCurve]
    split_ifs
    · rw [periodic_rimPoint]
    · rw [← periodic_rimPoint.sub_eq (x := 1 / 4 - t)]; ring_nf
  · simp only [stateCurve]
    rw [periodic_rimPoint]

/-- A disc is an embedded one. -/
theorem injective_stateDisc (h : ℝ) (j : Fin 3) : Injective (stateDisc h j) := fun z w e => by
  have e' : ∀ i, stateDisc h j z i = stateDisc h j w i := fun i => by rw [e]
  fin_cases j <;> simp [stateDisc, placed, Fin.forall_fin_succ] at e' <;>
    exact Complex.ext (by linarith [e'.1, e'.2.1, e'.2.2]) (by linarith [e'.1, e'.2.1, e'.2.2])

/-- A leaf is injective in the point of the circle. -/
theorem injective_leafPoint (j : Fin 3) : Injective (leafPoint j) := fun z w e => by
  have e' : ∀ i, leafPoint j z i = leafPoint j w i := fun i => by rw [e]
  fin_cases j <;> simp [leafPoint, placed, Fin.forall_fin_succ] at e' <;>
    exact Complex.ext (by linarith [e'.1, e'.2]) (by linarith [e'.1, e'.2])

/-- A disc is immersed. -/
theorem injective_fderiv_stateDisc (h : ℝ) (j : Fin 3) (z : ℂ) :
    Injective (fderiv ℝ (stateDisc h j) z) := by
  let π₀ : V →L[ℝ] ℝ := EuclideanSpace.proj j
  let π₁ : V →L[ℝ] ℝ := EuclideanSpace.proj (j + 1)
  have hd : DifferentiableAt ℝ (stateDisc h j) z :=
    (contDiff_stateDisc_apply h j).differentiable (by simp) z
  have h₀ : (π₀.comp (fderiv ℝ (stateDisc h j) z)) = (2 : ℝ) • Complex.reCLM :=
    (π₀.hasFDerivAt.comp z hd.hasFDerivAt).unique
      ((((2 : ℝ) • Complex.reCLM).hasFDerivAt).congr_of_eventuallyEq (.of_forall fun w => by
        fin_cases j <;> simp [π₀, stateDisc, placed]))
  have h₁ : (π₁.comp (fderiv ℝ (stateDisc h j) z)) = Complex.imCLM :=
    (π₁.hasFDerivAt.comp z hd.hasFDerivAt).unique
      (Complex.imCLM.hasFDerivAt.congr_of_eventuallyEq (.of_forall fun w => by
        fin_cases j <;> simp [π₁, stateDisc, placed]))
  refine fun v w e => Complex.ext ?_ ?_
  · have := congrArg π₀ e
    simp only [← ContinuousLinearMap.comp_apply, h₀] at this
    simpa using this
  · have := congrArg π₁ e
    simp only [← ContinuousLinearMap.comp_apply, h₁] at this
    simpa using this

/-- Without a lift the curves are the standard ones. -/
theorem range_stateCurve_zero (c : Bool × Fin 3) :
    range (stateCurve 0 c) = yGraphComponent c := by
  have hsurj : ∀ z : ℂ, ‖z‖ = 1 → z ∈ range rimPoint := fun z hz => by
    rw [range_rimPoint]; simpa using hz
  refine Subset.antisymm (range_subset_iff.2 fun t => ?_) fun p hp => ?_
  · obtain ⟨_ | _, j⟩ := c
    · obtain h := re_sq_add_im_sq (norm_rimPoint (if j = 0 then t else 1 / 4 - t))
      fin_cases j <;> simp [stateCurve, stateDisc, placed, lift, yGraphComponent] at h ⊢ <;>
        linarith
    · obtain h := re_sq_add_im_sq (norm_rimPoint t)
      fin_cases j <;> simp [stateCurve, leafPoint, placed, yGraphComponent] <;> linarith
  · obtain ⟨_ | _, j⟩ := c <;> obtain ⟨h₁, h₂⟩ := hp
    · obtain ⟨s, hs⟩ := hsurj ⟨p j / 2, p (j + 1)⟩ (by
        rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]; linarith)
      refine ⟨if j = 0 then s else 1 / 4 - s, ?_⟩
      simp only [stateCurve]
      have : rimPoint (if j = 0 then if j = 0 then s else 1 / 4 - s
          else 1 / 4 - if j = 0 then s else 1 / 4 - s) = (⟨p j / 2, p (j + 1)⟩ : ℂ) := by
        split_ifs
        exacts [hs, by rw [sub_sub_cancel]; exact hs]
      rw [this]
      ext i
      fin_cases j <;> simp at h₂ <;> fin_cases i <;>
        simp [stateDisc, placed, lift, h₂] <;> ring
    · obtain ⟨s, hs⟩ := hsurj ⟨2 * (p j - 2), 2 * p (j + 2)⟩ (by
        rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]; linarith)
      refine ⟨s, ?_⟩
      simp only [stateCurve, hs]
      ext i
      fin_cases j <;> simp at h₂ <;> fin_cases i <;> simp [leafPoint, placed, h₂]

/-- The discs lie in the handlebody. -/
theorem stateDisc_mem_domain {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) (j : Fin 3) {z : ℂ}
    (hz : ‖z‖ ≤ 1) : stateDisc h j z ∈ yGraphDomain := by
  intro k hk
  have hn := re_sq_add_im_sq_le hz
  have hl := lifted_mem hh j z.re
  fin_cases j <;> fin_cases k <;> simp [stateDisc, placed] at hk hl <;>
    nlinarith [hk.1, hl.1, hl.2, sq_nonneg z.re, sq_nonneg z.im]

/-- The leaves lie in the handlebody. -/
theorem leafPoint_mem_domain (j : Fin 3) {z : ℂ} (hz : ‖z‖ = 1) :
    leafPoint j z ∈ yGraphDomain := by
  intro k hk
  have hn := re_sq_add_im_sq hz
  fin_cases j <;> fin_cases k <;> simp [leafPoint, placed] at hk <;>
    (try obtain ⟨a, b⟩ := hk) <;> nlinarith [sq_nonneg z.re, sq_nonneg z.im]

/-- A disc meets its leaf only where it is pierced and misses the other leaves. -/
theorem stateDisc_notMem_leaf {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) {j k : Fin 3} {z w : ℂ}
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ = 1) (e : stateDisc h j z = leafPoint k w) :
    k = j ∧ z = 3 / 4 := by
  have hn := re_sq_add_im_sq_le hz
  have hm := re_sq_add_im_sq hw
  have hl := lifted_mem hh j z.re
  have hp : profile z.re ≠ 0 → |z.re| < 1 / 4 := fun hp => by
    by_contra hc
    exact hp (profile_eq_zero (not_lt.1 hc))
  have e' : ∀ i, stateDisc h j z i = leafPoint k w i := fun i => by rw [e]
  by_cases hkj : k = j
  · subst hkj
    refine ⟨rfl, ?_⟩
    have e₀ : 2 * z.re = 2 + w.re / 2 := by
      fin_cases k <;> simp [stateDisc, leafPoint, placed, Fin.forall_fin_succ] at e' <;>
        linarith [e'.1, e'.2]
    have e₁ : z.im = 0 ∧ lift h k * profile z.re = w.im / 2 := by
      fin_cases k <;> simp [stateDisc, leafPoint, placed, Fin.forall_fin_succ] at e' <;>
        tauto
    have hw1 : -1 ≤ w.re := by nlinarith [sq_nonneg (w.re + 1), sq_nonneg w.im]
    have h3 : 3 / 4 ≤ z.re := by linarith
    have hprof : profile z.re = 0 := profile_eq_zero (by rw [abs_of_nonneg] <;> linarith)
    rw [hprof, mul_zero] at e₁
    have hw2 : w.re = 1 ∨ w.re = -1 := sq_eq_one_iff.1 (by nlinarith [e₁.2])
    have hz1 : z.re ≤ 1 := by nlinarith [sq_nonneg (z.re - 1), sq_nonneg z.im]
    rcases hw2 with hw2 | hw2
    · linarith
    · refine Complex.ext ?_ ?_ <;> simp <;> linarith [e₁.1]
  · exfalso
    have a := e' 0
    have b := e' 1
    have c := e' 2
    fin_cases j <;> fin_cases k <;>
      simp [stateDisc, leafPoint, placed, lift] at hkj a b c hl
    all_goals nlinarith [sq_nonneg z.re, sq_nonneg w.im, sq_nonneg (w.re + 1),
      sq_nonneg (z.im - 1)]

/-- The disc of the next ellipse misses the other ellipses once the first one is lifted off,
that of the third meets only the next one, and the curves of the ellipses are disjoint. -/
theorem stateDisc_notMem_ring {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) {j k : Fin 3} (hkj : k ≠ j)
    {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ = 1) (e : stateDisc h j z = stateDisc h k w) :
    j ≠ 1 ∧ k = 1 ∨ (j = 1 ∧ k = 0 ∧ h ^ 2 ≤ 3 / 4) ∨ (j = 0 ∧ k = 2) := by
  have hn := re_sq_add_im_sq_le hz
  have hm := re_sq_add_im_sq hw
  have hlz := lifted_mem hh j z.re
  have hlw := lifted_mem hh k w.re
  have e' : ∀ i, stateDisc h j z i = stateDisc h k w i := fun i => by rw [e]
  have a := e' 0
  have b := e' 1
  have c := e' 2
  fin_cases j <;> fin_cases k <;> simp at hkj ⊢ <;>
    simp [stateDisc, placed, lift] at a b c hlz hlw
  · rw [a, profile_zero, mul_one] at c
    rw [a] at hm
    rw [← c]
    nlinarith [show (2 * z.re) ^ 2 = w.im ^ 2 by rw [b]]
  · rw [← a] at hm
    nlinarith [sq_nonneg z.re, show z.im ^ 2 = (2 * w.re) ^ 2 by rw [c]]
  · rw [← b] at hm
    nlinarith [sq_nonneg z.re, show z.im ^ 2 = (2 * w.re) ^ 2 by rw [a]]

/-- The six curves lie in the handlebody. -/
theorem stateCurve_mem_domain {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) (c : Bool × Fin 3) (t : ℝ) :
    stateCurve h c t ∈ yGraphDomain := by
  obtain ⟨_ | _, j⟩ := c
  · exact stateDisc_mem_domain hh j (norm_rimPoint _).le
  · exact leafPoint_mem_domain j (norm_rimPoint _)

/-- Leaves are disjoint. -/
theorem leafPoint_ne {j k : Fin 3} (hjk : j ≠ k) {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    leafPoint j z ≠ leafPoint k w := fun e => by
  have hm := re_sq_add_im_sq hz
  have hn := re_sq_add_im_sq hw
  have a := congrArg (fun v : V => v 0) e
  have b := congrArg (fun v : V => v 1) e
  have c := congrArg (fun v : V => v 2) e
  fin_cases j <;> fin_cases k <;> simp [leafPoint, placed] at hjk a b c <;>
    nlinarith [sq_nonneg (z.re + 1), sq_nonneg (w.re + 1), sq_nonneg z.im, sq_nonneg w.im]

/-- In the two end states the six curves meet nowhere. -/
theorem stateCurve_eq_imp {h : ℝ} (hh : h = 0 ∨ h = 1) {c c' : Bool × Fin 3} {s t : ℝ}
    (e : stateCurve h c s = stateCurve h c' t) : c = c' ∧ ∃ k : ℤ, t = s + k := by
  have hI : h ∈ Icc (0 : ℝ) 1 := by rcases hh with rfl | rfl <;> simp
  obtain ⟨_ | _, j⟩ := c <;> obtain ⟨_ | _, k⟩ := c' <;> simp only [stateCurve] at e
  · by_cases hjk : k = j
    · subst hjk
      refine ⟨rfl, ?_⟩
      obtain ⟨n, hn⟩ := rimPoint_eq_imp (injective_stateDisc h k e)
      split_ifs at hn
      · exact ⟨n, hn⟩
      · exact ⟨-n, by push_cast; linarith⟩
    · exfalso
      have h1 := stateDisc_notMem_ring hI hjk (norm_rimPoint _).le (norm_rimPoint _) e
      have h2 := stateDisc_notMem_ring hI (Ne.symm hjk) (norm_rimPoint _).le
          (norm_rimPoint _) e.symm
      rcases hh with rfl | rfl <;> fin_cases j <;> fin_cases k <;> simp at h1 h2 hjk ⊢
      any_goals linarith
      all_goals
        rcases congrArg (fun v : V => (v 0, v 1, v 2)) e with e'
        simp [stateDisc, placed, lift] at e'
        obtain ⟨a, b, c⟩ := e'
      · have h3 : (rimPoint (4⁻¹ - t)).re ^ 2 = 1 := by
          nlinarith [re_sq_add_im_sq (norm_rimPoint (4⁻¹ - t))]
        nlinarith [re_sq_add_im_sq (norm_rimPoint s),
          show (rimPoint s).im ^ 2 = (2 * (rimPoint (4⁻¹ - t)).re) ^ 2 by rw [b]]
      · have h3 : (rimPoint (4⁻¹ - s)).re ^ 2 = 1 := by
          nlinarith [re_sq_add_im_sq (norm_rimPoint (4⁻¹ - s))]
        nlinarith [re_sq_add_im_sq (norm_rimPoint t),
          show (rimPoint t).im ^ 2 = (2 * (rimPoint (4⁻¹ - s)).re) ^ 2 by rw [b]]
  · obtain ⟨rfl, hz⟩ := stateDisc_notMem_leaf hI (norm_rimPoint _).le (norm_rimPoint _) e
    exact absurd ((congrArg norm hz).symm.trans (norm_rimPoint _)) (by norm_num)
  · obtain ⟨rfl, hz⟩ := stateDisc_notMem_leaf hI (norm_rimPoint _).le (norm_rimPoint _) e.symm
    exact absurd ((congrArg norm hz).symm.trans (norm_rimPoint _)) (by norm_num)
  · by_cases hjk : j = k
    · subst hjk
      exact ⟨rfl, rimPoint_eq_imp (injective_leafPoint j e)⟩
    · exact absurd e (leafPoint_ne hjk (norm_rimPoint _) (norm_rimPoint _))

/-- The motion of the unit disc that carries the centre to where the leaves pierce the discs. -/
def discShift (z : ℂ) : ℂ := (z + 3 / 4) / (1 + 3 / 4 * z)

/-- The disc of an ellipse, centred where its leaf pierces it. -/
def piercedDisc (h : ℝ) (j : Fin 3) (z : ℂ) : V := stateDisc h j (discShift z)

private theorem discShift_den_ne {z : ℂ} (hz : ‖z‖ < 4 / 3) : 1 + 3 / 4 * z ≠ 0 := fun e => by
  have h := congrArg norm (eq_neg_of_add_eq_zero_right e)
  simp at h
  linarith

private theorem normSq_shift (z : ℂ) :
    Complex.normSq (1 + 3 / 4 * z) - Complex.normSq (z + 3 / 4) =
      7 / 16 * (1 - Complex.normSq z) := by
  rw [Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  norm_num
  ring

/-- The motion keeps the unit disc and its edge. -/
theorem norm_discShift {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖discShift z‖ ≤ 1 ∧ (‖discShift z‖ = 1 ↔ ‖z‖ = 1) := by
  have hd := norm_pos_iff.2 (discShift_den_ne (hz.trans_lt (by norm_num)))
  have h := normSq_shift z
  simp only [← Complex.sq_norm] at h
  rw [discShift, norm_div, div_le_one hd, div_eq_one_iff_eq hd.ne']
  refine ⟨by nlinarith [norm_nonneg (z + 3 / 4), norm_nonneg z], fun e => ?_, fun e => ?_⟩
  · rw [e] at h
    nlinarith [norm_nonneg z]
  · rw [e] at h
    nlinarith [norm_nonneg (z + 3 / 4)]

/-- The motion is injective near the unit disc. -/
theorem injOn_discShift : InjOn discShift (ball 0 (4 / 3)) := fun z hz w hw e => by
  have hz' := discShift_den_ne (mem_ball_zero_iff.1 hz)
  have hw' := discShift_den_ne (mem_ball_zero_iff.1 hw)
  rw [discShift, discShift, div_eq_div_iff hz' hw'] at e
  linear_combination (16 / 7 : ℂ) * e

/-- The motion is a local diffeomorphism near the unit disc. -/
theorem discShift_immersed {z : ℂ} (hz : ‖z‖ < 4 / 3) :
    DifferentiableAt ℝ discShift z ∧ Injective (fderiv ℝ discShift z) := by
  have hd := ((hasDerivAt_id z).add_const (3 / 4 : ℂ)).div
    (((hasDerivAt_id z).const_mul (3 / 4 : ℂ)).const_add 1) (discShift_den_ne hz)
  have h : HasFDerivAt discShift _ z := hd.hasFDerivAt.restrictScalars ℝ
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  simp only [id_eq, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_eq_zero] at hv
  refine hv.resolve_right ?_
  refine div_ne_zero ?_ (pow_ne_zero _ (discShift_den_ne hz))
  ring_nf
  norm_num

/-- The centred discs are smooth near the unit disc. -/
theorem contDiffOn_piercedDisc (h : ℝ) (j : Fin 3) :
    ContDiffOn ℝ ∞ (piercedDisc h j) (ball 0 (4 / 3)) := by
  refine (contDiff_stateDisc_apply h j).comp_contDiffOn
    (f := discShift) ?_
  rw [show discShift = fun z : ℂ => (z + 3 / 4) * (1 + 3 / 4 * z)⁻¹ from
    funext fun z => div_eq_mul_inv _ _]
  exact (contDiff_id.add contDiff_const).contDiffOn.mul
    (((contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn).inv
      fun z hz => discShift_den_ne (mem_ball_zero_iff.1 hz))

/-- The centred discs are embedded near the unit disc. -/
theorem injOn_piercedDisc (h : ℝ) (j : Fin 3) : InjOn (piercedDisc h j) (ball 0 (4 / 3)) :=
  (injective_stateDisc h j).comp_injOn injOn_discShift

/-- The centred discs are immersed near the unit disc. -/
theorem injective_fderiv_piercedDisc (h : ℝ) (j : Fin 3) {z : ℂ} (hz : ‖z‖ < 4 / 3) :
    Injective (fderiv ℝ (piercedDisc h j) z) := by
  obtain ⟨hd, hi⟩ := discShift_immersed hz
  rw [show piercedDisc h j = stateDisc h j ∘ discShift from rfl, fderiv_comp z
    ((contDiff_stateDisc_apply h j).differentiable (by simp) _)
    hd]
  exact (injective_fderiv_stateDisc h j _).comp hi

/-- A centred disc meets its leaf at the centre, and there across it. -/
theorem piercedDisc_crosses (h : ℝ) (j : Fin 3) :
    piercedDisc h j 0 = stateCurve h (true, j) (1 / 2) ∧
      ∀ v, fderiv ℝ (piercedDisc h j) 0 v ≠ deriv (stateCurve h (true, j)) (1 / 2) := by
  have h0 : discShift 0 = ((3 / 4 : ℝ) : ℂ) := by simp [discShift]
  obtain ⟨e₁, e₂⟩ := rimPoint_re_im (1 / 2)
  rw [show 2 * π * (1 / 2) = π by ring, cos_pi] at e₁
  rw [show 2 * π * (1 / 2) = π by ring, sin_pi] at e₂
  have hp : profile (3 / 4) = 0 := profile_eq_zero (by norm_num)
  refine ⟨?_, fun v e => ?_⟩
  · simp only [piercedDisc, h0, stateCurve, leafPoint, stateDisc, Complex.ofReal_re,
      Complex.ofReal_im, e₁, e₂, hp, mul_zero]
    ext i
    fin_cases j <;> fin_cases i <;> simp [placed] <;> norm_num
  let π₂ : V →L[ℝ] ℝ := EuclideanSpace.proj (j + 2)
  have hd : DifferentiableAt ℝ (piercedDisc h j) 0 :=
    ((contDiffOn_piercedDisc h j).contDiffAt
      (ball_mem_nhds _ (by norm_num))).differentiableAt (by simp)
  have hl : π₂.comp (fderiv ℝ (piercedDisc h j) 0) = 0 := by
    refine (π₂.hasFDerivAt.comp 0 hd.hasFDerivAt).unique
      ((hasFDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq ?_)
    have hc : ContinuousAt (fun z => (discShift z).re) 0 :=
      Complex.continuous_re.continuousAt.comp
        (discShift_immersed (by norm_num : ‖(0 : ℂ)‖ < 4 / 3)).1.continuousAt
    filter_upwards [hc.eventually_mem (Ioi_mem_nhds (a := (1 / 4 : ℝ))
      (show (1 / 4 : ℝ) < (discShift 0).re by rw [h0]; norm_num))] with z hz
    have hp' := profile_eq_zero (x := (discShift z).re) (hz.le.trans (le_abs_self _))
    fin_cases j <;> simp [π₂, piercedDisc, stateDisc, placed, hp']
  have hr : HasDerivAt (fun t => π₂ (stateCurve h (true, j) t)) (-π) (1 / 2) := by
    have hs : HasDerivAt (fun t : ℝ => (rimPoint t).im / 2) (-π) (1 / 2) := by
      have := ((hasDerivAt_id (1 / 2 : ℝ)).const_mul (2 * π)).sin.div_const 2
      simp only [id_eq, show 2 * π * (1 / 2) = π by ring, cos_pi] at this
      rw [show (fun t : ℝ => (rimPoint t).im / 2) = fun t => sin (2 * π * t) / 2 from
        funext fun t => by rw [(rimPoint_re_im t).2]]
      exact this.congr_deriv (by ring)
    refine hs.congr_of_eventuallyEq (.of_forall fun t => ?_)
    fin_cases j <;> simp [π₂, stateCurve, leafPoint, placed]
  have := (π₂.hasFDerivAt.comp_hasDerivAt (1 / 2)
    (((contDiff_stateCurve_apply h (true, j)).differentiable
      (by simp) (1 / 2 : ℝ)).hasDerivAt (f := stateCurve h (true, j)))).unique hr
  rw [← e] at this
  exact pi_ne_zero (neg_eq_zero.1 (this.symm.trans (DFunLike.congr_fun hl v)))

/-- The curves are immersed. -/
theorem deriv_stateCurve_ne_zero (h : ℝ) (c : Bool × Fin 3) (t : ℝ) :
    deriv (stateCurve h c) t ≠ 0 := by
  have hrim : ∀ u, (2 * π : ℝ) • (rimPoint u * Complex.I) ≠ 0 := fun u e => by
    have := congrArg norm e
    simp [norm_rimPoint, pi_ne_zero] at this
  obtain ⟨_ | _, j⟩ := c
  · have hD := ((contDiff_stateDisc_apply h j).differentiable
      (by simp) (rimPoint (if j = 0 then t else 1 / 4 - t))).hasFDerivAt
    intro e
    by_cases hj : j = 0
    · simp only [hj, if_true] at hD e
      have hd := hD.comp_hasDerivAt t (deriv_rimPoint t)
      rw [show stateCurve h (false, 0) = stateDisc h 0 ∘ rimPoint from funext fun u => by
        simp [stateCurve], hd.deriv] at e
      exact hrim t (injective_fderiv_stateDisc h 0 _ (e.trans (map_zero _).symm))
    · simp only [hj, if_false] at hD
      have hd := hD.comp_hasDerivAt t
        ((deriv_rimPoint _).scomp t ((hasDerivAt_id t).const_sub (1 / 4 : ℝ)))
      rw [show stateCurve h (false, j) = stateDisc h j ∘ rimPoint ∘ fun u => 1 / 4 - u from
        funext fun u => by simp [stateCurve, hj]] at e
      rw [show deriv (stateDisc h j ∘ rimPoint ∘ fun u => 1 / 4 - u) t = _ from hd.deriv] at e
      exact hrim _ (neg_eq_zero.1 (by
        simpa using injective_fderiv_stateDisc h j _ (e.trans (map_zero _).symm)))
  · intro e
    obtain ⟨e₁, e₂⟩ := rimPoint_re_im t
    have hl : ∀ i : Fin 3, HasDerivAt (fun u => stateCurve h (true, j) u i) 0 t := fun i => by
      have := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
        (((contDiff_stateCurve_apply h (true, j)).differentiable
          (by simp) t).hasDerivAt (f := stateCurve h (true, j)))
      rw [e, map_zero] at this
      exact this
    have hc : HasDerivAt (fun u : ℝ => 2 + (rimPoint u).re / 2)
        (-sin (2 * π * t) * (2 * π) / 2) t := by
      have := (((hasDerivAt_id t).const_mul (2 * π)).cos.div_const 2).const_add 2
      simpa [← (rimPoint_re_im _).1] using this
    have hs : HasDerivAt (fun u : ℝ => (rimPoint u).im / 2) (cos (2 * π * t) * (2 * π) / 2) t := by
      have := ((hasDerivAt_id t).const_mul (2 * π)).sin.div_const 2
      simpa [← (rimPoint_re_im _).2] using this
    have h₁ := (hc.congr_of_eventuallyEq (.of_forall fun u => by
      fin_cases j <;> simp [stateCurve, leafPoint, placed])).unique (hl j)
    have h₂ := (hs.congr_of_eventuallyEq (.of_forall fun u => by
      fin_cases j <;> simp [stateCurve, leafPoint, placed])).unique (hl (j + 2))
    have h3 := sin_sq_add_cos_sq (2 * π * t)
    simp [pi_ne_zero] at h₁ h₂
    simp [h₁, h₂] at h3

end Canon.YGraphModel

end
