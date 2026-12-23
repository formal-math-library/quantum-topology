import Canon.Lemmas.RefinedNotions.StateContinuation.Pieces
import Canon.Lemmas.RefinedNotions.StateContinuation.StateIntegrand
import Canon.Lemmas.RefinedNotions.StateContinuation.StateSlice

/-!
# Continuation of partition values to reachable angles

Let angles be given that need not be positive.  They are reachable if for each choice of one angle
of every tetrahedron some gauge transformation makes the chosen angles positive.  Then the partition
values of a closed rigid triangulation continue analytically from all shapes to these angles, to one
function of the angles.

## Main definitions

* `OrderedTriangulation.IsReachable`

## Main results

* `OrderedTriangulation.exists_valueFunction`
-/

noncomputable section

open Complex Filter MeasureTheory Topology Finset RefinedNotions.StateContinuation
open scoped Real

namespace QuantumTeichmuller.OrderedTriangulation

variable {X : OrderedTriangulation} {b : ℂ} {Q M : ℝ}

/-- For each choice of one angle of every tetrahedron, a gauge transformation makes the chosen
angles positive. -/
def IsReachable (X : OrderedTriangulation) (a : X.Tet → Fin 3 → ℝ) : Prop :=
  (∀ t, ∑ j, a t j = π) ∧ ∀ q : X.Tet → Fin 3, ∃ g : X.Edge → ℝ,
    (∀ d, ¬ X.IsInternalEdge d → g d = 0) ∧
      ∀ t, 0 < a t (q t) + π * X.cyclicDiff t (X.pairSum g t) (q t)

variable (X) in
/-- The angles `a` after the gauge transformation by `g`. -/
def gaugedAngle (a : X.Tet → Fin 3 → ℝ) (g : X.Edge → ℝ) (t : X.Tet) (j : Fin 3) : ℝ :=
  a t j + π * X.cyclicDiff t (X.pairSum g t) j

/-- Reachable angles for which the parameters after the gauge transformations stay in a square. -/
def IsReachableWithin (X : OrderedTriangulation) (Q M : ℝ) (a : X.Tet → Fin 3 → ℝ) : Prop :=
  ∀ q : X.Tet → Fin 3, ∃ g : X.Edge → ℝ, (∀ d, ¬ X.IsInternalEdge d → g d = 0) ∧
    ∀ t, angleParameter Q (gaugedAngle X a g t) ∈ region Q M (q t)

/-- A gauge transformation does not change the sum of the angles. -/
theorem sum_gaugedAngle (a : X.Tet → Fin 3 → ℝ) (g : X.Edge → ℝ) (t : X.Tet) :
    ∑ j, gaugedAngle X a g t j = ∑ j, a t j := by
  simp only [gaugedAngle, cyclicDiff, Fin.sum_univ_three]
  rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) - 1 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) - 1 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) - 1 = 1 from rfl]
  ring

/-- Gauge transformations along a segment. -/
theorem gaugedAngle_segment (a a' : X.Tet → Fin 3 → ℝ) (g g' : X.Edge → ℝ) (s : ℝ) (t : X.Tet) :
    gaugedAngle X (a + s • (a' - a)) (g + s • (g' - g)) t =
      gaugedAngle X a g t + s • (gaugedAngle X a' g' t - gaugedAngle X a g t) := by
  funext j
  have h : ∀ k, X.pairSum (g + s • (g' - g)) t k =
      X.pairSum g t k + s * (X.pairSum g' t k - X.pairSum g t k) := fun k => by
    simp only [pairSum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by split_ifs <;> simp
  simp only [gaugedAngle, cyclicDiff, h, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- Reachable angles are reachable within all large squares. -/
theorem IsReachable.exists_within {a : X.Tet → Fin 3 → ℝ} (ha : X.IsReachable a) (hQ : 0 < Q) :
    ∃ M₀, ∀ M, M₀ ≤ M → X.IsReachableWithin Q M a := by
  choose g hg hpos using ha.2
  obtain ⟨B, hB⟩ := (Set.finite_range fun z : (X.Tet → Fin 3) × X.Tet =>
    |(angleParameter Q (gaugedAngle X a (g z.1) z.2)).1| +
      |(angleParameter Q (gaugedAngle X a (g z.1) z.2)).2|).bddAbove
  refine ⟨B + 1, fun M hM q => ⟨g q, hg q, fun t => ⟨edgeRate_angleParameter hQ ?_ (hpos q t), ?_⟩⟩⟩
  · rw [sum_gaugedAngle, ha.1]
  · have h := hB ⟨(q, t), rfl⟩
    simp only at h
    constructor <;> linarith [abs_nonneg (angleParameter Q (gaugedAngle X a (g q) t)).1,
      abs_nonneg (angleParameter Q (gaugedAngle X a (g q) t)).2]

/-- Near a segment between angles that are reachable within a square, all angles on the line are. -/
theorem IsReachableWithin.eventually {a a' : X.Tet → Fin 3 → ℝ} (ha : X.IsReachableWithin Q M a)
    (ha' : X.IsReachableWithin Q M a') {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᶠ s in 𝓝 s, X.IsReachableWithin Q M (a + s • (a' - a)) := by
  refine eventually_all.2 fun q => ?_
  obtain ⟨g, hg, h⟩ := ha q
  obtain ⟨g', hg', h'⟩ := ha' q
  let P : ℝ → X.Tet → ℝ × ℝ := fun s t =>
    angleParameter Q (gaugedAngle X (a + s • (a' - a)) (g + s • (g' - g)) t)
  have hP : ∀ s t, P s t = angleParameter Q (gaugedAngle X a g t) +
      s • (angleParameter Q (gaugedAngle X a' g' t) - angleParameter Q (gaugedAngle X a g t)) :=
    fun s t => by
      simp only [P, gaugedAngle_segment, angleParameter, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq]
      constructor <;> ring
  have hev : ∀ᶠ s in 𝓝 s, ∀ t, P s t ∈ region Q M (q t) := eventually_all.2 fun t => by
    refine ContinuousAt.eventually_mem ?_ ((isOpen_region Q M (q t)).mem_nhds ?_)
    · simp only [hP]
      fun_prop
    · rw [hP]
      exact (convex_region Q M (q t)).add_smul_sub_mem (h t) (h' t) hs
  filter_upwards [hev] with s hs
  exact ⟨g + s • (g' - g), fun d hd => by simp [hg d hd, hg' d hd], hs⟩

/-- The parameters of a shape lie in the regions of all three pieces. -/
theorem Shape.angleParameter_mem (γ : X.Shape) (hQ : 0 < Q) (hM : π * Q + Q ≤ M) (t : X.Tet)
    (j : Fin 3) : angleParameter Q (γ.angle t) ∈ region Q M j := by
  have hπ := Real.pi_pos
  have h1 := γ.sum_angle t
  have h2 := γ.angle_pos t
  refine ⟨edgeRate_angleParameter hQ h1 (h2 j), ?_⟩
  rw [Fin.sum_univ_three] at h1
  simp only [angleParameter]
  rw [abs_of_pos (mul_pos hQ (h2 2)), abs_of_pos (mul_pos (by positivity) (h2 0))]
  have h3 : Q / (2 * π) * γ.angle t 0 < Q := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [h2 1, h2 2]
  constructor <;> nlinarith [h2 0, h2 1, mul_pos hπ hQ]

/-- The angles of a shape are reachable. -/
theorem Shape.isReachableWithin (γ : X.Shape) (hQ : 0 < Q) (hM : π * Q + Q ≤ M) :
    X.IsReachableWithin Q M γ.angle := fun q => ⟨0, fun _ _ => rfl, fun t => by
  have h : gaugedAngle X γ.angle 0 t = γ.angle t := funext fun j => by
    simp [gaugedAngle, cyclicDiff, pairSum]
  rw [h]
  exact γ.angleParameter_mem hQ hM t (q t)⟩

/-- The continuation to the angles that are reachable within a square. -/
theorem exists_valueFunction_within (hX : X.IsRigid) (hc : X.IsClosed) (hQ : 0 < Q)
    (hb : b + b⁻¹ = (Q : ℂ)) (hM : π * Q + Q ≤ M) :
    ∃ F : (X.Tet → Fin 3 → ℝ) → ℂ, (∀ γ : X.Shape, γ.HasPartitionValue b (F γ.angle)) ∧
      ∀ a a', X.IsReachableWithin Q M a → X.IsReachableWithin Q M a' →
        AnalyticOnNhd ℝ (fun s : ℝ => F (a + s • (a' - a))) (Set.Icc 0 1) := by
  obtain ⟨R, e, c, he, heV, heR, hval⟩ := exists_stateSlice hX hc
  have hsign : ∀ t, ((X.sign t : ℤ) : ℝ) * ((X.sign t : ℤ) : ℝ) = 1 := fun t => by
    rcases Int.units_eq_one_or (X.sign t) with h | h <;> simp [h]
  obtain ⟨f, hf, hsum⟩ := exists_dilogarithm_pieces hQ hb
    (R := M) (by nlinarith [mul_pos Real.pi_pos hQ])
  let β : R →ₗ[ℝ] R →ₗ[ℝ] ℝ := X.phaseForm.compl₁₂ e.toLinearMap e.toLinearMap
  let u : X.Tet → R →ₗ[ℝ] ℝ := fun t => shearForm X t ∘ₗ e.toLinearMap
  let p : (X.Tet → Fin 3 → ℝ) → X.Tet → ℝ := fun a t => (angleParameter Q (a t)).1
  let h : (X.Tet → Fin 3 → ℝ) → X.Tet → ℝ := fun a t =>
    ((X.sign t : ℤ) : ℝ) * (angleParameter Q (a t)).2
  let D : X.Tet → Fin 3 → Set (ℝ × ℝ) := fun t j => signedRegion (X.sign t) (region Q M j)
  have hmem : ∀ (a : Fin 3 → ℝ) (t : X.Tet) (j : Fin 3), angleParameter Q a ∈ region Q M j →
      ((angleParameter Q a).1, ((X.sign t : ℤ) : ℝ) * (angleParameter Q a).2) ∈ D t j :=
    fun a t j h1 => by
    simp only [D, signedRegion, Set.mem_preimage]
    rwa [← mul_assoc, hsign, one_mul]
  obtain ⟨W, hWf, hW⟩ := exists_continuation (Measure.addHaar : Measure R) β (u := u) (D := D)
    (fun r hr => he r (funext hr)) (fun t j => (hf j).signedFactor (X.sign t))
    (fun t j => convex_signedRegion _ (convex_region Q M j))
  refine ⟨fun a => c * (exp ((anglePhase X Q a : ℝ) * I) * W (p a) (h a)), fun γ => ?_,
    fun a a' ha ha' s hs => ?_⟩
  · have h1 := hWf (fun t => signedFactor (X.sign t) (dilogarithmFactor b Q)) (p γ.angle)
      (h γ.angle) (fun t j => hmem _ t j (γ.angleParameter_mem hQ hM t j))
      fun t x => signedFactor_eq_sum _ (d := (p γ.angle t, h γ.angle t)) (fun x => by
        have h0 := (γ.angleParameter_mem hQ hM t 0).1
        have h1 := (γ.angleParameter_mem hQ hM t 1).1
        have h2 := (γ.angleParameter_mem hQ hM t 2).1
        have h3 := (abs_lt.1 (γ.angleParameter_mem hQ hM t 0).2.2).2
        simp only [edgeRate, Matrix.cons_val] at h0 h1 h2 h3
        simp only [h]
        rw [← mul_assoc, hsign, one_mul]
        refine hsum _ ?_ ?_ ?_ <;> rw [add_im, ofReal_im, zero_add, mul_I_im, ofReal_re]
        · exact h0
        · nlinarith [Real.pi_gt_three]
        · exact h3.le) x
    have h3 := hval b Q hQ hb γ
    simp only [integrand_eq_phaseIntegrand hQ hb γ (E := R) e] at h3
    rw [integral_const_mul] at h3
    beta_reduce
    rw [h1]
    exact h3
  · have hmov : ∀ a, X.IsReachableWithin Q M a → IsMovable (E := R) β u D (p a) (h a) :=
      fun a ha q => by
      obtain ⟨g, hg, hgd⟩ := ha q
      have hsilent : ∀ n ∈ X.silentSpace, ∀ v, X.phaseForm v n = 0 := fun n hn v => by
        rw [phaseForm_apply, (mem_silentSpace.1 hn).2.1]
        simp
      obtain ⟨ρ, hρ⟩ := heR (gaugeShift Q g) (faceForms_gaugeShift Q _) fun n hn => by
        have h1 := phaseForm_gaugeShift_add hg Q (mem_silentSpace.1 hn).1
        rw [(mem_silentSpace.1 hn).2.1, hsilent n hn, add_zero] at h1
        simpa using h1.symm
      refine ⟨ρ, fun t => π * Q * X.cyclicDiff t (X.pairSum g t) 2, fun r => ?_, fun t => ?_⟩
      · refine (phaseForm_gaugeShift_add hg Q (heV r).1).trans ?_
        have h1 := hsilent _ hρ (e r)
        have h2 := (heV r).2 _ hρ
        rw [map_sub, sub_eq_zero] at h1
        rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h2
        rw [h1, h2]
        rfl
      · have h1 : u t ρ = X.shearVar (gaugeShift Q g) t := by
          have h2 := congrFun (mem_silentSpace.1 hρ).2.1 t
          simp only [shearVar, Pi.sub_apply, Pi.zero_apply] at h2
          change e ρ (X.face t 3) - e ρ (X.face t 2) = _
          rw [shearVar]
          linarith
        convert hmem _ t (q t) (hgd t) using 1
        rw [h1, shearVar_gaugeShift]
        simp only [p, h, angleParameter, gaugedAngle, Prod.mk.injEq]
        constructor
        · ring
        · field_simp
    have h1 : AnalyticAt ℝ (fun s : ℝ => anglePhase X Q (a + s • (a' - a))) s := by
      simp only [anglePhase, weightPhase, div_eq_mul_inv, Pi.add_apply, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul]
      fun_prop
    have h2 : AnalyticAt ℝ (fun s : ℝ => ((anglePhase X Q (a + s • (a' - a)) : ℝ) : ℂ)) s :=
      (ofRealCLM.analyticAt _).comp h1
    have h3 : AnalyticAt ℝ (fun s : ℝ => exp ((anglePhase X Q (a + s • (a' - a)) : ℝ) * I)) s :=
      (analyticAt_cexp.restrictScalars).comp_of_eq (h2.mul analyticAt_const) rfl
    refine analyticAt_const.mul (h3.mul ?_)
    have hp : ∀ s : ℝ, p (a + s • (a' - a)) = fun t => p a t + s * (p a' t - p a t) := fun s => by
      funext t
      simp only [p, angleParameter, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    have hh : ∀ s : ℝ, h (a + s • (a' - a)) = fun t => h a t + s * (h a' t - h a t) := fun s => by
      funext t
      simp only [h, angleParameter, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    simp only [hp, hh]
    exact hW _ _ _ _ (hmov a ha) (hmov a' ha') s hs

/-- **Continuation to reachable angles.**  The partition values of a closed rigid triangulation are
the values of a function that is analytic along all segments between reachable angles. -/
theorem exists_valueFunction (hX : X.IsRigid) (hc : X.IsClosed) (hQ : 0 < Q)
    (hb : b + b⁻¹ = (Q : ℂ)) :
    ∃ F : (X.Tet → Fin 3 → ℝ) → ℂ, (∀ γ : X.Shape, γ.HasPartitionValue b (F γ.angle)) ∧
      ∀ a a', X.IsReachable a → X.IsReachable a' →
        AnalyticOnNhd ℝ (fun s : ℝ => F (a + s • (a' - a))) (Set.Icc 0 1) := by
  classical
  choose! F hF hFa using fun M (hM : π * Q + Q ≤ M) => exists_valueFunction_within hX hc hQ hb hM
  let α : X.Shape := ⟨fun _ _ => π / 3, fun _ _ => by positivity, fun _ => by simp; ring⟩
  -- the functions for two squares agree
  have huniq : ∀ M M' a, π * Q + Q ≤ M → π * Q + Q ≤ M' → (∀ t, ∑ j, a t j = π) →
      X.IsReachableWithin Q M a → X.IsReachableWithin Q M' a → F M a = F M' a :=
    fun M M' a hM hM' hsum ha ha' => by
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t j, 0 < (α.angle + s • (a - α.angle)) t j :=
      eventually_all.2 fun t => eventually_all.2 fun j => by
        have h2 : ContinuousAt (fun s : ℝ => (α.angle + s • (a - α.angle)) t j) 0 := by
          simp only [Pi.add_apply, Pi.smul_apply]
          fun_prop
        exact h2.eventually_const_lt (by simpa using α.angle_pos t j)
    have h2 := (hFa M hM _ _ (α.isReachableWithin hQ hM) ha).eqOn_of_preconnected_of_eventuallyEq
      (hFa M' hM' _ _ (α.isReachableWithin hQ hM') ha') isPreconnected_Icc
      (Set.left_mem_Icc.2 zero_le_one) (h1.mono fun s hs => by
        let γ : X.Shape := ⟨α.angle + s • (a - α.angle), hs, fun t => by
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sum_add_distrib,
            ← mul_sum, sum_sub_distrib, hsum, α.sum_angle]
          ring⟩
        exact tendsto_nhds_unique (hF M hM γ).2.2.2.1 (hF M' hM' γ).2.2.2.1)
      (Set.right_mem_Icc.2 zero_le_one)
    simpa using h2
  have hex : ∀ M a, π * Q + Q ≤ M → (∀ t, ∑ j, a t j = π) → X.IsReachableWithin Q M a →
      (if H : ∃ M, π * Q + Q ≤ M ∧ X.IsReachableWithin Q M a then F H.choose a else 0) = F M a :=
    fun M a hM hsum ha => by
    have H : ∃ M, π * Q + Q ≤ M ∧ X.IsReachableWithin Q M a := ⟨M, hM, ha⟩
    rw [dif_pos H]
    exact huniq _ _ _ H.choose_spec.1 hM hsum H.choose_spec.2 ha
  refine ⟨fun a => if H : ∃ M, π * Q + Q ≤ M ∧ X.IsReachableWithin Q M a then F H.choose a else 0,
    fun γ => ?_, fun a a' ha ha' s hs => ?_⟩
  · beta_reduce
    rw [hex _ _ le_rfl γ.sum_angle (γ.isReachableWithin hQ le_rfl)]
    exact hF _ le_rfl γ
  · obtain ⟨M₀, h0⟩ := ha.exists_within hQ
    obtain ⟨M₁, h1⟩ := ha'.exists_within hQ
    set M := max (π * Q + Q) (max M₀ M₁)
    have hM : π * Q + Q ≤ M := le_max_left _ _
    have h0' := h0 M ((le_max_left _ _).trans (le_max_right _ _))
    have h1' := h1 M ((le_max_right _ _).trans (le_max_right _ _))
    refine (hFa M hM a a' h0' h1' s hs).congr ?_
    filter_upwards [h0'.eventually h1' hs] with s' hs'
    refine (hex M _ hM (fun t => ?_) hs').symm
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sum_add_distrib,
      ← mul_sum, sum_sub_distrib, ha.1, ha'.1]
    ring

end QuantumTeichmuller.OrderedTriangulation

end
