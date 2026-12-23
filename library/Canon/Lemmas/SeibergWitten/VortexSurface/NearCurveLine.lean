/-
Near solutions for moving one-forms follow curves.
-/
import Canon.Lemmas.MonopoleFloer.Levels.RigidValue
import Canon.Lemmas.MonopoleFloer.Lines.ClusteredData
import Canon.Lemmas.MonopoleFloer.Lines.NearFollowing
import Canon.Lemmas.SeibergWitten.VortexSurface.CurvatureMeans
import Canon.Lemmas.SeibergWitten.VortexSurface.NearLineEnergy
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallChange

/-!
# Solutions near a moving one-form

A rigid solution for a moving one-form follows a curve. We consider the solutions for small changes
of the equations whose flux is near that of the rigid solution. They follow curves, too, and their
energy is bounded.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_followsCurves_smallChange`
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Topology Uniformity

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- Some intervals of length one cover a long interval, so an interval that meets none of them is on
one side. -/
private theorem exists_forall_lt_or_lt {T : ℝ} (hT : 0 ≤ T) : ∃ (N : ℕ) (s : Fin N → ℝ), ∀ a b,
    a ≤ b → (∀ i, s i + 1 < a ∨ b < s i) → b < -T ∨ T < a := by
  refine ⟨⌊2 * T⌋₊ + 1, fun i => i - T, fun a b hab h => ?_⟩
  by_contra! H
  have h1 : 0 ≤ max a (-T) + T := by linarith [le_max_right a (-T)]
  have h2 : max a (-T) ≤ T := max_le H.2 (by linarith)
  have h3 : max a (-T) ≤ b := max_le hab H.1
  have h4 := Nat.floor_le h1
  have h5 := Nat.lt_floor_add_one (max a (-T) + T)
  rcases h ⟨⌊max a (-T) + T⌋₊, Nat.lt_succ_of_le (Nat.floor_le_floor (by linarith))⟩ with h | h
  · linarith [le_max_left a (-T), show (⌊max a (-T) + T⌋₊ : ℝ) - T + 1 < a from h]
  · linarith [show b < (⌊max a (-T) + T⌋₊ : ℝ) - T from h]

variable {D : SliceDatum}

section Ends

variable {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)}
  {h a ε E : ℝ} {u : D.Slice → Fin 3 → ℝ} (hD : D.perturbation = fun _ => (u, 0)) (h0 : 0 < h)
include hD h0

/-- The levels of the monopoles for perturbations near a one-form. -/
private theorem IsClusterLabelling.eventually_le_value {ζ : D.Slice → Fin 3 → ℝ} {b : ℝ}
    (hl : D.IsClusterLabelling lab (fun _ => ζ) h (fun _ => b) a ε E) (hε : ε < 1)
    {q : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice} (hq : D.TendsToForm q ζ) :
    ∀ᶠ n in atTop, ∀ (hq : IsTame D.isLocalFrameOn D.field (q n)) {x k},
      IsStationary D.isLocalFrameOn D.field (q n) x → (D.perturb hq).HasDegree x k →
        -2 ≤ h * ((D.perturb (hl.isTame 0)).value x k + 1 / 20) + b ∧ ∀ m, x ∈ lab m →
          h * ((D.perturb (hl.isTame 0)).value x k - 1 / 20) + b ≤ A m.label + 1 := by
  obtain ⟨C, hC, hC'⟩ := exists_forall_abs_functional_sub_le D (fieldNorm D.frame 0 (ζ, 0))
  set δ : ℝ := min 1 (1 / (20 * (C + 1)))
  have hδ : 0 < δ := by positivity
  filter_upwards [hl.eventually_isLevelled hD (t := 0) (by simp) hq hε one_pos,
    TendsToForm.eventually_isSmallChange (D := D.perturb (hl.isTame 0)) hq rfl hδ]
    with n h1 h2 hqn x k hx hk
  obtain ⟨c, hc, h3⟩ := h2.exists_fieldNorm_sub_le
  have h4 := (hC' (hl.isTame 0) rfl le_rfl δ ⟨hδ.le, min_le_left _ _⟩ x hx.smooth).2 (q n) hqn
    fun x hx => (h3 x hx).trans (mul_le_mul_of_nonneg_right hc.le (by positivity))
  rw [hx.gradient_eq_zero, fieldNorm_zero_right] at h4
  have h5 : δ * (20 * (C + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have h6 : |(D.perturb hqn).value x k - (D.perturb (hl.isTame 0)).value x k| ≤ 1 / 20 := by
    simp only [value, Int.cast_zero, mul_zero, add_zero, add_sub_add_right_eq_sub] at h4 ⊢
    linarith
  have h7 := abs_le.1 h6
  refine ⟨((h1 hqn).neg_two_le hx hk).trans ?_, fun m hm => ?_⟩
  · exact add_le_add_left (mul_le_mul_of_nonneg_left (by linarith) h0.le) _
  · have h8 := (abs_le.1 ((h1 hqn).abs_sub_le hx hk hm)).2
    have h9 := mul_le_mul_of_nonneg_left (show (D.perturb (hl.isTame 0)).value x k - 1 / 20 ≤
      (D.perturb hqn).value x k by linarith) h0.le
    linarith

variable {κ Q : Type*} {l : Fin 2 → GradedLabel A} {ρ : κ → Weight}
  {η : κ → D.Slice → Fin 3 → ℝ} {x : Fin 2 → κ → ℝ} {c : Q → ℝ → κ → ℝ}
  {V : Set ((κ → ℝ) × (κ → ℝ))} {J : Finset κ} {r R E₀ C v α v' : ℝ} {ξ₁ : D.Slice → Fin 3 → ℝ}
  {k : κ} {q : Q} (L : D.CurveLine lab l ρ η x c V J r R E₀ h a ε E C v α v' ξ₁ k q)

/-- The drop of the functional for near perturbations, compared with that for the rigid solution. -/
private theorem CurveLine.eventually_drop_sub_drop_le
    (hξ₁ : D.IsCurveEnd lab l ρ η x c V h a ε E v v' ξ₁) (hl : A (l 1).label < A (l 0).label)
    (hla : A (l 0).label ≤ a) (hε : ε ≤ 1 / 2) {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (Q : TameFamily D.isLocalFrameOn D.field H) {e : ℕ → H × H}
    (he : Tendsto e atTop (𝓝 0)) : ∀ᶠ n in atTop, ∀ {c c' : D.Change},
      (∀ y, c.perturbation y =
        (exactForm D.isLocalFrameOn (L.primitive (-L.time)), 0) + Q.map (e n).1 y) →
      (∀ y, c'.perturbation y = (exactForm D.isLocalFrameOn ξ₁, 0) + Q.map (e n).2 y) →
      ∀ {x' y' m k k'}, IsStationary D.isLocalFrameOn D.field c.perturbation x' →
        IsStationary D.isLocalFrameOn D.field c'.perturbation y' → c.datum.HasDegree x' k →
        c'.datum.HasDegree y' k' → k' ≤ k → m ≤ l 0 → x' ∈ lab m →
          L.isRigidLine.drop x' y' - L.isRigidLine.drop L.left L.right ≤
            (a + 4) / h + 2 * Real.pi ^ 2 + 1 / 10 := by
  obtain ⟨b, hb⟩ := L.isCurveEnd.exists_isClusterLabelling
  obtain ⟨b', hb'⟩ := hξ₁.exists_isClusterLabelling
  have hrest := L.nonneg
  have hx := L.isRigidLine.isNondegenerate_left.1
  have hy := L.isRigidLine.isNondegenerate_right.1
  -- the forms at the ends
  have hζ : exactForm D.isLocalFrameOn (L.primitive (-(L.time + 22))) =
      exactForm D.isLocalFrameOn (L.primitive (-L.time)) :=
    congrArg _ (L.eq_left (by linarith))
  have hζ' : exactForm D.isLocalFrameOn (L.primitive (L.time + 22)) =
      exactForm D.isLocalFrameOn ξ₁ := congrArg _ (L.eq_right (by linarith))
  have hfun {ζ ζ' : D.Slice → Fin 3 → ℝ} (h1 : IsTame D.isLocalFrameOn D.field fun _ => (ζ, 0))
      (h2 : IsTame D.isLocalFrameOn D.field fun _ => (ζ', 0)) (h : ζ = ζ') :
      (D.perturb h1).functional = (D.perturb h2).functional := by
    subst h
    rfl
  -- the degrees of the ends of the rigid solution
  obtain ⟨k₀, hk₀⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := D) hx.smooth)
  obtain ⟨k₁, hk₁⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := D) hy.smooth)
  have hk : k₀ - k₁ = 1 := by
    rw [HasDegree.sub_eq_flow (D := D) hk₀ hk₁ hx.smooth hy.smooth,
      ← flow_eq_of_const hD (L.isRigidLine.isTame 0) hx.smooth hy.smooth]
    exact L.isRigidLine.flow_eq
  obtain rfl : k₀ = k₁ + 1 := by omega
  have hx₀ : IsStationary D.isLocalFrameOn D.field
      (fun _ => (exactForm D.isLocalFrameOn (L.primitive (-L.time)), 0)) L.left :=
    hζ ▸ hx.toIsStationary
  have hy₀ : IsStationary D.isLocalFrameOn D.field
      (fun _ => (exactForm D.isLocalFrameOn ξ₁, 0)) L.right := hζ' ▸ hy.toIsStationary
  have h1 := (abs_le.1 (hb.abs_level_sub_le (t := 0) (by simp) hx₀
    (zeroPart_mem_symmOps (D := D) hx.smooth) (by simp) hk₀ L.isOnlyPair_left.mem)).1
  have h2 := (abs_le.1 (hb'.abs_level_sub_le (t := 0) (by simp) hy₀
    (zeroPart_mem_symmOps (D := D) hy.smooth) (by simp) hk₁ L.isOnlyPair_right.mem)).2
  filter_upwards [hb.eventually_le_value hD h0 (by linarith) (q := fun n y =>
      (exactForm D.isLocalFrameOn (L.primitive (-L.time)), 0) + Q.map (e n).1 y)
      ⟨H, _, _, ‹_›, Q, _, he.fst_nhds, fun _ _ => rfl⟩,
    hb'.eventually_le_value hD h0 (by linarith) (q := fun n y =>
      (exactForm D.isLocalFrameOn ξ₁, 0) + Q.map (e n).2 y)
      ⟨H, _, _, ‹_›, Q, _, he.snd_nhds, fun _ _ => rfl⟩]
    with n h3 h4 ⟨p, hp, S, hS⟩ ⟨p', hp', S', hS'⟩ hc hc' x' y' m k k' hx' hy' hk hk' hkk hm hxm
  obtain rfl : p = _ := funext hc
  obtain rfl : p' = _ := funext hc'
  have h5 := (h3 hp hx' hk).2 m hxm
  have h6 := (h4 hp' hy' hk').1
  have h7 : A m.label ≤ A (l 0).label := by
    rcases hm with rfl | hm
    exacts [le_rfl, hm.1.le]
  simp only [IsRigidLine.drop, hfun _ (hb.isTame 0) hζ, hfun _ (hb'.isTame 0) hζ']
  simp only [value] at h1 h2 h5 h6
  set F := (D.perturb (hb.isTame 0)).functional
  set F' := (D.perturb (hb'.isTame 0)).functional
  push_cast at h1
  have h8 : F x' - F' y' - (F L.left - F' L.right) + 2 * Real.pi ^ 2 * (k - k') -
      2 * Real.pi ^ 2 - 1 / 10 ≤ (a + 4) / h := by
    rw [le_div_iff₀ h0]
    linarith
  have h9 : (0 : ℝ) ≤ 2 * Real.pi ^ 2 * (k - k') :=
    mul_nonneg (by positivity) (sub_nonneg.2 (mod_cast hkk))
  linarith

end Ends

/-- **Near solutions follow the curves**, and they have bounded energy. -/
theorem exists_forall_followsCurves_smallChange {κ Q : Type*} {x : Fin 2 → κ → ℝ}
    (hx : x 0 ≠ x 1) {c : Q → ℝ → κ → ℝ}
    (hc : ∀ q, Tendsto (c q) atBot (𝓝 (x 0)) ∧ Tendsto (c q) atTop (𝓝 (x 1)))
    {W : Set ((κ → ℝ) × (κ → ℝ))} (hW : W ∈ 𝓤 (κ → ℝ)) : ∃ V₀ ∈ 𝓤 (κ → ℝ), ∀ V ⊆ V₀,
      ∀ {D : SliceDatum} {u : D.Slice → Fin 3 → ℝ}, D.perturbation = (fun _ => (u, 0)) →
      ∀ {Λ : Type*} {A : Λ → ℝ}
      {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {l : Fin 2 → GradedLabel A}
      {ρ : κ → Weight} {η : κ → D.Slice → Fin 3 → ℝ} {J : Finset κ}
      {r R E₀ h a ε E C v α v' : ℝ} {ξ₁ : D.Slice → Fin 3 → ℝ} {k : κ} {q : Q},
      A (l 1).label < A (l 0).label → (l 0).degree = (l 1).degree + 1 → A (l 0).label ≤ a →
      (∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η j)) → 0 < h → ε ≤ 1 / 2 → 0 < R →
      5 * (E₀ + (a + 5) / h + R + 20) + 2 ≤ E → D.IsCurveEnd lab l ρ η x c V h a ε E v v' ξ₁ →
      ∀ (L : D.CurveLine lab l ρ η x c V J r R E₀ h a ε E C v α v' ξ₁ k q) {H : Type}
        [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
        (Q : TameFamily D.isLocalFrameOn D.field H) {e : ℕ → H × H}, Tendsto e atTop (𝓝 0) →
      ∀ {θ : ℕ → ℝ → D.Slice → Fin 3 → ℝ},
        (∀ n, IsSmoothFunctionFamily (θ n) ∧ ∀ t, L.time + 22 ≤ |t| → θ n t = 0) →
        TendsToPath D.frame univ (fun n t => (θ n t, 0)) 0 →
      ∀ {β : ℕ → ℝ}, Tendsto β atTop (𝓝 0) → ∀ᶠ n in atTop,
        let p := smallChange Q (fun t => exactForm D.isLocalFrameOn (L.primitive t)) (θ n)
          (L.time + 22) (e n)
        let B z := (D.velocityFlux L.primitive z - D.velocityFlux L.primitive L.path) ^ 2 - R ^ 2 -
          β n
        D.FollowsCurves lab l (D.curvatureMeans ρ η) x c W B E p ∧ ∀ {c c' : D.Change},
          (∀ y, c.perturbation y =
            (exactForm D.isLocalFrameOn (L.primitive (-L.time)), 0) + Q.map (e n).1 y) →
          (∀ y, c'.perturbation y = (exactForm D.isLocalFrameOn ξ₁, 0) + Q.map (e n).2 y) →
          ∀ {z x' y' m k k'}, IsFlowOn D.isLocalFrameOn D.field p univ z →
            TendsToField D.frame atBot z x' → TendsToField D.frame atTop z y' →
            IsStationary D.isLocalFrameOn D.field c.perturbation x' →
            IsStationary D.isLocalFrameOn D.field c'.perturbation y' → c.datum.HasDegree x' k →
            c'.datum.HasDegree y' k' → k' ≤ k → m ≤ l 0 → x' ∈ lab m → B z ≤ 0 → ∀ a b, a ≤ b →
              ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 ≤ E := by
  obtain ⟨V₀, hV₀, H⟩ := exists_forall_followsCurves hx hc hW
  refine ⟨V₀, hV₀, fun V hV D u hD Λ A lab l ρ η J r R E₀ h a ε E C v α v' ξ₁ k q hA hdeg hla hη h0
    hε hR hE hξ₁ L H' _ _ _ Q e he θ hθ hθ0 β hβ => ?_⟩
  have hS := L.nonneg
  have hL := L.isRigidLine
  obtain ⟨b, hb⟩ := L.isCurveEnd.exists_isClusterLabelling
  have hα := L.isSmooth.deriv
  have hα0 (t : ℝ) (ht : L.time + 22 ≤ |t|) :
      (fun y => deriv (fun t => L.primitive t y) t) = 0 := by
    rcases le_abs.1 ht with ht | ht
    · have h1 : L.primitive =ᶠ[𝓝 t] fun _ => ξ₁ :=
        (eventually_gt_nhds (show L.time < t by linarith)).mono fun s hs => L.eq_right hs.le
      exact funext fun y => (h1.fun_comp (· y)).deriv_eq.trans (deriv_const t _)
    · have h1 : L.primitive =ᶠ[𝓝 t] fun _ => L.primitive (-L.time) :=
        (eventually_lt_nhds (show t < -L.time by linarith)).mono fun s hs => L.eq_left hs.le
      exact funext fun y => (h1.fun_comp (· y)).deriv_eq.trans (deriv_const t _)
  have hB : D.IsPathCondition fun z =>
      (D.velocityFlux L.primitive z - D.velocityFlux L.primitive L.path) ^ 2 - R ^ 2 :=
    fun y y₀ g h1 h2 h3 =>
      (((isPathCondition_curvatureFlux hα hα0 y y₀ g h1 h2 h3).sub_const _).pow 2).sub_const _
  have hend {ξ : D.Slice → Fin 3 → ℝ} (hξ : D.IsCurveEnd lab l ρ η x c V h a ε E v v' ξ) :
      IsTame D.isLocalFrameOn D.field (exactPerturbation D.isLocalFrameOn ξ) ∧
        KeepsLabels D.isLocalFrameOn D.field lab
          (fun _ : Unit => exactPerturbation D.isLocalFrameOn ξ) (fun _ => 1) 0 0 E ∧
        D.FollowsCurves lab l (D.curvatureMeans ρ η) x c V₀ (fun _ => -1) E
          fun _ => exactPerturbation D.isLocalFrameOn ξ := by
    obtain ⟨b, hb⟩ := hξ.exists_isClusterLabelling
    exact ⟨hb.isTame 0, hb.keepsLabels (t := 0) (by simp) _ _, hξ.followsCurves.mono hV⟩
  have h1 := H hb.isLabelling (l := l)
    (lt_of_le_of_ne (.inr ⟨hA, by omega⟩) fun h => hA.ne (by rw [h])) (fun m h1 h2 => by
      rcases h1 with h1 | h1
      · exact .inr h1.symm
      rcases h2 with h2 | h2
      · exact .inl h2
      · omega) (fun j => isPathCondition_curvatureMeans (hη j)) hB
    (w := fun t => exactForm D.isLocalFrameOn (L.primitive t)) hL.contMDiff_form (S := L.time)
    (N := 0) (fun σ hσ => by
      rcases hσ with rfl | rfl
      · simp only [neg_one_mul]
        exact ⟨fun t ht => congrArg _ (L.eq_left (by linarith)), hend L.isCurveEnd⟩
      · simp only [one_mul, L.eq_right le_rfl]
        exact ⟨fun t ht => congrArg _ (L.eq_right ht), hend hξ₁⟩)
    (L.followsCurves.mono hV) (hL.isTameFamily_smallChange Q he (fun n => (hθ n).1)
      (fun n => (hθ n).2) hθ0)
    (fun t y hy => tendsto_smallChange Q he (fun n => (hθ n).1) hθ0 t hy)
    ⟨L.time + 23, fun σ hσ n t ht => by
      rcases hσ with rfl | rfl
      · exact (hL.smallChange_eq_left Q (hθ n).2 (by linarith)).trans
          (hL.smallChange_eq_left Q (hθ n).2 (by linarith)).symm
      · exact (hL.smallChange_eq_right Q (hθ n).2 (by linarith)).trans
          (hL.smallChange_eq_right Q (hθ n).2 (by linarith)).symm⟩ hβ
  -- the energy
  obtain ⟨N, s, hs⟩ := exists_forall_lt_or_lt (T := L.time + 23) (by linarith)
  obtain ⟨δ, hδ, hδ'⟩ := hL.exists_forall_integral_sq_le hα hα0 (fun t y k =>
    (SeibergWitten.LargeField.deriv_frameCurl L.isSmooth k t y).trans (congrArg
      (fun f => frameCurl D.isLocalFrameOn f k y) (funext₂ fun i y =>
        (hasDerivAt_pi.1 (L.isSmooth.differentiableAt y t).hasDerivAt i).deriv))) (K := E₀)
    (fun a b hab => by
      have h2 := MonopoleFloer.isSmoothFamily_timeDeriv hL.isMovingLine.smooth 1
      refine le_trans (intervalIntegral.integral_mono_on hab ((contDiff_fieldInner D.isLocalFrameOn
        h2 h2).continuous.intervalIntegrable _ _) ((MonopoleFloer.continuous_fieldNorm_sq
          D.isLocalFrameOn h2 0).intervalIntegrable _ _) fun t _ => ?_) (L.integral_le a b hab)
      have h3 := isSmoothField_slice h2 t
      exact (le_abs_self _).trans ((abs_fieldInner_le D.isLocalFrameOn h3 h3).trans_eq
        (sq _).symm)) N
  have h2 : ∀ᶠ n in atTop, ∀ t x, IsSmoothField x → fieldNorm D.frame 0
      (smallChange Q (fun t => exactForm D.isLocalFrameOn (L.primitive t)) (θ n) (L.time + 22) (e n)
        t x - (exactForm D.isLocalFrameOn (L.primitive t), 0)) ≤
          δ * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) + 1) := by
    obtain ⟨C, hC, hC'⟩ := exists_fieldNorm_smallChange_sub_le Q
    have hθs (n : ℕ) : IsSmoothFamily fun t => ((θ n t, 0) : MonopoleFloer.Field D.Slice) :=
      ⟨(hθ n).1, contMDiff_const⟩
    have h2 := he.norm.const_mul C
    rw [norm_zero, mul_zero] at h2
    filter_upwards [h2.eventually_le_const (half_pos hδ), hθ0.eventually_fieldNorm_le
      D.isLocalFrameOn hθs ⟨contMDiff_const, contMDiff_const⟩ (mem_univ (-(L.time + 22)))
        (mem_univ (L.time + 22)) (by linarith) 0 (half_pos hδ)] with n h2 h3 t x hx
    have h4 : fieldNorm D.frame 0 ((θ n t, 0) : MonopoleFloer.Field D.Slice) ≤ δ / 2 := by
      rcases le_total (L.time + 22) |t| with ht | ht
      · rw [(hθ n).2 t ht]
        exact (fieldNorm_zero_right 0).trans_le (half_pos hδ).le
      · simpa using h3 t (abs_le.1 ht)
    have h5 : 0 ≤ √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) := Real.sqrt_nonneg _
    refine (hC' (isSmoothField_slice (hθs n) t) hx).trans ?_
    nlinarith
  filter_upwards [h1, h2, L.eventually_drop_sub_drop_le hD h0 hξ₁ hA hla hε Q he,
    hβ.eventually_le_const one_pos] with n h1 h2 h3 h4
  refine ⟨h1, fun {c c'} hc hc' z x' y' m k k' hz hzx hzy hx' hy' hk hk' hkk hm hxm hBz t t' ht =>
    (hδ' h2 ⟨s, fun a b hab h => ?_⟩ hz hzx hzy t t' ht).trans ?_⟩
  · rcases hs a b hab h with h | h
    · exact ⟨_, ((D.perturb (hL.isTame _)).change Q (e n).1).isTame, fun t ht =>
        ⟨hL.smallChange_eq_left Q (hθ n).2 (by linarith [ht.2]),
          (hL.eq_left (by linarith [ht.2])).trans (hL.eq_left (by linarith)).symm⟩⟩
    · exact ⟨_, ((D.perturb (hL.isTame _)).change Q (e n).2).isTame, fun t ht =>
        ⟨hL.smallChange_eq_right Q (hθ n).2 (by linarith [ht.1]),
          (hL.eq_right (by linarith [ht.1])).trans (hL.eq_right (by linarith)).symm⟩⟩
  · have h5 := h3 hc hc' hx' hy' hk hk' hkk hm hxm
    have h6 : D.velocityFlux L.primitive z - D.velocityFlux L.primitive L.path ≤ R + 1 := by
      refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
      nlinarith
    have h7 : Real.pi ^ 2 < 987 / 100 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
    have h8 : (a + 4) / h ≤ (a + 5) / h := div_le_div_of_nonneg_right (by linarith) h0.le
    simp only [velocityFlux] at h6
    linarith

end FurtherProofs.MonopoleKnot.SliceDatum
