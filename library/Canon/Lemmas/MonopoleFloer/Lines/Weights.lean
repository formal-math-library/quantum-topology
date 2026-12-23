/-
The weights between the equations on a cylinder over data with hills.
-/
import Canon.Lemmas.MonopoleFloer.Lines.HillEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Fields
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.WeightedEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.NeckRates

/-!
# Weights on cylinders between data with hills

On a cylinder over a datum with a hill the perturbation may have a weight which is one far out.  Its
monopoles have bounded energy, so the rate grows at most by a constant along the cylinder.  If the
rate is bounded at the allowed pairs at the incoming end, it is bounded at the outgoing end, and so
the limits there are allowed if enough pairs are.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_keeps_of_weight`: **the monopoles on these
  cylinders have allowed limits.**
-/

open scoped Manifold ContDiff Topology
open Filter Manifold MeasureTheory MonopoleFloer Set

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {D : SliceDatum} {c : D.Slice → Fin 3 → ℝ}

namespace SliceDatum

/-- **Rates along a cylinder with a weight.** -/
private theorem exists_rate_le_of_weight {β : ℝ → ℝ} {r : ℝ}
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    (hc : IsTame D.isLocalFrameOn D.field fun _ => (c, 0)) (hβ : ContDiff ℝ ∞ β)
    (hβ1 : ∀ t, β t ∈ Icc 0 1) (hβr : ∀ t, r < |t| → β t = 1) (C : ℝ) :
    ∃ M, ∀ L, ∀ᶠ q in nearHills D.isLocalFrameOn D.field (D.perturbation - fun _ => (c, 0)),
      ∀ l ∈ Icc (0 : ℝ) 1, ∀ v, D.spinc.pairs.IsSmooth v →
        D.neck.SolvesOn (fun t => (fun _ => (c, 0)) + (1 - l + l * β t) • q) univ v →
        let f t := perturbedValue D.isLocalFrameOn D.field ((fun _ => (c, 0)) + q)
          (D.neck.slice v t)
        (∀ᶠ t in atBot, f t ≤ C ∧ (D.neck.slice v t).2 ≠ 0 ∧
          rate D.isLocalFrameOn D.field 0 (blowUp D.frame (D.neck.slice v t)) ≤ L) →
        (∀ᶠ t in atTop, -C ≤ f t) → ∀ t, (D.neck.slice v t).2 ≠ 0 ∧
          rate D.isLocalFrameOn D.field 0 (blowUp D.frame (D.neck.slice v t)) ≤ L + M := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  set κ : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice := fun _ => (c, 0)
  have hq : IsTame D.isLocalFrameOn D.field (D.perturbation - κ) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ]
    exact isTame_add hu hu0 D.isTame (hc.smul (-1))
  -- the change of the weight
  have h1 : HasCompactSupport (deriv β) :=
    HasCompactSupport.intro (isCompact_Icc (a := -r) (b := r)) fun t ht => by
      have h2 : r < |t| := lt_of_not_ge fun h => ht (abs_le.1 h)
      have h3 : β =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [continuous_abs.continuousAt.eventually_const_lt h2] with s hs using hβr s hs
      rw [h3.deriv_eq, deriv_const]
  have h2 : Continuous (deriv β) := hβ.continuous_deriv (by simp)
  obtain ⟨b, hb⟩ := h2.bounded_above_of_compact_support h1
  have h3 : Integrable fun t => |deriv β t| := (h2.integrable_of_hasCompactSupport h1).abs
  have h4 (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) (t : ℝ) :
      |deriv (fun t => 1 - l + l * β t) t| ≤ |deriv β t| := by
    rw [((((hβ.differentiable (by simp)) t).hasDerivAt.const_mul l).const_add (1 - l)).deriv,
      abs_mul, abs_of_nonneg hl.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hl.2
  -- the energy
  obtain ⟨B, hB⟩ := exists_isLinearlyBounded (lp (fun _ : ℕ => ℝ) 1) hq
  obtain ⟨C₁, hC₁, hE⟩ := D.neck.exists_perturbedValue_add_le hc B b
  -- the rates
  obtain ⟨M, hM⟩ := SpincBundle.Neck.exists_rate_le_add_of_weight (N := D.neck) hc hq
    (fun x hx => by
      have h5 : κ + (D.perturbation - κ) = D.perturbation := add_sub_cancel _ _
      exact h5.symm ▸ ha.1 x (h5 ▸ hx)) (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi / 2))
    (β := fun z => 1 - Real.sin z.1 ^ 2 + Real.sin z.1 ^ 2 * β z.2) (by
      have h5 : ContDiff ℝ ∞ fun z : ℝ × ℝ => Real.sin z.1 ^ 2 :=
        (Real.contDiff_sin.comp contDiff_fst).pow 2
      exact (contDiff_const.sub h5).add (h5.mul (hβ.comp contDiff_snd))) (fun z => by
        have h5 := Real.sin_sq_le_one z.1
        have h6 := hβ1 z.2
        constructor <;> nlinarith [sq_nonneg (Real.sin z.1), h6.1, h6.2,
          mul_nonneg (sq_nonneg (Real.sin z.1)) h6.1,
          mul_nonneg (sq_nonneg (Real.sin z.1)) (sub_nonneg.2 h6.2)]) (r + 1)
    (C₁ * (2 * C + C₁ * ∫ t, |deriv β t|))
  refine ⟨M, fun L => ?_⟩
  have h5 : ∀ᶠ q in nearHills D.isLocalFrameOn D.field (D.perturbation - κ),
      IsTame D.isLocalFrameOn D.field q ∧ IsLinearlyBounded D.frame B q :=
    eventually_nearHills_iff.2 fun Q k ε δ q' h => (hB Q k ε δ q' h).mono fun n hn =>
      ⟨(h.isTameFamily hu hu0 hq).2 n, hn⟩
  filter_upwards [hM L, h5] with q h6 ⟨h7, h8⟩ l hl v hv hsol f hf hf' t
  obtain ⟨s, hs, hsl⟩ : ∃ s ∈ Icc 0 (Real.pi / 2), Real.sin s ^ 2 = l :=
    ⟨Real.arcsin √l, ⟨Real.arcsin_nonneg.2 (Real.sqrt_nonneg l), Real.arcsin_le_pi_div_two _⟩, by
      rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg l]) (Real.sqrt_le_one.2 hl.2),
        Real.sq_sqrt hl.1]⟩
  obtain ⟨a₁, ha₁⟩ := eventually_atBot.1 hf
  obtain ⟨b₁, hb₁⟩ := eventually_atTop.1 hf'
  obtain ⟨a, haa, har, hat⟩ : ∃ a, a + 4 ≤ a₁ ∧ a < -|r| ∧ a + 4 ≤ t :=
    ⟨min a₁ (min (-|r|) t) - 4, by linarith [min_le_left a₁ (min (-|r|) t)], by
      linarith [(min_le_right a₁ (min (-|r|) t)).trans (min_le_left _ _)], by
      linarith [(min_le_right a₁ (min (-|r|) t)).trans (min_le_right _ _)]⟩
  obtain ⟨b', hbb, hbr, hbt⟩ : ∃ b, b₁ ≤ b ∧ |r| < b ∧ t + 4 ≤ b :=
    ⟨max b₁ (max (|r| + 1) (t + 4)), le_max_left _ _, by
      linarith [(le_max_left (|r| + 1) (t + 4)).trans (le_max_right b₁ _)],
      (le_max_right _ _).trans (le_max_right b₁ _)⟩
  have hr0 := le_abs_self r
  have hw (τ : ℝ) (hτ : r < |τ|) : 1 - l + l * β τ = 1 := by
    rw [hβr τ hτ]
    ring
  let F (τ : ℝ) := perturbedValue D.isLocalFrameOn D.field (κ + (1 - l + l * β τ) • q)
    (D.neck.slice v τ)
  have h9 (τ : ℝ) (hτ : r < |τ|) : F τ = f τ := by
    simp only [F, f, hw τ hτ, one_smul]
  let e := ∫ τ in a..b', fieldNorm D.frame 0 (gradient D.isLocalFrameOn D.field
    (κ + (1 - l + l * β τ) • q) (D.neck.slice v τ)) ^ 2
  have h10 : F b' + C₁⁻¹ * e ≤ F a + C₁ * ∫ τ in a..b', |deriv (fun t => 1 - l + l * β t) τ| :=
    hE q h7 h8 (fun t => 1 - l + l * β t) (contDiff_const.add (contDiff_const.mul hβ))
      (fun t => by
        have h10 := hβ1 t
        constructor <;> nlinarith [hl.1, hl.2, h10.1, h10.2, mul_nonneg hl.1 h10.1,
          mul_nonneg hl.1 (sub_nonneg.2 h10.2)])
      (fun t => (h4 l hl t).trans (hb t)) v a b' hv (by linarith) (subset_univ _)
        (hsol.mono (subset_univ _))
  rw [h9 a (by rw [abs_of_neg (by linarith [abs_nonneg r])]; linarith),
    h9 b' (by rw [abs_of_pos (by linarith [abs_nonneg r])]; linarith)] at h10
  have h11 : ∫ τ in a..b', |deriv (fun t => 1 - l + l * β t) τ| ≤ ∫ t, |deriv β t| := by
    have hab : a ≤ b' := by linarith
    refine (intervalIntegral.integral_mono_on hab ?_ h3.intervalIntegrable
      fun τ _ => h4 l hl τ).trans ?_
    · exact ((contDiff_const.add (contDiff_const.mul hβ)).continuous_deriv
        (by simp)).abs.intervalIntegrable _ _
    · rw [intervalIntegral.integral_of_le hab]
      exact setIntegral_le_integral h3 (ae_of_all _ fun t => abs_nonneg _)
  have h12 : e ≤ C₁ * (2 * C + C₁ * ∫ t, |deriv β t|) := by
    refine (inv_mul_le_iff₀ hC₁).1 ?_
    have h14 := (ha₁ a (by linarith)).1
    have h15 := hb₁ b' hbb
    have h16 := mul_le_mul_of_nonneg_left h11 hC₁.le
    linarith
  exact h6 s hs v a b' 1 one_pos (subset_univ _) hv (by
    simp only [hsl]
    exact hsol.mono (subset_univ _)) (fun τ _ hτ => by
      simp only [hsl]
      exact hw τ (by linarith)) (by
        simp only [hsl]
        exact h12) (a + 4) t le_rfl hat hbt (ha₁ _ haa).2.1 (ha₁ _ haa).2.2

end SliceDatum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

namespace SpincBundle.Cobordism.IsCylinder

variable {T : MetricFrame I M 4} {S : SpincBundle T}
  {W : S.Cobordism (fun _ : Unit => D) fun _ : Unit => D}
  {j : Unit → OpenPartialHomeomorph (ℝ × D.Slice) M} (hW : W.IsCylinder j)
  (hc : IsTame D.isLocalFrameOn D.field fun _ => (c, 0)) {w : ℝ → ℝ} {v : M → PairSpace}
include hW

/-- The perturbation with a weight on the slices. -/
private theorem equation_term (t : ℝ) (y : D.Slice) : (hW.equation hc w).term v (j () (t, y)) =
    D.pathEquiv (0, fun _ => (c, 0) + w t • (D.perturbation (D.neck.slice (v ∘ j ()) t) - (c, 0)))
      (0, y) := by
  have hp := hW.mem_source () (t, y)
  set F := D.pathLinear.toLinearMap ∘ₗ LinearMap.inr ℝ (ℝ → D.Slice → ℝ) _
  refine (congrArg₂ (· + ·) ((hW.neck ()).term_perturb_map D.isTame w v hp)
    ((hW.neck ()).term_perturb_map hc (fun t => 1 - w t) v hp)).trans ?_
  have h3 : D.pathEquiv (0, fun _ => (c, 0) + w t •
      (D.perturbation (D.neck.slice (v ∘ j ()) t) - (c, 0))) (0, y) = F ((fun _ => (c, 0)) +
        w t • ((fun s => D.perturbation (D.neck.slice (v ∘ j ()) s)) - fun _ => (c, 0))) (t, y) :=
    D.pathEquiv_congr rfl rfl
  rw [h3, map_add, map_smul, map_sub]
  show w t • F (fun s => D.perturbation (D.neck.slice (v ∘ j ()) s)) (t, y) +
    (1 - w t) • F (fun _ => (c, 0)) (t, y) = F (fun _ => (c, 0)) (t, y) + w t • (F (fun s =>
      D.perturbation (D.neck.slice (v ∘ j ()) s)) (t, y) - F (fun _ => (c, 0)) (t, y))
  module

variable [BoundarylessManifold I M]

/-- Monopoles on a cylinder with a weight as pairs on the product. -/
private theorem solvesOn_neck (hv : S.pairs.IsSmooth v)
    (h : (S.problem (hW.equation hc w)).IsSolution ((), v)) :
    D.neck.SolvesOn (fun t => (fun _ => (c, 0)) + w t • (D.perturbation - fun _ => (c, 0))) univ
      (v ∘ j ()) := fun t _ y =>
  have h1 : D.spinc.equation (v ∘ j ()) (t, y) = S.theory.equation 1 v (j () (t, y)) :=
    (SpincBundle.equation_comp (hW.isIdentification_plus ()) (hW.mem_source () (t, y))
      (hv.isDiffAt _)).trans (S.theory_equation_eq hv (.of_forall fun _ => rfl)).symm
  (congrArg₂ (· + ·) h1 (hW.equation_term hc t y).symm).trans
    (congrFun h.equation_eq_zero (j () (t, y)))

end SpincBundle.Cobordism.IsCylinder

variable [BoundarylessManifold I M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]

/-- **Weights on cylinders between data with hills.**  The monopoles on a cylinder over a datum with
a hill have allowed limits for all weights between the constant one and `β`, if enough pairs are
allowed at the outgoing end. -/
theorem SliceDatum.exists_keeps_of_weight (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    (hc : IsTame D.isLocalFrameOn D.field fun _ => (c, 0)) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hβ1 : ∀ t, β t ∈ Icc 0 1) {r : ℝ} (hβr : ∀ t, r < |t| → β t = 1) :
    ∃ K : ℝ → ℝ, ∀ L, ∃ R, ∀ {k : ℝ → ℝ} {C C' : ℝ}, IsHillProfile k C C' → R ≤ C →
      ∀ {p σ} (P : D.Push p σ k), ∀ᶠ n in atTop,
        ∀ {R₀ L₂ : ℝ} {A A₂ : Set (P.datum n).BlownUpClass} (h : P.IsClosedRange R₀ L A)
          (h₂ : P.IsClosedRange (K L) L₂ A₂) (hA : A ⊆ A₂) (d : (P.datum n).OrientationData)
          {T : MetricFrame I M 4} {S : SpincBundle T}
          {W : S.Continuation (h.counted d) (h.counted d)} {j} (hW : W.IsCylinder j),
          ∀ l ∈ Icc (0 : ℝ) 1, (W.enlarge (h.enlargement h₂ hA d)).Keeps univ
            (hW.equation hc fun t => 1 - l + l * β t) := by
  obtain ⟨C, hC⟩ := Push.exists_keeps_of_hasRate (I := I) (M := M) hf hf
  obtain ⟨M₀, hM⟩ := exists_rate_le_of_weight ha hc hβ hβ1 hβr C
  choose R hR using fun L => hC (L + C + M₀)
  refine ⟨R, fun L => ⟨R L, fun {k K K'} hk hRK p σ P => ?_⟩⟩
  have hP := P.tendsToPerturbation hk
  have hP' : TendsToPerturbation P.family k (D.perturbation - fun _ => (c, 0)) P.small P.radius
      fun n => (P.datum n).perturbation - fun _ => (c, 0) :=
    ⟨hP.contDiff, hP.eq_zero, hP.tendsto_parameter, hP.pos, hP.tendsto_radius, fun n => by
      rw [hP.eq_add]
      abel⟩
  filter_upwards [hR L hk hRK P P, hP'.tendsto_nearHills.eventually (hM (L + C))] with n h1 h2 R₀ L₂
    A A₂ h h₂ hA d T S W j hW l hl
  obtain ⟨r₀, hr₀, hs⟩ := hW.exists_slice_eq
  set e' := SpincBundle.Ends.toEnd (W.enlarge (h.enlargement h₂ hA d)) (.inr ())
  refine h1 (a := |r| + |r₀|) h h₂ d d (W.enlarge (h.enlargement h₂ hA d)) (fun _ _ => rfl)
    (fun v t y ht => ?_) fun v hv hsol hvr => ?_
  · have ht0 : 0 < t := (add_nonneg (abs_nonneg r) (abs_nonneg r₀)).trans_lt ht
    have h3 : 1 - l + l * β (t + r₀) = 1 := by
      rw [hβr _ (lt_of_lt_of_le ?_ (le_abs_self _))]
      · ring
      · linarith [le_abs_self r, neg_abs_le r₀]
    have h4 := hW.equation_term hc (w := fun t => 1 - l + l * β t) (v := v) (t + r₀) y
    rw [h3, one_smul, add_sub_cancel] at h4
    refine (congrArg _ ((hr₀ () (t, y)).2 ht0)).trans (h4.trans (Eq.trans ?_
      (e'.toNeck.term_one_map v ((e'.mem_times t).2 (ht0.trans_eq (one_mul t).symm)) y).symm))
    exact congrArg (fun x => D.pathEquiv (0, fun _ => (P.datum n).perturbation x) (0, y))
      ((hs () v t).2 ht0).2.symm
  · set e := SpincBundle.Ends.toEnd (W.enlarge (h.enlargement h₂ hA d)) (.inl ())
    have h3 (t : ℝ) (ht : 0 < -(t + r₀)) : e.slice v (e.sign * -(t + r₀)) =
        D.neck.slice (v ∘ j ()) t := by
      have h4 := ((hs () v (t + r₀)).1 (neg_pos.1 ht)).2
      rw [add_sub_cancel_right] at h4
      exact (congrArg (e.slice v) ((neg_one_mul _).trans (neg_neg _))).trans h4
    have h4 (t : ℝ) (ht : 0 < t - r₀) : e'.slice v (e'.sign * (t - r₀)) =
        D.neck.slice (v ∘ j ()) t := by
      have h4 := ((hs () v (t - r₀)).2 ht).2
      rw [sub_add_cancel] at h4
      exact (congrArg (e'.slice v) (one_mul _)).trans h4
    have h5 : Tendsto (fun t => -(t + r₀)) atBot atTop :=
      tendsto_neg_atBot_atTop.comp (tendsto_atBot_add_const_right _ r₀ tendsto_id)
    have h6 : Tendsto (fun t => t - r₀) atTop atTop :=
      tendsto_atTop_add_const_right _ (-r₀) tendsto_id
    have h7 := h2 l hl (v ∘ j ()) (hW.isSmooth_iff.1 hv ())
      (hW.solvesOn_neck hc hv hsol)
    rw [add_sub_cancel] at h7
    have h8 := h7 (by
      filter_upwards [h5.eventually hvr, h5.eventually (eventually_gt_atTop 0)]
        with t ⟨⟨h8, h9⟩, h10, _⟩ ht
      rw [← h3 t ht]
      exact ⟨h10, h8, h9⟩) (by
      filter_upwards [h6.eventually hvr, h6.eventually (eventually_gt_atTop 0)]
        with t ⟨_, _, h8⟩ ht
      rw [← h4 t ht]
      exact h8)
    filter_upwards [eventually_gt_atTop 0] with t ht
    have h9 := h8 (t + r₀)
    rw [← h4 (t + r₀) (by linarith), add_sub_cancel_right] at h9
    exact h9

end FurtherProofs.MonopoleKnot
