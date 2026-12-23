/-
The index of operators over a cylinder between the limits of two monopoles.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ConstantPerturbation
import Canon.Lemmas.MonopoleFloer.Signs.LimitSigns
import Canon.Lemmas.MonopoleFloer.Signs.MovingTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointIndex
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SlicePaths
import Canon.Lemmas.SeibergWitten.VortexSurface.LineClock
import Canon.Lemmas.SeibergWitten.VortexSurface.PathIndex

/-!
# The index between the limits of two monopoles

The operators over a cylinder between the limits of two monopoles for one-forms have the difference
of the degrees of the monopoles as their index.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsLimitAt.exists_index_eq`: **the index**, for the
  adjoints of the opposite operators.
-/

open Filter Manifold MeasureTheory MonopoleFloer Real SeibergWitten.VortexSurface Set
open ContinuousLinearMap (adjoint)
open scoped BoundedContinuousFunction ContDiff Manifold Topology
open private exists_isFredholm_path from Canon.Lemmas.SeibergWitten.VortexSurface.PathIndex

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {c c' x y : MonopoleFloer.Field D.Slice} {k k' : ℤ}

/-- Two pairs are joined by a path which is constant far out. -/
private theorem exists_path (hx : IsSmoothField x) (hy : IsSmoothField y) :
    ∃ z : ℝ → MonopoleFloer.Field D.Slice, IsSmoothFamily z ∧ (∀ t ≤ -1, z t = x) ∧
      ∀ t ≥ 1, z t = y := by
  have h1 (x : MonopoleFloer.Field D.Slice) (hx : IsSmoothField x) :
      IsSmoothFamily fun _ : ℝ => x := ⟨hx.1.comp contMDiff_snd, hx.2.comp contMDiff_snd⟩
  refine ⟨fun t => x + smoothTransition t • (y - x), isSmoothFamily_add (h1 x hx)
    (isSmoothFamily_smul (h1 _ (isSmoothField_sub hy hx)) smoothTransition.contDiff),
      fun t ht => ?_, fun t ht => ?_⟩
  · simp [smoothTransition.zero_of_nonpos (by linarith : t ≤ 0)]
  · simp [smoothTransition.one_of_one_le ht]

/-- The family of perturbations without parameters. -/
private def noFamily (D : SliceDatum) : TameFamily D.isLocalFrameOn D.field Unit where
  map := 0
  isTame _ := D.unperturbed.isTame
  exists_pathNormNat_le k z _ := ⟨0, fun ε => by
    have h1 (j : ℕ) (t : ℝ) : timeDeriv j (fun _ : ℝ => (0 : MonopoleFloer.Field D.Slice)) t = 0 :=
      Prod.ext (funext fun _ => by simp [timeDeriv]) (funext fun _ => by simp [timeDeriv])
    have h2 (j : ℕ) := fieldNorm_zero_field D.isLocalFrameOn j
    simp [pathNormNat, h1, h2]⟩

/-- Paths which are constant far out converge. -/
private theorem tendsToField_of_eventually_eq {l : Filter ℝ} {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsSmoothFamily z) (hx : IsSmoothField x) (h : ∀ᶠ t in l, z t = x) :
    TendsToField D.frame l z x :=
  (tendsToField_iff D.isLocalFrameOn (isSmoothField_slice hz) hx).2 fun k =>
    tendsto_const_nhds.congr' <| h.mono fun t ht => by
      simp only [ht, sub_self, fieldNorm_zero_field D.isLocalFrameOn]

/-- **The index of operators between the limits of two monopoles** is the difference of their
degrees. -/
private theorem exists_index_line_eq (hq : IsTame D.isLocalFrameOn D.field fun _ => c)
    (hq' : IsTame D.isLocalFrameOn D.field fun _ => c') (hx : (D.perturb hq).IsNondegenerate x)
    (hy : (D.perturb hq').IsNondegenerate y) (hk : (D.perturb hq).HasDegree x k)
    (hk' : (D.perturb hq').HasDegree y k') :
    ∃ b : ℝ →ᵇ D.ZeroTerm, Tendsto b atBot (𝓝 ((D.perturb hq).limitTerm hx.1.smooth)) ∧
      Tendsto b atTop (𝓝 ((D.perturb hq').limitTerm hy.1.smooth)) ∧ (D.line b).IsFredholm ∧
        (D.line b).toLinearMap.index = k - k' := by
  obtain ⟨z, hz, h₀, h₁⟩ := exists_path hx.1.smooth hy.1.smooth
  obtain ⟨hm, hF, hi⟩ := exists_isFredholm_path hq hq' hx hy hk hk' hz h₀ h₁
  have hzx := tendsToField_of_eventually_eq hz hx.1.smooth (eventually_le_atBot (-1) |>.mono h₀)
  have hzy := tendsToField_of_eventually_eq hz hy.1.smooth (eventually_ge_atTop 1 |>.mono h₁)
  have hu := D.isField_pathEquiv hz hzx hzy
  obtain ⟨b, hb⟩ := exists_forall_isPairTerm D.noFamily (ε := fun _ => ()) continuous_const
    tendsto_const_nhds tendsto_const_nhds hz hzx hzy
  have hs := isSmoothField_slice hz
  have h2 {c : MonopoleFloer.Field D.Slice} (hq : IsTame D.isLocalFrameOn D.field fun _ => c)
      {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) :
      D.IsPairTerm (D.noFamily.map ()) x ((D.perturb hq).limitTerm hx) :=
    (isPairTerm_limitTerm (D := D.perturb hq) hx).congr (D.noFamily.isTame ()).smooth fun _ _ =>
      (fieldDerivative_const_succ _ _ _).trans (fieldDerivative_const_succ _ _ _).symm
  refine ⟨b, tendsto_of_isPairTerm_map D.noFamily tendsto_const_nhds
    ((tendsToField_iff D.isLocalFrameOn hs hx.1.smooth).1 hzx 2) hb (h2 hq _),
    tendsto_of_isPairTerm_map D.noFamily tendsto_const_nhds
    ((tendsToField_iff D.isLocalFrameOn hs hy.1.smooth).1 hzy 2) hb (h2 hq' _), ?_⟩
  let P : D.spinc.Family Unit := D.unperturbed.family Unit
  have hP (v : ℝ × D.Slice → PairSpace) : P.term () v = D.pathEquiv (0, fun _ => 0) :=
    D.unperturbed.family_term () v
  have hB : P.IsTermDeriv () (D.pathEquiv (0, z)) 0 := fun J w _ => by
    filter_upwards [Lp.coeFn_zero PairSpace 2 D.metric.cylinder.volume] with q hq
    simp only [hP]
    rw [zero_apply, hq]
    exact hasDerivAt_const _ _
  obtain ⟨L, hL⟩ := SpincBundle.Family.exists_isLinearization (C := fun _ _ => ())
    (D.spinc.theory.isCondition_of_contDiff contDiff_const) hu hB
  obtain ⟨β, hβ, -, h3⟩ := SpincBundle.exists_isEquationDeriv_eq (G := P.metric ()) hu
    isCompact_empty fun _ _ => rfl
  have h4 := h3.isFredholm_index_eq hu isCompact_empty (fun _ _ => rfl) (fun _ => Matrix.PosDef.one)
    hm (MetricBundle.isLowerTerm_of_isCompactOperator isCompactOperator_zero) (by rwa [add_zero])
  rw [add_zero, add_zero] at h4
  have h5 : D.line b = _ := ContinuousLinearMap.ext fun J =>
    (fst_linearization_eq_line (fun _ => (D.noFamily.isTame ()).smooth) hb rfl (a := 0)
      (fun v _ => (hP v).trans (congrArg (fun a => D.pathEquiv (0, fun _ => a)) (add_zero 0).symm))
      hu (fun κ _ => (congrArg IsSmoothFamily (funext fun t =>
        fieldDerivative_const_succ _ _ _)).mpr ⟨contMDiff_const, contMDiff_const⟩) hL J).symm.trans
        ((SpincBundle.Family.fst_linearization_apply hL hu h3 hB J).trans (add_zero _))
  rw [h5]
  exact ⟨h4.1, h4.2.trans hi⟩

/-- Operators over the cylinder and the adjoints of the opposite ones. -/
private theorem exists_index_eq_of_line {β : D.ZeroTerm}
    (hβ : (D.line (.const ℝ β)).IsInvertible) {b : ℝ →ᵇ D.ZeroTerm} {β₀ β₁ : D.ZeroTerm}
    (h₀ : Tendsto b atBot (𝓝 β₀)) (h₁ : Tendsto b atTop (𝓝 β₁)) (hb : (D.line b).IsFredholm)
    {n : ℤ} (hn : (D.line b).toLinearMap.index = -n) :
    ∃ T ∈ greenHull 1 (adjoint (oppositeOperator (D.green β))) (adjoint (β - β₁))
      (adjoint (β - β₀)), T.toLinearMap.index = n := by
  have h2 (t : ℝ) : (D.metric.cylinderEnd 1 (by norm_num)).sign * t = t := one_mul t
  have h3 : D.line b ∈ D.lines 1 (by norm_num) β₀ β₁ :=
    ⟨b, h₀.congr fun t => congrArg b (h2 t).symm, h₁.congr fun t => congrArg b (h2 t).symm, rfl⟩
  exact exists_index_eq_of_carriedClass (carriedClass_lines hβ (by norm_num) β₀ β₁) h3 hb hn

/-- The term of the limit of a monopole for a one-form. -/
theorem IsLimitAt.term_eq {v : D.Slice → Fin 3 → ℝ} {s : D.Limit} (hs : D.IsLimitAt v x s)
    (hv : IsTame D.isLocalFrameOn D.field fun _ => (v, 0)) (hx : IsSmoothField x) :
    s.term = (D.perturb hv).limitTerm hx := by
  obtain ⟨_, _, T, hT, rfl⟩ := hs
  exact congrArg Prod.snd hT

/-- **The index of operators between the limits of two monopoles** for one-forms is the difference
of their degrees. -/
theorem IsLimitAt.exists_index_eq (hD : D.perturbation = fun _ => c) {β : D.ZeroTerm}
    (hβ : (D.line (.const ℝ β)).IsInvertible) {v w : D.Slice → Fin 3 → ℝ}
    (hv : IsTame D.isLocalFrameOn D.field fun _ => (v, 0))
    (hw : IsTame D.isLocalFrameOn D.field fun _ => (w, 0)) {s t : D.Limit}
    (hs : D.IsLimitAt v x s) (ht : D.IsLimitAt w y t) (hx : (D.perturb hv).IsNondegenerate x)
    (hy : (D.perturb hw).IsNondegenerate y) (hk : D.HasDegree x k) (hk' : D.HasDegree y k') :
    ∃ T ∈ greenHull 1 (adjoint (oppositeOperator (D.green β))) (adjoint (β - s.term))
      (adjoint (β - t.term)), T.toLinearMap.index = k - k' := by
  have hk1 : (D.perturb hv).HasDegree x k := (hasDegree_iff_of_const hD hv hx.1.smooth).2 hk
  have hk1' : (D.perturb hw).HasDegree y k' := (hasDegree_iff_of_const hD hw hy.1.smooth).2 hk'
  have h1 := exists_index_line_eq hw hv hy hx hk1' hk1
  rw [← hs.term_eq hv hx.1.smooth, ← ht.term_eq hw hy.1.smooth] at h1
  obtain ⟨b, h₀, h₁, hb, hi⟩ := h1
  exact exists_index_eq_of_line hβ h₀ h₁ hb (hi.trans (neg_sub _ _).symm)

end FurtherProofs.MonopoleKnot.SliceDatum
