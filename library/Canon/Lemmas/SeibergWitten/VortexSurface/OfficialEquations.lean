/-
Regular equations on a moving cylinder for data near the first and the last one-form.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.FamilySum
import Canon.Lemmas.MonopoleFloer.Lines.ConstantFrames
import Canon.Lemmas.MonopoleFloer.Lines.ControlledLimits
import Canon.Lemmas.MonopoleFloer.Lines.GradedLabels
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.FormRanges
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.MapOfEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.NearForms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.EndClocks
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidLine

/-!
# Regular equations on moving cylinders

On a moving cylinder with one metric the data at both ends have perturbations near the first and the
last one-form of a path.  Then small further terms make the Seiberg-Witten equations regular: the
perturbations of the ends and a small one-form.

## Main results

* `FurtherProofs.MonopoleKnot.sobolevSize_const_smul`: the norms of multiples.
* `FurtherProofs.MonopoleKnot.exists_tendsToPath_smul`: small multiples of one-forms.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.exists_isRegularOver`: regular equations on lines.
* `FurtherProofs.MonopoleKnot.DataPath.eventually_isNearChange`: near changes.
* `FurtherProofs.MonopoleKnot.DataPath.exists_isSmallChange_isRegularOver`: **regular equations**
  on the moving cylinder.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open InstantonFloer (isLocalFrameOn_cylinderFrame)
open Real (smoothTransition)
open scoped ContDiff Manifold Topology ENNReal

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The norms of multiples. -/
theorem sobolevSize_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {ι : Type*} [Fintype ι]
    {e : ι → (x : M) → TangentSpace I x} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : Set M) (k : ℕ) {c : ℝ} (hc : c ≠ 0) (f : M → V) :
    sobolevSize e K k (c • f) = ‖c‖ₑ * sobolevSize e K k f := by
  induction k generalizing f with
  | zero => exact eLpNorm_const_smul c f 2 _
  | succ k ih =>
    have h (i : ι) : frameDeriv e i (c • f) = c • frameDeriv e i f := funext fun x => by
      by_cases hf : MDifferentiableAt I 𝓘(ℝ, V) f x
      · simp only [frameDeriv, const_smul_mfderiv hf]
        rfl
      · have h1 : ¬ MDifferentiableAt I 𝓘(ℝ, V) (c • f) x := fun h1 => hf <| by
          simpa [smul_smul, inv_mul_cancel₀ hc] using h1.const_smul c⁻¹
        simp only [frameDeriv, mfderiv_zero_of_not_mdifferentiableAt hf,
          mfderiv_zero_of_not_mdifferentiableAt h1, Pi.smul_apply]
        exact (smul_zero (A := V) c).symm
    simp only [sobolevSize_succ, h, ih, mul_add, Finset.mul_sum]

/-- **Small multiples** of one-forms tend to zero. -/
theorem exists_tendsToPath_smul {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {w : ℕ → ℝ → Y → Fin 3 → ℝ}
    (hw : ∀ n, IsSmoothFunctionFamily (w n)) {p : ℕ → ℝ → Prop} (hp : ∀ n, ∀ᶠ a in 𝓝 0, p n a) :
    ∃ m : ℕ → ℕ, TendsToPath e univ (fun n t => ((m n + 1 : ℝ)⁻¹ • w n t, 0)) 0 ∧
      ∀ n, p n (m n + 1 : ℝ)⁻¹ := by
  let f (n : ℕ) : ℝ × Y → PairSpace := slabField 0 fun t => (w n t, 0)
  let N (n k : ℕ) (a : ℝ) : ℝ≥0∞ :=
    sobolevSize (InstantonFloer.cylinderFrame e) (Icc (-n : ℝ) n ×ˢ univ) k (a • f n)
  have h1 (n : ℕ) (a : ℝ) : (slabField 0 fun t => (a • w n t, 0)) - slabField 0 0 = a • f n := by
    refine funext fun p => WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) ?_)
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact (sub_zero _).trans (mul_zero a).symm
      · exact sub_zero _
    · exact (sub_zero _).trans (smul_zero a).symm
  have h2 (n : ℕ) : ∃ m : ℕ, N n n (m + 1 : ℝ)⁻¹ ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ∧
      p n (m + 1 : ℝ)⁻¹ := by
    have h3 := sobolevSize_lt_top (isLocalFrameOn_cylinderFrame he)
      ((isCompact_Icc (a := (-n : ℝ)) (b := n)).prod (isCompact_univ (X := Y)))
      (contMDiff_slabField (c := 0) contMDiff_const (w := fun t => (w n t, 0))
        ⟨hw n, contMDiff_const⟩) (k := n)
    have h4 : Tendsto (fun m : ℕ => (m + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h5 := ENNReal.Tendsto.mul_const h4.enorm (.inr h3.ne)
    rw [enorm_zero, zero_mul] at h5
    obtain ⟨m, h6, h7⟩ := ((h5.eventually_le_const (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top
      (n + 1)))).and (h4.eventually (hp n))).exists
    exact ⟨m, (sobolevSize_const_smul _ _ (inv_ne_zero m.cast_add_one_ne_zero) _).trans_le h6, h7⟩
  choose m h3 h4 using h2
  refine ⟨m, fun a _ b _ k => ?_, h4⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop k, tendsto_natCast_atTop_atTop.eventually_ge_atTop (-a),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop b] with n hk ha hb
  rw [h1]
  exact (sobolevSize_mono (prod_mono_left (Icc_subset_Icc (neg_le.1 ha) hb))).trans
    ((monotone_nat_of_le_succ (f := fun k => N n k (m n + 1 : ℝ)⁻¹)
      (fun k => sobolevSize_le_succ) hk).trans (h3 n))

open InstantonKnot

namespace SliceDatum.Line

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {D D' : SliceDatum} {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}

/-- **Regular equations on lines**: small forms between the ends make the equation regular. -/
theorem exists_isRegularOver (V : D.Line D' f f') (hr : D.IsRegular) (hr' : D'.IsRegular) :
    ∃ η, V.bundle.IsForm η ∧ tsupport η ⊆ V.core ∧ ∀ n : ℕ, ∃ F : V.bundle.Family Unit,
      F.equation () = (V.equation 1).add (fun _ => (n + 1 : ℝ)⁻¹ • η) ∧ F.HasNecks V.ends ∧
        (∀ m, Disjoint V.core (F.neckTerm m).support) ∧
          (F.KeepsAllowed V.ends → F.IsRegularOver V.ends (fun _ _ => ()) univ 1) := by
  have hN : ∀ k, (Sum.elim (fun _ : Unit => D) (fun _ : Unit => D') k).IsRegular := by
    rintro (k | k)
    exacts [hr, hr']
  obtain ⟨P, hP, h1, -, h2⟩ := SpincBundle.Ends.exists_equation_eq V.ends V.isForm_base
  have h3 : P.equation () = V.equation 1 := h2
  have hM : ∀ U : Set (ℝ × Y), IsClopen U → U.Nonempty → ∃ x ∈ U, 0 < V.ends.time x :=
    fun U => V.exists_time_pos
  have hE {x : ℝ × Y} (hx : x ∈ V.core) (k) :
      x ∉ (SpincBundle.Ends.endTerm V.ends k).support := by
    rintro ⟨⟨t, y⟩, ⟨ht, -⟩, rfl⟩
    have h1 := (SpincBundle.Ends.endTerm V.ends k).tsupport_weight_subset ht
    rcases k with k | k
    · have h2 : 0 < -1 * t := h1
      have h3 := V.map_inl (t + -1 * 20) y (by linarith)
      have h4 := hx.1.1.trans_eq (congrArg Prod.fst h3)
      linarith
    · have h2 : 0 < 1 * t := h1
      have h3 := V.map_inr (t + 1 * 20) y (by linarith)
      have h4 := (congrArg Prod.fst h3).symm.trans_le hx.1.2
      linarith
  have hKP (m) : Disjoint V.core (P.neckTerm m).support := by
    obtain ⟨k, hk⟩ := h1 m
    exact hk ▸ disjoint_left.2 fun x hx => hE hx k
  obtain ⟨η, hη, hηK, h4⟩ := hP.hasNecks.exists_isForm hN hM (f := fun _ => ())
    contDiff_const (fun _ _ _ => ⟨0, rfl⟩) (k := 1) V.isCompact_core hKP
      fun U => V.nonempty_inter_interior_core
  refine ⟨η, hη, hηK, fun n => ⟨P.addForm (b := fun _ => (n + 1 : ℝ)⁻¹) contDiff_const hη,
    ?_, hP.hasNecks.addForm _ hη, hKP, fun hA => ?_⟩⟩
  · rw [← h3]
    exact (Equation.mk.injEq ..).mpr ⟨rfl, funext₂ fun v x => P.addForm_term _ hη () v x⟩
  · have h5 : (P.addForm (b := fun _ => (n + 1 : ℝ)⁻¹) contDiff_const hη).IsOver V.ends :=
      ⟨hP.posDef, hP.exists_endTerm, hP.isInner, hP.disjoint⟩
    exact ⟨h5.hasRegularEnds hN hA
      (fun t U hU hne => V.ends.isEndSystem.exists_lt_of_exists hU (hM U hU hne) t)
      (V.bundle.theory.isCondition_of_contDiff contDiff_const), isOpen_univ,
      (toFinite _).isCompact, fun x => (h4 n x).mono fun _ hz => hz.1, fun _ _ _ => by simp⟩

end SliceDatum.Line

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {s s' : ℝ} {L : TimeLine s s'}

/-- Changes whose perturbations tend to the one-form of the path are near. -/
theorem eventually_isNearChange {c : ∀ _ : ℕ, (P.datum s).Change}
    (hc : (P.datum s).TendsToForm (fun n => (c n).perturbation) (P.form s)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, P.IsNearChange ρ (c n) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨E, _, _, _, Q, ε, hε, hq⟩ := hc
  obtain ⟨C, hC⟩ := Q.exists_fieldNorm_le
  have h1 : Tendsto (fun n => C * ‖ε n‖) atTop (𝓝 0) := by simpa using hε.norm.const_mul C
  filter_upwards [h1.eventually_le_const hρ] with n hn x hx
  refine (congrArg (fieldNorm (P.frame s) 0) ((congrArg (· - _) (hq n x)).trans
    (add_sub_cancel_left _ _))).trans_le ((hC _ x hx).trans ?_)
  exact mul_le_mul_of_nonneg_right hn (by positivity)

/-- Every line moves during finitely many intervals of length one only. -/
private theorem exists_isSlow (L : TimeLine s s') : ∃ ρ m, L.IsSlow 0 ρ m := by
  have h0 := L.one_le_bound
  have hb {f : ℝ → ℝ} (hf : Continuous f) {x x' : ℝ} (h : ∀ τ < -L.bound, f τ = x)
      (h' : ∀ τ > L.bound, f τ = x') : ∃ C, ∀ τ, |f τ| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -L.bound) (b := L.bound)).exists_bound_of_continuousOn
      hf.continuousOn
    refine ⟨max C (max |x| |x'|), fun τ => ?_⟩
    rcases lt_or_ge τ (-L.bound) with h1 | h1
    · exact h τ h1 ▸ (le_max_left _ _).trans (le_max_right _ _)
    rcases lt_or_ge L.bound τ with h2 | h2
    · exact h' τ h2 ▸ (le_max_right _ _).trans (le_max_right _ _)
    · exact (hC τ ⟨h1, h2⟩).trans (le_max_left _ _)
  have hd {U : Set ℝ} (hU : IsOpen U) {x τ : ℝ} (hτ : τ ∈ U) (h : ∀ r ∈ U, L.toFun r = x) :
      deriv L.toFun τ = 0 :=
    (Filter.EventuallyEq.deriv_eq (f := fun _ => x) (mem_of_superset (hU.mem_nhds hτ) h)).trans
      (deriv_const τ x)
  obtain ⟨A, hA⟩ := hb L.contDiff.continuous L.eq_left L.eq_right
  obtain ⟨B, hB⟩ := hb (L.contDiff.continuous_deriv (by simp))
    (fun τ hτ => hd isOpen_Iio hτ L.eq_left) fun τ hτ => hd isOpen_Ioi hτ L.eq_right
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * L.bound)
  refine ⟨max A B, m, fun τ => ?_, fun τ => (hB τ).trans (le_max_right _ _),
    fun i => -L.bound + i, fun a b hab τ hτ => ?_⟩
  · rw [sub_zero]
    exact (hA τ).trans (le_max_left _ _)
  rcases lt_or_ge b (-L.bound) with h1 | h1
  · rw [L.eq_left τ (hτ.2.trans_lt h1), L.eq_left a ((hτ.1.trans hτ.2).trans_lt h1)]
  rcases lt_or_ge L.bound a with h2 | h2
  · rw [L.eq_right τ (h2.trans_le hτ.1), L.eq_right a h2]
  have h3 : max a (-L.bound) ∈ Icc (-L.bound) L.bound :=
    ⟨le_max_right _ _, max_le h2 (by linarith)⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (Icc_subset_iUnion (m := m) (by linarith)
    (Nat.cast_pos.1 (lt_trans (by linarith) hm)) h3)
  rcases hab i with h4 | h4
  · exact absurd (h4.trans_le (le_max_left _ _)) hi.2.not_gt
  · exact absurd (h4.trans_le hi.1) (max_le (hτ.1.trans hτ.2) h1).not_gt

section

variable (hP : ∀ t, P.frame t = P.frame 0)
include hP

/-- For one metric the data have the same families of perturbations. -/
private theorem tendsToForm_zero {q : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    {w : Y → Fin 3 → ℝ} (h : (P.datum s).TendsToForm q w) : (P.datum 0).TendsToForm q w := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨E, i, j, k, Q, ε, hε, hq⟩ := h
  obtain ⟨Q', hQ'⟩ := (datum_congr (P := P) (Q := P) rfl (hP s) fun he u =>
    ∃ Q' : TameFamily he u E, ∀ n (x : MonopoleFloer.Field Y),
      q n x = ((w, 0) : MonopoleFloer.Field Y) + Q'.map (ε n) x).mp ⟨Q, fun n x => hq n x⟩
  exact ⟨E, i, j, k, Q', ε, hε, fun n x => hQ' n x⟩

/-- Equations with a small form between the ends keep the allowed pairs. -/
private theorem exists_forall_keepsAllowed_add {c : ∀ _ : ℕ, (P.datum s).Change}
    {c' : ∀ _ : ℕ, (P.datum s').Change}
    (hc : (P.datum s).TendsToForm (fun n => (c n).perturbation) (P.form s))
    (hc' : (P.datum s').TendsToForm (fun n => (c' n).perturbation) (P.form s'))
    (hK : ∀ m : ℕ, ∃ ρ > 0, ∀ᶠ n in atTop, ∀ {F : (P.line L).Family Unit}, F.metric () = 1 →
      P.IsNearTerm L (c n).perturbation (c' n).perturbation ρ m (F.term ()) →
        F.KeepsAllowed ((P.toLine L).change (c n) (c' n)).ends) : ∃ δ > 0, ∀ᶠ n in atTop,
    ∀ {F : (P.line L).Family Unit} {ζ : ℝ × Y → PairSpace}, (P.line L).IsForm ζ →
      tsupport ζ ⊆ (P.toLine L).core → (∀ x, ‖ζ x‖ ≤ δ) →
        F.equation () = (((P.toLine L).change (c n) (c' n)).equation 1).add (fun _ => ζ) →
          F.KeepsAllowed ((P.toLine L).change (c n) (c' n)).ends := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have h0 := L.one_le_bound
  obtain ⟨ρ', m₀, hL⟩ := exists_isSlow L
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * L.bound)
  obtain ⟨ρ, hρ, h⟩ := hK (m₀ + 2 + k)
  set B := √((frameVolume (P.frame 0)).real univ)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  refine ⟨ρ / (8 * (B + 1)), by positivity, ?_⟩
  filter_upwards [h, eventually_isNearChange hc (half_pos hρ),
    eventually_isNearChange hc' (half_pos hρ)] with n hn h1 h2 F ζ hζ hζK hζδ hF
  obtain ⟨w, hw, hws, hwζ⟩ := exists_eq_pathEquiv hζ
  obtain ⟨R, -, -, -, hR⟩ := SpincBundle.Ends.exists_equation_eq
    ((P.toLine L).change (c n) (c' n)).ends ((P.toLine L).change (c n) (c' n)).isForm_base
  have hR' : R.term () = (((P.toLine L).change (c n) (c' n)).equation 1).term :=
    congrArg Equation.term hR
  have h3 : P.IsNearTerm L (c n).perturbation (c' n).perturbation (ρ / 2) (m₀ + 2) (R.term ()) :=
    hR' ▸ isNearTerm_equation hL h1 h2
  have h4 (τ : ℝ) : IsSmoothField ((w τ, 0) : MonopoleFloer.Field Y) :=
    ⟨hws.comp (contMDiff_const.prodMk contMDiff_id), contMDiff_const⟩
  refine hn (congrArg Equation.metric hF) ((h3.add (r := fun τ _ => (w τ, 0)) (ε := ρ / 2) (k := k)
    (a := fun i => -L.bound + i) (fun τ x _ => ⟨h4 τ, ?_⟩) (fun τ hτ => ?_) fun v _ => ?_).mono
      (add_halves ρ).le le_rfl)
  · have h5 := SliceDatum.fieldNorm_zero_le_of_forall_norm_le (D := P.datum 0) (h4 τ)
      (r := 2 * (ρ / (8 * (B + 1)))) (by positivity) fun y => ⟨(hwζ τ y).trans
        (mul_le_mul_of_nonneg_left (hζδ _) two_pos.le), norm_zero.trans_le (by positivity)⟩
    have h6 : 2 * B * (2 * (ρ / (8 * (B + 1)))) ≤ ρ / 2 := by
      rw [← sub_nonneg, show ρ / 2 - 2 * B * (2 * (ρ / (8 * (B + 1)))) = ρ / (2 * (B + 1)) by
        field_simp; ring]
      positivity
    refine (congrArg (fieldNorm (P.frame (L.toFun τ)) 0) (add_sub_cancel_left _ _)).trans_le ?_
    rw [hP]
    exact (h5.trans h6).trans (le_mul_of_one_le_right (half_pos hρ).le
      (le_add_of_nonneg_left (Real.sqrt_nonneg _)))
  · refine funext fun _ => Prod.ext (funext fun y => norm_le_zero_iff.1 ?_) rfl
    have h5 : ζ (τ, y) = 0 := image_eq_zero_of_notMem_tsupport fun h5 => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (Icc_subset_iUnion (a := -L.bound) (b := L.bound) (m := k)
        (by linarith) (Nat.cast_pos.1 (lt_trans (by linarith) hk)) (hζK h5).1)
      exact (hτ i).elim hi.2.not_gt hi.1.not_gt
    exact (hwζ τ y).trans_eq (by rw [h5, norm_zero, mul_zero])
  · refine (congrFun (congrArg Equation.term hF) v).trans (funext fun x => ?_)
    exact congrArg₂ (· + ·) (congrFun₂ hR' v x).symm (congrFun hw x)

/-- **Regular equations on a moving cylinder** between data near the first and the last one-form. -/
theorem exists_isSmallChange_isRegularOver {c : ∀ _ : ℕ, (P.datum s).Change}
    {c' : ∀ _ : ℕ, (P.datum s').Change}
    (hc : (P.datum s).TendsToForm (fun n => (c n).perturbation) (P.form s))
    (hc' : (P.datum s').TendsToForm (fun n => (c' n).perturbation) (P.form s'))
    (hr : ∀ n, (c n).datum.IsRegular) (hr' : ∀ n, (c' n).datum.IsRegular)
    (hK : ∀ m : ℕ, ∃ ρ > 0, ∀ᶠ n in atTop, ∀ {F : (P.line L).Family Unit}, F.metric () = 1 →
      P.IsNearTerm L (c n).perturbation (c' n).perturbation ρ m (F.term ()) →
        F.KeepsAllowed ((P.toLine L).change (c n) (c' n)).ends) :
    letI : MeasurableSpace Y := borel Y
    haveI : BorelSpace Y := ⟨rfl⟩
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (Q : TameFamily (P.datum 0).isLocalFrameOn (P.datum 0).field E) (ε : ℕ → E × E)
      (θ : ℕ → ℝ → Y → Fin 3 → ℝ), Tendsto ε atTop (𝓝 0) ∧
      (∀ n (x : MonopoleFloer.Field (P.datum 0).Slice),
        (c n).perturbation x =
          ((P.form s, 0) : MonopoleFloer.Field (P.datum 0).Slice) + Q.map (ε n).1 x ∧
        (c' n).perturbation x =
          ((P.form s', 0) : MonopoleFloer.Field (P.datum 0).Slice) + Q.map (ε n).2 x) ∧
      (∀ n, IsSmoothFunctionFamily (θ n) ∧ ∀ t, L.bound + 21 ≤ |t| → θ n t = 0) ∧
      TendsToPath (P.frame 0) univ (fun n t => (θ n t, 0)) 0 ∧
      ∀ᶠ n in atTop, ∃ F : (P.line L).Family Unit, IsSmallChange P L Q (ε n) (θ n) F ∧
        F.IsRegularOver ((P.toLine L).change (c n) (c' n)).ends (fun _ _ => ()) univ 1 ∧
          F.HasRoom ((P.toLine L).change (c n) (c' n)).ends := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨δ, hδ, hK'⟩ := exists_forall_keepsAllowed_add hP hc hc' hK
  obtain ⟨E₁, _, _, _, Q₁, ε₁, hε₁, hq₁⟩ := tendsToForm_zero hP hc
  obtain ⟨E₂, _, _, _, Q₂, ε₂, hε₂, hq₂⟩ := tendsToForm_zero hP hc'
  let Q := Q₁.prod (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero Q₂
  let ε (n : ℕ) : (E₁ × E₂) × (E₁ × E₂) := ((ε₁ n, 0), (0, ε₂ n))
  have hQ₁ (n) (x : MonopoleFloer.Field (P.datum 0).Slice) : (c n).perturbation x =
      ((P.form s, 0) : MonopoleFloer.Field (P.datum 0).Slice) + Q.map (ε n).1 x := by
    refine (hq₁ n x).trans (congrArg (_ + ·) ?_)
    simp [Q, ε, TameFamily.prod]
  have hQ₂ (n) (x : MonopoleFloer.Field (P.datum 0).Slice) : (c' n).perturbation x =
      ((P.form s', 0) : MonopoleFloer.Field (P.datum 0).Slice) + Q.map (ε n).2 x := by
    refine (hq₂ n x).trans (congrArg (_ + ·) ?_)
    simp [Q, ε, TameFamily.prod]
  let V (n : ℕ) := (P.toLine L).change (c n) (c' n)
  choose η hη hηV F hF hFn hFK hFr using fun n => (V n).exists_isRegularOver (hr n) (hr' n)
  choose w hw hws hwη using fun n => exists_eq_pathEquiv (P := P) (L := L) (hη n)
  obtain ⟨m, hm, hm'⟩ := exists_tendsToPath_smul (P.isLocalFrameOn 0) hws
    fun n => (hη n).eventually_norm_smul_le (half_pos hδ)
  refine ⟨E₁ × E₂, inferInstance, inferInstance, inferInstance, Q, ε,
    fun n t => (m n + 1 : ℝ)⁻¹ • w n t,
    (hε₁.prodMk_nhds tendsto_const_nhds).prodMk_nhds (tendsto_const_nhds.prodMk_nhds hε₂),
    fun n x => ⟨hQ₁ n x, hQ₂ n x⟩, fun n => ⟨?_, fun t ht => ?_⟩, hm, ?_⟩
  · exact (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := (m n + 1 : ℝ)⁻¹)).smul (hws n)
  · refine funext fun y => norm_le_zero_iff.1 ?_
    have h1 : η n (t, y) = 0 := image_eq_zero_of_notMem_tsupport fun h1 => by
      have h2 : |t| ≤ L.bound := abs_le.2 (hηV n h1).1
      linarith
    have h2 : w n t y = 0 := norm_le_zero_iff.1
      ((hwη n t y).trans_eq (by rw [h1, norm_zero, mul_zero]))
    show ‖(m n + 1 : ℝ)⁻¹ • w n t y‖ ≤ 0
    rw [h2, smul_zero, norm_zero]
  filter_upwards [hK'] with n hn
  have h1 : tsupport ((m n + 1 : ℝ)⁻¹ • η n) ⊆ (V n).core :=
    (closure_mono (Function.support_const_smul_subset _ _)).trans (hηV n)
  refine ⟨F n (m n), ⟨congrArg Equation.metric (hF n (m n)), fun v _ => ?_⟩,
    hFr n (m n) (hn ((hη n).const_smul _) h1 (fun x => (hm' n x).trans (half_le_self hδ.le))
      (hF n (m n))), ⟨hFn n (m n), (V n).core, (V n).isCompact_core, hFK n (m n),
        fun U => (V n).nonempty_inter_interior_core, fun ξ hξ hξV => ?_⟩⟩
  · have h2 := term_equation (L := L) (funext (hQ₁ n)) (funext (hQ₂ n)) (p := fun τ x =>
      ((P.form (L.toFun τ), 0) : MonopoleFloer.Field (P.datum 0).Slice) +
        Q.map (smoothTransition (-τ - (L.bound + 21)) • (ε n).1 +
          smoothTransition (τ - (L.bound + 21)) • (ε n).2) x) (fun τ x => ?_) v
    · refine (congrFun (congrArg Equation.term (hF n (m n))) v).trans (funext fun x => ?_)
      rw [(P.comp L.contDiff).pathEquiv_datum (Q := P) rfl 0 0]
      refine (congrArg₂ (· + ·) (congrFun h2 x) ((congrArg ((m n + 1 : ℝ)⁻¹ • ·)
        (congrFun (hw n) x)).trans (congrFun (((P.comp L.contDiff).datum 0).pathLinear.map_smul
          _ _) x).symm)).trans ((congrFun (((P.comp L.contDiff).datum 0).pathLinear.map_add
            _ _) x).symm.trans (SliceDatum.pathEquiv_congr _ ?_ ?_))
      · exact (zero_add _).trans (smul_zero (A := Y → ℝ) (m n + 1 : ℝ)⁻¹)
      · exact (add_right_comm _ _ _).trans (congrArg₂ (fun y y' : MonopoleFloer.Field Y => y + y')
          (Prod.ext rfl ((zero_add _).trans (smul_zero (A := Y → Quaternion ℝ) (m n + 1 : ℝ)⁻¹)))
            rfl)
    · refine congrArg (((P.form (L.toFun τ), 0) : MonopoleFloer.Field Y) + ·) (Eq.trans ?_
        (congrArg₂ (fun y y' => smoothTransition (-(L.bound + 21) - τ) • y +
          smoothTransition (τ - (L.bound + 21)) • y') (add_sub_cancel_left _ _)
            (add_sub_cancel_left _ _)).symm)
      rw [map_add, map_smul, map_smul, show -(L.bound + 21) - τ = -τ - (L.bound + 21) by ring]
      rfl
  · filter_upwards [hξ.eventually_norm_smul_le (half_pos hδ)] with a ha h
    refine hn (((hη n).const_smul _).add h) ((tsupport_add _ _).trans (union_subset h1
      ((closure_mono (Function.support_const_smul_subset _ _)).trans hξV)))
        (fun x => ((norm_add_le _ _).trans (add_le_add (hm' n x) (ha x))).trans_eq
          (add_halves δ)) ?_
    refine (Equation.mk.injEq ..).mpr ⟨congrArg Equation.metric (hF n (m n)), funext₂ fun v x => ?_⟩
    refine (SpincBundle.Family.addForm_term _ _ _ () v x).trans
      ((congrArg₂ (· + ·) (congrFun₂ (congrArg Equation.term (hF n (m n))) v x)
        (one_smul ℝ _)).trans (add_assoc _ _ _))

end

end DataPath

end FurtherProofs.MonopoleKnot
