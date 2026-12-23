/-
The differential between two clusters of monopole Floer theory as a sum over curves.
-/
import Canon.Lemmas.MonopoleFloer.Levels.TorsionPeriod
import Canon.Lemmas.MonopoleFloer.Lines.FallingLabels
import Canon.Lemmas.MonopoleFloer.Lines.Following
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.NearCurves

/-!
# The differential between two labels

Let two labels be one degree apart, and let the lower one belong to a single generator `t`.  If the
trajectories between pairs with these labels follow finitely many curves, then the coefficient of
the differential at `t`, on the cluster with the higher label, is a sum of functionals.  Each of
them is the number of trajectories with a clock near one of the curves, and it vanishes on
boundaries.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum.clockNumber X h b l t`: the functional.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum.exists_forall_isClock`
-/

open Filter Finsupp Function MonopoleFloer Set
open FurtherProofs.AdmissibleFloer
open scoped Topology Uniformity

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum

variable {D : SliceDatum} {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {a : ℝ} (X : D.LabelledDatum lab a)

/-- The number of trajectories to `t` with the clock `h = 0` in the region `b < 0`, for generators
with the label `l` and inner degree zero. -/
def clockNumber (h b : (ℝ × D.Slice → PairSpace) → ℝ) (l : Λ) (t : X.toChange.datum.CriticalClass) :
    (X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] ℤ :=
  open Classical in
  linearCombination ℤ fun g => if X.label g = l ∧ X.degree g = 0 then
    X.counted.clockEntries h b g t else 0

variable {X}

section

variable {h b : (ℝ × D.Slice → PairSpace) → ℝ} {l : Λ} {t : X.toChange.datum.CriticalClass}
  {v : X.toChange.datum.CriticalClass →₀ ℤ}

/-- This is the number for all generators of the chain `v`, if the others do not contribute. -/
theorem clockNumber_eq (hv : ∀ g, v g ≠ 0 → X.counted.clockEntries h b g t ≠ 0 →
    X.label g = l ∧ X.degree g = 0) : X.clockNumber h b l t v =
      mapOfMatrix (fun g g' : X.toChange.datum.CriticalClass => X.counted.clockEntries h b g g') v
        t := by
  have := X.isRegular.finite_criticalClass
  have := Fintype.ofFinite X.toChange.datum.CriticalClass
  rw [mapOfMatrix_apply]
  refine ((linearCombination_apply ..).trans (sum_fintype _ _ fun _ => zero_smul _ _)).trans
    (Finset.sum_congr rfl fun g _ => ?_)
  by_cases h1 : v g = 0
  · simp [h1]
  refine congrArg (v g * ·) ?_
  split_ifs with h2
  exacts [rfl, by_contra fun h3 => h2 (hv g h1 (Ne.symm h3))]

private theorem clockNumber_eq_zero (hv : ∀ g, v g ≠ 0 → X.label g = l → X.degree g ≠ 0) :
    X.clockNumber h b l t v = 0 :=
  (linearCombination_apply ..).trans (Finset.sum_eq_zero fun g hg => by
    dsimp only
    rw [if_neg fun h1 => hv g (mem_support_iff.1 hg) h1.1 h1.2, smul_zero])

end

/-- The entries of the differential come from trajectories of index one. -/
theorem exists_isFlowLine_of_differential {g g' : X.toChange.datum.CriticalClass}
    (h : X.counted.differential (single g 1) g' ≠ 0) : ∃ y z w, g.IsRepresentedBy y ∧
      g'.IsRepresentedBy z ∧ IsFlowLine D.isLocalFrameOn D.field X.perturbation y z w ∧
        X.toChange.datum.flow y z = 1 := by
  have := X.isRegular.finite_criticalClass
  have h1 : X.counted.differential (single g 1) g' = integralRigid X.orientation g g' :=
    (mapOfMatrix_single_apply _ g 1 g').trans (one_mul _)
  rw [h1, integralRigid_eq_signedCount] at h
  obtain ⟨O, hO⟩ := nonempty_of_signedCount_ne_zero h
  obtain ⟨y, z, w, hy, hz, hw, h2, -⟩ := X.isRegular.mem_rigidTrajectories_iff.1 hO
  exact ⟨y, z, w, hy, hz, hw, h2⟩

section

variable {κ Q : Type*} {δ : κ → κ} {l : Fin 2 → GradedLabel A} {x : Fin 2 → κ → ℝ}
  {c : Q → ℝ → κ → ℝ} {V : Set ((κ → ℝ) × (κ → ℝ))}
  {T : (ℝ → MonopoleFloer.Field D.Slice) → κ → ℝ} {B : ℕ → ℝ} {n : ℕ} {ρ b ε E β E' : ℝ}
  (hlab : IsLabelling D.isLocalFrameOn D.field lab) (ha : A (l 0).label ≤ a) (hρ : 0 < ρ)
  (hX : X.toChange.datum.IsLevelled lab ρ b a ε) (hε : ε ≤ 1) (hE : 4 * ((a + 4) / ρ) ≤ E)
  (hk : KeepsLabels D.isLocalFrameOn D.field lab (fun _ : Unit => X.perturbation) B n β E')
  (hF : D.FollowsCurves lab l T x c V (fun _ => -1) E fun _ => X.perturbation)
  {m : GradedLabel A} (hm : m ≤ l 0) {g g' : X.toChange.datum.CriticalClass}
  {y z : MonopoleFloer.Field D.Slice} {w : ℝ → MonopoleFloer.Field D.Slice}
  (hy : g.IsRepresentedBy y) (hz : g'.IsRepresentedBy z)
  (hw : IsFlowLine D.isLocalFrameOn D.field X.perturbation y z w)
include hlab ha hρ hX hε hE hk hF hm hy hz hw

/-- **The labels at the ends** of a trajectory, up to gauge transformations. -/
private theorem exists_le_of_isRepresentedBy
    (hT : X.counted.IsObservable δ fun v => T (X.counted.pathEquiv.symm v).2)
    (hg : ∃ y ∈ lab m, g.IsRepresentedBy y) :
    ∃ m' ≤ m, (∃ z ∈ lab m', g'.IsRepresentedBy z) ∧ X.label g' = m'.label ∧
      X.degree g' + m'.degree = X.degree g + m.degree - X.toChange.datum.flow y z ∧
      ∀ {i j}, m = l i → m' = l j → (i = j ∧ ∀ τ, (x i, T fun t => w (t + τ)) ∈ V) ∨
        i = 0 ∧ j = 1 ∧ ∃ q σ, ∀ τ, (c q τ, T fun t => w (t + (σ + τ))) ∈ V := by
  obtain ⟨γ, hγ, m', hm', hy₀m, hz₀m, h1, h2, h3⟩ :=
    exists_gaugeField_of_isFlowLine hlab ha hρ hX hε hE hk
      (fun hz hE hm => hF.exists_le hz hE (by norm_num) hm) hm hg hy hz hw
  have hys := hy.isMonopole.smooth
  have hzs := hz.isMonopole.smooth
  have hz₀ := hz.gaugeField hγ
  have hw₀ := hw.gaugeField D.contMDiff_field D.field_ne_zero X.isTame hys hzs hγ
  refine ⟨m', hm', ⟨_, hz₀m, hz₀⟩, h2, h3, fun {i j} hi hj => ?_⟩
  subst hi hj
  have h5 (τ : ℝ) : (T fun t => gaugeField D.isLocalFrameOn D.field γ (w (t + τ))) =
      T fun t => w (t + τ) := by
    have hf := isField_flowLine (D := X.counted.toSliceDatum) (hw.shift hys hzs τ)
      (X.isRegular.isNondegenerate hy.isMonopole) (X.isRegular.isNondegenerate hz.isMonopole)
    refine funext fun j => ?_
    have h6 := (hT.isCondition j).eq_of_isGaugeEquivalent () hf
      ((isGaugeEquivalent_pathEquiv_iff X.counted.toSliceDatum).2 ⟨γ, hγ, fun t => rfl⟩)
    simp only [Equiv.symm_apply_apply] at h6
    exact h6.symm
  simpa only [h5] using (hF.follows ⟨hw₀.smooth, fun t _ => hw₀.flow t⟩ h1 (by norm_num)
    (hlab.eventually_mem hw₀.smooth (hy.gaugeField hγ).isMonopole.smooth hw₀.tendsto_atBot hy₀m)
    (hlab.eventually_mem hw₀.smooth hz₀.isMonopole.smooth hw₀.tendsto_atTop hz₀m)).2

end

/-- **The differential between two labels near curves** is a sum of functionals, which vanish on
boundaries. -/
theorem exists_forall_isClock {κ Q : Type*} [Fintype Q] {δ : κ → κ} {x : Fin 2 → κ → ℝ}
    {c : Q → ℝ → κ → ℝ} (hc : ∀ q k τ, HasDerivAt (fun τ => c q τ k) (c q τ (δ k)) τ)
    (hcx : ∀ q, Tendsto (c q) atBot (𝓝 (x 0)) ∧ Tendsto (c q) atTop (𝓝 (x 1)))
    (hci : Injective fun p : Q × ℝ => c p.1 p.2) (hcn : ∀ q τ i, c q τ ≠ x i) {k : Q → κ}
    (hk : ∀ q, c q 0 (δ (k q)) ≠ 0) :
    ∃ (K₀ : Q → Finset κ) (r₀ : Q → ℝ), (∀ q, 0 < r₀ q) ∧ ∀ (K : Q → Finset κ) (r : Q → ℝ),
      (∀ q, K₀ q ⊆ K q ∧ r q ∈ Ioo 0 (r₀ q)) → ∃ V ∈ 𝓤 (κ → ℝ), ∀ {D : SliceDatum} {Λ : Type*}
        {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {a : ℝ},
        IsLabelling D.isLocalFrameOn D.field lab → D.HasShifts lab → ∀ {l : Fin 2 → GradedLabel A},
        (∀ i, ∃ x ∈ lab (l i), IsSmoothField x) → A (l 1).label < A (l 0).label →
        (l 0).degree = (l 1).degree + 1 → A (l 0).label ≤ a →
        ∀ {X : D.LabelledDatum lab a} {ρ b ε E : ℝ}, 0 < ρ →
        X.toChange.datum.IsLevelled lab ρ b a ε → ε ≤ 1 → 4 * ((a + 4) / ρ) ≤ E →
        ∀ {B : ℕ → ℝ} {n : ℕ} {β E' : ℝ},
        KeepsLabels D.isLocalFrameOn D.field lab (fun _ : Unit => X.perturbation) B n β E' →
        ∀ {T : (ℝ → MonopoleFloer.Field D.Slice) → κ → ℝ},
        X.counted.IsObservable δ (fun v => T (X.counted.pathEquiv.symm v).2) →
        D.FollowsCurves lab l T x c V (fun _ => -1) E (fun _ => X.perturbation) →
        ∀ {t}, X.label t = (l 1).label → X.degree t = 0 →
        (∀ g, X.label g = (l 1).label → g = t) → ∀ {ν : ℝ}, 0 < ν →
        ∃ h r' : Q → ℝ, (∀ q, |h q - c q 0 (k q)| < ν ∧ |r' q - r q| < ν) ∧
          let H q (v : ℝ × D.Slice → PairSpace) := T (X.counted.pathEquiv.symm v).2 (k q) - h q
          let b q (v : ℝ × D.Slice → PairSpace) :=
            ∑ j ∈ K q, (T (X.counted.pathEquiv.symm v).2 j - c q 0 j) ^ 2 - r' q
          (∀ q, X.counted.IsClock (H q) (b q)) ∧
          (∀ g, X.label g = (l 0).label → X.degree g = 0 →
            X.counted.differential (single g 1) t = ∑ q, (if 0 < c q 0 (δ (k q)) then -1 else 1) *
              X.clockNumber (H q) (b q) (l 0).label t (single g 1)) ∧
          ∀ g, X.label g = (l 0).label → ∀ q, X.clockNumber (H q) (b q) (l 0).label t
            (X.counted.differential (single g 1)) = 0 := by
  obtain ⟨K₀, r₀, hr₀, h1⟩ := exists_isClock_of_isFollowed (finite_range x) hc
    (fun q => ⟨_, mem_range_self 0, _, mem_range_self 1, hcx q⟩) hci
    (fun q τ ⟨i, hi⟩ => hcn q τ i hi.symm) hk
  refine ⟨K₀, r₀, hr₀, fun K r hK => ?_⟩
  obtain ⟨V, hV, h2⟩ := h1 K r hK
  refine ⟨V, hV, fun {D Λ A lab a} hlab hS {l} hl hA hd ha {X ρ b ε E} hρ hX hε hE {B n β E'} hkl
    {T} hT hF {t} ht ht0 ht1 {ν} hν => ?_⟩
  obtain ⟨h, r', h3, h4, h5⟩ := h2 hT hν
  have key {m} (hm : m ≤ l 0) {g g'} (hg) {y z w} (hy) (hz) (hw) :=
    exists_le_of_isRepresentedBy (X := X) (m := m) (g := g) (g' := g') (y := y) (z := z) (w := w)
      hlab ha hρ hX hε hE hkl hF hm hy hz hw hT hg
  -- generators with the label `l 0` have representatives with this label and its degree
  have hrep {g} (hg : X.label g = (l 0).label) : ∃ y ∈ lab (l 0), g.IsRepresentedBy y := by
    obtain ⟨y, hy, m, hm⟩ := X.hasClusters.exists_mem (hg ▸ ha)
    have hys := hy.isMonopole.smooth
    obtain ⟨j, hj⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := X.toChange.datum) hys)
    obtain ⟨γ, hγ, h6⟩ := hS hm (hl 0).choose_spec.1 hys (hl 0).choose_spec.2
      ((X.hasClusters.eq_of_mem hy hj hm).1.symm.trans hg)
    exact ⟨_, (h6 y hys).1 hm, hy.gaugeField hγ⟩
  -- the degrees of the representatives of `t` differ by even numbers
  have heq {m} (hm : m ≤ l 0) (hz : ∃ z ∈ lab m, t.IsRepresentedBy z)
      (h6 : (l 1).degree ≤ m.degree + 1) : m = l 1 := by
    obtain ⟨z, hz, ht'⟩ := hz
    have hzs := ht'.isMonopole.smooth
    obtain ⟨j', hj'⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := X.toChange.datum) hzs)
    have h7 : m.label = (l 1).label := (X.hasClusters.eq_of_mem ht' hj' hz).1.symm.trans ht
    obtain ⟨γ, hγ, h8⟩ := hS hz (hl 1).choose_spec.1 hzs (hl 1).choose_spec.2 h7
    obtain ⟨j, hj⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := D) hzs)
    have h9 := hasDegreePeriod_two D z j _ γ hzs hγ hj ((h8 z hzs).2 j hj)
    have h10 : m.degree < (l 0).degree := by
      obtain rfl | h := hm
      exacts [(hA.ne (congrArg A h7.symm)).elim, h.2]
    exact GradedLabel.ext h7 (by omega)
  have hfol {g} (hg : X.label g = (l 0).label) (h0 : 0 ≤ X.degree g) :
      X.counted.IsFollowed (fun v => T (X.counted.pathEquiv.symm v).2) g t c univ V := by
    intro y z w hy hz hw hle
    have hle' : X.toChange.datum.flow y z ≤ 2 := hle
    obtain ⟨m, hm, h6, -, h7, h8⟩ := key le_rfl (hrep hg) hy hz hw
    obtain h10 | ⟨-, -, q, σ, h10⟩ := h8 rfl (heq hm h6 (by omega))
    · exact absurd h10.1 zero_ne_one
    · exact ⟨q, mem_univ q, σ, fun τ => by simpa [add_assoc, add_comm τ] using h10 τ⟩
  -- trajectories of index at most two to `t` begin at the label `l 0`
  have hcase {m} (hm : m ≤ l 0) {g'} (hg' : ∃ z ∈ lab m, g'.IsRepresentedBy z)
      (hg'm : X.label g' = m.label) (hne : g' ≠ t) {y z w} (hy : g'.IsRepresentedBy y)
      (hz : t.IsRepresentedBy z)
      (hw : IsFlowLine D.isLocalFrameOn D.field X.perturbation y z w)
      (h6 : X.toChange.datum.flow y z + (l 1).degree ≤ X.degree g' + m.degree + 1) : m = l 0 := by
    obtain ⟨m', hm', h7, -, h8, -⟩ := key hm hg' hy hz hw
    obtain rfl := heq (hm'.trans hm) h7 (by omega)
    obtain rfl | h9 := hm'
    · exact (hne (ht1 _ hg'm)).elim
    · obtain rfl | h10 := hm
      · rfl
      · omega
  refine ⟨h, r', h3, h4, fun g hg hg0 => ?_, fun g hg q => ?_⟩
  · refine (h5 (hfol hg hg0.ge)).1.trans (Finset.sum_congr rfl fun q _ => congrArg _ ?_)
    simp only [clockNumber, linearCombination_single, hg, hg0, and_self, if_true, one_smul]
    rfl
  by_cases hg1 : X.degree g = 1
  · refine (clockNumber_eq fun g' h6 h7 => ?_).trans ((h5 (hfol hg (by omega))).2.2.2
      (fun g' hg' h7 {y z w} hy hz hw hle => ?_) q)
    · by_contra h8
      obtain ⟨y, z, w, hy, hz, hw, h9⟩ := exists_isFlowLine_of_differential h6
      obtain ⟨m, hm, h10, h11, h12, -⟩ := key le_rfl (hrep hg) hy hz hw
      have hne : g' ≠ t := by
        rintro rfl
        have h14 := congrArg GradedLabel.degree (heq hm h10 (by omega))
        omega
      refine h7 (CountedDatum.clockEntries_eq_zero hT
        (b := fun y => ∑ j ∈ K q, (y j - c q 0 j) ^ 2 - r' q) fun {y' z' w'} hy' hz' hw' hle _ _ =>
          h8 ?_)
      have hle' : X.toChange.datum.flow y' z' ≤ 2 := hle
      obtain rfl := hcase hm h10 h11 hne hy' hz' hw' (by omega)
      exact ⟨h11, by omega⟩
    · have hle' : X.toChange.datum.flow y z ≤ 2 := hle
      obtain ⟨m, hm, h8, h9, h10, h11⟩ := key le_rfl (hrep hg) hy hz hw
      obtain ⟨y', z', w', hy', hz', hw', h12⟩ := exists_isFlowLine_of_differential h7
      obtain rfl := hcase hm h8 h9 hg' hy' hz' hw' (by omega)
      obtain h13 | h13 := h11 rfl rfl
      · exact ⟨_, mem_range_self 0, by simpa using h13.2 0⟩
      · exact absurd h13.2.1 zero_ne_one
  · refine clockNumber_eq_zero fun g' h6 h7 h8 => hg1 ?_
    obtain ⟨y, z, w, hy, hz, hw, h9⟩ := exists_isFlowLine_of_differential h6
    obtain ⟨m, hm, -, h10, h11, -⟩ := key le_rfl (hrep hg) hy hz hw
    obtain rfl | h12 := hm
    · omega
    · exact (h12.1.ne (congrArg A (h10.symm.trans h7))).elim

end FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum
