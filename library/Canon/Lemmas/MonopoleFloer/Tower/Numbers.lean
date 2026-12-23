/-
The critical classes and the trajectories of monopole Floer theory with a single reducible zero,
numbered by the integers.
-/
import Canon.Lemmas.MonopoleFloer.CriticalKinds
import Canon.Lemmas.MonopoleFloer.Signs.GaugeTransforms
import Canon.Lemmas.MonopoleFloer.Tower.Dimension
import Canon.Lemmas.MonopoleFloer.Tower.Eigenvectors
import Canon.Lemmas.MonopoleFloer.Tower.Energy
import Canon.Lemmas.MonopoleFloer.Tower.Regular

/-!
# The classes of a tower

If the gradient has one zero up to gauge, the critical classes are the eigenvectors of its Dirac
operator, numbered by the integers.  The classes with the numbers `0, 1, …` are boundary stable, the
others boundary unstable.  The trajectories lead to smaller numbers, and the dimensions of their
moduli spaces are even.

## Main results

* `MonopoleFloer.HasOneZero.exists_equiv`: the numbers of the classes.
* `MonopoleFloer.HasOneZero.exists_gauge_eq_path`: the trajectories.
* `MonopoleFloer.HasOneZero.isAdmissiblePerturbation`: the perturbation is admissible.
* `MonopoleFloer.HasOneZero.rigidTrajectories_eq_empty`: there are no rigid trajectories.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}
  (h : HasOneZero he u q a) (F : DiracBasis he u q a)

include h

/-- Flat connections are gauge transforms of the given one. -/
theorem HasOneZero.exists_gauge_form_eq {b : Y → Fin 3 → ℝ}
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (hb0 : starCurvature he u b = 0) :
    ∃ g ∈ gaugeGroup Y, ∀ φ, (gaugeField he u g (b, φ)).1 = a := by
  obtain ⟨f, hf, rfl⟩ := h.exists_eq_sub b hb hb0
  refine ⟨_, exp_mem_gaugeGroup hf (-1), fun φ => ?_⟩
  rw [gaugeField_exp hf]
  exact funext fun y => funext fun k => by simp [orbitPath]

/-- The eigenvectors are critical points, and their rates are the eigenvalues. -/
theorem HasOneZero.isCriticalPoint_vector (n : ℤ) : IsCriticalPoint he u q ⟨a, 0, F.vector n⟩ ∧
    rate he u q ⟨a, 0, F.vector n⟩ = F.value n := by
  have h1 := F.rate_vector n
  exact ⟨h.isCriticalPoint_iff.2 ⟨⟨⟨h.contMDiff, F.contMDiff_vector n⟩, le_rfl,
    F.integral_norm_sq n⟩, rfl, h.starCurvature_eq_zero, h1 ▸ F.reducibleDirac_vector n⟩, h1⟩

/-- **The critical classes** are numbered by the integers. -/
theorem HasOneZero.exists_equiv : ∃ N : ℤ ≃ CriticalClass he u q,
    ∀ n, (N n).IsRepresentedBy he u q ⟨a, 0, F.vector n⟩ := by
  have hv := h.isCriticalPoint_vector F
  refine ⟨.ofBijective (fun n => Quot.mk _ ⟨⟨a, 0, F.vector n⟩, (hv n).1⟩) ⟨fun n m hnm => ?_,
    fun A => Quot.inductionOn A fun ⟨c, hc⟩ => ?_⟩, fun n => ⟨(hv n).1, rfl⟩⟩
  · have h1 := (h.eq_iff_rate_eq ⟨(hv n).1, rfl⟩ ⟨(hv m).1, rfl⟩).1 hnm
    rw [(hv n).2, (hv m).2] at h1
    exact F.strictMono_value.injective h1
  · obtain ⟨h1, h2, h3, -⟩ := h.isCriticalPoint_iff.1 hc
    obtain ⟨g, hg, h4⟩ := h.exists_gauge_form_eq h1.1.1 h3
    have hc' := hc.gauge h.contMDiff_field h.field_ne_zero h.isTame hg
    obtain ⟨φ, hφ⟩ : ∃ φ, c.gauge (e := e) he u g = ⟨a, 0, φ⟩ :=
      ⟨_, BlownUp.ext (h4 c.spinor) h2 rfl⟩
    rw [hφ] at hc'
    have h0 : φ ≠ 0 := fun h0 => by simpa [h0] using hc'.1.2.2
    obtain ⟨n, z, hn, -⟩ := F.exists_eq _ φ hc'.1.1.2 h0 hc'.reducibleDirac_eq
    refine ⟨n, (h.eq_iff_rate_eq ⟨(hv n).1, rfl⟩ ⟨hc, rfl⟩).2 ?_⟩
    rw [(hv n).2, ← hn, ← hφ, rate_gauge h.contMDiff_field h.field_ne_zero h.isTame hg hc.1.1]

variable {F} {N : ℤ ≃ CriticalClass he u q}
  (hN : ∀ n, (N n).IsRepresentedBy he u q ⟨a, 0, F.vector n⟩)

/-- There are no irreducible classes. -/
theorem HasOneZero.irreducibleClasses_eq_empty : irreducibleClasses he u q = ∅ := by
  refine eq_empty_of_forall_notMem fun A ⟨c, ⟨hc, _⟩, hr⟩ => ?_
  exact hr.ne' (h.isCriticalPoint_iff.1 hc).2.1

include hN

/-- The stable classes have the numbers `0, 1, …`. -/
theorem HasOneZero.mem_stableClasses_iff (n : ℤ) : N n ∈ stableClasses he u q ↔ 0 ≤ n := by
  rw [MonopoleFloer.mem_stableClasses_iff h.contMDiff_field h.field_ne_zero h.isTame (hN n),
    (h.isCriticalPoint_vector F n).2]
  refine ⟨fun h1 => not_lt.1 fun h2 => h1.2.not_gt (F.value_neg n h2), fun h1 =>
    ⟨rfl, F.value_pos n h1⟩⟩

/-- The unstable classes have the numbers `-1, -2, …`. -/
theorem HasOneZero.mem_unstableClasses_iff (n : ℤ) : N n ∈ unstableClasses he u q ↔ n < 0 := by
  rw [MonopoleFloer.mem_unstableClasses_iff h.contMDiff_field h.field_ne_zero h.isTame (hN n),
    (h.isCriticalPoint_vector F n).2]
  refine ⟨fun h1 => not_le.1 fun h2 => h1.2.not_gt (F.value_pos n h2), fun h1 =>
    ⟨rfl, F.value_neg n h1⟩⟩

variable [ConnectedSpace Y]

/-- **The trajectories** are the paths of sums of eigenvectors, up to gauge. -/
theorem HasOneZero.exists_gauge_eq_path {i j : ℤ} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory he u q (N i) (N j) γ) : (∀ t, (γ t).radius = 0) ∧
      ∃ g ∈ gaugeGroup Y, ∃ (z : ℤ →₀ ℂ) (hz : z.support.Nonempty),
        (fun t => (γ t).gauge (e := e) he u g) = F.path z ∧
          z.support.max' hz = i ∧ z.support.min' hz = j := by
  obtain ⟨b, hb, hb0, h1⟩ := h.exists_form_eq hγ
  obtain ⟨g, hg, h2⟩ := h.exists_gauge_form_eq hb hb0
  have h3 := hγ.gauge h.contMDiff_field h.field_ne_zero h.isTame hg
  obtain ⟨z, hz, h4, h5, h6⟩ := (h.isTrajectory_iff F
    (γ := fun t => (γ t).gauge (e := e) he u g) fun t => ⟨(congrArg
      (fun b => (gaugeField he u g (b, (γ t).spinor)).1) (h1 t).1).trans (h2 _), (h1 t).2⟩).1 h3
  refine ⟨fun t => (h1 t).2, g, hg, z, hz, h4, ?_, ?_⟩
  · exact N.injective ((hN _).choose_spec.symm.trans h5.choose_spec)
  · exact N.injective ((hN _).choose_spec.symm.trans h6.choose_spec)

/-- The dimension of a moduli space, also inside the boundary, is twice the difference of the
numbers. -/
private theorem HasOneZero.eq_of_hasDimensionWithin {i j : ℤ} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory he u q (N i) (N j) γ) {T : Set (ℝ → Tangent Y)} (hT : boundaryVariations ⊆ T)
    (hT' : ∀ g : Y → ℂ, ∀ v ∈ T, (fun t => turnTangent he u g (v t)) ∈ T) {k : ℕ}
    (hk : HasDimensionWithin he u q T γ k) : (k : ℤ) = 2 * (i - j) := by
  obtain ⟨-, g, hg, z, hz, h1, rfl, rfl⟩ := h.exists_gauge_eq_path hN hγ
  have h2 := HasDimensionWithin.gauge h.contMDiff_field h.field_ne_zero h.isTame hg hγ hT' hk
  rw [h1] at h2
  exact (h.hasDimensionWithin_path_iff F hz hT).1 h2

/-- **The dimension of a moduli space** is twice the difference of the numbers. -/
theorem HasOneZero.eq_of_hasDimension {i j : ℤ} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory he u q (N i) (N j) γ) {k : ℕ} :
    (HasDimension he u q γ k → (k : ℤ) = 2 * (i - j)) ∧
      (HasReducibleDimension he u q γ k → (k : ℤ) = 2 * (i - j)) :=
  ⟨h.eq_of_hasDimensionWithin hN hγ (subset_univ _) fun _ _ _ => mem_univ _,
    h.eq_of_hasDimensionWithin hN hγ subset_rfl fun _ _ hv => hv⟩

omit hN

/-- **The perturbation is admissible.** -/
theorem HasOneZero.isAdmissiblePerturbation : IsAdmissiblePerturbation he u q := by
  refine ⟨fun c hc => h.isNondegenerate hc, fun A B γ hγ => ?_,
    fun h1 => (h1 ⟨a, h.contMDiff, h.starCurvature_eq_zero⟩).elim⟩
  obtain ⟨b, hb, hb0, h1⟩ := h.exists_form_eq hγ
  have h' := h.of_starCurvature_eq_zero hb hb0
  obtain ⟨F⟩ := h'.nonempty_diracBasis
  obtain ⟨z, hz, rfl, -⟩ := (h'.isTrajectory_iff F h1).1 hγ
  exact h'.isRegularAt_path F hγ

/-- **There are no rigid trajectories**, since all dimensions are even. -/
theorem HasOneZero.rigidTrajectories_eq_empty (A B : CriticalClass he u q) :
    rigidTrajectories he u q A B = ∅ ∧ rigidReducibleTrajectories he u q A B = ∅ := by
  obtain ⟨F⟩ := h.nonempty_diracBasis
  obtain ⟨N, hN⟩ := h.exists_equiv F
  obtain ⟨i, rfl⟩ := N.surjective A
  obtain ⟨j, rfl⟩ := N.surjective B
  refine ⟨eq_empty_of_forall_notMem fun P ⟨γ, hγ, _, hk, _⟩ => ?_,
    eq_empty_of_forall_notMem fun P ⟨γ, hγ, _, _, hk, _⟩ => ?_⟩
  · have h1 := (h.eq_of_hasDimension hN hγ).1 hk
    omega
  · have h1 := (h.eq_of_hasDimension hN hγ).2 hk
    omega

end MonopoleFloer
