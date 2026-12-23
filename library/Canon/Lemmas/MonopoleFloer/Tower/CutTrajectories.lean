/-
The trajectories that the map `U` of monopole Floer theory counts for a single reducible zero.
-/
import Canon.Lemmas.MonopoleFloer.Tower.Flow
import Canon.Lemmas.MonopoleFloer.Tower.Numbers

/-!
# The trajectories that the map `U` counts

Let the gradient have one zero up to gauge, and let a section of the line bundle of a basepoint be
complex linear in the spinor and vanish at no critical point.  Then it is generic.  Moduli spaces of
dimension two join neighbouring classes, and the section vanishes on one trajectory of each.

## Main results

* `MonopoleFloer.HasOneZero.isGenericSection`: the section is generic.
* `MonopoleFloer.HasOneZero.cutTrajectories_eq_singleton`: the trajectories that `U` counts.
* `MonopoleFloer.HasOneZero.cutTrajectories_eq_empty`: there are no others.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul)

noncomputable section

namespace MonopoleFloer

/-- Paths have the same orbit if one is a gauge transform of the other. -/
private theorem gaugeOrbit_eq_iff {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} (hu0 : ∀ y, u y ≠ 0) {γ γ' : ℝ → BlownUp Y} :
    gaugeOrbit (e := e) he u γ = gaugeOrbit (e := e) he u γ' ↔
      ∃ g ∈ gaugeGroup Y, γ' = fun t => (γ t).gauge (e := e) he u g := by
  have h := setOf_eq_setOf_iff (equivalence_gauge (he := he) hu0 ⊥) (a := γ) (b := γ')
  simp only [AddSubgroup.mem_bot, exists_eq_left, add_zero] at h
  exact h

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}
  (h : HasOneZero he u q a) (F : DiracBasis he u q a) {σ : BlownUp Y → ℂ}
  (hl : ∀ b r φ η, IsSmoothField (b, φ) → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η → ∀ z : ℂ,
    σ ⟨b, r, fun y => φ y + spinorSMul (direction he u y) z (η y)⟩ =
      σ ⟨b, r, φ⟩ + z * σ ⟨b, r, η⟩)

include h hl

omit [ConnectedSpace Y] in
/-- The section is real linear in the spinor. -/
private theorem HasOneZero.apply_add_smul (r c : ℝ) {φ η : Y → ℍ[ℝ]}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η) :
    σ ⟨a, r, φ + c • η⟩ = σ ⟨a, r, φ⟩ + c * σ ⟨a, r, η⟩ := by
  rw [← hl a r φ η ⟨h.contMDiff, hφ⟩ hη c]
  exact congrArg σ (BlownUp.ext rfl rfl (funext fun y => by
    simp [spinorSMul, Quaternion.mul_coe_eq_smul]))

omit [ConnectedSpace Y] in
/-- The section vanishes at the zero spinor. -/
private theorem HasOneZero.apply_zero (r : ℝ) : σ ⟨a, r, 0⟩ = 0 := by
  simpa using h.apply_add_smul hl r 1 (φ := 0) (η := 0) contMDiff_const contMDiff_const

omit [ConnectedSpace Y] in
/-- The section on a solution of the linear flow equation. -/
theorem HasOneZero.apply_flow (z : ℤ →₀ ℂ) :
    σ ⟨a, 0, F.flow z 0⟩ = ∑ n ∈ z.support, z n * σ ⟨a, 0, F.vector n⟩ := by
  have h1 (s : Finset ℤ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (∑ n ∈ s, F.line n (z n)) ∧
      σ ⟨a, 0, ∑ n ∈ s, F.line n (z n)⟩ = ∑ n ∈ s, z n * σ ⟨a, 0, F.vector n⟩ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨contMDiff_const, h.apply_zero hl 0⟩
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, add_comm, add_comm (z k * _), ← ih.2]
      exact ⟨ih.1.add (F.contMDiff_line h k _), hl a 0 _ _ ⟨h.contMDiff, ih.1⟩
        (F.contMDiff_vector k) (z k)⟩
  rw [F.flow_eq, ← (h1 z.support).2]
  simp

omit [ConnectedSpace Y] in
/-- The zeros of the section on the paths of the solutions. -/
private theorem HasOneZero.apply_path_eq_zero_iff {z : ℤ →₀ ℂ} (hz : z ≠ 0) :
    σ (F.path z 0) = 0 ↔ ∑ n ∈ z.support, z n * σ ⟨a, 0, F.vector n⟩ = 0 := by
  have h1 := (Real.sqrt_pos.2 (F.integral_norm_sq_flow_pos h hz 0)).ne'
  have h2 := h.apply_add_smul hl 0 (√(∫ y, ‖F.flow z 0 y‖ ^ 2 ∂frameVolume e))⁻¹ (φ := 0)
    contMDiff_const ((F.isSmoothFunctionFamily_flow h z).contMDiff 0)
  rw [zero_add, h.apply_zero hl, zero_add, h.apply_flow F hl] at h2
  rw [DiracBasis.path, h2, mul_eq_zero]
  simp [h1]

omit [ConnectedSpace Y] in
/-- The derivative of the section, at a spinor on which it vanishes, along a second spinor without
its part along the first. -/
theorem HasOneZero.deriv_apply_move {φ ψ : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) (hφ0 : σ ⟨a, 0, φ⟩ = 0) (r c : ℝ) :
    deriv (fun s : ℝ => σ (BlownUp.move ⟨a, 0, φ⟩ s (0, 0, r • (ψ - c • φ)))) 0 =
      r * σ ⟨a, 0, ψ⟩ := by
  have h1 (s : ℝ) : σ (BlownUp.move ⟨a, 0, φ⟩ s (0, 0, r • (ψ - c • φ))) =
      s * (r * σ ⟨a, 0, ψ⟩) := by
    have h2 : BlownUp.move ⟨a, 0, φ⟩ s (0, 0, r • (ψ - c • φ)) =
        ⟨a, 0, 0 + (1 - s * r * c) • φ + (s * r) • ψ⟩ :=
      BlownUp.ext (by simp [BlownUp.move]) (by simp [BlownUp.move]) (by
        simp only [BlownUp.move]
        module)
    have h3 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (0 + (1 - s * r * c) • φ) :=
      contMDiff_const.add (((1 - s * r * c) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hφ)
    rw [h2, h.apply_add_smul hl 0 _ h3 hψ, h.apply_add_smul hl 0 _ (φ := 0) contMDiff_const hφ,
      h.apply_zero hl, hφ0]
    push_cast
    ring
  rw [funext h1]
  simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const _).deriv

/-- **The section is generic.** -/
theorem HasOneZero.isGenericSection {p : Y} (hσ : IsBasepointSection e (direction he u) p σ)
    (h0 : ∀ c, IsCriticalPoint he u q c → σ c ≠ 0) : IsGenericSection he u q p σ := by
  refine ⟨hσ, fun A B γ hγ hγ0 => ?_⟩
  obtain ⟨b, hb, hb0, h1⟩ := h.exists_form_eq hγ
  have h' := h.of_starCurvature_eq_zero hb hb0
  obtain ⟨F⟩ := h'.nonempty_diracBasis
  obtain ⟨z, hz, rfl, -⟩ := (h'.isTrajectory_iff F h1).1 hγ
  suffices h2 : IsTransverseAt he u q σ boundaryVariations (F.path z) from
    ⟨fun w => (h2 w).imp fun _ h => ⟨trivial, h.2⟩, fun _ => h2⟩
  intro w
  have hk := h0 _ (h'.isCriticalPoint_vector F (z.support.min' hz)).1
  set k := z.support.min' hz
  obtain ⟨v, hv, hd, hv0, hv1⟩ := h'.exists_variation F hz
    (x := Finsupp.single k (w / σ ⟨b, 0, F.vector k⟩)) fun n hn => by
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hn)]
      exact ⟨le_rfl, Finset.min'_le_max' _ hz⟩
  have h2 : σ ⟨b, 0, F.flow (.single k (w / σ ⟨b, 0, F.vector k⟩)) 0⟩ = w := by
    rw [h'.apply_flow F hl]
    by_cases hw : w = 0
    · simp [hw]
    · simp [Finsupp.support_single _ (div_ne_zero hw hk), hk]
  refine ⟨v, hv, hd, hv0, ?_⟩
  have h3 := h'.deriv_apply_move hl (hγ.2.1 0).1.2
    ((F.isSmoothFunctionFamily_flow h' (.single k (w / σ ⟨b, 0, F.vector k⟩))).contMDiff 0) hγ0 1
      (∫ y, ⟪(F.path z 0).spinor y, F.flow (.single k (w / σ ⟨b, 0, F.vector k⟩)) 0 y⟫
        ∂frameVolume e)
  rw [h2, one_smul, Complex.ofReal_one, one_mul] at h3
  rw [sectionDeriv, hv1]
  exact h3

omit hl [ConnectedSpace Y] in
/-- Complex multiples of a solution of the linear flow equation. -/
private theorem HasOneZero.flow_smul (w : ℂ) (z : ℤ →₀ ℂ) (t : ℝ) (y : Y) :
    F.flow (w • z) t y = spinorSMul (direction he u y) w (F.flow z t y) := by
  have h1 := SeibergWitten.direction_sq_add_sq_add_sq he u (h.field_ne_zero y)
  rw [DiracBasis.flow, DiracBasis.flow, Finsupp.sum_smul_index (by simp [spinorSMul]), Finsupp.sum,
    Finsupp.sum, spinorSMul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← spinorSMul, SeibergWitten.spinorSMul_smul, SeibergWitten.spinorSMul_spinorSMul h1,
    mul_comm (z n)]

omit hl [ConnectedSpace Y] in
/-- Complex multiples of a solution have the same path up to gauge. -/
private theorem HasOneZero.path_smul {w : ℂ} (hw : w ≠ 0) (z : ℤ →₀ ℂ) :
    ∃ g ∈ gaugeGroup Y, F.path (w • z) = fun t => (F.path z t).gauge (e := e) he u g := by
  have h1 (y : Y) := SeibergWitten.direction_sq_add_sq_add_sq he u (h.field_ne_zero y)
  have hw' := norm_ne_zero_iff.2 hw
  have hw1 : ‖w / ‖w‖‖ = 1 := by simp [hw]
  have h2 (y : Y) (ψ : ℍ[ℝ]) : spinorSMul (direction he u y) w ψ =
      ‖w‖ • spinorSMul (direction he u y) (w / ‖w‖) ψ := by
    rw [spinorSMul_re_add_im, spinorSMul_re_add_im _ (w / ‖w‖), smul_add, smul_smul, smul_smul,
      Complex.div_ofReal_re, Complex.div_ofReal_im, mul_div_cancel₀ _ hw', mul_div_cancel₀ _ hw']
  refine ⟨fun _ => w / ‖w‖, const_mem_gaugeGroup hw1, funext fun t =>
    BlownUp.ext (funext fun y => funext fun k => ?_) rfl (funext fun y => ?_)⟩
  · simp [DiracBasis.path, BlownUp.gauge, gaugeField, FrameHodge.frameDeriv_constant]
  · have h3 : ∫ y, ‖F.flow (w • z) t y‖ ^ 2 ∂frameVolume e =
        ‖w‖ ^ 2 * ∫ y, ‖F.flow z t y‖ ^ 2 ∂frameVolume e := by
      simp_rw [h.flow_smul F, h2, norm_smul, norm_norm, SeibergWitten.norm_spinorSMul (h1 _) hw1,
        mul_pow, integral_const_mul]
    change (√(∫ y, ‖F.flow (w • z) t y‖ ^ 2 ∂frameVolume e))⁻¹ • F.flow (w • z) t y =
      spinorSMul (direction he u y) (w / ‖w‖)
        ((√(∫ y, ‖F.flow z t y‖ ^ 2 ∂frameVolume e))⁻¹ • F.flow z t y)
    rw [h3, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg w), h.flow_smul F, h2,
      SeibergWitten.spinorSMul_smul, smul_smul, mul_inv_rev, inv_mul_cancel_right₀ hw']

/-- The coefficients of the trajectory from the class `n + 1` to the class `n` on which the section
vanishes. -/
def DiracBasis.cut (F : DiracBasis he u q a) (σ : BlownUp Y → ℂ) (n : ℤ) : ℤ →₀ ℂ :=
  .single (n + 1) (σ ⟨a, 0, F.vector n⟩) - .single n (σ ⟨a, 0, F.vector (n + 1)⟩)

variable (h0 : ∀ c, IsCriticalPoint he u q c → σ c ≠ 0)
include h0

omit hl [ConnectedSpace Y] in
/-- Both coefficients are not zero. -/
theorem HasOneZero.support_cut (n : ℤ) : (F.cut σ n).support = {n, n + 1} := by
  have h1 (k : ℤ) := h0 _ (h.isCriticalPoint_vector F k).1
  ext k
  by_cases hk : k = n
  · subst hk
    simp [DiracBasis.cut, h1]
  · by_cases hk' : k = n + 1
    · subst hk'
      simp [DiracBasis.cut, h1]
    · simp [DiracBasis.cut, hk, hk']

omit hl [ConnectedSpace Y] in
/-- Coefficients of these two classes on which the section vanishes are a complex multiple. -/
theorem HasOneZero.eq_smul_cut {n : ℤ} {z : ℤ →₀ ℂ} (hz : z.support ⊆ {n, n + 1})
    (hz0 : ∑ k ∈ z.support, z k * σ ⟨a, 0, F.vector k⟩ = 0) :
    z = (z (n + 1) / σ ⟨a, 0, F.vector n⟩) • F.cut σ n := by
  have hn := h0 _ (h.isCriticalPoint_vector F n).1
  rw [Finset.sum_subset hz fun k _ hk => by simp [Finsupp.notMem_support_iff.1 hk],
    Finset.sum_pair (by simp)] at hz0
  ext1 k
  by_cases hk : k = n
  · subst hk
    simp [DiracBasis.cut]
    field_simp
    linear_combination hz0
  · by_cases hk' : k = n + 1
    · subst hk'
      simp [DiracBasis.cut, hn]
    · have h7 : z k = 0 := Finsupp.notMem_support_iff.1 fun h7 => by
        simpa [hk, hk'] using hz h7
      simp [DiracBasis.cut, hk, hk', h7]

omit [ConnectedSpace Y] in
/-- The section vanishes on the path of these coefficients. -/
theorem HasOneZero.apply_path_cut (n : ℤ) : σ (F.path (F.cut σ n) 0) = 0 := by
  have h1 := h.support_cut F h0 n
  refine (h.apply_path_eq_zero_iff F hl (Finsupp.support_nonempty_iff.1 (by simp [h1]))).2 ?_
  rw [h1, Finset.sum_pair (by simp)]
  simp [DiracBasis.cut, mul_comm]

variable {F} {N : ℤ ≃ CriticalClass he u q}
  (hN : ∀ n, (N n).IsRepresentedBy he u q ⟨a, 0, F.vector n⟩)
include hN

/-- The trajectory on which the section vanishes. -/
private theorem HasOneZero.isTrajectory_cut (n : ℤ) :
    IsTrajectory he u q (N (n + 1)) (N n) (F.path (F.cut σ n)) ∧
      σ (F.path (F.cut σ n) 0) = 0 ∧ HasDimension he u q (F.path (F.cut σ n)) 2 ∧
        HasReducibleDimension he u q (F.path (F.cut σ n)) 2 := by
  have h1 := h.support_cut F h0 n
  have h2 : (F.cut σ n).support.Nonempty := by simp [h1]
  have h3 : (F.cut σ n).support.max' h2 = n + 1 := by simp [h1]
  have h4 : (F.cut σ n).support.min' h2 = n := by simp [h1]
  have h5 : (2 : ℤ) = 2 * ((F.cut σ n).support.max' h2 - (F.cut σ n).support.min' h2) := by
    rw [h3, h4]
    ring
  refine ⟨(h.isTrajectory_iff F fun t => ⟨rfl, rfl⟩).2 ⟨_, h2, rfl, ?_, ?_⟩,
    h.apply_path_cut F hl h0 n, (h.hasDimensionWithin_path_iff F h2 (subset_univ _)).2 h5,
    (h.hasDimensionWithin_path_iff F h2 subset_rfl).2 h5⟩
  · rw [h3]
    exact hN _
  · rw [h4]
    exact hN _

/-- The section vanishes on one trajectory up to gauge. -/
private theorem HasOneZero.gaugeOrbit_eq {p : Y} (hσ : IsBasepointSection e (direction he u) p σ)
    {n : ℤ} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q (N (n + 1)) (N n) γ)
    (hγ0 : σ (γ 0) = 0) :
    gaugeOrbit (e := e) he u γ = gaugeOrbit (e := e) he u (F.path (F.cut σ n)) := by
  obtain ⟨-, g, hg, z, hz, h1, h2, h3⟩ := h.exists_gauge_eq_path hN hγ
  have hs (k : ℤ) := h0 _ (h.isCriticalPoint_vector F k).1
  have h4 : z.support = {n, n + 1} := by
    refine Finset.Subset.antisymm (fun k hk => ?_) (Finset.insert_subset
      (h3 ▸ z.support.min'_mem hz) (Finset.singleton_subset_iff.2 (h2 ▸ z.support.max'_mem hz)))
    have h5 := z.support.min'_le k hk
    have h6 := z.support.le_max' k hk
    rw [Finset.mem_insert, Finset.mem_singleton]
    omega
  have h5 : σ (F.path z 0) = 0 := by
    rw [← h1, ((isBasepointSection_direction_iff he u).1 hσ).1 _ g hg (hγ.2.1 0).1, hγ0, mul_zero]
  have h6 := h.eq_smul_cut F h0 h4.subset
    ((h.apply_path_eq_zero_iff F hl (Finsupp.support_nonempty_iff.1 hz)).1 h5)
  have h7 : z (n + 1) ≠ 0 := Finsupp.mem_support_iff.1 (by simp [h4])
  obtain ⟨g', hg', h8⟩ := h.path_smul F (div_ne_zero h7 (hs n)) (F.cut σ n)
  rw [← h6] at h8
  rw [(gaugeOrbit_eq_iff h.field_ne_zero).2 ⟨g, hg, h1.symm⟩,
    (gaugeOrbit_eq_iff h.field_ne_zero).2 ⟨g', hg', h8⟩]

/-- **The trajectories that the map `U` counts** between neighbouring classes. -/
theorem HasOneZero.cutTrajectories_eq_singleton {p : Y}
    (hσ : IsBasepointSection e (direction he u) p σ) (n : ℤ) :
    cutTrajectories he u q σ (N (n + 1)) (N n) = {gaugeOrbit he u (F.path (F.cut σ n))} ∧
      cutReducibleTrajectories he u q σ (N (n + 1)) (N n) =
        {gaugeOrbit he u (F.path (F.cut σ n))} := by
  obtain ⟨h1, h2, h3, h4⟩ := h.isTrajectory_cut hl h0 hN n
  refine ⟨Subset.antisymm ?_ (singleton_subset_iff.2 ⟨_, h1, h3, h2, rfl⟩),
    Subset.antisymm ?_ (singleton_subset_iff.2 ⟨_, h1, fun _ => rfl, h4, h2, rfl⟩)⟩
  · rintro _ ⟨γ, hγ, -, hγ0, rfl⟩
    exact h.gaugeOrbit_eq hl h0 hN hσ hγ hγ0
  · rintro _ ⟨γ, hγ, -, -, hγ0, rfl⟩
    exact h.gaugeOrbit_eq hl h0 hN hσ hγ hγ0

omit hl h0 in
/-- There are no such trajectories between other classes. -/
theorem HasOneZero.cutTrajectories_eq_empty {i j : ℤ} (hij : i ≠ j + 1) :
    cutTrajectories he u q σ (N i) (N j) = ∅ ∧
      cutReducibleTrajectories he u q σ (N i) (N j) = ∅ := by
  refine ⟨eq_empty_of_forall_notMem fun P ⟨γ, hγ, hk, _⟩ => hij ?_,
    eq_empty_of_forall_notMem fun P ⟨γ, hγ, _, hk, _⟩ => hij ?_⟩
  · have h1 := (h.eq_of_hasDimension hN hγ).1 hk
    push_cast at h1
    linarith
  · have h1 := (h.eq_of_hasDimension hN hγ).2 hk
    push_cast at h1
    linarith

end MonopoleFloer
