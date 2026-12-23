/-
Paths on the blow-up that converge, and their triples in Coulomb gauge.
-/
import Canon.Lemmas.MonopoleFloer.Push.CoulombGauges
import Canon.Lemmas.MonopoleFloer.Push.PairLimits
import Canon.Lemmas.MonopoleFloer.Signs.GaugeTransforms

/-!
# Limits of paths and of their triples

Paths on the blow-up converge, uniformly in the time and up to gauge transformations, if and only if
their triples in Coulomb gauge do so in every order, at each time up to a rotation.

## Main results

* `MonopoleFloer.tendsToPath_of_embed`: triples that converge.
* `MonopoleFloer.TendsToPath.exists_isCoulombPath`: paths that converge, in every Coulomb gauge of
  the limit.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields contMDiff_slice jetNorm jetNorm_clm_le jetNorm_nonneg
  jetNorm_add_le)
open FarTopology.InstantonClosed.Cylinder (exists_norm_le_of_tendsto)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (rotate)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

section Points

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {c c' : BlownUp Y}
  (hc : IsConfiguration e c) (hc' : IsConfiguration e c') {m : ℕ} {r R : ℝ}

include he hc

/-- The norm of the spinor of a point, and its radius, in terms of its pair. -/
theorem radius_le_fieldNorm_toPair : 1 + c.radius ≤ fieldNorm e m c.toPair ∧
    fieldNorm e m (0, c.spinor) ≤ fieldNorm e m c.toPair := by
  have h0 : IsSmoothField ((0, c.spinor) : Field Y) := ⟨contMDiff_const, hc.1.2⟩
  have h1 (k : ℕ) : (1 + c.radius) * fieldNorm e k (0, c.spinor) ≤ fieldNorm e k c.toPair := by
    have h2 := fieldNorm_smul he k h0 (1 + c.radius)
    rw [abs_of_nonneg (by linarith [hc.2.1]), Prod.smul_mk, smul_zero] at h2
    exact h2.symm.trans_le (fieldNorm_snd_le he hc.isSmoothField_toPair)
  have h2 := h1 0
  rw [fieldNorm_spinor, hc.2.2, Real.sqrt_one, mul_one] at h2
  refine ⟨h2.trans (fieldNorm_mono (Nat.zero_le m) _), le_trans ?_ (h1 m)⟩
  exact le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith [hc.2.1])

include hc'

/-- The pairs of points that are near each other. -/
theorem IsNear.fieldNorm_toPair_le (h : IsNear e m r c c')
    (hR : fieldNorm e m c.toPair ≤ R) :
    fieldNorm e m (c'.toPair - c.toPair) ≤ (2 * R + r) * r := by
  have h0 : IsSmoothField ((0, c.spinor) : Field Y) := ⟨contMDiff_const, hc.1.2⟩
  have h2 : IsSmoothField ((c'.form - c.form, c'.spinor - c.spinor) : Field Y) :=
    ⟨hc'.1.1.sub hc.1.1, hc'.1.2.sub hc.1.2⟩
  have h3 : IsSmoothField ((0, c'.spinor - c.spinor) : Field Y) := ⟨contMDiff_const, h2.2⟩
  have h4 : c'.toPair - c.toPair = (c'.form - c.form, c'.spinor - c.spinor) +
      c'.radius • (0, c'.spinor - c.spinor) + (c'.radius - c.radius) • (0, c.spinor) := by
    refine Prod.ext (by simp [BlownUp.toPair]) ?_
    simp only [BlownUp.toPair, Prod.snd_sub, Prod.snd_add, Prod.smul_snd]
    module
  have h5 := fieldNorm_add_le he m (isSmoothField_add_smul h2 h3 c'.radius)
    (isSmoothField_smul h0 (c'.radius - c.radius))
  have h6 := fieldNorm_add_le he m h2 (isSmoothField_smul h3 c'.radius)
  rw [fieldNorm_smul he m h3, abs_of_nonneg hc'.2.1] at h6
  rw [fieldNorm_smul he m h0, ← h4] at h5
  obtain ⟨h7, h8⟩ := radius_le_fieldNorm_toPair (m := m) he hc
  have h9 := fieldNorm_snd_le (k := m) he h2
  have h10 := (abs_lt.1 h.2).2
  have h11 : 0 ≤ fieldNorm e m (0, c.spinor) := Real.sqrt_nonneg _
  have h12 : 0 ≤ fieldNorm e m (0, c'.spinor - c.spinor) := Real.sqrt_nonneg _
  have h13 := h.1
  have h14 := hc'.2.1
  have h15 := mul_le_mul h.2.le (h8.trans hR) h11 ((abs_nonneg _).trans h.2.le)
  have h16 := mul_le_mul (show c'.radius ≤ R - 1 + r by linarith) (h9.trans h13.le) h12
    (by linarith)
  linarith

/-- Points are near each other if their pairs are. -/
theorem isNear_of_toPair (h : fieldNorm e m (c'.toPair - c.toPair) < r)
    (hR : fieldNorm e m c.toPair ≤ R) : IsNear e m ((2 + R) * r) c c' := by
  have h0 : IsSmoothField ((0, c.spinor) : Field Y) := ⟨contMDiff_const, hc.1.2⟩
  have h1 : IsSmoothField ((0, (1 + c.radius) • c.spinor) : Field Y) :=
    ⟨contMDiff_const, hc.isSmoothField_toPair.2⟩
  have h1' : IsSmoothField ((0, (1 + c'.radius) • c'.spinor) : Field Y) :=
    ⟨contMDiff_const, hc'.isSmoothField_toPair.2⟩
  have h2 : IsSmoothField (c'.toPair - c.toPair) :=
    ⟨hc'.isSmoothField_toPair.1.sub hc.isSmoothField_toPair.1,
      hc'.isSmoothField_toPair.2.sub hc.isSmoothField_toPair.2⟩
  have h3 : IsSmoothField ((0, (c'.toPair - c.toPair).2) : Field Y) := ⟨contMDiff_const, h2.2⟩
  -- the radii
  have hnorm {c : BlownUp Y} (hc : IsConfiguration e c) :
      fieldNorm e 0 (0, (1 + c.radius) • c.spinor) = 1 + c.radius := by
    have h4 := fieldNorm_smul he 0 (x := (0, c.spinor)) ⟨contMDiff_const, hc.1.2⟩ (1 + c.radius)
    rwa [fieldNorm_spinor, hc.2.2, Real.sqrt_one, mul_one, Prod.smul_mk, smul_zero,
      abs_of_nonneg (by linarith [hc.2.1])] at h4
  have h4 : |c'.radius - c.radius| ≤ fieldNorm e m (c'.toPair - c.toPair) := by
    have h5 := ((fieldNorm_snd_le (k := 0) he h2).trans (fieldNorm_mono (Nat.zero_le m) _))
    have h6 := fieldNorm_add_le he 0 h1 h3
    have h7 := fieldNorm_add_le he 0 h1' (isSmoothField_smul h3 (-1))
    rw [fieldNorm_smul he 0 h3, abs_neg, abs_one, one_mul, hnorm hc'] at h7
    rw [hnorm hc] at h6
    have h8 : ((0, (1 + c.radius) • c.spinor) : Field Y) + (0, (c'.toPair - c.toPair).2) =
        (0, (1 + c'.radius) • c'.spinor) :=
      Prod.ext (add_zero _) (add_sub_cancel ((1 + c.radius) • c.spinor) _)
    have h9 : ((0, (1 + c'.radius) • c'.spinor) : Field Y) +
        (-1 : ℝ) • (0, (c'.toPair - c.toPair).2) = (0, (1 + c.radius) • c.spinor) := by
      rw [← h8]
      module
    rw [h8, hnorm hc'] at h6
    rw [h9, hnorm hc] at h7
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨-, h5⟩ := radius_le_fieldNorm_toPair (m := m) he hc
  have hr : 0 < r := (Real.sqrt_nonneg _).trans_lt h
  have hR0 : 0 ≤ R := (Real.sqrt_nonneg _).trans hR
  have hd : 0 < 1 + c'.radius := by linarith [hc'.2.1]
  refine ⟨?_, (h4.trans_lt h).trans_le (by nlinarith)⟩
  have h6 : ((c'.form - c.form, c'.spinor - c.spinor) : Field Y) =
      ((c'.toPair - c.toPair).1, 0) + ((1 + c'.radius)⁻¹ • (0, (c'.toPair - c.toPair).2) +
        (-((1 + c'.radius)⁻¹ * (c'.radius - c.radius))) • (0, c.spinor)) := by
    refine Prod.ext (by simp [BlownUp.toPair]) ?_
    simp only [BlownUp.toPair, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, zero_add]
    rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
    have h7 : (1 + c'.radius)⁻¹ * (1 + c.radius) =
        1 - (1 + c'.radius)⁻¹ * (c'.radius - c.radius) := by
      field_simp
      ring
    rw [h7]
    module
  have h7 := fieldNorm_add_le he m (x := ((c'.toPair - c.toPair).1, 0)) ⟨h2.1, contMDiff_const⟩
    (isSmoothField_add_smul (isSmoothField_smul h3 (1 + c'.radius)⁻¹) h0
      (-((1 + c'.radius)⁻¹ * (c'.radius - c.radius))))
  have h8 := fieldNorm_add_le he m (isSmoothField_smul h3 (1 + c'.radius)⁻¹)
    (isSmoothField_smul h0 (-((1 + c'.radius)⁻¹ * (c'.radius - c.radius))))
  rw [← h6] at h7
  rw [fieldNorm_smul he m h3, fieldNorm_smul he m h0, abs_neg, abs_mul] at h8
  have h9 : |(1 + c'.radius)⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.2 hd)]
    exact inv_le_one_of_one_le₀ (by linarith [hc'.2.1])
  have h10 := fieldNorm_snd_le (k := m) he h2
  have h11 := fieldNorm_fst_le (k := m) he h2
  have h12 : 0 ≤ fieldNorm e m (0, (c'.toPair - c.toPair).2) := Real.sqrt_nonneg _
  have h13 : 0 ≤ fieldNorm e m (0, c.spinor) := Real.sqrt_nonneg _
  have h14 := mul_le_mul_of_nonneg_right h9 h12
  have h15 := mul_le_mul (mul_le_mul h9 (h4.trans h.le) (abs_nonneg _) zero_le_one) (h5.trans hR)
    h13 (by linarith)
  linarith

omit [CompactSpace Y] he in
/-- A gauge transformation keeps points near each other. -/
theorem IsNear.gauge {u : (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {g : Y → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hC' : ∀ w, IsSmoothField w →
      fieldNorm e m (turnField he u g w) ≤ C * fieldNorm e m w) (h : IsNear e m r c c') :
    IsNear e m ((C + 1) * r) (c.gauge (e := e) he u g) (c'.gauge (e := e) he u g) := by
  have h0 : 0 ≤ fieldNorm e m (c'.form - c.form, c'.spinor - c.spinor) := Real.sqrt_nonneg _
  have h1 := gaugeField_add_smul (he := he) (u := u) (g := g) (c.form, c.spinor)
    (c'.form - c.form, c'.spinor - c.spinor) 1
  rw [one_smul, one_smul, Prod.mk_add_mk, add_sub_cancel, add_sub_cancel,
    ← sub_eq_iff_eq_add'] at h1
  have h2 := hC' (c'.form - c.form, c'.spinor - c.spinor) ⟨hc'.1.1.sub hc.1.1, hc'.1.2.sub hc.1.2⟩
  refine ⟨(congrArg (fieldNorm e m) h1).trans_lt (h2.trans_lt ?_), ?_⟩
  · nlinarith [h.1]
  · have h3 := h.2
    have h4 : r ≤ (C + 1) * r := by nlinarith [h.1]
    exact h3.trans_le h4

end Points

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}

/-- The norms of the function and the pair of a triple. -/
theorem exists_fieldNorm_triple_le (hj : IsJetScale hT) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ w : FrameFields e.isFrame SpinorPair,
      fieldNorm e.toFun m (fun y _ => (extendedSection.symm ⇑w).1 y, 0) ≤ C * ‖hT.embed m w‖ ∧
        fieldNorm e.toFun m (extendedSection.symm ⇑w).2 ≤ C * ‖hT.embed m w‖ := by
  obtain ⟨A, hA⟩ := hj.exists_jetNorm_le m
  obtain ⟨B, hB⟩ := exists_fieldNorm_symm_le e.isFrame m
  set L := (ContinuousLinearMap.fst ℝ ℝ ((Fin 3 → ℝ) × ℍ[ℝ])).comp
    (extendedValue.symm : SpinorPair →L[ℝ] ℝ × (Fin 3 → ℝ) × ℍ[ℝ])
  refine ⟨max (|A| * (3 * (m + 1) * ‖L‖)) (|A| * |B|), by positivity, fun w => ?_⟩
  have h0 (w : FrameFields e.isFrame SpinorPair) := jetNorm_nonneg (e := e.toFun) m ⇑w
  have h1 : jetNorm e.toFun m ⇑w ≤ |A| * ‖hT.embed m w‖ :=
    (hA w).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (norm_nonneg _))
  have h2 {D : ℝ} (hD : 0 ≤ D) (h : |A| * D ≤ max (|A| * (3 * (m + 1) * ‖L‖)) (|A| * |B|)) :
      D * jetNorm e.toFun m ⇑w ≤ max (|A| * (3 * (m + 1) * ‖L‖)) (|A| * |B|) * ‖hT.embed m w‖ := by
    refine (mul_le_mul_of_nonneg_left h1 hD).trans ?_
    rw [← mul_assoc, mul_comm D]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  refine ⟨le_trans ?_ (h2 (by positivity) (le_max_left _ _)), ((hB _ w.contMDiff).trans
    (mul_le_mul_of_nonneg_right (le_abs_self B) (h0 w))).trans
      (h2 (abs_nonneg B) (le_max_right _ _))⟩
  have h3 := jetNorm_clm_le e.isFrame L m w.contMDiff
  have h4 : jetNorm e.toFun m (0 : Y → ℍ[ℝ]) ≤ 0 :=
    (jetNorm_clm_le e.isFrame (0 : SpinorPair →L[ℝ] ℍ[ℝ]) m w.contMDiff).trans_eq (by simp)
  refine (fieldNorm_le_jetNorm e.isFrame (h := (fun y _ => (extendedSection.symm ⇑w).1 y, 0))
    ⟨contMDiff_pi_space.2 fun _ => (isSmoothExtended_symm w.contMDiff).1, contMDiff_const⟩ m).trans
      ?_
  have h5 : jetNorm e.toFun m (extendedSection.symm ⇑w).1 ≤ ‖L‖ * jetNorm e.toFun m ⇑w := h3
  simp only [Fin.sum_univ_three]
  nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- The norm of a triple. -/
theorem exists_norm_embed_triple_le (hj : IsJetScale hT) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ w : FrameFields e.isFrame SpinorPair, ‖hT.embed m w‖ ≤
      C * (fieldNorm e.toFun m (fun y _ => (extendedSection.symm ⇑w).1 y, 0) +
        fieldNorm e.toFun m (extendedSection.symm ⇑w).2) := by
  obtain ⟨A, hA⟩ := hj.exists_norm_embed_le m
  obtain ⟨B, hB⟩ := exists_jetNorm_extendedSection_le e.isFrame m
  set L := (extendedValue : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] SpinorPair).comp
    (ContinuousLinearMap.inl ℝ ℝ ((Fin 3 → ℝ) × ℍ[ℝ]))
  refine ⟨|A| * (‖L‖ * 2 ^ m + |B|), by positivity, fun w => ?_⟩
  obtain ⟨h1, h2⟩ := isSmoothExtended_symm w.contMDiff
  have h3 : ⇑w = (fun y => L ((extendedSection.symm ⇑w).1 y)) +
      extendedSection (0, (extendedSection.symm ⇑w).2) := by
    conv_lhs => rw [← extendedSection.apply_symm_apply ⇑w]
    exact (congrArg extendedSection (Prod.ext (add_zero _).symm (zero_add _).symm)).trans
      (map_add extendedSection ((extendedSection.symm ⇑w).1, 0) (0, (extendedSection.symm ⇑w).2))
  have h4 : jetNorm e.toFun m ⇑w ≤ jetNorm e.toFun m (fun y => L ((extendedSection.symm ⇑w).1 y)) +
      jetNorm e.toFun m (extendedSection (0, (extendedSection.symm ⇑w).2)) := by
    conv_lhs => rw [h3]
    exact jetNorm_add_le e.isFrame m (L.contMDiff.comp h1)
      (contMDiff_extendedSection ⟨contMDiff_const, h2⟩)
  have h5 := (jetNorm_component_le e.isFrame (h := (fun y _ => (extendedSection.symm ⇑w).1 y, 0))
    ⟨contMDiff_pi_space.2 fun _ => h1, contMDiff_const⟩ m).2 0
  have h6 := (jetNorm_clm_le e.isFrame L m h1).trans (mul_le_mul_of_nonneg_left h5 (norm_nonneg L))
  have h7 := (hB _ h2).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (Real.sqrt_nonneg _))
  have h8 : 0 ≤ fieldNorm e.toFun m (fun y _ => (extendedSection.symm ⇑w).1 y, 0) :=
    Real.sqrt_nonneg _
  have h9 : 0 ≤ fieldNorm e.toFun m (extendedSection.symm ⇑w).2 := Real.sqrt_nonneg _
  refine (hA w).trans ((mul_le_mul_of_nonneg_right (le_abs_self A) (jetNorm_nonneg _ _)).trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (h4.trans ((add_le_add h6 h7).trans ?_)) (abs_nonneg A)
  have h10 : 0 ≤ ‖L‖ * 2 ^ m := by positivity
  have h11 := mul_nonneg h10 h9
  have h12 := mul_nonneg (abs_nonneg B) h8
  linarith

variable [T2Space Y] (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ} {s : ℝ}
  {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)} (h : IsCoulombFlow hT b lam J s q N)
  {p : Field Y → Field Y} (hp : IsTame e.isFrame u p) {a a' : CriticalClass e.isFrame u p}
  {γ : ℝ → BlownUp Y} (hγ : IsTrajectory e.isFrame u p a a' γ)
  {γ' : ℕ → ℝ → BlownUp Y}

include hu hu0 hp hγ

omit hp hγ hu hu0 [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  [CompactSpace Y] in
/-- The difference of the triples of two paths. -/
theorem IsCoulombPath.symm_sub {γ' : ℝ → BlownUp Y} {θ θ' : ℝ → Y → ℝ}
    {v v' : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v)
    (hv' : IsCoulombPath u γ' θ' v') (t : ℝ) :
    extendedSection.symm ⇑(v t - v' t) = (fun y => deriv (fun s => θ' s y - θ s y) t,
      ((γ t).gauge e.isFrame u fun y => Complex.exp (θ t y * Complex.I)).toPair -
        ((γ' t).gauge e.isFrame u fun y => Complex.exp (θ' t y * Complex.I)).toPair) := by
  have hd {θ : ℝ → Y → ℝ} (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × Y => θ p.1 p.2) (y : Y) : DifferentiableAt ℝ (fun s => θ s y) t := by
    have h1 := (hθ.comp (contMDiff_id.prodMk (contMDiff_const (c := y)))).contDiff
    exact h1.differentiable (by simp) t
  refine (congrArg extendedSection.symm (congrArg₂ (· - ·) (hv.coe_eq t) (hv'.coe_eq t))).trans ?_
  rw [← map_sub, LinearEquiv.symm_apply_apply]
  exact Prod.ext (funext fun y => (neg_sub_neg _ _).trans
    (deriv_fun_sub (hd hv'.contMDiff y) (hd hv.contMDiff y)).symm) rfl

omit hp hγ hu [T2Space Y] in
/-- Paths whose triples are near each other at a time. -/
private theorem exists_isNear_of_embed (hj : IsJetScale hT) (m : ℕ) (B : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ s > 0, ∀ (γ γ' : ℝ → BlownUp Y) (θ θ' : ℝ → Y → ℝ)
      (v v' : ℝ → FrameFields e.isFrame SpinorPair) (t : ℝ),
      IsCoulombPath u γ θ v → IsCoulombPath u γ' θ' v' → IsConfiguration e.toFun (γ t) →
      IsConfiguration e.toFun (γ' t) → ‖hT.embed m (v t)‖ ≤ B →
      ‖hT.embed m (v' t) - hT.embed m (v t)‖ < s →
      fieldNorm e.toFun m (fun y _ => deriv (fun s => θ' s y - θ s y) t, 0) < r ∧
      IsNear e.toFun m r ((γ t).gauge e.isFrame u fun y => Complex.exp (θ t y * Complex.I))
        ((γ' t).gauge e.isFrame u fun y => Complex.exp (θ' t y * Complex.I)) := by
  obtain ⟨C, hC, hC'⟩ := exists_fieldNorm_triple_le hj m
  set R := max (C * B) 0
  refine ⟨r / ((2 + R) * (C + 1)), by positivity, fun γ γ' θ θ' v v' t hv hv' hc hc' hB h => ?_⟩
  have h1 := hC' (v t - v' t)
  rw [map_sub, norm_sub_rev, hv.symm_sub hv'] at h1
  have h2 : C * ‖hT.embed m (v' t) - hT.embed m (v t)‖ < r / (2 + R) := by
    rw [← div_div, lt_div_iff₀ (by positivity)] at h
    nlinarith [norm_nonneg (hT.embed m (v' t) - hT.embed m (v t))]
  have h3 : r / (2 + R) ≤ r := div_le_self hr.le (by linarith [le_max_right (C * B) 0])
  refine ⟨(h1.1.trans_lt h2).trans_le h3, ?_⟩
  have hg := hc.gauge hn (hv.mem_gaugeGroup t) hu0
  have hg' := hc'.gauge hn (hv'.mem_gaugeGroup t) hu0
  have h4 := isNear_of_toPair (r := r / (2 + R)) (R := R) (m := m) e.isFrame hg hg' ?_ ?_
  · rwa [mul_div_cancel₀ r (by positivity)] at h4
  · rw [fieldNorm_sub_comm e.isFrame hg'.isSmoothField_toPair hg.isSmoothField_toPair]
    exact h1.2.trans_lt h2
  · have h5 := (hC' (v t)).2
    rw [hv.coe_eq, LinearEquiv.symm_apply_apply] at h5
    exact (h5.trans (mul_le_mul_of_nonneg_left hB hC)).trans (le_max_left _ _)

omit hp hγ hu [T2Space Y] in
/-- The triples of paths that are near each other at a time. -/
private theorem exists_embed_of_isNear (hj : IsJetScale hT) (m : ℕ) (B : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ s > 0, ∀ (γ γ' : ℝ → BlownUp Y) (θ θ' : ℝ → Y → ℝ)
      (v v' : ℝ → FrameFields e.isFrame SpinorPair) (t : ℝ),
      IsCoulombPath u γ θ v → IsCoulombPath u γ' θ' v' → IsConfiguration e.toFun (γ t) →
      IsConfiguration e.toFun (γ' t) → ‖hT.embed m (v t)‖ ≤ B →
      fieldNorm e.toFun m (fun y _ => deriv (fun s => θ' s y - θ s y) t, 0) < s →
      IsNear e.toFun m s ((γ t).gauge e.isFrame u fun y => Complex.exp (θ t y * Complex.I))
        ((γ' t).gauge e.isFrame u fun y => Complex.exp (θ' t y * Complex.I)) →
      ‖hT.embed m (v' t) - hT.embed m (v t)‖ < r := by
  obtain ⟨C, hC, hC'⟩ := exists_fieldNorm_triple_le hj m
  obtain ⟨D, hD, hD'⟩ := exists_norm_embed_triple_le hj m
  set R := max (C * B) 0
  have hR : 0 ≤ R := le_max_right _ _
  refine ⟨min 1 (r / ((D + 1) * (2 + 2 * R))), by positivity,
    fun γ γ' θ θ' v v' t hv hv' hc hc' hB h h' => ?_⟩
  set s := min 1 (r / ((D + 1) * (2 + 2 * R)))
  have hg := hc.gauge hn (hv.mem_gaugeGroup t) hu0
  have hg' := hc'.gauge hn (hv'.mem_gaugeGroup t) hu0
  have h1 := hD' (v t - v' t)
  rw [map_sub, norm_sub_rev, hv.symm_sub hv', fieldNorm_sub_comm e.isFrame
    hg.isSmoothField_toPair hg'.isSmoothField_toPair] at h1
  have h2 := h'.fieldNorm_toPair_le (R := R) e.isFrame hg hg' (by
    have h5 := (hC' (v t)).2
    rw [hv.coe_eq, LinearEquiv.symm_apply_apply] at h5
    exact (h5.trans (mul_le_mul_of_nonneg_left hB hC)).trans (le_max_left _ _))
  have h3 : s ≤ 1 := min_le_left _ _
  have h4 : (D + 1) * (s * (2 + 2 * R)) ≤ r := by
    have h5 := min_le_right 1 (r / ((D + 1) * (2 + 2 * R)))
    rw [le_div_iff₀ (by positivity)] at h5
    linarith
  have h5 : 0 < s := (Real.sqrt_nonneg _).trans_lt h
  have h6 : 0 < s * (2 + 2 * R) := by positivity
  refine (h1.trans (mul_le_mul_of_nonneg_left (add_le_add h.le h2) hD)).trans_lt ?_
  have h7 : s + (2 * R + s) * s ≤ s * (2 + 2 * R) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h7 hD]

include h

/-- **Triples that are near each other** belong to paths that converge. -/
theorem tendsToPath_of_embed {θ : ℝ → Y → ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair}
    (hθ : IsCoulombGauge e.isFrame u γ θ) (hv : IsCoulombPath u γ θ v)
    {g' : ℕ → Y → ℂ} {θ' : ℕ → ℝ → Y → ℝ} {v' : ℕ → ℝ → FrameFields e.isFrame SpinorPair}
    (h' : ∀ᶠ n in atTop, (∀ t, IsConfiguration e.toFun (γ' n t)) ∧ g' n ∈ gaugeGroup Y ∧
      IsCoulombGauge e.isFrame u (fun t => (γ' n t).gauge e.isFrame u (g' n)) (θ' n) ∧
      IsCoulombPath u (fun t => (γ' n t).gauge e.isFrame u (g' n)) (θ' n) (v' n))
    (hlim : ∀ m r, 0 < r → ∀ᶠ n in atTop, ∀ t, ∃ α,
      ‖hT.embed m (v' n t) - rotate J α (hT.embed m (v t))‖ < r) :
    TendsToPath e.isFrame u γ' γ := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hJ := h.isCircleAction_phase hu0
  obtain ⟨v₁, -, -, x, x', hv₁, -, -, -, -, hl⟩ := hθ.exists_isCoulombPath hu hu0 hp hγ (hT := hT)
  obtain rfl : v₁ = v := funext fun t =>
    FarTopology.InstantonClosed.FrameFields.ext' ((hv₁.coe_eq t).trans (hv.coe_eq t).symm)
  refine ⟨fun _ => 1, g', θ, θ', const_mem_gaugeGroup norm_one, by simpa only [BlownUp.gauge_one],
    h'.mono fun n hn => ⟨hn.2.1, hn.2.2.1⟩, fun m r hr => ?_⟩
  obtain ⟨B, hB⟩ := exists_norm_le_of_tendsto
    (hj.continuous_embed (hv.isSmoothFamily hu hu0 hγ.1) m) (hl m).2 (hl m).1
  obtain ⟨s, hs, hs'⟩ := exists_isNear_of_embed hu0 hj m B hr
  filter_upwards [h', hlim m s hs] with n h1 h2 t
  obtain ⟨α, hα⟩ := h2 t
  obtain ⟨w, hw, hw'⟩ := hv.exists_rotate hu0 h α
  rw [← hw'] at hα
  have h3 := hs' _ _ _ _ _ _ t hw h1.2.2.2 (hγ.2.1 t) ((h1.1 t).gauge hn h1.2.1 hu0)
    (by rw [hw', hJ.norm_rotate]; exact hB t) hα
  rw [gauge_gauge_point hu0 (h1.2.2.2.mem_gaugeGroup t) h1.2.1] at h3
  refine ⟨lt_of_eq_of_lt (congrArg (fun f : Y → Fin 3 → ℝ => fieldNorm e.toFun m (f, 0))
    (funext fun y => funext fun _ => ?_)) h3.1, α, ?_⟩
  · simp only [← sub_sub, deriv_sub_const]
  · simpa only [one_mul, Complex.ofReal_add] using h3.2

/-- **Paths that converge** have triples that are near each other, in every Coulomb gauge of the
limit. -/
theorem TendsToPath.exists_isCoulombPath (hlim : TendsToPath e.isFrame u γ' γ)
    (hγ' : ∀ᶠ n in atTop, IsSmoothTangentPath (coordinates (γ' n)) ∧
      ∀ t, IsConfiguration e.toFun (γ' n t)) {θ : ℝ → Y → ℝ}
    {v : ℝ → FrameFields e.isFrame SpinorPair} (hθ : IsCoulombGauge e.isFrame u γ θ)
    (hv : IsCoulombPath u γ θ v) :
    ∃ (g' : ℕ → Y → ℂ) (θ' : ℕ → ℝ → Y → ℝ) (v' : ℕ → ℝ → FrameFields e.isFrame SpinorPair),
      (∀ᶠ n in atTop, g' n ∈ gaugeGroup Y ∧
        IsCoulombGauge e.isFrame u (fun t => (γ' n t).gauge e.isFrame u (g' n)) (θ' n) ∧
        IsCoulombPath u (fun t => (γ' n t).gauge e.isFrame u (g' n)) (θ' n) (v' n)) ∧
      ∀ m r, 0 < r → ∀ᶠ n in atTop, ∀ t, ∃ α,
        ‖hT.embed m (v' n t) - rotate J α (hT.embed m (v t))‖ < r := by
  obtain ⟨g, g', θ₁, θ', hg, hθ₁, h', hnear⟩ := hlim
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hJ := h.isCircleAction_phase hu0
  obtain ⟨k, hk, hd, hgk, hkθ⟩ := hθ.exists_mem_gaugeGroup hu0 hn (fun t => (hγ.2.1 t).1) hg hθ₁
  obtain ⟨v₁, -, -, x, x', hv₁, -, -, -, -, hl⟩ := hθ.exists_isCoulombPath hu hu0 hp hγ (hT := hT)
  obtain rfl : v₁ = v := funext fun t =>
    FarTopology.InstantonClosed.FrameFields.ext' ((hv₁.coe_eq t).trans (hv.coe_eq t).symm)
  -- the triples
  have h1 (n : ℕ) : ∃ w : ℝ → FrameFields e.isFrame SpinorPair,
      (g' n ∈ gaugeGroup Y ∧ IsCoulombGauge e.isFrame u (fun t => (γ' n t).gauge e.isFrame u (g' n))
        (θ' n)) ∧ IsSmoothTangentPath (coordinates (γ' n)) ∧
          (∀ t, IsConfiguration e.toFun (γ' n t)) →
        IsCoulombGauge e.isFrame u (fun t => (γ' n t).gauge e.isFrame u fun y => g' n y * k y)
          (θ' n) ∧
        IsCoulombPath u (fun t => (γ' n t).gauge e.isFrame u fun y => g' n y * k y) (θ' n) w := by
    by_cases h1 : (g' n ∈ gaugeGroup Y ∧ IsCoulombGauge e.isFrame u
      (fun t => (γ' n t).gauge e.isFrame u (g' n)) (θ' n)) ∧
        IsSmoothTangentPath (coordinates (γ' n)) ∧ ∀ t, IsConfiguration e.toFun (γ' n t)
    · have hgk := mul_mem_gaugeGroup h1.1.1 hk
      have h2 : IsSmoothTangentPath (coordinates fun t => (γ' n t).gauge e.isFrame u
          fun y => g' n y * k y) := ⟨isSmoothFamily_gaugeField e.isFrame hu hu0 h1.2.1.1
            (G := fun _ y => g' n y * k y) (hgk.1.comp contMDiff_snd) fun _ => hgk.2, h1.2.1.2⟩
      have h3 := isSmoothFamily_coulomb (e := e) hu hu0 h2 h1.1.2.contMDiff
      refine ⟨fun t => .mk e.isFrame _ (contMDiff_slice h3 t), fun _ => ⟨?_, h1.1.2.contMDiff,
        fun _ => rfl⟩⟩
      have h4 := hkθ _ _ (fun t => ((h1.2.2 t).gauge hn h1.1.1 hu0).1) h1.1.2
      simpa only [gauge_gauge_point hu0 hk h1.1.1] using h4
    · exact ⟨fun _ => 0, fun h => (h1 h).elim⟩
  choose v' hv' using h1
  refine ⟨fun n y => g' n y * k y, θ', v', ?_, fun m r hr => ?_⟩
  · filter_upwards [h', hγ'] with n h1 h2
    exact ⟨mul_mem_gaugeGroup h1.1 hk, hv' n ⟨h1, h2⟩⟩
  obtain ⟨B, hB⟩ := exists_norm_le_of_tendsto
    (hj.continuous_embed (hv.isSmoothFamily hu hu0 hγ.1) m) (hl m).2 (hl m).1
  obtain ⟨s, hs, hs'⟩ := exists_embed_of_isNear hu0 hj m B hr
  obtain ⟨C, hC, hC'⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ w, IsSmoothField w →
      fieldNorm e.toFun m (turnField e.isFrame u k w) ≤ C * fieldNorm e.toFun m w := by
    have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
    obtain ⟨C, hC, hC'⟩ := exists_fieldNorm_turnField_le (he := e.isFrame) hu hu0 m
      (max (fieldNorm e.toFun m 0) (fieldNorm e.toFun m (gaugeField e.isFrame u k 0)))
    exact ⟨C, hC, hC' k hk 0 h0 (le_max_left _ _) (le_max_right _ _)⟩
  filter_upwards [h', hγ', hnear m (s / (C + 1)) (by positivity)] with n h1 h2 h3 t
  obtain ⟨h4, α, h5⟩ := h3 t
  obtain ⟨w, hw, hw'⟩ := hv.exists_rotate hu0 h α
  refine ⟨α, ?_⟩
  rw [← hw']
  refine hs' _ _ _ _ _ _ t hw (hv' n ⟨h1, h2⟩).2 (hγ.2.1 t)
    ((h2.2 t).gauge hn (mul_mem_gaugeGroup h1.1 hk) hu0) ?_ ?_ ?_
  · rw [hw', hJ.norm_rotate]
    exact hB t
  · have h6 {θ : ℝ → Y → ℝ} (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        fun p : ℝ × Y => θ p.1 p.2) (y : Y) : DifferentiableAt ℝ (fun s => θ s y) t :=
      (hθ.comp (contMDiff_id.prodMk (contMDiff_const (c := y)))).contDiff.differentiable (by simp) t
    refine (lt_of_eq_of_lt (congrArg (fun f : Y → Fin 3 → ℝ => fieldNorm e.toFun m (f, 0))
      (funext fun y => funext fun _ => ?_)) h4).trans_le (div_le_self hs.le (by linarith))
    rw [deriv_fun_sub (h6 h1.2.contMDiff y) (h6 hθ₁.contMDiff y), ← hd,
      ← deriv_fun_sub (h6 h1.2.contMDiff y) (h6 hθ.contMDiff y)]
    simp only [← sub_sub, deriv_sub_const]
  · have h6 : (fun y => Complex.exp ((θ t y + α : ℝ) * Complex.I)) =
        fun y => g y * Complex.exp ((θ₁ t y + α) * Complex.I) * k y := by
      funext y
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, ← hgk t y, add_mul, Complex.exp_add]
      ring
    have h7 : (fun y => g y * Complex.exp ((θ₁ t y + α) * Complex.I)) ∈ gaugeGroup Y := by
      have h8 := exp_mem_gaugeGroup ((contMDiff_slice hθ₁.contMDiff t).add
        (contMDiff_const (c := α))) 1
      simpa using mul_mem_gaugeGroup hg h8
    have h8 : (fun y => g' n y * Complex.exp (θ' n t y * Complex.I)) ∈ gaugeGroup Y := by
      simpa using mul_mem_gaugeGroup h1.1
        (exp_mem_gaugeGroup (contMDiff_slice h1.2.contMDiff t) 1)
    have h9 := h5.gauge (u := u) (he := e.isFrame) ((hγ.2.1 t).gauge hn h7 hu0)
      ((h2.2 t).gauge hn h8 hu0) hC hC'
    rw [gauge_gauge_point hu0 hk h7, gauge_gauge_point hu0 hk h8, ← h6,
      mul_div_cancel₀ s (by positivity)] at h9
    rw [gauge_gauge_point hu0 ((hv' n ⟨h1, h2⟩).2.mem_gaugeGroup t) (mul_mem_gaugeGroup h1.1 hk)]
    simpa only [mul_right_comm] using h9

end MonopoleFloer
