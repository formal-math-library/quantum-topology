/-
The kernel of the operator along a trajectory.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.HessianSpectrum
import Canon.Lemmas.MonopoleFloer.Signs.GaugeFixing
import Canon.Lemmas.MonopoleFloer.Signs.Kernel
import Canon.Lemmas.MonopoleFloer.Signs.ZeroDirection

/-!
# The kernel of the operator along a trajectory

The solutions of the linearised flow equation along a trajectory modulo gauge are the kernel of the
operator with gauge fixing that orients the trajectory.  So the kernel has the dimension of the
moduli space, in the blow-up or in its boundary.

## Main results

* `MonopoleFloer.isLinearMap_pathOperator_trajectory`: the operator is linear.
* `MonopoleFloer.HasDimensionWithin.exists_basis`, `MonopoleFloer.HasDimensionWithin.mem_span`: as
  many independent solutions as the dimension span the kernel.
* `MonopoleFloer.exists_isFraming_pathOperator`: the operator has borders.
* `MonopoleFloer.exists_hasDimension`: the dimensions exist.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter Module UniformSpace
open FurtherProofs.MonopoleKnot

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

section Linear

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- Gauge directions of differences. -/
theorem gaugeDirection_sub (c : BlownUp Y) {f f' : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hf' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f') : gaugeDirection (e := e) he u c (f - f') =
      gaugeDirection (e := e) he u c f - gaugeDirection (e := e) he u c f' := by
  have h := gaugeDirection_add (he := he) (u := u) c (hf.sub hf') hf'
  exact eq_sub_of_add_eq (h.symm.trans (congrArg _ (sub_add_cancel f f')))

/-- The variations held by slow paths depend linearly on the path. -/
theorem isLinearMap_toTangent [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {c : BlownUp Y}
    (hc : Continuous c.spinor) {δ : ℝ} (t : ℝ) :
    IsLinearMap ℝ fun w : slowPaths Y δ => toTangent e c (w.1 t).2 where
  map_add v w := by
    have i1 (w : slowPaths Y δ) : Integrable (fun y => ⟪c.spinor y, (w.1 t).2.2 y⟫)
        (frameVolume e) := integrable_frameVolume he (hc.inner
      (isSmoothField_slice w.2.2.1 t).2.continuous)
    have h1 := integral_add (i1 v) (i1 w)
    simp only [← inner_add_right] at h1
    refine Prod.ext rfl (Prod.ext h1 (funext fun y => ?_))
    change (v.1 t).2.2 y + (w.1 t).2.2 y - (∫ z, ⟪c.spinor z, (v.1 t).2.2 z + (w.1 t).2.2 z⟫
      ∂frameVolume e) • c.spinor y = (v.1 t).2.2 y - _ • c.spinor y + ((w.1 t).2.2 y - _)
    rw [h1]
    module
  map_smul r w := by
    have h1 := integral_const_mul (μ := frameVolume e) r fun y => ⟪c.spinor y, (w.1 t).2.2 y⟫
    simp only [← real_inner_smul_right] at h1
    refine Prod.ext rfl (Prod.ext h1 (funext fun y => ?_))
    change r • (w.1 t).2.2 y - (∫ z, ⟪c.spinor z, r • (w.1 t).2.2 z⟫ ∂frameVolume e) •
      c.spinor y = r • ((w.1 t).2.2 y - _ • c.spinor y)
    rw [h1]
    module

variable (u) in
/-- The paths with the variations which they hold up to infinitesimal gauge transformations, whose
derivatives are the functions of the paths. -/
private def heldPaths [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {γ : ℝ → BlownUp Y}
    (hγ : ∀ t, Continuous (γ t).spinor) : Submodule ℝ (slowPaths Y 0 × (ℝ → Tangent Y)) where
  carrier := {x | ∃ F : ℝ → Y → ℝ, FarTopology.InstantonClosed.IsSmoothFamily F ∧
    (∀ t y, HasDerivAt (fun s => F s y) ((x.1.1 t).1 y) t) ∧
      ∀ t, x.2 t = toTangent e (γ t) (x.1.1 t).2 + gaugeDirection (e := e) he u (γ t) (F t)}
  zero_mem' := ⟨0, contMDiff_const, fun t y => hasDerivAt_const t 0, fun t => by
    have h := (isLinearMap_toTangent (δ := 0) he (hγ t) t).map_zero
    exact (add_zero _).symm.trans
      (congrArg₂ (· + ·) h (gaugeDirection_zero (he := he) (u := u) (γ t))).symm⟩
  add_mem' := by
    rintro x y ⟨F, hF, h1, h2⟩ ⟨G, hG, h3, h4⟩
    refine ⟨F + G, hF.add hG, fun t z => (h1 t z).add (h3 t z), fun t => ?_⟩
    have h := (isLinearMap_toTangent (δ := 0) he (hγ t) t).map_add x.1 y.1
    have h' := gaugeDirection_add (he := he) (u := u) (γ t)
      (FarTopology.InstantonClosed.contMDiff_slice hF t)
      (FarTopology.InstantonClosed.contMDiff_slice hG t)
    refine Eq.trans ?_ (congrArg₂ (· + ·) h h').symm
    rw [add_add_add_comm, ← h2, ← h4]
    rfl
  smul_mem' := by
    rintro r x ⟨F, hF, h1, h2⟩
    refine ⟨r • F, (contMDiff_const (c := r)).mul hF, fun t z => (h1 t z).const_mul r,
      fun t => ?_⟩
    have h := (isLinearMap_toTangent (δ := 0) he (hγ t) t).map_smul r x.1
    have h' := gaugeDirection_smul (he := he) (u := u) (γ t) r
      (FarTopology.InstantonClosed.contMDiff_slice hF t)
    refine Eq.trans ?_ (congrArg₂ (· + ·) h h').symm
    rw [← smul_add, ← h2]
    rfl

variable (he) in
/-- A path holds its variations up to the gauge transformations of a primitive of its function. -/
private theorem mem_heldPaths [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    {γ : ℝ → BlownUp Y} (hγ : ∀ t, Continuous (γ t).spinor) {w : slowPaths Y 0} {F : ℝ → Y → ℝ}
    (hF : FarTopology.InstantonClosed.IsSmoothFamily F)
    (hw : ∀ t y, (w.1 t).1 y = deriv (fun s => F s y) t) :
    (w, fun t => toTangent e (γ t) (w.1 t).2 + gaugeDirection (e := e) he u (γ t) (F t)) ∈
      heldPaths u he hγ :=
  ⟨F, hF, fun t y => (hw t y).symm ▸ FarTopology.InstantonClosed.hasDerivAt_timePartial hF t y,
    fun _ => rfl⟩

/-- Combinations of paths hold the combinations of the variations. -/
private theorem sum_mem_heldPaths [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    {γ : ℝ → BlownUp Y} {hγ : ∀ t, Continuous (γ t).spinor} {n : ℕ} {w : Fin n → slowPaths Y 0}
    {v : Fin n → ℝ → Tangent Y} (h : ∀ i, (w i, v i) ∈ heldPaths u he hγ) (x : Fin n → ℝ) :
    (∑ i, x i • w i, fun t => ∑ i, x i • v i t) ∈ heldPaths u he hγ := by
  have h1 : (∑ i, x i • w i, fun t => ∑ i, x i • v i t) = ∑ i, x i • (w i, v i) :=
    Prod.ext (by simp [Prod.fst_sum]) (funext fun t => by simp [Prod.snd_sum])
  exact h1 ▸ sum_mem fun i _ => Submodule.smul_mem _ (x i) (h i)

end Linear

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)
  {c c' : BlownUp Y} (hc : IsNondegenerate he u q c) (hc' : IsNondegenerate he u q c')
  (h₀ : TendsToPoint e atBot γ c) (h₁ : TendsToPoint e atTop γ c')

include hu hu0 hq hγ hc hc' h₀ h₁

/-- The operator along a trajectory is linear on the admitted paths. -/
theorem isLinearMap_pathOperator_trajectory : IsLinearMap ℝ fun w : slowPaths Y 0 =>
    pathOperator he u q γ (fun _ => 0) w := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hn := SeibergWitten.contMDiff_direction e.isFrame u hu hu0
  obtain ⟨K, -, hK⟩ := exists_mem_convergingTerms_haveOperators hu hu0 hq
    (solvableOperator_freeOperator hu hu0 hn) hγ hc.1 hc'.1 h₀ h₁ 0
  exact isLinearMap_pathOperator hu hu0 (K := fun t => K t) fun t v => hK t v

/-- Variations which decay and solve the linearised flow equation are held by solutions. -/
private theorem exists_mem_heldPaths {v : ℝ → Tangent Y} (hv : IsDecaying he u γ v)
    (h : linearisedFlow he u q γ v = 0) : ∃ w : slowPaths Y 0,
      pathOperator he u q γ (fun _ => 0) w = 0 ∧
        (w, v) ∈ heldPaths u he fun t => (hγ.2.1 t).1.2.continuous := by
  obtain ⟨w, hw, F, hF, hwF, hvw, h0⟩ := exists_pathOperator_eq_of_isDecaying hu hu0 hq hγ hc hc' h₀
    h₁ hv (R := 0) (fun t _ => congrFun h t) (g := fun _ _ => 0) contMDiff_const fun _ _ => rfl
  refine ⟨⟨w, hw⟩, h0.trans (funext fun t => ?_), F, hF, fun t y => ?_, hvw⟩
  · simp only [h, Pi.zero_apply]
    exact Prod.ext rfl (Prod.ext rfl (funext fun y => by simp))
  · rw [hwF]
    exact FarTopology.InstantonClosed.hasDerivAt_timePartial hF t y

/-- Solutions are zero if the variations which they hold are infinitesimal gauge transformations
constant in time. -/
private theorem eq_zero_iff_of_mem_heldPaths {w : slowPaths Y 0}
    (h : pathOperator he u q γ (fun _ => 0) w = 0) {v : ℝ → Tangent Y}
    (hv : (w, v) ∈ heldPaths u he fun t => (hγ.2.1 t).1.2.continuous) :
    w = 0 ↔ ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      ∀ t, v t = gaugeDirection (e := e) he u (γ t) f := by
  obtain ⟨F, hF, h1, h2⟩ := hv
  constructor
  · rintro rfl
    have h3 (t : ℝ) : F t = F 0 := funext fun y => is_const_of_deriv_eq_zero
      (f := fun s => F s y) (fun s => (h1 s y).differentiableAt) (fun s => (h1 s y).deriv) t 0
    have h0 (t : ℝ) :=
      (isLinearMap_toTangent (δ := 0) he (hγ.2.1 t).1.2.continuous t).map_zero
    exact ⟨F 0, FarTopology.InstantonClosed.contMDiff_slice hF 0, fun t =>
      (h2 t).trans ((congrArg₂ (· + ·) (h0 t) (by rw [h3])).trans (zero_add _))⟩
  · rintro ⟨f, hf, h3⟩
    refine Subtype.ext (eq_zero_of_pathOperator_of_gaugeDirection hu hu0 hq hγ hc hc' h₀ h₁ w.2 h
      (F := fun t => F t - f) (hF.sub (hf.comp contMDiff_snd))
      (fun t y => ((h1 t y).sub_const (f y)).deriv.symm) fun t => ?_)
    rw [gaugeDirection_sub _ (FarTopology.InstantonClosed.contMDiff_slice hF t) hf, ← add_sub_assoc,
      sub_eq_zero, ← h3]
    exact (h2 t).symm

/-- **The kernel of the operator along a trajectory**: the solutions which hold variations in `T`
are combinations of as many independent solutions as the dimension of the moduli space, and these
hold variations in `T` up to gauge. -/
theorem HasDimensionWithin.exists_basis {T : Set (ℝ → Tangent Y)} (hT : 0 ∈ T) {n : ℕ}
    (h : HasDimensionWithin he u q T γ n) : ∃ w : Fin n → ExtendedPath Y, LinearIndependent ℝ w ∧
      (∀ i, w i ∈ weightedPaths Y ∧ pathOperator he u q γ (fun _ => 0) (w i) = 0 ∧
        ∃ F : ℝ → Y → ℝ, (fun t => toTangent e (γ t) (w i t).2 +
          gaugeDirection (e := e) he u (γ t) (F t)) ∈ T) ∧
      ∀ v ∈ weightedPaths Y, pathOperator he u q γ (fun _ => 0) v = 0 → (∀ F : ℝ → Y → ℝ, (fun t =>
        toTangent e (γ t) (v t).2 + gaugeDirection (e := e) he u (γ t) (F t)) ∈ T) →
          v ∈ Submodule.span ℝ (range w) := by
  let D := (isLinearMap_pathOperator_trajectory hu hu0 hq hγ hc hc' h₀ h₁).mk'
  have hn := SeibergWitten.contMDiff_direction he u hu hu0
  obtain ⟨v, hv, huniq⟩ := h
  choose W hW hWv using fun i =>
    exists_mem_heldPaths hu hu0 hq hγ hc hc' h₀ h₁ (hv i).2.1 (hv i).2.2
  have hD (x : Fin n → ℝ) : D (∑ i, x i • W i) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, show D (W i) = 0 from hW i, smul_zero]
  have hsum := sum_mem_heldPaths hWv
  have hi : LinearIndependent ℝ W := Fintype.linearIndependent_iff.2 fun x hx => by
    have hg0 (t : ℝ) := gaugeDirection_zero (he := he) (u := u) (γ t)
    have h2 := funext hg0 ▸ hγ.isDecaying_gaugeDirection hn (f := 0) contMDiff_const
    have h3 := funext hg0 ▸ linearisedFlow_gaugeDirection hu hu0 hq hγ.1 hγ.2.2.1 (f := 0)
      contMDiff_const
    obtain ⟨f, hf, h4⟩ := (eq_zero_iff_of_mem_heldPaths hu hu0 hq hγ hc hc' h₀ h₁ (hD (-x))
      (hsum (-x))).1 (by simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hx, neg_zero])
    exact congrFun ((huniq 0 hT h2 h3).unique (y₁ := x) (y₂ := 0) ⟨f, hf, fun t => by
      simp [← h4]⟩ ⟨0, contMDiff_const, fun t => by simp [hg0]⟩)
  refine ⟨_, hi.map' (slowPaths Y 0).subtype (Submodule.ker_subtype _), fun i =>
    ⟨(W i).2, hW i, ?_⟩, fun v' hv' h0 hvT => ?_⟩
  · obtain ⟨F, -, -, hF⟩ := hWv i
    exact ⟨F, funext hF ▸ (hv i).1⟩
  · obtain ⟨F, hF, hFv, h1, h2⟩ := exists_isDecaying_of_pathOperator hu hu0 hq hγ hc hc' h₀ h₁
      hv' h0
    obtain ⟨x, ⟨f, hf, hx⟩, -⟩ := huniq _ (hvT F) h1 h2
    let V : slowPaths Y 0 := ⟨v', hv'⟩
    have h3 := (eq_zero_iff_of_mem_heldPaths hu hu0 hq hγ hc hc' h₀ h₁
      ((map_sub D V (∑ i, x i • W i)).trans (by rw [hD, sub_zero]; exact h0))
      (sub_mem (mem_heldPaths (u := u) (w := V) he (fun t => (hγ.2.1 t).1.2.continuous) hF hFv)
        (hsum x))).2 ⟨f, hf, fun t => sub_eq_of_eq_add' (hx t)⟩
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).2
      ⟨x, by simpa using (congrArg Subtype.val (sub_eq_zero.1 h3)).symm⟩

/-- **Solutions along a trajectory** which hold variations in `T` are combinations of as many
independent ones as the dimension of the moduli space. -/
theorem HasDimensionWithin.mem_span {T : Set (ℝ → Tangent Y)} (hT : 0 ∈ T) {n : ℕ}
    (h : HasDimensionWithin he u q T γ n) {w : Fin n → ExtendedPath Y}
    (hi : LinearIndependent ℝ w) (hw : ∀ i, w i ∈ weightedPaths Y ∧
      pathOperator he u q γ (fun _ => 0) (w i) = 0 ∧ ∀ F : ℝ → Y → ℝ, (fun t =>
        toTangent e (γ t) (w i t).2 + gaugeDirection (e := e) he u (γ t) (F t)) ∈ T)
    {v : ExtendedPath Y} (hv : v ∈ weightedPaths Y)
    (hv0 : pathOperator he u q γ (fun _ => 0) v = 0) (hvT : ∀ F : ℝ → Y → ℝ, (fun t =>
      toTangent e (γ t) (v t).2 + gaugeDirection (e := e) he u (γ t) (F t)) ∈ T) :
    v ∈ Submodule.span ℝ (range w) := by
  obtain ⟨w', hi', -, hker⟩ := h.exists_basis hu hu0 hq hγ hc hc' h₀ h₁ hT
  have : FiniteDimensional ℝ (Submodule.span ℝ (range w')) := .span_of_finite ℝ (finite_range _)
  rw [Submodule.eq_of_le_of_finrank_eq (S₁ := Submodule.span ℝ (range w))
    (Submodule.span_le.2 (range_subset_iff.2 fun j => hker _ (hw j).1 (hw j).2.1 (hw j).2.2))
    ((finrank_span_eq_card hi).trans (finrank_span_eq_card hi').symm)]
  exact hker v hv hv0 hvT

/-- **The operator along a trajectory has borders.** -/
theorem exists_isFraming_pathOperator :
    ∃ b : SingularInstanton.Border (ExtendedPath Y) (ExtendedPath Y), b.IsFraming
      (pathOperator he u q γ fun _ => 0) (weightedPaths Y) (weightedPaths Y) (evalForms Y) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hn := SeibergWitten.contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator hu hu0 hn
  obtain ⟨K, ⟨K', hK⟩, h⟩ :=
    exists_mem_convergingTerms_haveOperators hu hu0 hq hT hγ hc.1 hc'.1 h₀ h₁ 0
  obtain ⟨-, -, B₁, -, -, -, -, h2, h3⟩ := hK.exists_isOrderZero
  have hgap (τ x y) (h4 : FurtherProofs.InstantonKnot.IsWeakEigenvector
      (-freeOperator hn + K' ⊤) 0 τ x y) : x = 0 ∧ y = 0 :=
    eq_zero_of_isWeakEigenvector hu hu0 hq hc' (h ⊤) (fun v w => by
      rw [← Completion.inner_coe (K ⊤ v), ← Completion.inner_coe v, ← h2, h3]) h4
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  exact SliceDatum.exists_isFraming (D := ⟨Y, e.toFun, e.isFrame, u, hu, hu0, q, hq, univ,
    fun _ _ _ _ => trivial⟩) hK hgap fun t => h t

/-- **The solutions along a trajectory have a dimension** modulo gauge, also in a space which
contains the gauge directions. -/
theorem exists_hasDimensionWithin (T : Submodule ℝ (ℝ → Tangent Y))
    (hT : ∀ F : ℝ → Y → ℝ, (fun t => gaugeDirection (e := e) he u (γ t) (F t)) ∈ T) :
    ∃ n, HasDimensionWithin he u q T γ n := by
  let D := (isLinearMap_pathOperator_trajectory hu hu0 hq hγ hc hc' h₀ h₁).mk'
  let τ : slowPaths Y 0 →ₗ[ℝ] ℝ → Tangent Y := LinearMap.pi fun t =>
    (isLinearMap_toTangent (δ := 0) he (hγ.2.1 t).1.2.continuous t).mk'
  have : FiniteDimensional ℝ D.ker := by
    obtain ⟨b, -, -, hadd, hsmul, hb⟩ := exists_isFraming_pathOperator hu hu0 hq hγ hc hc' h₀ h₁
    let Q : D.ker →ₗ[ℝ] Fin b.n → ℝ :=
      { toFun := fun w => b.Q w.1
        map_add' := fun v w => hadd _ v.1.2 _ w.1.2
        map_smul' := fun r w => hsmul r _ w.1.2 }
    have hQ (w : D.ker) : SingularInstanton.Border.extend (pathOperator he u q γ fun _ => 0) b.ψ b.Q
        b.M (w.1, 0) = (0, Q w) := by
      have h1 : pathOperator he u q γ (fun _ => 0) w.1 = 0 := w.2
      simp [SingularInstanton.Border.extend, h1, Q]
    refine .of_injective Q ((injective_iff_map_eq_zero Q).2 fun w hw => ?_)
    have h1 := (hb 0 (zero_mem (slowPaths Y 0)) 0).unique (y₁ := (w.1, 0)) (y₂ := (0, 0))
      ⟨w.1.2, (hQ w).trans (by rw [hw])⟩
      ⟨zero_mem (slowPaths Y 0), (hQ 0).trans (by rw [map_zero])⟩
    exact Subtype.ext (Subtype.ext (congrArg Prod.fst h1))
  let N : Submodule ℝ (slowPaths Y 0) := D.ker ⊓ T.comap τ
  have : FiniteDimensional ℝ N := Submodule.finiteDimensional_inf_left ..
  let B := finBasis ℝ N
  choose F hF hFB hv hv0 using fun i =>
    exists_isDecaying_of_pathOperator hu hu0 hq hγ hc hc' h₀ h₁ (B i).1.2 (B i).2.1
  refine ⟨_, _, fun i => ⟨T.add_mem (B i).2.2 (hT (F i)), hv i, hv0 i⟩, fun w hw hwd hw0 => ?_⟩
  obtain ⟨W, hW, hWw⟩ := exists_mem_heldPaths hu hu0 hq hγ hc hc' h₀ h₁ hwd hw0
  have hWT : τ W ∈ T := by
    obtain ⟨G, -, -, h⟩ := hWw
    have h1 : τ W = w - fun t => gaugeDirection (e := e) he u (γ t) (G t) :=
      funext fun t => eq_sub_of_add_eq (h t).symm
    exact h1 ▸ T.sub_mem hw (hT G)
  have hx (x : Fin (finrank ℝ N) → ℝ) := eq_zero_iff_of_mem_heldPaths hu hu0 hq hγ hc hc' h₀
    h₁ ((⟨W, hW, hWT⟩ : N) - ∑ i, x i • B i).2.1 (by
      convert sub_mem hWw (sum_mem_heldPaths (fun i => mem_heldPaths he
        (fun t => (hγ.2.1 t).1.2.continuous) (hF i) (hFB i)) x)
      simp)
  refine (existsUnique_congr fun x => ?_).1 (B.equivFun.symm.bijective.existsUnique ⟨W, hW, hWT⟩)
  rw [B.equivFun_symm_apply, eq_comm, ← sub_eq_zero]
  simp only [← sub_eq_iff_eq_add']
  exact Subtype.ext_iff.trans (hx x)

omit hc hc' h₀ h₁ in
/-- **Moduli spaces have dimensions** at trajectories between non-degenerate critical points, in the
blow-up and in its boundary. -/
theorem exists_hasDimension (hN : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) :
    (∃ n, HasDimension he u q γ n) ∧ ∃ n, HasReducibleDimension he u q γ n := by
  obtain ⟨c, hc, h₀⟩ := hγ.2.2.2.1
  obtain ⟨c', hc', h₁⟩ := hγ.2.2.2.2
  have h := exists_hasDimensionWithin hu hu0 hq hγ (hN c hc.1) (hN c' hc'.1) h₀ h₁
  let T : Submodule ℝ (ℝ → Tangent Y) :=
    { carrier := boundaryVariations
      zero_mem' := fun _ => rfl
      add_mem' := fun hv hw t => (congrArg₂ (· + ·) (hv t) (hw t)).trans (add_zero 0)
      smul_mem' := fun r _ hv t => (congrArg (r * ·) (hv t)).trans (mul_zero r) }
  exact ⟨h ⊤ fun _ => trivial, h T fun _ _ => rfl⟩

end MonopoleFloer
