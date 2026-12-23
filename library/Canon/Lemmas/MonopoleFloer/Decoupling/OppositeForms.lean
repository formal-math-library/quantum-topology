/-
Signs of operators along trajectories that go round opposite halves of a circle.
-/
import Canon.Lemmas.MonopoleFloer.Decoupling.Invertible
import Canon.Lemmas.MonopoleFloer.Decoupling.Parts
import Canon.Lemmas.MonopoleFloer.Decoupling.SplitSigns
import Canon.Lemmas.MonopoleFloer.Decoupling.Terms
import Canon.Lemmas.MonopoleFloer.Decoupling.Triangular
import Canon.Lemmas.MonopoleFloer.Push.FarTerms
import Canon.Lemmas.MonopoleFloer.Push.TurnedPaths
import Canon.Lemmas.MonopoleFloer.Signs.JoinedLimits

/-!
# Opposite halves of a circle of flat connections

Let two trajectories on the boundary of the blow-up go round the two halves of a circle of flat
connections, from the same critical point to points that differ by a gauge transformation. If the
perturbation is a cosine on the circle, the second derivatives on the forms are the same along both.
We decouple forms and spinors, first along the trajectories and then everywhere. As the linearised
equations on the spinors can be made complex linear, the signs of the two operators agree.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsLimitLine.eq_of_opposite_forms`
-/

open scoped Manifold ContDiff Quaternion Real BoundedContinuousFunction Topology
open scoped RealInnerProductSpace
open Set Filter Manifold Manifold.FrameHodge MeasureTheory MonopoleFloer UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer.IsCosineAt

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {h : Y → Fin 3 → ℝ}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {q : Field Y → Field Y}
  (hh : IsCosineAt he q h)

include hh

/-- The cosine of the coordinate along the line through a form with integral coordinate. -/
private theorem cos_torusCoordinates {A a : Y → Fin 3 → ℝ} {m : ℤ}
    (hA : torusCoordinates e ![h] A 0 = m) (ha : Continuous a) {s : ℝ}
    (h1 : a = A + s • coordinateForm e h) :
    Real.cos (2 * π * torusCoordinates e ![h] a 0) = Real.cos (2 * π * s) := by
  have h2 : A = a + (-s) • coordinateForm e h := by rw [h1, neg_smul, add_neg_cancel_right]
  have h3 := hh.torusCoordinates_add_smul ha (-s)
  rw [← h2, hA] at h3
  rw [show torusCoordinates e ![h] a 0 = s + m by linarith, mul_add, mul_comm _ (m : ℝ),
    Real.cos_add_int_mul_two_pi]

/-- Affine functions of the cosine along the half turn. -/
private theorem exists_cosinePath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
    ∃ α : ℝ →ᵇ E, (∀ t, α t = x + Real.cos (2 * π * halfTurn e h t) • y) ∧
      Tendsto α atBot (𝓝 (x + (1 : ℝ) • y)) ∧ Tendsto α atTop (𝓝 (x + (-1 : ℝ) • y)) := by
  have h1 : Continuous (halfTurn e h) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_halfTurn t).continuousAt
  have h2 : Continuous fun s : ℝ => x + Real.cos (2 * π * s) • y := by fun_prop
  refine ⟨.ofNormedAddCommGroup _ (h2.comp h1) (‖x‖ + ‖y‖) fun t => (norm_add_le _ _).trans ?_,
    fun t => rfl, ?_, ?_⟩
  · rw [norm_smul]
    exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)) _
  · have h3 := (h2.tendsto 0).comp (tendsto_halfTurn_atBot hh.formLengthSq_pos)
    rwa [mul_zero, Real.cos_zero] at h3
  · have h3 := (h2.tendsto (1 / 2)).comp (tendsto_halfTurn_atTop hh.formLengthSq_pos)
    rwa [mul_one_div, mul_div_cancel_left₀ _ two_ne_zero, Real.cos_pi] at h3

end MonopoleFloer.IsCosineAt

section General

variable {C E F : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Maps which are conjugate up to maps that act on both summands. -/
private theorem parts_of_conj {P : C ≃L[ℝ] E × F} {U : C ≃ₗᵢ[ℝ] C} (hU : ∀ x, (P (U x)).1 = (P x).1)
    {b b' B B' : C →L[ℝ] C} (h : ∀ x, (b' - B') (U x) = U ((b - B) x)) {a : E →L[ℝ] E}
    {c c' : F →L[ℝ] F} (hB : ∀ x, P (B x) = (a (P x).1, c (P x).2))
    (hB' : ∀ x, P (B' x) = (a (P x).1, c' (P x).2)) (hb : ∀ x, (P (b x)).1 = a (P x).1)
    (hb' : ∀ w, (P (b (P.symm (0, w)))).2 = c w) :
    (∀ x, (P (b' x)).1 = a (P x).1) ∧ ∀ w, (P (b' (P.symm (0, w)))).2 = c' w := by
  have h1 (x : C) : b' (U x) = B' (U x) + U (b x - B x) := by
    rw [← sub_eq_iff_eq_add']
    exact h x
  refine ⟨fun y => ?_, fun w => ?_⟩
  · obtain ⟨x, rfl⟩ := U.surjective y
    rw [h1, map_add, Prod.fst_add, hB', hU, hU, map_sub, Prod.fst_sub, hb, hB, sub_self, add_zero]
  · obtain ⟨x, hx⟩ := U.surjective (P.symm (0, w))
    have h2 : (P x).1 = 0 := by rw [← hU, hx, P.apply_symm_apply]
    have h3 : b x = B x := by
      have h4 : x = P.symm (0, (P x).2) := P.eq_symm_apply.2 (Prod.ext h2 rfl)
      refine P.injective (Prod.ext ?_ ?_)
      · rw [hb, hB]
      · rw [hB]
        conv_lhs => rw [h4]
        exact hb' _
    rw [← hx, h1, h3, sub_self, map_zero, add_zero, hB', hx, P.apply_symm_apply]

open FurtherProofs.InstantonKnot in
/-- Operators without conditions. -/
private theorem isInvertible_withForms_zero {L : E →L[ℝ] F} {ℓ : E →L[ℝ] Fin 0 → ℝ} :
    (withForms L ℓ).IsInvertible ↔ L.IsInvertible := by
  have h1 : withForms L ℓ = (ContinuousLinearEquiv.prodUnique ℝ F (Fin 0 → ℝ)).symm ∘L L ∘L
      (ContinuousLinearEquiv.prodUnique ℝ E (Fin 0 → ℝ) : _ →L[ℝ] _) :=
    ContinuousLinearMap.ext fun v => Prod.ext rfl (Subsingleton.elim _ _)
  rw [h1, ContinuousLinearMap.isInvertible_equiv_comp, ContinuousLinearMap.isInvertible_comp_equiv]

/-- The inner product of two pairs, the second part of one of which vanishes. -/
private theorem inner_lpProd {M W W' : Type*} [MeasurableSpace M] {μ : Measure M}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
    {f : Lp (WithLp 2 (W × W')) 2 μ} (hf : ∀ᵐ x ∂μ, (f x).snd = 0)
    (g : Lp (WithLp 2 (W × W')) 2 μ) : ⟪f, g⟫ =
      ⟪(WithLp.fstL 2 ℝ W W').compLpL 2 μ f, (WithLp.fstL 2 ℝ W W').compLpL 2 μ g⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, (WithLp.fstL 2 ℝ W W').coeFn_compLpL (p := 2) f,
    (WithLp.fstL 2 ℝ W W').coeFn_compLpL (p := 2) g] with x h1 h2 h3
  have h4 : (f x).ofLp.2 = 0 := h1
  rw [h2, h3, WithLp.prod_inner_apply, h4, inner_zero_left, add_zero]
  rfl

/-- Signs cancel. -/
private theorem eq_of_signs {p q s t r r' : ℤ} (hp : p * p = 1) (hq : q * q = 1) (hs : s * s = 1)
    (ht : t * t = 1) (h : p * q * (s * t * r') = p * q * (s * t * r)) : r' = r := by
  have h0 {x : ℤ} (hx : x * x = 1) : x ≠ 0 := by
    rintro rfl
    exact zero_ne_one hx
  exact mul_left_cancel₀ (mul_ne_zero (h0 hs) (h0 ht))
    (mul_left_cancel₀ (mul_ne_zero (h0 hp) (h0 hq)) h)

end General

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot MetricBundle
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}

section Parts

variable {l : Filter ℝ} {a : D.FormPart} {c : D.SpinorPart}

/-- The part on spinors is linear in the term. -/
private theorem exists_eq_spinorPart :
    ∃ L : D.ZeroTerm →L[ℝ] D.SpinorPart, ∀ β, L β = spinorPart β :=
  ⟨ContinuousLinearMap.compL ℝ _ _ _ (.snd ℝ _ _ ∘L
      (prodSlice D.metric.sliceForms D.spinors).toContinuousLinearMap) ∘L
    (ContinuousLinearMap.compL ℝ _ _ _).flip
      ((prodSlice D.metric.sliceForms D.spinors).symm.toContinuousLinearMap ∘L .inr ℝ _ _),
    fun _ => rfl⟩

private theorem HasParts.eq_spinorPart {β : D.ZeroTerm} (h : HasParts β a c) : c = spinorPart β :=
  ContinuousLinearMap.ext fun w => (h.spinor_eq w).symm

/-- The parts of a limit. -/
private theorem hasParts_of_tendsto [l.NeBot] {η : ℝ → D.ZeroTerm} {α : ℝ → D.FormPart}
    {κ : ℝ → D.SpinorPart} (h : ∀ t, HasParts (η t) (α t) (κ t)) {β : D.ZeroTerm}
    (hη : Tendsto η l (𝓝 β)) (hα : Tendsto α l (𝓝 a)) : HasParts β a (spinorPart β) where
  form_eq v := by
    have h1 : Continuous fun β : D.ZeroTerm => (prodSlice D.metric.sliceForms D.spinors (β v)).1 :=
      continuous_fst.comp ((prodSlice D.metric.sliceForms D.spinors).continuous.comp
        (ContinuousLinearMap.apply ℝ _ v).continuous)
    have h2 : Continuous fun a : D.FormPart => a (prodSlice D.metric.sliceForms D.spinors v).1 :=
      (ContinuousLinearMap.apply ℝ _ _).continuous
    exact tendsto_nhds_unique ((h1.tendsto β).comp hη)
      (((h2.tendsto a).comp hα).congr fun t => ((h t).form_eq v).symm)
  spinor_eq w := rfl

/-- Turned terms act on both parts, too. -/
private theorem exists_turnTerm_eq {β : D.ZeroTerm}
    (hβ : β = prodTerm D.metric.sliceForms D.spinors (a, c)) (g : D.turns) :
    ∃ c' : D.SpinorPart, turnTerm g β = prodTerm D.metric.sliceForms D.spinors (a, c') := by
  have h1 := carriesTerm_turnTerm g β
  have h2 := h1.exists_eq_prodTerm (h := D.metric.isParallelSymbol_sliceForms)
    slicePairSymbol_apply hβ (A := fun _ => .id ℝ _)
      (A' := fun y => (phase (g.1 y)).toContinuousLinearMap) fun _ _ => rfl
  exact h2.elim fun a' h => h.elim fun c' h => by
    have h3 := h1.fst (F := D.metric.sliceForms) (F' := D.spinors) (β' := fun i => cliffordSymbol
      i.succ) (h := D.metric.isParallelSymbol_sliceForms) (U := 1) slicePairSymbol_apply hβ h
      fun v => DFunLike.ext _ _ fun y => rfl
    exact ⟨c', h.trans (congrArg
      (fun a => prodTerm D.metric.sliceForms D.spinors (a, c')) (h3.eq (.one a)))⟩

private theorem prodSlice_turnSection (g : D.turns) (x : Completion (SmoothSection D.pairs)) :
    (prodSlice D.metric.sliceForms D.spinors (completionCongr (D.turnSection g) x)).1 =
      (prodSlice D.metric.sliceForms D.spinors x).1 := by
  have h := (prodSlice D.metric.sliceForms D.spinors).continuous
  have h' := (completionCongr (D.turnSection g)).continuous
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (continuous_fst.comp (h.comp h')) (continuous_fst.comp h)
  | ih v =>
    rw [completionCongr_coe]
    refine (congrArg Prod.fst (prodSlice_coe (F := D.metric.sliceForms) (F' := D.spinors)
      (D.turnSection g v))).trans (Eq.trans ?_ (congrArg Prod.fst
        (prodSlice_coe (F := D.metric.sliceForms) (F' := D.spinors) v)).symm)
    exact congrArg Completion.coe' (DFunLike.ext _ _ fun y => rfl)

/-- Turned terms have the same part on forms. -/
private theorem HasParts.exists_turnTerm {β P : D.ZeroTerm} (h : HasParts β a c)
    (hP : P = prodTerm D.metric.sliceForms D.spinors (a, c)) (g : D.turns) :
    ∃ c' : D.SpinorPart, turnTerm g P = prodTerm D.metric.sliceForms D.spinors (a, c') ∧
      HasParts (turnTerm g β) a c' :=
  (exists_turnTerm_eq hP g).imp fun c' hc => by
    have h1 := parts_of_conj (P := prodSlice D.metric.sliceForms D.spinors)
      (U := completionCongr (D.turnSection g)) (b := β) (b' := turnTerm g β) (B := P)
      (B' := turnTerm g P) (a := a) (c := c) (c' := c') (prodSlice_turnSection g)
      ((carriesTerm_turnTerm g β).sub_apply (carriesTerm_turnTerm g P))
      (fun x => (congrArg _ (DFunLike.congr_fun hP x)).trans (prodSlice_prodTerm x))
      (fun x => (congrArg _ (DFunLike.congr_fun hc x)).trans (prodSlice_prodTerm x)) h.form_eq
      h.spinor_eq
    exact ⟨hc, h1.1, h1.2⟩

variable {η : ℝ →ᵇ D.ZeroTerm} {α : ℝ →ᵇ D.FormPart}

/-- The parts on spinors along a path. -/
private theorem exists_spinorPath (hη : ∀ t, ∃ κ : D.SpinorPart,
      D.isComplexField_spinors.IsLinearTerm D.isParallelSymbol_spinors κ ∧ HasParts (η t) (α t) κ) :
    ∃ κ : ℝ →ᵇ D.SpinorPart, (∀ t, κ t = spinorPart (η t)) ∧ (∀ t, HasParts (η t) (α t) (κ t)) ∧
      ∀ t, D.isComplexField_spinors.IsLinearTerm D.isParallelSymbol_spinors (κ t) := by
  obtain ⟨L, hL⟩ := exists_eq_spinorPart (D := D)
  refine ⟨L.compLeftContinuousBounded ℝ η, fun t => hL (η t), fun t => ?_, fun t => ?_⟩ <;>
    obtain ⟨κ, h1, h2⟩ := hη t
  · exact ((hL (η t)).trans h2.eq_spinorPart.symm) ▸ h2
  · exact ((hL (η t)).trans h2.eq_spinorPart.symm) ▸ h1

/-- Limits of terms which act on both parts. -/
private theorem tendsto_prodTerm {κ : ℝ →ᵇ D.SpinorPart} (hκ : ∀ t, κ t = spinorPart (η t))
    {β : ℝ →ᵇ D.ZeroTerm}
    (hβ : ∀ t, β t = prodTerm D.metric.sliceForms D.spinors (α t, κ t)) {P Q : D.ZeroTerm}
    (hP : Tendsto η l (𝓝 P)) (ha : Tendsto α l (𝓝 a)) (hac : HasParts P a c)
    (hQ : Q = prodTerm D.metric.sliceForms D.spinors (a, c)) : Tendsto β l (𝓝 Q) := by
  obtain ⟨L, hL⟩ := exists_eq_spinorPart (D := D)
  have h1 : Tendsto κ l (𝓝 c) := by
    rw [hac.eq_spinorPart, ← hL]
    exact ((L.continuous.tendsto P).comp hP).congr fun t => (hL _).trans (hκ t).symm
  rw [hQ]
  exact (((prodTerm D.metric.sliceForms D.spinors).continuous.tendsto (a, c)).comp
    (ha.prodMk_nhds h1)).congr fun t => (hβ t).symm

end Parts

/-- Paths of forms have no spinors. -/
private theorem snd_pathLp {v : ExtendedPath D.Slice} (hv : ∀ t, (v t).2.2 = 0) :
    ∀ᵐ p ∂D.metric.cylinder.volume, (D.pathLp v p).snd = 0 := by
  by_cases h : v ∈ decayingPaths D.Slice
  · filter_upwards [coeFn_pathLp h] with p hp
    have h1 := congrArg WithLp.snd (D.slicePair_pathEquiv (fun t => (v t).1) (fun t => (v t).2) p)
    rw [hp]
    exact h1.trans (norm_eq_zero.1 ((norm_toSpinor D.isLocalFrameOn D.contMDiff_field
      D.field_ne_zero).trans (norm_eq_zero.2 (congrFun (hv p.1) p.2))))
  · rw [pathLp, dif_neg h]
    filter_upwards [Lp.coeFn_zero PairSpace 2 D.metric.cylinder.volume] with p hp
    rw [hp]
    rfl

/-- Conditions on the forms. -/
private theorem exists_formCondition {f : Lp PairSpace 2 D.metric.cylinder.volume}
    (hf : ∀ᵐ p ∂D.metric.cylinder.volume, (f p).snd = 0)
    {ℓ : D.spinc.pairs.jets →L[ℝ] Fin 1 → ℝ} (hℓ : ∀ v i, ℓ v i = ⟪f, D.spinc.pairs.jetValue v⟫) :
    ∃ ℓ₁ : D.metric.lineForms.jets →L[ℝ] Fin 1 → ℝ,
      (∀ v i, ℓ₁ v i = ⟪(lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] D.metric.cylinder.volume f).1,
        D.metric.lineForms.jetValue v⟫) ∧
      ∀ v, ℓ v = ℓ₁ (prodJets D.metric.lineForms D.spinc.plus v).1 := by
  refine ⟨.pi fun _ => innerSL ℝ _ ∘L D.metric.lineForms.jetValue, fun v i => rfl,
    fun v => funext fun i => ?_⟩
  refine (hℓ v i).trans ((inner_lpProd hf _).trans ?_)
  exact congrArg (inner ℝ _) (jetValue_mapJets isParallel_fstL v).symm

/-- An invertible operator with conditions has no kernel. -/
private theorem eq_zero_of_withForms {k : ℕ} {L : D.spinc.pairs.jets →L[ℝ]
      Lp PairSpace 2 D.metric.cylinder.volume} {ℓ : D.spinc.pairs.jets →L[ℝ] Fin k → ℝ}
    (h : (withForms L ℓ).IsInvertible) (v : D.spinc.pairs.jets) (h1 : L v = 0) (h2 : ℓ v = 0) :
    v = 0 := by
  obtain ⟨A, hA⟩ := h
  have h3 : A (v, 0) = 0 := (DFunLike.congr_fun hA (v, 0)).trans (Prod.ext h1 h2)
  exact congrArg Prod.fst (A.map_eq_zero_iff.1 h3)

section Segments

/-- The segment between two constant terms. -/
private theorem const_segment (β β' : D.ZeroTerm) (z : ℝ) :
    (1 - z) • BoundedContinuousFunction.const ℝ β + z • BoundedContinuousFunction.const ℝ β' =
      .const ℝ ((1 - z) • β + z • β') := BoundedContinuousFunction.ext fun _ => rfl

/-- The end of a segment. -/
private theorem segment_one (β β' : D.ZeroTerm) : (1 - (1 : ℝ)) • β + (1 : ℝ) • β' = β' := by
  rw [sub_self, zero_smul, one_smul, zero_add]

/-- At a critical point the operator stays invertible while it is decoupled. -/
private theorem exists_isInvertible_segment
    (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) {x : D.Point}
    (h0 : x.1.radius = 0) (hx : 0 < rate D.isLocalFrameOn D.field D.perturbation x.1) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ {β : D.ZeroTerm}, D.IsDecoupledTerm ε x.1 β →
      ∀ z ∈ Icc (0 : ℝ) 1,
        (D.line (.const ℝ ((1 - z) • D.pointTerm x.1 + z • β))).IsInvertible := by
  have hl {l : Filter ℝ} : TendsToPoint D.frame l (fun _ => x.1) x.1 :=
    ⟨fun w ε hε => .of_forall fun t y => by simpa using hε, tendsto_const_nhds,
      fun w ε hε => .of_forall fun t y => by simpa using hε⟩
  obtain ⟨ε₀, hε₀, H⟩ := exists_isInvertible_decoupled hD (a := Quot.mk _ x) (b := Quot.mk _ x)
    (CriticalClass.IsRepresentedBy.isTrajectory_const ⟨x.2, rfl⟩) (fun _ => h0) hl hl hx hx
  refine ⟨ε₀, hε₀, fun ε hε {β} hβ z hz => ?_⟩
  have h := H ε hε (c := .const ℝ (D.pointTerm x.1)) (c' := .const ℝ β)
    (fun _ => isPointTerm_pointTerm x) (fun _ => hβ) (k := 0) (ℓ := 0) (h := 0)
    (χ := fun i => i.elim0) (zero_mem _) (fun i => i.elim0) (fun i => i.elim0)
    (fun v i => i.elim0) (isInvertible_withForms_zero.2 (isInvertible_line_point hD (.inl x))) z hz
  rwa [isInvertible_withForms_zero, const_segment] at h

/-- The operator stays invertible while the coupling is removed. -/
private theorem isInvertible_segment_prodTerm {β P : D.ZeroTerm} {a : D.FormPart}
    {c : D.SpinorPart} (hac : HasParts β a c)
    (hP : P = prodTerm D.metric.sliceForms D.spinors (a, c))
    (ha : ∀ v, D.metric.formLine (.const ℝ a) v = 0 → v = 0)
    (hi : (D.line (.const ℝ β)).IsInvertible) (z : ℝ) :
    (D.line (.const ℝ ((1 - z) • β + z • P))).IsInvertible := by
  have h := isInvertible_of_hasParts (a := .const ℝ a) (c := .const ℝ c) (b := .const ℝ β)
    (b' := .const ℝ P) (fun _ => hac) (fun _ => hP) (ℓ := 0) (ℓ' := 0) (k := 0) (fun _ => rfl)
    (isInvertible_withForms_zero.2 hi) (fun v hv _ => ha v hv) z
  rwa [isInvertible_withForms_zero, const_segment] at h

end Segments

variable (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)

/-- The limit at the critical point `x` is joined with its decoupled limit `T`, and `T` with `S`,
where forms and spinors are not coupled at all. The part on forms is `a`, that on spinors `c`. -/
private structure IsSplitEnd (e : D.LimitPath → ℤ) (ε : ℝ) (x : D.Point) (T S : D.PlacedTerm)
    (ς ς' : ℤ) (a : D.FormPart) (c : D.SpinorPart) : Prop where
  joined : AreJoined e (placed hD x) T ς
  joined' : AreJoined e T S ς'
  mul_self : ς * ς = 1
  mul_self' : ς' * ς' = 1
  isDecoupledTerm : D.IsDecoupledTerm ε x.1 T.1.2
  hasParts : HasParts T.1.2 a c
  eq_prodTerm : S.1.2 = prodTerm D.metric.sliceForms D.spinors (a, c)

/-- A path of terms that act on forms by `α` and on spinors by `κ`, with limits `S` and `T`, the
operator of which is invertible with the conditions `ℓ`. -/
private structure IsSplitPath (S T : D.PlacedTerm) {k : ℕ} (ℓ : D.spinc.pairs.jets →L[ℝ] Fin k → ℝ)
    (α : ℝ →ᵇ D.FormPart) (κ : ℝ →ᵇ D.SpinorPart) (β : ℝ →ᵇ D.ZeroTerm) : Prop where
  eq_prodTerm (t : ℝ) : β t = prodTerm D.metric.sliceForms D.spinors (α t, κ t)
  isLinearTerm (t : ℝ) : D.isComplexField_spinors.IsLinearTerm D.isParallelSymbol_spinors (κ t)
  tendsto_atBot : Tendsto β atBot (𝓝 S.1.2)
  tendsto_atTop : Tendsto β atTop (𝓝 T.1.2)
  isInvertible : (withForms (D.line β) ℓ).IsInvertible

section Split

variable {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  {e : D.LimitPath → ℤ} (he : IsPathSign ρ e) {ε : ℝ} {x y : D.Point} {S S' T T' : D.PlacedTerm}
  {ς ς' δ δ' : ℤ} {a a' : D.FormPart} {c c' : D.SpinorPart}

include he

/-- Limits are joined with split ones. -/
private theorem exists_isSplitEnd {β P : D.ZeroTerm} (hβ : D.IsDecoupledTerm ε x.1 β)
    (hac : HasParts β a c) (hP : P = prodTerm D.metric.sliceForms D.spinors (a, c))
    (ha : ∀ v, D.metric.formLine (.const ℝ a) v = 0 → v = 0)
    (h : ∀ z ∈ Icc (0 : ℝ) 1,
      (D.line (.const ℝ ((1 - z) • D.pointTerm x.1 + z • β))).IsInvertible) :
    ∃ (T S : D.PlacedTerm) (ς ς' : ℤ), IsSplitEnd hD e ε x T S ς ς' a c := by
  have h1 : (D.line (.const ℝ β)).IsInvertible := segment_one _ β ▸ h 1 (by simp)
  have h2 := isInvertible_segment_prodTerm hac hP ha h1
  let T : D.PlacedTerm := ⟨(x.1, β), (placed hD x).2.1, h1⟩
  let S : D.PlacedTerm := ⟨(x.1, P), (placed hD x).2.1, segment_one β P ▸ h2 1⟩
  obtain ⟨ς, hς, h4⟩ := he.exists_areJoined (S := placed hD x) (T := T) h
  obtain ⟨ς', hς', h5⟩ := he.exists_areJoined (S := T) (T := S) fun z _ => h2 z
  exact ⟨T, S, ς, ς', h4, h5, hς, hς', hβ, hac, hP⟩

/-- Gauge transformations keep split limits. -/
private theorem IsSplitEnd.smul (h : IsSplitEnd hD e ε x S S' ς ς' a c) (g : D.turns)
    {β : D.ZeroTerm} (hβ : D.IsDecoupledTerm ε (g • x).1 β) :
    ∃ c', IsSplitEnd hD e ε (g • x) (g • S) (g • S') ς ς' a c' :=
  (h.hasParts.exists_turnTerm h.eq_prodTerm g).imp fun _ h1 =>
    ⟨placed_smul hD g x ▸ he.areJoined_smul h.joined g, he.areJoined_smul h.joined' g, h.mul_self,
      h.mul_self', (congrArg (D.IsDecoupledTerm ε (g • x).1)
        (h.isDecoupledTerm.eq_turnTerm g hβ)).mp hβ, h1.2, h1.1⟩

/-- The operator along a trajectory is connected with one that acts on forms and on spinors. -/
private theorem eq_of_isSplitEnd (hx : IsSplitEnd hD e ε x S S' ς ς' a c)
    (hy : IsSplitEnd hD e ε y T T' δ δ' a' c') {b b' : D.BlownUpClass} {γ : ℝ → BlownUp D.Slice}
    (hγ : IsTrajectory _ _ _ b b' γ) (h₀ : TendsToPoint D.frame atBot γ x.1)
    (h₁ : TendsToPoint D.frame atTop γ y.1) {β η β' : ℝ →ᵇ D.ZeroTerm}
    (hβ : ∀ t, D.IsPointTerm (γ t) (β t)) (hη₀ : Tendsto η atBot (𝓝 S.1.2))
    (hη₁ : Tendsto η atTop (𝓝 T.1.2)) {α : ℝ →ᵇ D.FormPart} (hα₀ : Tendsto α atBot (𝓝 a))
    (hα₁ : Tendsto α atTop (𝓝 a')) {κ : ℝ →ᵇ D.SpinorPart} (hκ : ∀ t, κ t = spinorPart (η t))
    (hη : ∀ t, HasParts (η t) (α t) (κ t))
    (hκ' : ∀ t, D.isComplexField_spinors.IsLinearTerm D.isParallelSymbol_spinors (κ t))
    (hβ' : ∀ t, β' t = prodTerm D.metric.sliceForms D.spinors (α t, κ t)) {k : ℕ}
    {ℓ : D.spinc.pairs.jets →L[ℝ] Fin k → ℝ} {ℓ₁ : D.metric.lineForms.jets →L[ℝ] Fin k → ℝ}
    (hℓ : ∀ v, ℓ v = ℓ₁ (prodJets D.metric.lineForms D.spinc.plus v).1)
    (hker : ∀ v, D.metric.formLine α v = 0 → ℓ₁ v = 0 → v = 0)
    (hi : (withForms (D.line β) ℓ).IsInvertible)
    (h : ∀ z ∈ Icc (0 : ℝ) 1, (withForms (D.line ((1 - z) • β + z • η)) ℓ).IsInvertible) :
    IsSplitPath S' T' ℓ α κ β' ∧ ρ (.inl T') (.inl S') (withForms (D.line β') ℓ) =
      δ' * ς' * (δ * ς * ρ (.inl (placed hD y)) (.inl (placed hD x)) (withForms (D.line β) ℓ)) :=
  have h2 := tendsto_of_forall_isPointTerm hγ h₀ h₁ hβ
  have h3 := tendsto_prodTerm hκ hβ' hη₀ hα₀ hx.hasParts hx.eq_prodTerm
  have h4 := tendsto_prodTerm hκ hβ' hη₁ hα₁ hy.hasParts hy.eq_prodTerm
  have h5 := he.eq_of_areJoined hy.joined hx.joined h2.2 hη₁ h2.1 hη₀ hi fun z hz =>
    eq_zero_of_withForms (h z hz)
  have h6 := he.eq_of_areJoined hy.joined' hx.joined' hη₁ h4 hη₀ h3 h5.1 fun z _ =>
    eq_zero_of_withForms (isInvertible_of_hasParts hη hβ' hℓ h5.1 hker z)
  ⟨⟨hβ', hκ', h3, h4, h6.1⟩, h6.2.trans (congrArg _ h5.2)⟩

/-- **The operator along a trajectory** is connected with one that acts on forms and on spinors. -/
private theorem exists_isSplitPath (hx : IsSplitEnd hD e ε x S S' ς ς' a c)
    (hy : IsSplitEnd hD e ε y T T' δ δ' a' c') {b b' : D.BlownUpClass} {γ : ℝ → BlownUp D.Slice}
    (hγ : IsTrajectory _ _ _ b b' γ) (h₀ : TendsToPoint D.frame atBot γ x.1)
    (h₁ : TendsToPoint D.frame atTop γ y.1) {β : ℝ →ᵇ D.ZeroTerm}
    (hβ : ∀ t, D.IsPointTerm (γ t) (β t)) {α : ℝ →ᵇ D.FormPart} (hα₀ : Tendsto α atBot (𝓝 a))
    (hα₁ : Tendsto α atTop (𝓝 a')) (hη : ∀ t η, D.IsDecoupledTerm ε (γ t) η → ∃ κ : D.SpinorPart,
      D.isComplexField_spinors.IsLinearTerm D.isParallelSymbol_spinors κ ∧ HasParts η (α t) κ)
    {k : ℕ} {ℓ : D.spinc.pairs.jets →L[ℝ] Fin k → ℝ} {ℓ₁ : D.metric.lineForms.jets →L[ℝ] Fin k → ℝ}
    (hℓ : ∀ v, ℓ v = ℓ₁ (prodJets D.metric.lineForms D.spinc.plus v).1)
    (hker : ∀ v, D.metric.formLine α v = 0 → ℓ₁ v = 0 → v = 0)
    (hi : (withForms (D.line β) ℓ).IsInvertible)
    (h : ∀ η : ℝ →ᵇ D.ZeroTerm, (∀ t, D.IsDecoupledTerm ε (γ t) (η t)) →
      ∀ z ∈ Icc (0 : ℝ) 1, (withForms (D.line ((1 - z) • β + z • η)) ℓ).IsInvertible) :
    ∃ κ β', IsSplitPath S' T' ℓ α κ β' ∧ ρ (.inl T') (.inl S') (withForms (D.line β') ℓ) =
      δ' * ς' * (δ * ς * ρ (.inl (placed hD y)) (.inl (placed hD x)) (withForms (D.line β) ℓ)) := by
  obtain ⟨η, _, _, h1, h2, h3, h4, h5⟩ := exists_isDecoupledTerm hγ h₀ h₁ ε
  obtain ⟨κ, hκ, h6, h7⟩ := exists_spinorPath fun t => hη t (η t) (h1 t)
  obtain ⟨β', hβ'⟩ := exists_prodTerm (F := D.metric.sliceForms) (F' := D.spinors) α κ
  exact ⟨κ, β', eq_of_isSplitEnd hD he hx hy hγ h₀ h₁ hβ (h2.eq hx.isDecoupledTerm ▸ h4)
    (h3.eq hy.isDecoupledTerm ▸ h5) hα₀ hα₁ hκ h6 h7 hβ' hℓ hker hi (h η h1)⟩

/-- Two trajectories with the same part on forms. -/
private theorem eq_of_forall_hasParts (hρ : D.IsLimitLine ρ)
    (hx : IsSplitEnd hD e ε x S S' ς ς' a c) (hy : IsSplitEnd hD e ε y T T' δ δ' a' c')
    {g : D.turns} {b b' : D.BlownUpClass} {γ γ' : ℝ → BlownUp D.Slice}
    (hγ : IsTrajectory _ _ _ b b' γ) (hγ' : IsTrajectory _ _ _ b b' γ')
    (h₀ : TendsToPoint D.frame atBot γ x.1) (h₁ : TendsToPoint D.frame atTop γ y.1)
    (h₀' : TendsToPoint D.frame atBot γ' x.1) (h₁' : TendsToPoint D.frame atTop γ' (g • y).1)
    {β β' : ℝ →ᵇ D.ZeroTerm} (hβ : ∀ t, D.IsPointTerm (γ t) (β t))
    (hβ' : ∀ t, D.IsPointTerm (γ' t) (β' t)) {α : ℝ →ᵇ D.FormPart} (hα₀ : Tendsto α atBot (𝓝 a))
    (hα₁ : Tendsto α atTop (𝓝 a')) (hη : ∀ t η, D.IsDecoupledTerm ε (γ t) η ∨
      D.IsDecoupledTerm ε (γ' t) η → ∃ κ : D.SpinorPart,
        D.isComplexField_spinors.IsLinearTerm D.isParallelSymbol_spinors κ ∧ HasParts η (α t) κ)
    {k : ℕ} {ℓ : D.spinc.pairs.jets →L[ℝ] Fin k → ℝ} {ℓ₁ : D.metric.lineForms.jets →L[ℝ] Fin k → ℝ}
    (hℓ : ∀ v, ℓ v = ℓ₁ (prodJets D.metric.lineForms D.spinc.plus v).1)
    (hker : ∀ v, D.metric.formLine α v = 0 → ℓ₁ v = 0 → v = 0)
    (hi : (withForms (D.line β) ℓ).IsInvertible) (hi' : (withForms (D.line β') ℓ).IsInvertible)
    (h : ∀ η : ℝ →ᵇ D.ZeroTerm, (∀ t, D.IsDecoupledTerm ε (γ t) (η t)) →
      ∀ z ∈ Icc (0 : ℝ) 1, (withForms (D.line ((1 - z) • β + z • η)) ℓ).IsInvertible)
    (h' : ∀ η : ℝ →ᵇ D.ZeroTerm, (∀ t, D.IsDecoupledTerm ε (γ' t) (η t)) →
      ∀ z ∈ Icc (0 : ℝ) 1, (withForms (D.line ((1 - z) • β' + z • η)) ℓ).IsInvertible) :
    ρ (.inl (placed hD (g • y))) (.inl (placed hD x)) (withForms (D.line β') ℓ) =
      ρ (.inl (placed hD y)) (.inl (placed hD x)) (withForms (D.line β) ℓ) := by
  obtain ⟨-, -, η₁, -, -, h1, -⟩ := exists_isDecoupledTerm hγ' h₀' h₁' ε
  obtain ⟨c₁, h2⟩ := hy.smul hD he g h1
  obtain ⟨κ, η, h3, h4⟩ := exists_isSplitPath hD he hx hy hγ h₀ h₁ hβ hα₀ hα₁
    (fun t η h => hη t η (.inl h)) hℓ hker hi h
  obtain ⟨κ', η', h5, h6⟩ := exists_isSplitPath hD he hx h2 hγ' h₀' h₁' hβ' hα₀ hα₁
    (fun t η h => hη t η (.inr h)) hℓ hker hi' h'
  exact eq_of_signs hy.mul_self' hx.mul_self' hy.mul_self hx.mul_self (h6.symm.trans
    ((hρ.eq_of_prodTerm g h3.eq_prodTerm h5.eq_prodTerm h3.isLinearTerm h5.isLinearTerm
      h3.tendsto_atBot h3.tendsto_atTop h5.tendsto_atBot h5.tendsto_atTop hℓ h3.isInvertible
        h5.isInvertible).trans h4))

end Split

/-- Limits of trajectories in a stable class. -/
private theorem rate_pos {b : D.BlownUpClass} (hb : b ∈ stableClasses _ _ _) {l : Filter ℝ}
    [l.NeBot] {γ : ℝ → BlownUp D.Slice} {c : BlownUp D.Slice} (hc : TendsToPoint D.frame l γ c)
    (h : ∃ c, b.IsRepresentedBy _ _ _ c ∧ TendsToPoint D.frame l γ c) :
    c.radius = 0 ∧ 0 < rate D.isLocalFrameOn D.field D.perturbation c := by
  obtain ⟨c₁, h1, h2⟩ := h
  obtain rfl := hc.unique h2
  obtain ⟨c₂, h3, h4, h5⟩ := hb
  have h6 := h3.rate_eq D.contMDiff_field D.field_ne_zero D.isTame h1
  exact ⟨h6.1.trans h4, h5.trans_eq h6.2.symm⟩

variable {h : D.Slice → Fin 3 → ℝ} (hh : IsCosineAt D.isLocalFrameOn D.perturbation h)
  {a b : D.BlownUpClass}

include hh

/-- The part on forms along a trajectory whose forms move along the half turn. -/
private theorem exists_hasParts_of_form {γ : ℝ → BlownUp D.Slice} (hγ : IsTrajectory _ _ _ a b γ)
    (hr : ∀ t, (γ t).radius = 0) {A : D.Slice → Fin 3 → ℝ} {m : ℤ}
    (hA : torusCoordinates D.frame ![h] A 0 = m) {s : ℝ → ℝ}
    (hs : ∀ t, Real.cos (2 * π * s t) = Real.cos (2 * π * halfTurn D.frame h t))
    (hf : ∀ t, (γ t).form = A + s t • coordinateForm D.frame h) {ε : ℝ} {α₀ α₁ : D.FormPart}
    (hα : ∀ (ε : ℝ) (c : BlownUp D.Slice) (β : D.ZeroTerm), IsConfiguration D.frame c →
      c.radius = 0 → D.IsDecoupledTerm ε c β → ∃ κ : D.SpinorPart,
        D.isComplexField_spinors.IsLinearTerm D.isParallelSymbol_spinors κ ∧
        HasParts β (α₀ + Real.cos (2 * π * torusCoordinates D.frame ![h] c.form 0) • α₁) κ)
    {α : ℝ →ᵇ D.FormPart} (hα' : ∀ t, α t = α₀ + Real.cos (2 * π * halfTurn D.frame h t) • α₁)
    (t : ℝ) (η : D.ZeroTerm) (hη : D.IsDecoupledTerm ε (γ t) η) : ∃ κ : D.SpinorPart,
      D.isComplexField_spinors.IsLinearTerm D.isParallelSymbol_spinors κ ∧ HasParts η (α t) κ := by
  have h1 := hγ.2.1 t
  rw [hα', ← hs, ← hh.cos_torusCoordinates hA h1.1.1.continuous (hf t)]
  exact hα ε _ η h1 (hr t) hη

/-- **Operators along opposite halves of the circle** have the same sign. -/
theorem IsLimitLine.eq_of_opposite_forms (ha : a ∈ stableClasses _ _ _)
    (hb : b ∈ stableClasses _ _ _) {ρ} (hρ : D.IsLimitLine ρ) {γ γ' : ℝ → BlownUp D.Slice}
    (hγ : IsTrajectory _ _ _ a b γ) (hr : ∀ t, (γ t).radius = 0)
    (hγ' : IsTrajectory _ _ _ a b γ') (hr' : ∀ t, (γ' t).radius = 0)
    {A : D.Slice → Fin 3 → ℝ} {m : ℤ} (hA : torusCoordinates D.frame ![h] A 0 = m)
    (hf : ∀ t, (γ t).form = A + halfTurn D.frame h t • coordinateForm D.frame h)
    (hf' : ∀ t, (γ' t).form = A - halfTurn D.frame h t • coordinateForm D.frame h)
    {x y : D.Point} {g : D.turns} (h₀ : TendsToPoint D.frame atBot γ x.1)
    (h₁ : TendsToPoint D.frame atTop γ y.1) (h₀' : TendsToPoint D.frame atBot γ' x.1)
    (h₁' : TendsToPoint D.frame atTop γ' (g • y).1) {c c' : ℝ →ᵇ D.ZeroTerm}
    (hc : ∀ t, D.IsPointTerm (γ t) (c t)) (hc' : ∀ t, D.IsPointTerm (γ' t) (c' t))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ' : HasCompactSupport χ) (hχ0 : ∀ t, 0 ≤ χ t)
    (hχ1 : χ ≠ 0) {ℓ : D.spinc.pairs.jets →L[ℝ] Fin 1 → ℝ}
    (hℓ : ∀ v i, ℓ v i = ⟪D.pathLp fun t => (0, (χ t • h, 0)), D.spinc.pairs.jetValue v⟫)
    (hi : (withForms (D.line c) ℓ).IsInvertible) (hi' : (withForms (D.line c') ℓ).IsInvertible) :
    ρ (.inl (placed hD (g • y))) (.inl (placed hD x)) (withForms (D.line c') ℓ) =
      ρ (.inl (placed hD y)) (.inl (placed hD x)) (withForms (D.line c) ℓ) := by
  obtain ⟨e, he⟩ := exists_isPathSign hρ
  obtain ⟨hx0, hx⟩ := rate_pos ha h₀ hγ.2.2.2.1
  obtain ⟨hy0, hy⟩ := rate_pos hb h₁ hγ.2.2.2.2
  obtain ⟨ε₁, h1, H₁⟩ := exists_isInvertible_decoupled hD hγ hr h₀ h₁ hx hy
  obtain ⟨ε₂, h2, H₂⟩ := exists_isInvertible_decoupled hD hγ' hr' h₀' h₁' hx
    (rate_pos hb h₁' hγ'.2.2.2.2).2
  obtain ⟨ε₃, h3, H₃⟩ := exists_isInvertible_segment hD hx0 hx
  obtain ⟨ε₄, h4, H₄⟩ := exists_isInvertible_segment hD hy0 hy
  obtain ⟨ε, h5, h6, h7, h8, h9⟩ : ∃ ε > 0, ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ ∧ ε ≤ ε₄ :=
    ⟨min (min ε₁ ε₂) (min ε₃ ε₄), by positivity, by simp, by simp, by simp, by simp⟩
  obtain ⟨α₀, α₁, hα, hα', hα''⟩ := exists_hasParts hh
  obtain ⟨α, hα0, hα1, hα2⟩ := hh.exists_cosinePath α₀ α₁
  have hη := exists_hasParts_of_form hh hγ hr hA (fun _ => rfl) hf (ε := ε) hα hα0
  have hη' := exists_hasParts_of_form hh hγ' hr' hA (s := fun t => -halfTurn D.frame h t)
    (fun t => by rw [mul_neg, Real.cos_neg]) (fun t => by rw [hf', neg_smul, sub_eq_add_neg])
      (ε := ε) hα hα0
  obtain ⟨η, β₀, β₁, k1, k2, k3, k4, k5⟩ := exists_isDecoupledTerm hγ h₀ h₁ ε
  obtain ⟨κ, -, k6, -⟩ := exists_spinorPath fun t => hη t (η t) (k1 t)
  obtain ⟨S, S', ς, ς', hS⟩ := exists_isSplitEnd hD he k2 (hasParts_of_tendsto k6 k4 hα1) rfl
    (hα' 1 (by norm_num)) (H₃ ε ⟨h5, h8⟩ k2)
  obtain ⟨T, T', δ, δ', hT⟩ := exists_isSplitEnd hD he k3 (hasParts_of_tendsto k6 k5 hα2) rfl
    (hα' (-1) (by norm_num)) (H₄ ε ⟨h5, h9⟩ k3)
  obtain ⟨ℓ₁, l1, l2⟩ := exists_formCondition (snd_pathLp fun _ => rfl) hℓ
  exact eq_of_forall_hasParts hD he hρ hS hT hγ hγ' h₀ h₁ h₀' h₁' hc hc' hα1 hα2
    (fun t η h => h.elim (hη t η) (hη' t η)) l2 (fun v hv hv' => hα'' α χ hα0 hχ hχ' hχ0 hχ1 v hv
      ((l1 v 0).symm.trans (congrFun hv' 0))) hi hi'
    (fun η k => H₁ ε ⟨h5, h6⟩ hc k hh.mem_harmonicForms (fun _ => hχ) (fun _ => hχ') hℓ hi)
    fun η k => H₂ ε ⟨h5, h7⟩ hc' k hh.mem_harmonicForms (fun _ => hχ) (fun _ => hχ') hℓ hi'

end FurtherProofs.MonopoleKnot.SliceDatum
