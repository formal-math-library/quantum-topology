/-
Turns of the one-forms as paths of isomorphisms over the cylinder.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldPaths
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedForms

/-!
# Turning the one-forms over the cylinder

Let a moving unit field `v` on a slice come to rest, and let `w` be a static one which is never
nearly opposite to it.  Multiplication of the one-forms by unit quaternions turns `v` to `w`.  It is
joined to the identity by such multiplications, so coherent signs are carried along.

## Main definitions

* `SeibergWitten.VortexSurface.turnForms v w r`: the multiplications.
* `SeibergWitten.VortexSurface.turnEnd D β v w r`: their terms for a static field `v`.

## Main results

* `SeibergWitten.VortexSurface.isTurnPath_turnForms`: **moving unit fields.**
* `SeibergWitten.VortexSurface.isTurnPath_turnEnd`: static unit fields.
-/

open Filter FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

/-- Multiplication of forms depends linearly on the quaternion. -/
private theorem exists_formMul_eq : ∃ M : ℍ[ℝ] →L[ℝ] SpinorPair →L[ℝ] SpinorPair,
    ∀ q, formMul q = M q + formMul 0 := by
  let J : ℍ[ℝ] →L[ℝ] SpinorPair :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.toContinuousLinearMap ∘L .inl ℝ ℍ[ℝ] ℍ[ℝ]
  refine ⟨.compL ℝ SpinorPair ℍ[ℝ] SpinorPair J ∘L
    (ContinuousLinearMap.compL ℝ SpinorPair ℍ[ℝ] ℍ[ℝ]).flip (WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]) ∘L
      (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip, fun q => ContinuousLinearMap.ext fun V =>
        pair_ext ?_ ?_⟩
  · change V.fst * q = V.fst * q + V.fst * 0
    rw [mul_zero, add_zero]
  · exact (zero_add _).symm

private theorem continuous_formMul : Continuous formMul := by
  obtain ⟨M, hM⟩ := exists_formMul_eq
  rw [funext hM]
  exact M.continuous.add continuous_const

private theorem formMul_comp_formMul {p q : ℍ[ℝ]} (h : q * p = 1) :
    formMul p ∘L formMul q = .id ℝ SpinorPair :=
  ContinuousLinearMap.ext fun _ => pair_ext
    ((mul_assoc _ _ _).trans ((congrArg _ h).trans (mul_one _))) rfl

private theorem formMul_pathSymbol (q : ℍ[ℝ]) (s : ℝ) (c : ℍ[ℝ]) (V : SpinorPair) :
    formMul q (pathSymbol s c V) = pathSymbol s c (formMul q V) :=
  pair_ext (mul_assoc _ _ _) rfl

private theorem continuousAt_turnPath {v w : Fin 3 → ℝ} (h : 0 < 1 + w ⬝ᵥ v) {r : ℝ}
    (hr : r ∈ Icc 0 1) : ContinuousAt (fun v => turnPath v w r) v := by
  have h1 : ‖1 - r • (imQ w * imQ v)‖ ≠ 0 := fun h1 => by
    have h2 := norm_turnPath h hr
    rw [turnPath, h1, inv_zero, zero_smul, norm_zero] at h2
    exact zero_ne_one h2
  have h2 : Continuous fun v => 1 - r • (imQ w * imQ v) := by
    have h3 := imQCLM.continuous
    change Continuous fun v => imQ v at h3
    fun_prop
  exact (h2.continuousAt.norm.inv₀ h1).smul h2.continuousAt

/-- The field of linear maps that turns one-forms from `v` to `w`. -/
def turnForms {Y : Type*} (v : ℝ → Y → Fin 3 → ℝ) (w : Y → Fin 3 → ℝ) (r t : ℝ) (y : Y) :
    SpinorPair →L[ℝ] SpinorPair :=
  formMul (turnPath (v t y) (w y) r)

section Turn

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he in
/-- Turned forms come to rest. -/
private theorem isSteady_formMul {g : ℝ → Y → ℍ[ℝ]} (hg : IsSteady e g) :
    IsSteady e fun t y => formMul (g t y) := by
  obtain ⟨M, hM⟩ := exists_formMul_eq
  have h1 := (hg.clm he M).add he (IsSteady.const he (contMDiff_const (c := formMul 0)))
  simpa only [← hM] using! h1

omit [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] in
/-- The derivatives of affine functions. -/
private theorem pathDeriv_affine {F W : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {Φ : F → W} {M : F →L[ℝ] W} {c : W}
    (hM : ∀ q, Φ q = M q + c) {g : ℝ → Y → F} {t : ℝ} {y : Y}
    (hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F) (fun p : ℝ × Y => g p.1 p.2) (t, y))
    (h : ℍ[ℝ]) : pathDeriv e (fun t y => Φ (g t y)) t y h = M (pathDeriv e g t y h) := by
  have h1 : HasFDerivAt Φ M (g t y) := by
    rw [funext hM]
    exact M.hasFDerivAt.add_const _
  rw [pathDeriv_comp hg h1.differentiableAt, h1.fderiv]

variable {v : ℝ → Y → Fin 3 → ℝ} (hv : IsSteady e v) {w : Y → Fin 3 → ℝ}
  (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) {c : ℝ} (hc : 0 < c)
  (h : ∀ t y, c ≤ 1 + w y ⬝ᵥ v t y)
include he hv hw hc h

/-- Turned forms depend continuously on the turn, with their derivatives. -/
theorem continuous_turnForms : ∃ hs : ∀ r : unitInterval, IsSteady e (turnForms v w r),
    (Continuous fun r => (hs r).boundedPath) ∧
      ∀ k, Continuous fun r => ((hs r).pathDeriv he k).boundedPath := by
  obtain ⟨M, hM⟩ := exists_formMul_eq
  obtain ⟨h1, C, hC⟩ := hv.turnPath he hw hc h (g := fun r t y => turnPath (v t y) (w y) r)
    fun _ _ _ => rfl
  have h2 (p q : ℍ[ℝ]) (r r' : unitInterval) (hpq : ‖p - q‖ ≤ C * |(r : ℝ) - r'|) :
      ‖M p - M q‖ ≤ ‖M‖ * C * |(r : ℝ) - r'| := by
    rw [← map_sub, mul_assoc]
    exact (M.le_opNorm _).trans (mul_le_mul_of_nonneg_left hpq (norm_nonneg M))
  refine ⟨fun r => isSteady_formMul he (h1 r r.2), IsSteady.continuous_boundedPath _ (C := ‖M‖ * C)
    fun r r' t y => ?_, fun k => IsSteady.continuous_boundedPath _ (C := ‖M‖ * C)
      fun r r' t y => ?_⟩
  · change ‖formMul _ - formMul _‖ ≤ _
    rw [hM, hM (turnPath _ _ (r' : ℝ)), add_sub_add_right_eq_sub]
    exact h2 _ _ _ _ (hC r r.2 r' r'.2 t y).1
  · have h3 (r : unitInterval) : pathDeriv e (turnForms v w r) t y (unit k) =
        M (pathDeriv e (fun t y => turnPath (v t y) (w y) r) t y (unit k)) :=
      pathDeriv_affine hM ((h1 r r.2).contMDiff.mdifferentiableAt (by simp)) _
    rw [h3, h3]
    exact h2 _ _ _ _ ((hC r r.2 r' r'.2 t y).2 k)

end Turn

section Line

open FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- The terms of the turns from `v` to `w`, if both do not depend on the time. -/
def turnEnd (D : SliceDatum) (β : D.ZeroTerm) (v w : D.Slice → Fin 3 → ℝ) (r : unitInterval) :
    D.ZeroTerm × D.ZeroTerm :=
  (D.fieldPath (turnForms (fun _ => v) w r) 0, D.fieldCommutator β (turnForms (fun _ => v) w r) 0)

/-- The reversal of the time exchanges the ends. -/
private theorem exists_end {σ : ℝ} (hσ : σ * σ = 1) {l : Filter ℝ} (hl : l = atTop ∨ l = atBot) :
    ∃ l' : Filter ℝ, (l' = atTop ∨ l' = atBot) ∧ Tendsto (fun t => σ * t) l l' ∧
      Tendsto (fun t => σ * t) l' l := by
  rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
  · simp only [one_mul]
    exact ⟨l, hl, tendsto_id, tendsto_id⟩
  · simp only [neg_one_mul]
    rcases hl with rfl | rfl
    · exact ⟨atBot, .inr rfl, tendsto_neg_atTop_atBot, tendsto_neg_atBot_atTop⟩
    · exact ⟨atTop, .inl rfl, tendsto_neg_atBot_atTop, tendsto_neg_atTop_atBot⟩

variable {β : D.ZeroTerm} (hβ : (D.line (.const ℝ β)).IsInvertible) {v : ℝ → D.Slice → Fin 3 → ℝ}
  (hv : IsSteady D.frame v) {w : D.Slice → Fin 3 → ℝ} (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w)
  {c : ℝ} (hc : 0 < c) (h : ∀ t y, c ≤ 1 + w y ⬝ᵥ v t y) {σ : ℝ} (hσ : σ * σ = 1)
include hβ hv hw hc h

private theorem isTurn_turnForms (r : unitInterval) : IsTurn (D.green β)
    (D.fieldPath (turnForms v w r)) (D.fieldCommutator β (turnForms v w r)) := by
  obtain ⟨h1, -⟩ := hv.turnPath D.isLocalFrameOn hw hc h
    (g := fun r t y => turnPath (v t y) (w y) r) fun _ _ _ => rfl
  have h2 := h1 r r.2
  have h3 : IsSteady D.frame fun t y => star (turnPath (v t y) (w y) r) :=
    h2.clm D.isLocalFrameOn starQuaternionCLM
  have h4 (t : ℝ) (y : D.Slice) := norm_turnPath (hc.trans_le (h t y)) r.2
  refine isTurn_fieldPath hβ (A' := fun t y => formMul (star (turnPath (v t y) (w y) r)))
    (isSteady_formMul D.isLocalFrameOn h2) (isSteady_formMul D.isLocalFrameOn h3)
      (fun t y k V => formMul_pathSymbol _ _ _ V) (fun t y k V => formMul_pathSymbol _ _ _ V)
        (fun t y => formMul_comp_formMul ?_) (fun t y => formMul_comp_formMul ?_)
  · rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, h4, mul_one,
      Quaternion.coe_one]
  · rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, h4, mul_one,
      Quaternion.coe_one]

omit hβ in
include hσ in
/-- The limits of turns. -/
private theorem tendsto_turnForms {l : Filter ℝ} (hl : l = atTop ∨ l = atBot)
    {x : D.Slice → Fin 3 → ℝ} (hx : ∀ y, Tendsto (fun t => v (σ * t) y) l (𝓝 (x y)))
    (r : unitInterval) : Tendsto (fun t => (D.fieldPath (turnForms v w r) (σ * t),
      D.fieldCommutator β (turnForms v w r) (σ * t))) l (𝓝 (turnEnd D β x w r)) := by
  obtain ⟨l', hl', h1, h2⟩ := exists_end hσ hl
  have : l'.NeBot := by rcases hl' with rfl | rfl <;> infer_instance
  have h3 (y : D.Slice) : Tendsto (fun t => v t y) l' (𝓝 (x y)) :=
    ((hx y).comp h2).congr fun t => by rw [Function.comp_apply, ← mul_assoc, hσ, one_mul]
  have h4 (y : D.Slice) : c ≤ 1 + w y ⬝ᵥ x y := ge_of_tendsto
    ((((continuous_const.dotProduct continuous_id).const_add 1).tendsto (x y)).comp (h3 y))
      (.of_forall fun t => h t y)
  obtain ⟨hs, -⟩ := continuous_turnForms D.isLocalFrameOn hv hw hc h
  have h5 (y : D.Slice) : Tendsto (fun t => turnForms v w r t y) l'
      (𝓝 (turnForms (fun _ => x) w r 0 y)) :=
    (continuous_formMul.tendsto _).comp ((continuousAt_turnPath (hc.trans_le (h4 y))
      r.2).tendsto.comp (h3 y))
  exact ((tendsto_fieldPath hl' (hs r) h5).comp h1).prodMk_nhds
    ((tendsto_fieldCommutator hl' (hs r) h5).comp h1)

include hσ in
/-- **Paths of turns** from the identity to one that makes a moving unit field static. -/
theorem isTurnPath_turnForms {x y : D.Slice → Fin 3 → ℝ}
    (hx : ∀ q, Tendsto (fun t => v (σ * t) q) atBot (𝓝 (x q)))
    (hy : ∀ q, Tendsto (fun t => v (σ * t) q) atTop (𝓝 (y q))) :
    IsTurnPath σ (D.green β) (fun r => D.fieldPath (turnForms v w r))
      (fun r => D.fieldCommutator β (turnForms v w r)) (turnEnd D β x w) (turnEnd D β y w) := by
  obtain ⟨hs, h1, h2⟩ := continuous_turnForms D.isLocalFrameOn hv hw hc h
  have h3 : turnForms v w ((0 : unitInterval) : ℝ) = fun _ _ => .id ℝ SpinorPair :=
    funext₂ fun t q => by
      rw [turnForms, Set.Icc.coe_zero, turnPath_zero]
      exact ContinuousLinearMap.ext fun V => pair_ext (mul_one _) rfl
  exact
    { continuous := continuous_fieldPath hs h1
      continuous_term := continuous_fieldCommutator hs h1 h2
      apply_zero := (congrArg D.fieldPath h3).trans fieldPath_id
      term_zero := (congrArg (D.fieldCommutator β) h3).trans (fieldCommutator_id β)
      isTurn := isTurn_turnForms hβ hv hw hc h
      tendsto_atBot := tendsto_turnForms hv hw hc h hσ (.inr rfl) hx
      tendsto_atTop := tendsto_turnForms hv hw hc h hσ (.inl rfl) hy }

omit hv h in
include hσ in
/-- Turns of static fields. -/
theorem isTurnPath_turnEnd {x : D.Slice → Fin 3 → ℝ}
    (hx : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ x) (h : ∀ q, c ≤ 1 + w q ⬝ᵥ x q) :
    IsTurnPath σ (D.green β) (fun r => .const ℝ (turnEnd D β x w r).1)
      (fun r => .const ℝ (turnEnd D β x w r).2) (turnEnd D β x w) (turnEnd D β x w) := by
  have h1 := isTurnPath_turnForms hβ (.const D.isLocalFrameOn hx) hw hc (fun _ => h) hσ (x := x)
    (y := x) (fun _ => tendsto_const_nhds) fun _ => tendsto_const_nhds
  have h2 : (fun r : unitInterval => D.fieldPath (turnForms (fun _ => x) w r)) =
      fun r => .const ℝ (turnEnd D β x w r).1 := funext fun r => fieldPath_const _
  have h3 : (fun r : unitInterval => D.fieldCommutator β (turnForms (fun _ => x) w r)) =
      fun r => .const ℝ (turnEnd D β x w r).2 := funext fun r => fieldCommutator_const β _
  rwa [h2, h3] at h1

end Line

end SeibergWitten.VortexSurface
