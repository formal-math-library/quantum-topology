/-
The index of the operators along the trajectories that `U` counts.
-/
import Canon.Lemmas.MonopoleFloer.GapIndex
import Canon.Lemmas.MonopoleFloer.Tower.EndGap
import Canon.Lemmas.MonopoleFloer.Tower.Flow
import Canon.Lemmas.MonopoleFloer.Tower.ModelTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SlowOperators

/-!
# The index between neighbouring eigenvectors

The operators along a path between neighbouring eigenvectors of the Dirac operator with positive
eigenvalues have the index two.

## Main result

* `MonopoleFloer.HasOneZero.isFredholm_evolution`: the index.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ComplexConjugate Topology
open scoped BoundedContinuousFunction
open Filter Set Manifold MeasureTheory UniformSpace
open SeibergWitten (direction spinorSMul contMDiff_direction)
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open FurtherTheory (hasSmoothCore_of_frame)
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed (FrameFields)

noncomputable section

namespace MonopoleFloer

section Model

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}
  (h : HasOneZero he u q a) (F : DiracBasis he u q a)

include h

/-- The multiples of the eigenvectors by numbers of norm one have norm one. -/
private theorem HasOneZero.integral_norm_sq_line (n : ℤ) {w : ℂ} (hw : ‖w‖ = 1) :
    ∫ y, ‖F.line n w y‖ ^ 2 ∂frameVolume e = 1 := by
  simp_rw [← real_inner_self_eq_norm_sq, F.integral_inner_line h, if_pos,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq, hw, one_pow]

/-- The spinor part of the model, and its inner products with the multiples of the eigenvectors. -/
private theorem HasOneZero.exists_coe_eq_modelHessian (n : ℤ) {w : ℂ} (hw : ‖w‖ = 1) (μ ν : ℝ)
    {x : Extended Y} (hx : IsSmoothExtended x) : ∃ g : FrameFields he ℍ[ℝ],
      ⇑g = (modelHessian he u q a (F.line n w) μ ν x).2.2 ∧ ∀ k z,
        ⟪FrameFields.mk he _ (F.contMDiff_line h k z), g⟫ =
          (F.value k - μ + if k = n then ν else 0) *
            ⟪FrameFields.mk he _ (F.contMDiff_line h k z), .mk he _ hx.2.2⟫ := by
  have hI (y : Y) : spinorSMul (direction he u y) Complex.I (F.line n w y) =
      F.line n (w * Complex.I) y := SeibergWitten.spinorSMul_spinorSMul
    (SeibergWitten.direction_sq_add_sq_add_sq he u (h.field_ne_zero y)) _ _ _
  have hD := contMDiff_reducibleDirac h.contMDiff_field h.field_ne_zero h.isTame h.contMDiff hx.2.2
  let f (k : ℤ) (z : ℂ) : FrameFields he ℍ[ℝ] := .mk he _ (F.contMDiff_line h k z)
  let Φ : FrameFields he ℍ[ℝ] := .mk he _ hx.2.2
  refine ⟨.mk he _ hD - μ • Φ + ν • (⟪f n w, Φ⟫ • f n w +
    ⟪f n (w * Complex.I), Φ⟫ • f n (w * Complex.I)), funext fun y => ?_, fun k z => ?_⟩
  · simp only [modelHessian, hI]
    rfl
  have hf (k m : ℤ) (z w : ℂ) : ⟪f k z, f m w⟫ = if k = m then (conj z * w).re else 0 :=
    F.integral_inner_line h k m z w
  have h1 := integral_inner_reducibleDirac h.contMDiff_field h.field_ne_zero h.isTame h.contMDiff
    (F.contMDiff_line h k z) hx.2.2
  rw [F.reducibleDirac_line h] at h1
  have h2 : ⟪f k z, .mk he _ hD⟫ = F.value k * ⟪f k z, Φ⟫ := by
    rw [← real_inner_smul_left]
    exact h1.symm
  change ⟪f k z, _⟫ = _ * ⟪f k z, Φ⟫
  rw [inner_add_right, inner_sub_right, h2, real_inner_smul_right, real_inner_smul_right,
    inner_add_right, real_inner_smul_right, real_inner_smul_right, hf, hf]
  split_ifs with hk
  · subst hk
    have h4 : w.re * w.re + w.im * w.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw, one_pow]
    have h5 : f k z = (conj z * w).re • f k w + (conj z * (w * Complex.I)).re •
        f k (w * Complex.I) := FrameFields.ext' <| by
      refine (F.line_eq k z).trans (Eq.trans ?_ (congrArg₂ (fun φ η => (conj z * w).re • φ +
        (conj z * (w * Complex.I)).re • η) (F.line_eq k w) (F.line_eq k (w * Complex.I))).symm)
      have h6 : z.re = (conj z * w).re * w.re + (conj z * (w * Complex.I)).re * -w.im := by
        simp
        linear_combination -z.re * h4
      have h7 : z.im = (conj z * w).re * w.im + (conj z * (w * Complex.I)).re * w.re := by
        simp
        linear_combination -z.im * h4
      nth_rw 1 [h6, h7]
      simp only [Complex.mul_I_re, Complex.mul_I_im]
      module
    rw [h5, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    ring
  · ring

/-- The model at an eigenvector on the multiples of the one before. -/
private theorem HasOneZero.modelHessian_line (n : ℤ) (w z : ℂ) :
    modelHessian he u q a (F.line (n + 1) w) (F.value (n + 1)) 1 (0, 0, F.line n z) =
      -(F.value (n + 1) - F.value n) • (0, 0, F.line n z) := by
  have hI (y : Y) : spinorSMul (direction he u y) Complex.I (F.line (n + 1) w y) =
      F.line (n + 1) (w * Complex.I) y := SeibergWitten.spinorSMul_spinorSMul
    (SeibergWitten.direction_sq_add_sq_add_sq he u (h.field_ne_zero y)) _ _ _
  have h0 (k : Fin 3) (y : Y) : frameDeriv e k (0 : Y → ℝ) y = 0 :=
    Manifold.FrameHodge.frameDeriv_constant (0 : ℝ) k y
  refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => funext fun k => ?_)
    (funext fun y => ?_))
  · simp [modelHessian, Manifold.FrameHodge.codifferential, ← Pi.zero_def, h0]
  · simp [modelHessian, frameCurl, ← Pi.zero_def, h0]
  · simp only [modelHessian, hI, F.reducibleDirac_line h, F.integral_inner_line h]
    simp
    module

variable [ConnectedSpace Y]

/-- The line from the model at one eigenvector to the one at the next, with the eigenvalues of the
first moved past zero. -/
private theorem HasOneZero.eq_zero_of_modelHessian {n : ℤ} {w₀ w₁ : ℂ} (hw₀ : ‖w₀‖ = 1)
    (hw₁ : ‖w₁‖ = 1) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) {x : Extended Y} (hx : IsSmoothExtended x)
    (h0 : (1 - l) • modelHessian he u q a (F.line n w₁) (F.value n) 1 x +
      l • (modelHessian he u q a (F.line (n + 1) w₀) (F.value (n + 1)) 1 x +
        (2 * (F.value (n + 1) - F.value n)) •
          (modelHessian he u q a (F.line n w₁) (F.value n) 1 x -
            modelHessian he u q a (F.line n w₁) (F.value n) 0 x)) = 0) : x = 0 := by
  have hδ := sub_pos.2 (F.strictMono_value (lt_add_one n))
  set δ := F.value (n + 1) - F.value n
  obtain ⟨g₁, hg₁, h₁⟩ := h.exists_coe_eq_modelHessian F n hw₁ (F.value n) 1 hx
  obtain ⟨g₂, hg₂, h₂⟩ := h.exists_coe_eq_modelHessian F n hw₁ (F.value n) 0 hx
  obtain ⟨g₀, hg₀, h₀⟩ := h.exists_coe_eq_modelHessian F (n + 1) hw₀ (F.value (n + 1)) 1 hx
  -- the spinor
  have h3 : (1 - l) • g₁ + l • (g₀ + (2 * δ) • (g₁ - g₂)) = 0 := FrameFields.ext' <| by
    have h4 := congrArg (fun x : Extended Y => x.2.2) h0
    simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, ← hg₀, ← hg₁, ← hg₂] at h4
    exact h4
  have h4 : x.2.2 = 0 := F.eq_zero _ hx.2.2 fun k z => by
    have h5 := congrArg (⟪FrameFields.mk he _ (F.contMDiff_line h k z), ·⟫) h3
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, h₀, h₁, h₂,
      inner_zero_right, ite_self] at h5
    refine (?_ : ⟪FrameFields.mk he _ (F.contMDiff_line h k z), .mk he _ hx.2.2⟫ = 0)
    generalize ⟪FrameFields.mk he _ (F.contMDiff_line h k z), .mk he _ hx.2.2⟫ = c at h5 ⊢
    have hl0 := hl.1
    have hl1 := sub_nonneg.2 hl.2
    have hpos {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h6 : ((1 - l) * s + l * t) * c = 0) : c = 0 :=
      (mul_eq_zero.1 h6).resolve_left fun h7 => by
        nlinarith [mul_nonneg hl1 hs.le, mul_nonneg hl0 ht.le]
    rcases lt_trichotomy k n with hk | rfl | hk
    · have h6 := F.strictMono_value hk
      rw [if_neg hk.ne, if_neg (by omega)] at h5
      refine hpos (s := F.value n - F.value k) (t := F.value (n + 1) - F.value k) (by linarith)
        (by linarith) ?_
      linear_combination -h5
    · rw [if_pos rfl, if_neg (by omega)] at h5
      refine hpos one_pos hδ ?_
      linear_combination h5
    · rcases eq_or_ne k (n + 1) with rfl | hk'
      · rw [if_neg (by omega), if_pos rfl] at h5
        refine hpos hδ one_pos ?_
        linear_combination h5
      · have h6 := F.strictMono_value (show n + 1 < k by omega)
        rw [if_neg hk.ne', if_neg hk'] at h5
        refine hpos (s := F.value k - F.value n) (t := F.value k - F.value (n + 1)) (by linarith)
          (by linarith) ?_
        linear_combination h5
  have h6 : modelHessian he u q a (F.line n w₁) (F.value n) 1 x = 0 := by
    have h7 : reducibleDirac he u q a 0 = 0 := by
      simpa using
        reducibleDirac_smul h.contMDiff_field h.field_ne_zero h.isTame h.contMDiff hx.2.2 0
    have h9 {V : Type} [AddCommGroup V] [Module ℝ V] (v : V) :
        (1 - l) • v + l • (v + (2 * δ) • (v - v)) = v := by module
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [← h9 (Prod.fst _)]
      exact congrArg Prod.fst h0
    · rw [← h9 (Prod.fst _)]
      exact congrArg (fun x : Extended Y => x.2.1) h0
    · simp [modelHessian, h4, h7]
      rfl
  exact (h.eq_zero_of_eigenvector (F.contMDiff_line h n w₁) (h.integral_norm_sq_line F n hw₁)
    (ν := 1) (l := 0) (τ := 0) (F.reducibleDirac_line h n w₁) one_pos ⟨le_rfl, zero_le_one⟩
      (by simp) hx hx (by simp [h6]) (by simp [h6])).1

/-- The eigenvectors of the model that move. -/
private theorem HasOneZero.exists_moving_eigenvectors
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)} {n : ℤ} {w₀ w₁ : ℂ} (hw₀ : ‖w₀‖ = 1)
    (hw₁ : ‖w₁‖ = 1) {M₀ M₁ : Module.End ℝ (FrameFields he SpinorPair)}
    (hM₀ : ∀ v : FrameFields he SpinorPair, extendedSection (modelHessian he u q a
      (F.line (n + 1) w₀) (F.value (n + 1)) 1 (extendedSection.symm ⇑v)) =
        ⇑(M₀ v - freeOperator hn v))
    (hM₁ : ∀ v : FrameFields he SpinorPair, extendedSection (modelHessian he u q a
      (F.line n w₁) (F.value n) 1 (extendedSection.symm ⇑v)) = ⇑(M₁ v - freeOperator hn v)) :
    ∃ v : Fin 2 → FrameFields he SpinorPair, Orthonormal ℝ v ∧
      (∀ i, M₀ (v i) - freeOperator hn (v i) = -(F.value (n + 1) - F.value n) • v i) ∧
      ∀ l ∈ Icc (0 : ℝ) 1, ∀ w, (1 - l) • M₁ w + l • (M₀ w +
        (2 * (F.value (n + 1) - F.value n)) • ∑ i, ⟪v i, w⟫ • v i) - freeOperator hn w = 0 →
          w = 0 := by
  let s (z : ℂ) : FrameFields he SpinorPair := .mk _ _ (contMDiff_extendedSection
    (w := (0, 0, F.line n z)) ⟨contMDiff_const, contMDiff_const, F.contMDiff_line h n z⟩)
  have hs (z : ℂ) : extendedSection.symm ⇑(s z) = (0, 0, F.line n z) :=
    extendedSection.symm_apply_apply _
  have hsi (z : ℂ) (v : FrameFields he SpinorPair) : ⟪s z, v⟫ =
      ∫ y, ⟪F.line n z y, (extendedSection.symm ⇑v).2.2 y⟫ ∂frameVolume e := by
    rw [FrameFields.inner_def]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have h3 := inner_extendedSection (0, 0, F.line n z) (extendedSection.symm ⇑v) y
    rw [LinearEquiv.apply_symm_apply] at h3
    exact h3.trans (by simp)
  have hss (z w : ℂ) : ⟪s z, s w⟫ = (conj z * w).re := by
    rw [hsi, hs]
    exact (F.integral_inner_line h n n z w).trans (if_pos rfl)
  have h1 : w₁.re * w₁.re + w₁.im * w₁.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw₁, one_pow]
  have hI (y : Y) : spinorSMul (direction he u y) Complex.I (F.line n w₁ y) =
      F.line n (w₁ * Complex.I) y := SeibergWitten.spinorSMul_spinorSMul
    (SeibergWitten.direction_sq_add_sq_add_sq he u (h.field_ne_zero y)) _ _ _
  refine ⟨![s w₁, s (w₁ * Complex.I)], ?_, ?_, fun l hl w hw => ?_⟩
  · rw [orthonormal_iff_ite, Fin.forall_fin_two]
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, hss]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith
  · have h2 (z : ℂ) : M₀ (s z) - freeOperator hn (s z) =
        -(F.value (n + 1) - F.value n) • s z := FrameFields.ext' <| by
      refine (hM₀ _).symm.trans ?_
      rw [hs, h.modelHessian_line F, map_smul]
      rfl
    exact Fin.forall_fin_two.2 ⟨h2 _, h2 _⟩
  · have hx := isSmoothExtended_symm w.contMDiff
    refine FrameFields.ext' (extendedSection.symm.map_eq_zero_iff.1 (h.eq_zero_of_modelHessian F
      (n := n) hw₀ hw₁ hl hx ?_))
    set x := extendedSection.symm ⇑w
    have h2 : modelHessian he u q a (F.line n w₁) (F.value n) 1 x -
        modelHessian he u q a (F.line n w₁) (F.value n) 0 x =
          ⟪s w₁, w⟫ • (0, 0, F.line n w₁) +
            ⟪s (w₁ * Complex.I), w⟫ • (0, 0, F.line n (w₁ * Complex.I)) := by
      rw [hsi, hsi]
      refine Prod.ext ?_ (Prod.ext ?_ (funext fun y => ?_))
      · simp [modelHessian]
      · simp [modelHessian]
      · simp only [modelHessian, hI]
        simp
        rfl
    refine extendedSection.injective ?_
    rw [map_add, map_smul, map_smul, map_add, map_smul, hM₀, hM₁, h2, map_add, map_smul, map_smul,
      map_zero]
    rw [Fin.sum_univ_two] at hw
    refine congrArg DFunLike.coe ((?_ : (1 - l) • (M₁ w - freeOperator hn w) +
      l • (M₀ w - freeOperator hn w + (2 * (F.value (n + 1) - F.value n)) •
        (⟪s w₁, w⟫ • s w₁ + ⟪s (w₁ * Complex.I), w⟫ • s (w₁ * Complex.I))) = _).trans hw)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    module

/-- The model at an end, and the gap on the line to it. -/
private theorem HasOneZero.exists_model
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
    {hT : SolvableOperator (freeOperator hn)} {n : ℤ} (hn0 : 0 ≤ n) {w : ℂ} (hw : ‖w‖ = 1)
    {Q : Module.End ℝ (FrameFields he SpinorPair)} (hQ : Q ∈ adjointableTerms hT)
    (hQ' : ∀ v : FrameFields he SpinorPair, extendedSection (extendedHessian he u q
      ⟨a, 0, F.line n w⟩ (extendedSection.symm ⇑v)) = ⇑(Q v - freeOperator hn v))
    {B : Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}
    (hB : ∀ v : FrameFields he SpinorPair, B v = Q v) :
    ∃ M ∈ adjointableTerms hT, M.IsSymmetric ∧
      (∀ v : FrameFields he SpinorPair, extendedSection (modelHessian he u q a (F.line n w)
        (F.value n) 1 (extendedSection.symm ⇑v)) = ⇑(M v - freeOperator hn v)) ∧
      ∃ C : Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair),
        (∀ v : FrameFields he SpinorPair, C v = M v) ∧
          ∀ l ∈ Icc (0 : ℝ) 1, HasGap (freeOperator hn) 0 ((1 - l) • B + l • C) := by
  obtain ⟨M, hM, hs, hM'⟩ := h.exists_modelHessian_eq hT (F.contMDiff_line h n w) (F.value n) 1
  obtain ⟨M', h1, -⟩ := id hM
  have hC (v : FrameFields he SpinorPair) : SolvableOperator.scaleMap (h1 0).1 v = M v :=
    SolvableOperator.scaleMap_embed (h1 0).1 v
  refine ⟨M, hM, hs, hM', _, hC, fun l hl => ?_⟩
  have h2 := F.value_pos n hn0
  have h3 := hl.1
  have h4 := sub_nonneg.2 hl.2
  refine h.hasGap_zero (F.contMDiff_line h n w) (h.integral_norm_sq_line F n hw)
    (F.reducibleDirac_line h n w) one_pos (l := 1 - l) ⟨h4, by linarith⟩ ?_ hM hQ hM' hQ'
      fun v => ?_
  · nlinarith [mul_nonneg h4 h2.le]
  · simp only [add_apply, smul_apply, hB, hC, LinearMap.add_apply, LinearMap.smul_apply,
      Completion.coe_add, Completion.coe_smul]
    module

end Model

variable {D : SliceDatum} {a : D.Slice → Fin 3 → ℝ}
  (h : HasOneZero D.isLocalFrameOn D.field D.perturbation a)
  (F : DiracBasis D.isLocalFrameOn D.field D.perturbation a)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)}
  {hT : SolvableOperator (freeOperator hn)}

include h

/-- **The index between neighbouring eigenvectors** with positive eigenvalues is two, also after a
small weight. -/
theorem HasOneZero.isFredholm_evolution {n : ℤ} (hn0 : 0 ≤ n) {w₀ w₁ : ℂ} (hw₀ : ‖w₀‖ = 1)
    (hw₁ : ‖w₁‖ = 1) {Q₀ Q₁ : Module.End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
    (hQ₀ : Q₀ ∈ adjointableTerms hT) (hQ₁ : Q₁ ∈ adjointableTerms hT)
    (hQ₀' : ∀ v : FrameFields D.isLocalFrameOn SpinorPair, extendedSection
      (extendedHessian D.isLocalFrameOn D.field D.perturbation ⟨a, 0, F.line (n + 1) w₀⟩
        (extendedSection.symm ⇑v)) = ⇑(Q₀ v - freeOperator hn v))
    (hQ₁' : ∀ v : FrameFields D.isLocalFrameOn SpinorPair, extendedSection
      (extendedHessian D.isLocalFrameOn D.field D.perturbation ⟨a, 0, F.line n w₁⟩
        (extendedSection.symm ⇑v)) = ⇑(Q₁ v - freeOperator hn v))
    {B : ℝ →ᵇ Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair)}
    {B₀ B₁ : Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair)}
    (hB₀ : Tendsto B atBot (𝓝 B₀)) (hB₁ : Tendsto B atTop (𝓝 B₁))
    (h₀ : ∀ v : FrameFields D.isLocalFrameOn SpinorPair, B₀ v = Q₀ v)
    (h₁ : ∀ v : FrameFields D.isLocalFrameOn SpinorPair, B₁ v = Q₁ v) :
    ∃ η₀ > 0, ∀ η, 0 < η → η ≤ η₀ → ∀ {φ : ℝ → ℝ} (hφ : HasRates φ η 0),
      ContinuousLinearMap.IsFredholm
        (D.pairs.evolution slicePairSymbol (weightedTerm D.sectionEquiv hφ B)) ∧
      (D.pairs.evolution slicePairSymbol
        (weightedTerm D.sectionEquiv hφ B)).toLinearMap.index = 2 := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  obtain ⟨M₀, hM₀, hs₀, hM₀', C₀, hC₀, g₀⟩ := h.exists_model F (by omega) hw₀ hQ₀ hQ₀' h₀
  obtain ⟨M₁, hM₁, hs₁, hM₁', C₁, hC₁, g₁⟩ := h.exists_model F hn0 hw₁ hQ₁ hQ₁' h₁
  obtain ⟨η₀, hη₀, h2⟩ := HasGap.exists_pos (by simpa using g₀ 0 ⟨le_rfl, zero_le_one⟩)
    hT.toRegularOperator
  refine ⟨η₀, hη₀, fun η hη hle φ hφ => ?_⟩
  refine (isFredholm_evolution_of_hasRates D.isParallelSymbol_slicePairSymbol inner_slicePairSymbol
    slicePairSymbol_slicePairSymbol (fun v => (D.sectionEquiv_freeOperator v).symm)
    hT.toRegularOperator hB₀ hB₁ (h2.mono hle) (by simpa using g₁ 0 ⟨le_rfl, zero_le_one⟩) hφ
      hη.le).imp_right fun h3 => h3.trans ?_
  obtain ⟨v, hv, hvM, hv0⟩ := h.exists_moving_eigenvectors F hw₀ hw₁ hM₀' hM₁'
  refine (index_evolution_eq_of_crossing D.isParallelSymbol_slicePairSymbol
    inner_slicePairSymbol slicePairSymbol_slicePairSymbol
    (fun v => (D.sectionEquiv_freeOperator v).symm) (hasSmoothCore_of_frame hu hu0) hM₀ hM₁ hs₀ hs₁
    (fun v hv => ?_) hv (sub_pos.2 (F.strictMono_value (lt_add_one n))) hvM hv0 hB₀ hB₁ hC₀ hC₁ g₀
      g₁).trans Nat.cast_ofNat
  have h3 : modelHessian D.isLocalFrameOn D.field D.perturbation a (F.line (n + 1) w₀)
      (F.value (n + 1)) 1 (extendedSection.symm ⇑v) = 0 :=
    extendedSection.injective (by rw [hM₀', hv, map_zero]; rfl)
  have h4 := isSmoothExtended_symm v.contMDiff
  exact FrameFields.ext' (extendedSection.symm.map_eq_zero_iff.1 (h.eq_zero_of_eigenvector
    (F.contMDiff_line h (n + 1) w₀)
    (h.integral_norm_sq_line F _ hw₀) (ν := 1) (l := 0) (τ := 0) (F.reducibleDirac_line h _ _)
      one_pos ⟨le_rfl, zero_le_one⟩ (by simp) h4 h4 (by simp [h3]) (by simp [h3])).1)

end MonopoleFloer
