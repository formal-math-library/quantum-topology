/-
The linearised equation for spinors along a flat connection.
-/
import Canon.Lemmas.MonopoleFloer.Tower.MixedTerm
import Canon.Lemmas.MonopoleFloer.Tower.SpinorVariation

/-!
# The linearised equation for spinors

Along a solution of the linear flow equation over a flat connection the linearised equation for
spinors has solutions that are smaller than this solution at both ends, up to complex multiples of
the solution itself.  The latter are needed only if the solution is a multiple of one eigenvector.

## Main results

* `MonopoleFloer.DiracBasis.exists_mixedFlow`: the terms that come from the one-forms.
* `MonopoleFloer.DiracBasis.exists_spinorPath`: the solutions.
-/

open scoped ContDiff Quaternion RealInnerProductSpace ComplexConjugate
open Manifold MeasureTheory
open FurtherProofs FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}
  (h : HasOneZero e.isFrame u q a)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}

omit [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The components of the section of a spinor. -/
theorem symm_spinorField {ψ : Y → ℍ[ℝ]} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) :
    extendedSection.symm ⇑(spinorField e hψ) = (0, 0, ψ) :=
  extendedSection.symm_apply_apply _

omit [T2Space Y] [ConnectedSpace Y] in
/-- The scalar products with a section that has nothing but a spinor. -/
theorem inner_eq_integral_spinor {S : FrameFields e.isFrame SpinorPair} {σ : Y → ℍ[ℝ]}
    (hS : extendedSection.symm ⇑S = (0, 0, σ)) (v : FrameFields e.isFrame SpinorPair) :
    ⟪S, v⟫ = ∫ y, ⟪σ y, (extendedSection.symm ⇑v).2.2 y⟫ ∂frameVolume e.toFun := by
  rw [FrameFields.inner_def]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h1 := inner_extendedSection (extendedSection.symm ⇑S) (extendedSection.symm ⇑v) y
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hS] at h1
  exact h1.trans (by simp)

omit [ConnectedSpace Y] in
/-- The spinors of the eigenvectors of the extended Hessian at the flat connection are eigenvectors
of the Dirac operator. -/
theorem HasOneZero.reducibleDirac_eq {v : FrameFields e.isFrame SpinorPair} {c : ℝ}
    (hv : h.term hn v - freeOperator hn v = c • v) :
    reducibleDirac e.isFrame u q a (extendedSection.symm ⇑v).2.2 =
      c • (extendedSection.symm ⇑v).2.2 := by
  obtain ⟨-, hb, hη⟩ := isSmoothExtended_symm v.contMDiff
  have h1 := h.symm_term_sub hn v
  rw [hv, FrameFields.coe_smul, map_smul] at h1
  have h2 := congrArg (fun w : Extended Y => w.2.2) h1
  have h3 := congrArg Prod.snd (fieldDerivative_reducible h.contMDiff_field h.field_ne_zero h.isTame
    h.contMDiff hb hη)
  refine h3.symm.trans (Eq.trans ?_ h2.symm)
  funext y
  simp [pairHessian, orbitDirection, spinorSMul]

namespace DiracBasis

variable (F : DiracBasis e.isFrame u q a) {z : ℤ →₀ ℂ} (hz : z.support.Nonempty) {r : ℝ}

include h

/-- **The variation of the Dirac operator** along a decaying path of one-forms and functions,
applied to a solution of the linear flow equation, is smaller than this solution at both ends. -/
theorem exists_mixedFlow {p : ℝ → FrameFields e.isFrame SpinorPair}
    (hp : p ∈ InstantonKnot.weightedPaths hT (-r) r) :
    ∃ g ∈ InstantonKnot.weightedPaths hT (F.value (z.support.max' hz) - r)
      (F.value (z.support.min' hz) + r), ∀ t, extendedSection.symm ⇑(g t) =
      (0, 0, fun y => diracVariation e.isFrame u q a (extendedSection.symm ⇑(p t)).2.1
        (F.flow z t) y + (extendedSection.symm ⇑(p t)).1 y •
          spinorSMul (direction e.isFrame u y) Complex.I (F.flow z t y)) := by
  choose g hg hgp using fun n => h.exists_mixedPath (F.contMDiff_line h n (z n)) hp
  have h1 : (∑ n ∈ z.support, fun t => Real.exp (-F.value n * t) • g n t) ∈
      InstantonKnot.weightedPaths hT (F.value (z.support.max' hz) - r)
        (F.value (z.support.min' hz) + r) := sum_mem fun n hn => by
    have h2 := F.strictMono_value.monotone (z.support.le_max' n hn)
    have h3 := F.strictMono_value.monotone (z.support.min'_le n hn)
    exact InstantonKnot.weightedPaths_mono (by linarith) (by linarith)
      (exp_mul_smul_mem_weightedPaths (hg n) (-F.value n))
  refine ⟨_, h1, fun t => ?_⟩
  obtain ⟨-, hb, -⟩ := isSmoothExtended_symm (p t).contMDiff
  let L : FrameFields e.isFrame SpinorPair →+ Extended Y :=
    { toFun := fun v => extendedSection.symm ⇑v
      map_zero' := map_zero extendedSection.symm
      map_add' := fun v w => map_add extendedSection.symm ⇑v ⇑w }
  have h2 (n : ℤ) : L (Real.exp (-F.value n * t) • g n t) = (0, 0, fun y =>
      Real.exp (-(F.value n * t)) • (diracVariation e.isFrame u q a
        (extendedSection.symm ⇑(p t)).2.1 (F.line n (z n)) y + (extendedSection.symm ⇑(p t)).1 y •
          spinorSMul (direction e.isFrame u y) Complex.I (F.line n (z n) y))) := by
    refine (map_smul extendedSection.symm _ ⇑(g n t)).trans ?_
    rw [hgp, neg_mul]
    exact Prod.ext (smul_zero _) (Prod.ext (smul_zero _) rfl)
  rw [Finset.sum_apply]
  refine (map_sum L _ _).trans ?_
  simp only [h2]
  refine Prod.ext (by simp [Prod.fst_sum]) (Prod.ext (by simp [Prod.fst_sum, Prod.snd_sum])
    (funext fun y => ?_))
  simp only [Prod.snd_sum, Finset.sum_apply, smul_add, Finset.sum_add_distrib,
    F.diracVariation_flow h hb, Pi.smul_apply]
  rw [F.flow_eq]
  simp [spinorSMul, Finset.sum_mul, Finset.smul_sum, smul_comm (Real.exp _)]

/-- The solutions for right hand sides that are orthogonal to the multiples of one eigenvector. -/
private theorem exists_solvesPath_of_orthogonal {E : ℝ → FrameFields e.isFrame SpinorPair}
    {ε : ℝ → Y → ℍ[ℝ]} {n m : ℤ} (hr : 0 < r) (hnm : m ≤ n)
    (hE : E ∈ InstantonKnot.weightedPaths hT (F.value n - r) (F.value m + r))
    (hε : ∀ t, extendedSection.symm ⇑(E t) = (0, 0, ε t))
    (h0 : n = m → ∀ t w, ⟪E t, spinorField e (F.contMDiff_line h n w)⟫ = 0) :
    ∃ r > 0, ∃ ζ ∈ InstantonKnot.weightedPaths hT (F.value n - r) (F.value m + r),
      InstantonKnot.SolvesPath (freeOperator hn) (fun _ => h.term hn) E ζ := by
  have hu := h.contMDiff_field
  have hu0 := h.field_ne_zero
  refine exists_solvesPath_of_inner_eq_zero (hasSmoothCore_freeOperator hu hu0 hn hT)
    (isSmoothTerm_const (isSmoothTerm_pairTerm hu hu0 hn h.isTame hT)
      (pairSection e.isFrame h.isSmoothField)) hr hE fun v c h1 h2 hv t => ?_
  have h3 : n = m := (F.strictMono_value.le_iff_le.1 (h1.trans h2)).antisymm hnm
  obtain rfl := h3
  obtain rfl := h1.antisymm h2
  obtain ⟨-, -, hη⟩ := isSmoothExtended_symm v.contMDiff
  rw [inner_eq_integral_spinor (hε t)]
  by_cases h3 : (extendedSection.symm ⇑v).2.2 = 0
  · simp [h3]
  · obtain ⟨k, w, h4, h5⟩ := F.exists_eq _ _ hη h3 (h.reducibleDirac_eq hv)
    obtain rfl := F.strictMono_value.injective h4
    refine Eq.trans ?_ (h0 rfl t w)
    rw [inner_eq_integral_spinor (hε t), h5, symm_spinorField]
    rfl

omit [ConnectedSpace Y] in
/-- **The projection off an eigenvector.** -/
private theorem exists_orthogonal {E : ℝ → FrameFields e.isFrame SpinorPair} {ε : ℝ → Y → ℍ[ℝ]}
    {α β : ℝ} {n : ℤ} {w : ℂ} (hw : w ≠ 0) (hE : E ∈ InstantonKnot.weightedPaths hT α β)
    (hε : ∀ t, extendedSection.symm ⇑(E t) = (0, 0, ε t)) : ∃ A B : ℝ → ℝ,
      (∃ k ∈ InstantonKnot.weightedPaths hT α β, ∀ t,
        extendedSection.symm ⇑(k t) = (fun _ => B t, 0, 0)) ∧
      ∃ E' ∈ InstantonKnot.weightedPaths hT α β, ∀ t, extendedSection.symm ⇑(E' t) =
        (0, 0, ε t - A t • F.line n w - B t • F.line n (w * Complex.I)) ∧
          ∀ w', ⟪E' t, spinorField e (F.contMDiff_line h n w')⟫ = 0 := by
  have hu := h.contMDiff_field
  have hu0 := h.field_ne_zero
  have hP (f g : FrameFields e.isFrame SpinorPair) : (fun t => ⟪f, E t⟫ • g) ∈
      InstantonKnot.weightedPaths hT α β := by
    obtain ⟨_, h1, -⟩ := smulRight_mem_adjointableTerms (hT := hT) f g
    exact apply_mem_weightedPaths_of_isScaleBounded (fun n => (h1 n).1) hE
  set Ψ : ℂ → FrameFields e.isFrame SpinorPair := fun w => spinorField e (F.contMDiff_line h n w)
  have hΨ (w w' : ℂ) : ⟪Ψ w, Ψ w'⟫ = (conj w * w').re := by
    rw [inner_eq_integral_spinor (symm_spinorField _), symm_spinorField,
      F.integral_inner_line h, if_pos rfl]
  have hΨ' (w' : ℂ) : Ψ w' = (w' / w).re • Ψ w + (w' / w).im • Ψ (w * Complex.I) := by
    refine FrameFields.ext' (extendedSection.symm.injective ?_)
    rw [FrameFields.coe_add, FrameFields.coe_smul, FrameFields.coe_smul, map_add, map_smul,
      map_smul, symm_spinorField, symm_spinorField, symm_spinorField]
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    have h1 : w' = (w' / w).re • w + (w' / w).im • (w * Complex.I) := by
      rw [Complex.real_smul, Complex.real_smul, mul_left_comm, mul_comm _ w, ← mul_add,
        Complex.re_add_im, mul_div_cancel₀ _ hw]
    have h2 := congrArg Complex.re h1
    have h3 := congrArg Complex.im h1
    rw [Complex.add_re, Complex.smul_re, Complex.smul_re] at h2
    rw [Complex.add_im, Complex.smul_im, Complex.smul_im] at h3
    change F.line n w' = (w' / w).re • F.line n w + (w' / w).im • F.line n (w * Complex.I)
    rw [F.line_eq n w', h2, h3, F.line_eq n w, F.line_eq n (w * Complex.I)]
    module
  set κ := ‖w‖ ^ 2 with hκ
  have hκ0 : κ ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hw)
  refine ⟨fun t => κ⁻¹ * ⟪Ψ w, E t⟫, fun t => κ⁻¹ * ⟪Ψ (w * Complex.I), E t⟫,
    ⟨_, Submodule.smul_mem _ κ⁻¹ (hP (Ψ (w * Complex.I)) (tripleField e
      (w := (fun _ => 1, 0, 0)) ⟨contMDiff_const, contMDiff_const, contMDiff_const⟩)), fun t => ?_⟩,
    _, sub_mem (sub_mem hE (Submodule.smul_mem _ κ⁻¹ (hP (Ψ w) (Ψ w)))) (Submodule.smul_mem _ κ⁻¹
      (hP (Ψ (w * Complex.I)) (Ψ (w * Complex.I)))), fun t => ⟨?_, fun w' => ?_⟩⟩
  · rw [Pi.smul_apply, FrameFields.coe_smul, FrameFields.coe_smul, map_smul, map_smul]
    refine (congrArg (fun x => κ⁻¹ • ⟪Ψ (w * Complex.I), E t⟫ • x)
      (extendedSection.symm_apply_apply _)).trans ?_
    refine Prod.ext (funext fun _ => ?_) (by simp)
    simp
  · simp only [Pi.sub_apply, Pi.smul_apply, FrameFields.coe_sub, FrameFields.coe_smul, map_sub,
      map_smul, hε, Ψ, symm_spinorField]
    exact Prod.ext (by simp) (Prod.ext (by simp) (by simp [smul_smul]))
  · have h1 : (conj w * w).re = κ := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have h2 : (conj (w * Complex.I) * (w * Complex.I)).re = κ := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      simp [hκ]
    have h3 : (conj w * (w * Complex.I)).re = 0 := by
      simp
      ring
    have h4 : (conj (w * Complex.I) * w).re = 0 := by
      simp
      ring
    change ⟪_, Ψ w'⟫ = 0
    rw [hΨ' w']
    simp only [Pi.sub_apply, Pi.smul_apply, inner_add_right, inner_sub_left, real_inner_smul_left,
      real_inner_smul_right, hΨ, h1, h2, h3, h4, real_inner_comm (E t)]
    field_simp
    ring

/-- **Solutions of the equation for spinors**, up to complex multiples of the solution of the linear
flow equation. -/
theorem exists_spinorPath {E : ℝ → FrameFields e.isFrame SpinorPair} {ε : ℝ → Y → ℍ[ℝ]}
    (hr : 0 < r) (hE : E ∈ InstantonKnot.weightedPaths hT (F.value (z.support.max' hz) - r)
      (F.value (z.support.min' hz) + r)) (hε : ∀ t, extendedSection.symm ⇑(E t) = (0, 0, ε t)) :
    ∃ x y : ℝ → ℝ, (∃ k ∈ InstantonKnot.weightedPaths hT (-r) r, ∀ t,
        extendedSection.symm ⇑(k t) = (fun _ => y t, 0, 0)) ∧
      ∃ r > 0, ∃ ζ ∈ InstantonKnot.weightedPaths hT (F.value (z.support.max' hz) - r)
        (F.value (z.support.min' hz) + r), ∃ E' : ℝ → FrameFields e.isFrame SpinorPair,
          InstantonKnot.SolvesPath (freeOperator hn) (fun _ => h.term hn) E' ζ ∧
            ∀ t, extendedSection.symm ⇑(E' t) = (0, 0, fun p => ε t p + x t • F.flow z t p -
              y t • spinorSMul (direction e.isFrame u p) Complex.I (F.flow z t p)) := by
  have hle := z.support.min'_le _ (z.support.max'_mem hz)
  rcases hle.eq_or_lt with hnm | hnm
  · set n := z.support.max' hz with hn'
    rw [hnm] at hE ⊢
    have hs : z.support = {n} := Finset.eq_singleton_iff_unique_mem.2
      ⟨z.support.max'_mem hz, fun k hk => (z.support.le_max' k hk).antisymm
        (hnm.symm.le.trans (z.support.min'_le k hk))⟩
    obtain ⟨A, B, ⟨k, hk, hkB⟩, E', hE', h1⟩ := F.exists_orthogonal h
      (Finsupp.mem_support_iff.1 (z.support.max'_mem hz)) hE hε
    obtain ⟨r', hr', ζ, hζ, hs'⟩ := F.exists_solvesPath_of_orthogonal h hr le_rfl hE'
      (fun t => (h1 t).1) fun _ t => (h1 t).2
    refine ⟨fun t => -(Real.exp (F.value n * t) * A t), fun t => Real.exp (F.value n * t) * B t,
      ⟨fun t => Real.exp (F.value n * t) • k t, ?_, fun t => ?_⟩, r', hr', ζ, hζ, E', hs',
        fun t => (h1 t).1.trans (Prod.ext rfl (Prod.ext rfl (funext fun p => ?_)))⟩
    · have h2 := exp_mul_smul_mem_weightedPaths hk (F.value n)
      rwa [sub_sub_cancel_left, add_sub_cancel_left] at h2
    · refine (map_smul extendedSection.symm _ ⇑(k t)).trans ?_
      rw [hkB]
      exact Prod.ext rfl (by simp)
    · have h2 : F.flow z t p = Real.exp (-(F.value n * t)) • F.line n (z n) p := by
        rw [F.flow_eq, hs, Finset.sum_singleton, Pi.smul_apply]
      have h4 (c : ℝ) : Real.exp (F.value n * t) * c * Real.exp (-(F.value n * t)) = c := by
        rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      dsimp only
      rw [h2, SeibergWitten.spinorSMul_smul, F.spinorSMul_line h]
      simp [smul_smul, h4, sub_eq_add_neg, ← hn']
  · obtain ⟨r', hr', ζ, hζ, hs⟩ := F.exists_solvesPath_of_orthogonal h hr hle hE hε
      fun h1 => absurd h1 hnm.ne'
    exact ⟨0, 0, ⟨0, zero_mem _, fun t => map_zero extendedSection.symm⟩, r', hr', ζ, hζ, E, hs,
      fun t => (hε t).trans (by simp)⟩

end DiracBasis

end MonopoleFloer
