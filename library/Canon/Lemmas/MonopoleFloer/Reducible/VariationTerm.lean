/-
The variation of the Dirac operator at reducible points, as a term of order zero.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.Hessian
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ConvergingFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.GaugeDefect

/-!
# The variation of the Dirac operator as a term of order zero

Let `K w` be symmetric operators that depend smoothly on `w` in every order.  Then so do their
derivatives at a fixed vector, as functions of the direction.  For the extended Hessians at pairs
this shows that the derivative of the Dirac operator at a reducible pair, applied to a spinor, is a
term of order zero in the one-form, and depends smoothly on the spinor.

## Main results

* `FurtherProofs.MonopoleKnot.IsSmoothTerm.derivative`: derivatives of smooth terms.
* `MonopoleFloer.exists_variationFamily`: the variation of the Dirac operator.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Module UniformSpace
open SeibergWitten (direction imQ spinorSMul)
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

universe v

/-- **Derivatives of smooth terms** at a vector `x` depend smoothly on the direction. -/
theorem IsSmoothTerm.derivative {S : Type v} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : End ℝ S} {hT : SolvableOperator T} {K K' : S → End ℝ S} (hK : IsSmoothTerm hT K) {x : S}
    (h : ∀ (n : ℕ) (g v : S), HasDerivAt (fun s : ℝ => hT.embed n (K (x + s • g) v))
      (hT.embed n (K' g v)) 0) : IsSmoothTerm hT K' where
  isSymmetric g v w := by
    have h1 (v w : S) : HasDerivAt (fun s : ℝ => ⟪w, K (x + s • g) v⟫) ⟪w, K' g v⟫ 0 := by
      have h2 := (innerSL ℝ (w : Completion S)).hasFDerivAt.comp_hasDerivAt 0 (h 0 g v)
      simpa only [Function.comp_def, innerSL_apply_apply, SolvableOperator.embed_zero,
        Completion.inner_coe] using h2
    refine (real_inner_comm _ _).trans ((h1 v w).unique ((h1 w v).congr_of_eventuallyEq
      (.of_forall fun s => ?_)))
    exact (real_inner_comm _ _).trans (hK.isSymmetric _ v w)
  exists_lift n hn := by
    obtain ⟨Λ, hΛ, h1⟩ := hK.exists_lift n hn
    refine ⟨fderiv ℝ Λ (hT.embed n x), ContinuousLinearMap.contDiff _, fun g v => ?_⟩
    have h2 : HasDerivAt (fun s : ℝ => hT.embed n (x + s • g)) (hT.embed n g) 0 := by
      simp only [map_add, map_smul]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (hT.embed n g)).const_add (hT.embed n x)
    have h3 : HasFDerivAt Λ (fderiv ℝ Λ (hT.embed n x)) (hT.embed n (x + (0 : ℝ) • g)) := by
      simpa using (hΛ.differentiable (by simp) _).hasFDerivAt
    have h4 := (ContinuousLinearMap.apply ℝ (Completion S)
      (hT.embed n v)).hasFDerivAt.comp_hasDerivAt 0 (h3.comp_hasDerivAt 0 h2)
    simp only [Function.comp_def, ContinuousLinearMap.apply_apply, h1] at h4
    exact h4.unique (h n g v)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}

/-- Smooth terms on fields that form smooth families along lines have derivatives. -/
theorem IsSmoothTerm.exists_derivative {P : Type} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [FiniteDimensional ℝ P] {T : End ℝ (FrameFields e.isFrame P)} {hT : SolvableOperator T}
    (h : IsJetScale hT) {K : FrameFields e.isFrame P → End ℝ (FrameFields e.isFrame P)}
    (hK : IsSmoothTerm hT K) {x : FrameFields e.isFrame P}
    (hs : ∀ g v, IsSmoothFamily fun s : ℝ => ⇑(K (x + s • g) v)) :
    ∃ K' : FrameFields e.isFrame P → End ℝ (FrameFields e.isFrame P), IsSmoothTerm hT K' ∧
      ∀ g v y, HasDerivAt (fun s : ℝ => K (x + s • g) v y) (K' g v y) 0 := by
  have hd (g v : FrameFields e.isFrame P) (y : Y) := hasDerivAt_timePartial (hs g v) 0 y
  let K' (g : FrameFields e.isFrame P) : End ℝ (FrameFields e.isFrame P) :=
    { toFun := fun v => .mk e.isFrame _ (contMDiff_slice (contMDiff_timeDeriv (hs g v)) 0)
      map_add' := fun v w => FrameFields.ext' (funext fun y => (hd g (v + w) y).unique (by
        simpa [timePartial] using (hd g v y).fun_add (hd g w y)))
      map_smul' := fun c v => FrameFields.ext' (funext fun y => (hd g (c • v) y).unique (by
        simpa [timePartial] using (hd g v y).fun_const_smul c)) }
  exact ⟨K', hK.derivative fun n g v => h.hasDerivAt_embed (hs g v) (hd g v) n, hd⟩

end FurtherProofs.MonopoleKnot

namespace MonopoleFloer

open FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hq : IsTame e.isFrame u q) {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} {a : Y → Fin 3 → ℝ}

include hu hu0 hq

omit [ConnectedSpace Y] in
include hn in
/-- The derivative of the gradient along a one-form varies with the spinor like the Dirac operator
with the one-form. -/
theorem hasDerivAt_fieldDerivative_spinor {b : Y → Fin 3 → ℝ} {φ : Y → ℍ[ℝ]}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (y : Y) : HasDerivAt (fun s : ℝ =>
      (fieldDerivative (gradient e.isFrame u q) ![((b, 0) : Field Y)] (a, s • φ)).2 y)
        (diracVariation e.isFrame u q a b φ y) 0 := by
  have hG := isSmoothMap_gradient hn hq.isSmoothMap
  have hx : IsSmoothField ((a, 0) : Field Y) := ⟨ha, contMDiff_const⟩
  have hb' : IsSmoothField ((b, 0) : Field Y) := ⟨hb, contMDiff_const⟩
  have hφ' : IsSmoothField ((0, φ) : Field Y) := ⟨contMDiff_const, hφ⟩
  have h1 := ((hG.fieldDerivative (h := ![((b, 0) : Field Y)]) (by simpa using hb')).hasDerivAt_line
    hx hφ' y).2
  rw [hG.fieldDerivative_comm hx hb' hφ'] at h1
  refine (h1.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => by simp)
  refine congrArg (fun f : ℝ → ℍ[ℝ] => deriv f 0) (funext fun s => ?_)
  have h2 := fieldDerivative_reducible_spinor hu hu0 hq (a := a + s • b)
    (ha.add ((s • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hb)) hφ
  have h3 : ((a, 0) : Field Y) + s • (b, 0) = (a + s • b, 0) := by simp
  exact (congrArg (fun x => (fieldDerivative (gradient e.isFrame u q) ![((0, φ) : Field Y)] x).2 y)
    h3).trans (congrArg (fun x : Field Y => x.2 y) h2)

omit [ConnectedSpace Y] hu hu0 in
/-- The extended Hessians along a line of pairs form smooth families. -/
theorem isSmoothFamily_pairTerm (x g v : FrameFields e.isFrame SpinorPair) :
    FarTopology.InstantonClosed.IsSmoothFamily fun s : ℝ =>
      ⇑(pairTerm hn hq.isSmoothMap (x + s • g) v) := by
  set w := extendedSection.symm ⇑v
  have h1 : IsSmoothFamily fun s : ℝ => (extendedSection.symm ⇑(x + s • g)).2 := by
    simpa using isSmoothFamily_add_smul (isSmoothExtended_symm x.contMDiff).2
      (isSmoothExtended_symm g.contMDiff).2
  have h2 : IsSmoothExtended w := isSmoothExtended_symm v.contMDiff
  have h3 := isSmoothFamily_fieldDerivative (isSmoothMap_gradient hn hq.isSmoothMap)
    (h := fun _ _ => w.2) (fun _ : Fin 1 => isSmoothFamily_const h2.2) h1
  simp only [← Matrix.cons_fin_one w.2 ![]] at h3
  have h4 := (isSmoothFamily_extendedSection_iff (w := fun s : ℝ =>
    pairHessian e.isFrame u q (extendedSection.symm ⇑(x + s • g)).2 w)).2
      ⟨isSmoothFamily_orbitAdjoint hn h1 (isSmoothFamily_const h2.2),
        isSmoothFamily_add h3 (isSmoothFamily_orbitDirection hn h1 (h2.1.comp contMDiff_snd))⟩
  exact h4.add ((freeOperator hn v).contMDiff.comp contMDiff_snd)

/-- **The variation of the Dirac operator** at a reducible pair as a term of order zero. -/
theorem exists_variationFamily (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) :
    ∃ V : FrameFields e.isFrame SpinorPair → End ℝ (FrameFields e.isFrame SpinorPair),
      (∀ p, IsConvergingFamily hT p → (fun t => V (p t)) ∈ convergingTerms hT) ∧
      ∀ {φ : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
        (v : FrameFields e.isFrame SpinorPair), ⇑(V (spinorField e hφ) v) =
          extendedSection (0, 0, fun y =>
            diracVariation e.isFrame u q a (extendedSection.symm ⇑v).2.1 φ y +
            (extendedSection.symm ⇑v).1 y •
              spinorSMul (direction e.isFrame u y) Complex.I (φ y)) := by
  have hJ := isJetScale_freeOperator hu hu0 hn hT
  let x : FrameFields e.isFrame SpinorPair :=
    tripleField e (w := (0, a, 0)) ⟨contMDiff_const, ha, contMDiff_const⟩
  let S := fieldMul e (contMDiff_const (c := sectionSpinor))
  have hS : (fun _ => S) ∈ convergingTerms hT :=
    const_mem_convergingTerms (fieldMul_mem_adjointableTerms hJ contMDiff_const)
  obtain ⟨K, hK, hd⟩ := (isSmoothTerm_pairTerm hu hu0 hn hq hT).exists_derivative hJ
    (isSmoothFamily_pairTerm hq x)
  refine ⟨fun g => S * K g * (1 - S), fun p hp => mul_mem (mul_mem hS
    (comp_mem_convergingTerms hK hp)) (sub_mem (one_mem _) hS), fun {φ} hφ v => ?_⟩
  set ξ := (extendedSection.symm ⇑v).1 with hξ
  set b := (extendedSection.symm ⇑v).2.1 with hb
  set w := (1 - S) v with hw
  have h0 : imQ (0 : Fin 3 → ℝ) = 0 := by simpa using SeibergWitten.imQ_smul 0 0
  have hw' : extendedSection.symm ⇑w = (ξ, b, 0) := by
    rw [LinearEquiv.symm_apply_eq]
    funext y
    have h1 : v y = extendedSection (extendedSection.symm ⇑v) y := by
      rw [LinearEquiv.apply_symm_apply]
    rw [hw, LinearMap.sub_apply, FrameFields.coe_sub, Pi.sub_apply, Module.End.one_apply,
      fieldMul_apply, h1, extendedSection_apply, extendedSection_apply, sectionSpinor_apply,
      ← WithLp.toLp_sub]
    simp [hξ, hb]
  have hp (s : ℝ) (y : Y) : pairTerm hn hq.isSmoothMap (x + s • spinorField e hφ) w y =
      extendedSection (pairHessian e.isFrame u q (a, s • φ) (ξ, b, 0)) y + freeOperator hn w y := by
    have h1 : (extendedSection.symm ⇑(x + s • spinorField e hφ)).2 = (a, s • φ) := by
      simp [x, tripleField, spinorField]
    rw [← h1, ← hw']
    rfl
  funext y
  have h1 := (((hasDerivAt_fieldDerivative_spinor hu hu0 hq (hn := hn) ha
    (isSmoothExtended_symm v.contMDiff).2.1 hφ y).add (((hasDerivAt_id (0 : ℝ)).smul_const
      (spinorSMul (direction e.isFrame u y) Complex.I (φ y))).const_smul (ξ y))).add_const
        (freeOperator hn w y).snd).congr_deriv (congrArg _ (congrArg _ (one_smul ℝ _)))
  refine (WithLp.ofLp_injective 2) (Prod.ext (?_ : (0 : ℍ[ℝ]) = (1 / 2 : ℝ) • imQ 0 - (0 : ℝ)) <|
    ((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).hasFDerivAt.comp_hasDerivAt 0 (hd (spinorField e hφ) w y)).unique
      (h1.congr_of_eventuallyEq (.of_forall fun s => ?_)))
  · simp [h0]
  · simp only [Function.comp_apply, hp]
    simp [extendedSection_apply, pairHessian, orbitDirection, SeibergWitten.spinorSMul_smul, hb]

end MonopoleFloer
