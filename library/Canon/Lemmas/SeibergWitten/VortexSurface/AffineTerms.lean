/-
The linearised Seiberg-Witten equations on paths are affine functions of the pair.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ExplicitPath
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Terms of order zero are affine functions of the pair

Let the operator `1 + b R` on square integrable paths be the linearised Seiberg-Witten equation at a
pair. If the values of `R` are dense, the pair determines the term `b`. This is an affine function
of the pair.

## Main results

* `SeibergWitten.VortexSurface.IsPairOperator.eq`: **the pair determines the term.**
* `SeibergWitten.VortexSurface.IsPairOperator.add_smul_sub`: **the term is affine.**
* `FurtherProofs.MonopoleKnot.SliceDatum.IsStaticPath.eq_add_smul`: static limits on a segment.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsStaticPath.exists_eq_sub_limitTerm`: static limits at
  exact solutions are limits of the equations on the cylinder.
-/

open Complex Filter Manifold MeasureTheory MonopoleFloer Set Topology UniformSpace
open FurtherProofs.InstantonKnot
open ContinuousLinearMap (adjoint)
open FloerAnalysis (fibreMul coeFn_fibreMul)
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 40000

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {R : SquarePaths H →L[ℝ] SquarePaths H} {b b' : ℝ →ᵇ H →L[ℝ] H}

/-- The operator `1 + b R` determines the term `b` if the values of `R` are dense. -/
theorem eq_of_greenOperator_eq (hR : DenseRange R) (h : greenOperator R b = greenOperator R b') :
    b = b' := by
  have h1 : fibreMul volume 2 (b - b') = 0 := by
    refine ContinuousLinearMap.coeFn_injective (hR.equalizer (by fun_prop) (by fun_prop) ?_)
    have h1 := greenOperator_sub R b' b
    rw [h, sub_self] at h1
    exact congrArg DFunLike.coe h1.symm
  refine BoundedContinuousFunction.ext fun t => ContinuousLinearMap.ext fun x => ?_
  have h2 : volume (Ioo (t - 1) (t + 1)) ≠ ⊤ := measure_Ioo_lt_top.ne
  let f : SquarePaths H := indicatorConstLp 2 measurableSet_Ioo h2 x
  have h3 : ∀ᵐ s ∂volume.restrict (Ioo (t - 1) (t + 1)), b s x = b' s x := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    have h4 := coeFn_fibreMul (b - b') f
    rw [h1] at h4
    filter_upwards [h4, Lp.coeFn_zero H 2 volume,
      indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioo) (hμs := h2) (c := x)]
      with s h5 h6 h7 hs
    have h8 : (0 : H) = (b - b') s (f s) := by
      rw [← h5]
      exact h6.symm
    rw [h7, indicator_of_mem hs] at h8
    exact sub_eq_zero.1 h8.symm
  exact Measure.eqOn_open_of_ae_eq h3 isOpen_Ioo (by fun_prop) (by fun_prop)
    ⟨by linarith, by linarith⟩

/-- The values of opposite operators are dense. -/
theorem denseRange_oppositeOperator (hR : DenseRange R) : DenseRange (oppositeOperator R) := by
  refine (backwardPath.surjective.denseRange.comp hR backwardPath.continuous).mono ?_
  rintro _ ⟨f, rfl⟩
  exact ⟨_, oppositeOperator_neg_backwardPath R f⟩

end FurtherProofs.InstantonKnot

namespace SeibergWitten.VortexSurface

open FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The linearised equations on the segment between two pairs. -/
private theorem pathHessian_add_smul_sub (s c : ℝ) (A φ A' φ' : ℝ → Y → ℍ[ℝ])
    (V : ℝ → Y → SpinorPair) (t : ℝ) (y : Y) :
    pathHessian he u s (fun t y => A t y + c • (A' t y - A t y))
        (fun t y => φ t y + c • (φ' t y - φ t y)) V t y =
      pathHessian he u s A φ V t y +
        c • (pathHessian he u s A' φ' V t y - pathHessian he u s A φ V t y) := by
  have h (n : Fin 3 → ℝ) (a φ : ℍ[ℝ]) (V : SpinorPair) :
      fieldTerm s n (c • a) (c • φ) V = c • fieldTerm s n a φ V := by
    have h1 : (c • a).im - ((s * (c • a).re : ℝ) : ℍ[ℝ]) =
        c • (a.im - ((s * a.re : ℝ) : ℍ[ℝ])) := by
      ext <;> simp
      ring
    rw [fieldTerm, fieldTerm, h1, smul_mul_assoc, map_smul, smul_add]
    refine congrArg _ ((WithLp.ofLp_injective 2) (Prod.ext (smul_zero _).symm ?_))
    change (1 / 2 : ℝ) • (c • _ * V.snd * imQ n) = c • (1 / 2 : ℝ) • (_ * V.snd * imQ n)
    rw [smul_mul_assoc, smul_mul_assoc, smul_comm]
  rw [pathHessian_eq_add A φ, pathHessian_eq_add A φ A' φ']
  simp only [add_sub_cancel_left, h]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
  {R : SquarePaths H →L[ℝ] SquarePaths H} {b b' : ℝ →ᵇ H →L[ℝ] H} {A φ A' φ' : ℝ → Y → ℍ[ℝ]}
  (h : IsPairOperator he u ι R b A φ)
include h

/-- **The pair determines the term.** -/
theorem IsPairOperator.eq (h' : IsPairOperator he u ι R b' A φ) (hR : DenseRange R) : b = b' := by
  refine eq_of_greenOperator_eq hR (ContinuousLinearMap.coeFn_injective
    (Continuous.ext_on h.dense (by fun_prop) (by fun_prop) ?_))
  rintro f ⟨V, hV, hf⟩
  exact (h.apply_eq hV hf).trans (h'.apply_eq hV hf).symm

/-- **The term is affine**: pairs on the segment between two pairs. -/
theorem IsPairOperator.add_smul_sub (h' : IsPairOperator he u ι R b' A' φ')
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hA' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A' p.1 p.2)
    (hφ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ' p.1 p.2)
    (hadd : ∀ V V', IsTestField univ V → IsTestField univ V' →
      ι (fun t y => V t y + V' t y) = ι V + ι V')
    (hsmul : ∀ (c : ℝ) V, IsTestField univ V → ι (fun t y => c • V t y) = c • ι V) (c : ℝ) :
    IsPairOperator he u ι R (b + c • (b' - b)) (fun t y => A t y + c • (A' t y - A t y))
      fun t y => φ t y + c • (φ' t y - φ t y) := by
  have h1 {R : SquarePaths H →L[ℝ] SquarePaths H} {b b' : ℝ →ᵇ H →L[ℝ] H} {s : ℝ}
      {f : SquarePaths H} {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V)
      (h2 : greenOperator R b f = ι (pathHessian he u s A φ V))
      (h3 : greenOperator R b' f = ι (pathHessian he u s A' φ' V)) :
      greenOperator R (b + c • (b' - b)) f =
        ι (pathHessian he u s (fun t y => A t y + c • (A' t y - A t y))
          (fun t y => φ t y + c • (φ' t y - φ t y)) V) := by
    have h4 : greenOperator R (b + c • (b' - b)) f =
        greenOperator R b f + c • (greenOperator R b' f - greenOperator R b f) := by
      have h5 := DFunLike.congr_fun (greenOperator_sub R b (b + c • (b' - b))) f
      have h6 := DFunLike.congr_fun (greenOperator_sub R b b') f
      rw [add_sub_cancel_left, map_smul] at h5
      refine (sub_eq_iff_eq_add'.1 h5).trans (congrArg _ ?_)
      exact congrArg (c • ·) h6.symm
    have h5 (c : ℝ) {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V) :
        IsTestField univ fun t y => c • V t y :=
      hV.of_eq_zero ((contDiff_const_smul c).contMDiff.comp hV.1) fun t y h => by rw [h, smul_zero]
    have h6 := hV.pathHessian (he := he) hu hu0 hA hφ s
    have h7 := hV.pathHessian (he := he) hu hu0 hA' hφ' s
    have h8 := hadd _ _ (h5 (1 - c) h6) (h5 c h7)
    rw [hsmul _ _ h6, hsmul _ _ h7] at h8
    rw [h4, h2, h3]
    refine Eq.trans (by module) (h8.symm.trans (congrArg ι (funext₂ fun t y => ?_)))
    rw [pathHessian_add_smul_sub]
    module
  refine ⟨h.dense, fun hV hf => h1 hV (h.apply_eq hV hf) (h'.apply_eq hV hf), h.dense_adjoint,
    fun {f V} hV hf => ?_⟩
  have h2 : adjointTerm (b + c • (b' - b)) =
      adjointTerm b + c • (adjointTerm b' - adjointTerm b) :=
    BoundedContinuousFunction.ext fun t => by
      change adjoint (b t + c • (b' t - b t)) = adjoint (b t) + c • (adjoint (b' t) - adjoint (b t))
      simp only [map_add, map_smulₛₗ, map_sub, conj_trivial]
  rw [h2]
  exact h1 hV (h.adjoint_apply_eq hV hf) (h'.adjoint_apply_eq hV hf)

end SeibergWitten.VortexSurface

namespace FurtherProofs.MonopoleKnot.SliceDatum

open SeibergWitten SeibergWitten.VortexSurface

variable {D : SliceDatum} {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u u' : (y : D.Slice) → TangentSpace (𝓡 3) y} {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice)
include hg

/-- Multiples of variations in the opposite frame. -/
theorem oppositePath_smul {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) (c : ℝ) :
    D.oppositePath g (fun t y => c • V t y) = c • D.oppositePath g V := by
  have h1 : IsTestField univ fun t y => flipPair (V t y) :=
    ⟨flipPair.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp hV.1,
      hV.2.1.comp_left (map_zero flipPair), subset_univ _⟩
  have h2 : IsTestField univ fun t y =>
      gaugePair (direction D.isLocalFrameOn D.field y) (g y) (flipPair (V t y)) := by
    have h3 : IsSmoothField (gaugeField D.isLocalFrameOn D.field g
        (fun _ : D.Slice => (0 : Fin 3 → ℝ), fun _ : D.Slice => (1 : ℍ[ℝ]))) :=
      isSmoothField_gaugeField (contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
        D.field_ne_zero) hg
        ⟨contMDiff_const (c := (0 : Fin 3 → ℝ)), contMDiff_const (c := (1 : ℍ[ℝ]))⟩
    let E := WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]
    have h4 : ContDiff ℝ ∞ fun x : ℍ[ℝ] × SpinorPair => E x.2 := E.contDiff.comp contDiff_snd
    have h5 : ContDiff ℝ ∞ fun x : ℍ[ℝ] × SpinorPair =>
        E.symm ((E x.2).1, (E x.2).2 * x.1) :=
      E.symm.contDiff.comp (h4.fst.prodMk (h4.snd.mul contDiff_fst))
    have h6 (n : Fin 3 → ℝ) (c : ℂ) (φ : ℍ[ℝ]) : spinorSMul n c φ = φ * spinorSMul n c 1 := by
      simp [spinorSMul]
    have h7 := h5.contMDiff.comp ((h3.2.comp contMDiff_snd).prodMk_space h1.1)
    exact h1.of_eq_zero (h7.congr fun p =>
      congrArg (fun q : ℍ[ℝ] => WithLp.toLp 2 ((flipPair (V p.1 p.2)).fst, q))
        (h6 (direction D.isLocalFrameOn D.field p.2) (g p.2) (flipPair (V p.1 p.2)).snd))
      fun t y h => (congrArg (gaugePair (direction D.isLocalFrameOn D.field y) (g y)) h).trans
        (map_zero _)
  refine Eq.trans (congrArg D.squarePath (funext₂ fun t y => ?_))
    ((congrArg D.paths (quaternionLp_smul (D := D) h2.isCompactPath c)).trans
      (map_smul D.paths c _))
  rw [map_smul, map_smul]

variable (ho : AreOpposite e D.frame u D.field 0 0) (hu' : direction he u = direction he u')
  {f r : unitInterval → ℝ} {A φ : D.Slice → ℍ[ℝ]} {V : D.Slice → SpinorPair} {θ : D.Slice → ℝ}
  (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) {p : unitInterval → D.ZeroTerm}
include ho hu' hθ

/-- **Static limits on a segment** of pairs. -/
theorem IsStaticPath.eq_add_smul {R : PathOperator (Completion (SmoothSection D.pairs))}
    (hR : DenseRange R) (h : IsStaticPath he u' R f r g A φ V θ p)
    (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (hV : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V) {s s₀ s₁ : unitInterval} (h0 : f s₀ = f s)
    (h1 : f s₁ = f s) (h0' : r s₀ = 0) (h1' : r s₁ = 1) :
    p s = p s₀ + r s • (p s₁ - p s₀) := by
  obtain ⟨hu, hu0⟩ := contMDiff_of_areOpposite ho
  have hg' : (fun y => exp ((f s * θ y : ℝ) * I) * g y) ∈ gaugeGroup D.Slice :=
    mul_mem_gaugeGroup (exp_mem_gaugeGroup hθ (f s)) hg
  have h2 := (h s₀).of_direction_eq hu'.symm
  have h3 := (h s₁).of_direction_eq hu'.symm
  rw [h0, h0'] at h2
  rw [h1, h1'] at h3
  have hcV (c : ℝ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞
      fun p : ℝ × D.Slice => c • V p.2 :=
    (contDiff_const_smul _).contMDiff.comp (hV.comp contMDiff_snd)
  have hA' (c : ℝ) := contMDiff_sub_two_mul_star_fst (V := fun _ y => c • V y) (A := fun _ => A)
    (hA.comp contMDiff_snd) (hcV c)
  have hφ' (c : ℝ) := contMDiff_add_snd (V := fun _ y => c • V y) (φ := fun _ => φ)
    (hφ.comp contMDiff_snd) (hcV c)
  have h4 := h2.add_smul_sub h3 hu hu0 (hA' 0) (hφ' 0) (hA' 1) (hφ' 1)
    (fun _ _ => oppositePath_add hg') (fun c _ hW => oppositePath_smul hg' hW c) (r s)
  have h5 (c : ℝ) (y : D.Slice) : star (c • V y).fst = c • star (V y).fst :=
    Quaternion.star_smul c (V y).fst
  have h6 (c : ℝ) (y : D.Slice) : (c • V y).snd = c • (V y).snd := rfl
  exact (DFunLike.congr_fun (h4.eq (b' := .const ℝ (p s)) ((congrArg₂ (IsPairOperator he u _ R _)
    (funext₂ fun t y => by simp only [h5, two_mul]; module)
    (funext₂ fun t y => by simp only [h6]; module)).mpr ((h s).of_direction_eq hu'.symm)) hR)
      0).symm

/-- **Static limits at exact solutions** are the limits of the equations on the cylinder. -/
theorem IsStaticPath.exists_eq_sub_limitTerm {β : D.ZeroTerm}
    (hβ : (D.line (.const ℝ β)).IsInvertible)
    (h : IsStaticPath he u' (oppositeOperator (D.green β)) f r g A φ V θ p)
    {a x : MonopoleFloer.Field D.Slice} (ha : D.perturbation = fun _ => a)
    (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) {τ ρ : ℝ}
    (hx : IsNearbyEnd e τ ρ A φ V x) {s : unitInterval} (hs : r s = 1) :
    ∃ h' : IsSmoothField (gaugeField D.isLocalFrameOn D.field
      (fun y => exp ((f s * θ y : ℝ) * I) * g y) (oppositeField x)), p s = β - D.limitTerm h' := by
  have hg' : (fun y => exp ((f s * θ y : ℝ) * I) * g y) ∈ gaugeGroup D.Slice :=
    mul_mem_gaugeGroup (exp_mem_gaugeGroup hθ (f s)) hg
  have h1 : IsSmoothField x := by
    have h0 : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : D.Slice => ((0 : ℝ), y) :=
      contMDiff_const.prodMk contMDiff_id
    have h1 := (contMDiff_sub_two_mul_star_fst (V := fun _ => V) (A := fun _ => A)
      (hA.comp contMDiff_snd) (hx.contMDiff.comp contMDiff_snd)).comp h0
    have h2 := (contMDiff_add_snd (V := fun _ => V) (φ := fun _ => φ)
      (hφ.comp contMDiff_snd) (hx.contMDiff.comp contMDiff_snd)).comp h0
    refine ⟨(imVecCLM.contMDiff.comp h1).congr fun y => ?_,
      h2.congr fun y => (hx.spinor_eq y).symm⟩
    refine Eq.trans (funext fun k => ?_) (congrArg imVecCLM (hx.form_eq y).symm)
    fin_cases k <;> rfl
  have h2 : IsSmoothField (gaugeField D.isLocalFrameOn D.field
      (fun y => exp ((f s * θ y : ℝ) * I) * g y) (oppositeField x)) :=
    isSmoothField_gaugeField (contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
      D.field_ne_zero) hg' ⟨h1.1.neg, h1.2⟩
  refine ⟨h2, ?_⟩
  have h3 := isPairOperator_opposite (he := he) hg' ho (z := fun _ => x)
    ⟨h1.1.comp contMDiff_snd, h1.2.comp contMDiff_snd⟩
    ⟨h2.1.comp contMDiff_snd, h2.2.comp contMDiff_snd⟩ ha hβ (b := .const ℝ (β - D.limitTerm h2))
    fun _ => rfl
  have h4 := (h s).of_direction_eq hu'.symm
  simp only [hs, one_smul, hx.form_eq, hx.spinor_eq] at h4
  exact DFunLike.congr_fun (h4.eq h3 (denseRange_oppositeOperator (denseRange_green hβ))) 0

end FurtherProofs.MonopoleKnot.SliceDatum
