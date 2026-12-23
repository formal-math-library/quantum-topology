/-
A slice solution with a smooth representative is the difference of a conjugate monopole.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.WeakPrimitive
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.LocalConjugation
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Perturbed
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Regularity
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions.Conjugate
import Canon.Lemmas.SeibergWitten.MonopoleMap.Algebra
import Canon.Lemmas.SeibergWitten.TorusGaugeGroup

/-!
# Smooth phases of slice solutions

Let `f` and `b` be smooth configurations, `k` a function and `D` a triple of class `L²_1` whose
value is the difference from `b` of the translate `(ψ_f g_k, a_f + 2 dk)` of `f`.  If the value of
`D` has a smooth representative, the differential of `k` is smooth, so `k` is almost everywhere a
smooth angle `φ`, and `D` is the jet of the difference from `b` of the conjugate of `f` by the
phase of `φ`, which solves the equations that `f` solves.  The value has a smooth representative if
`D` solves the expanded equations `T_c D + Q (B, D) + Q (D, D) / 2 + A = 0` at `b = c + B`.

## Main results

* `SeibergWitten.Cylinder.seibergWittenAt_conjugate`: conjugation carries solutions to solutions.
* `SeibergWitten.Cylinder.exists_sliceMonopole`: the smooth phase and the conjugate solution.
* `SeibergWitten.Cylinder.exists_sliceMonopole_of_equation`: the same for solutions of the
  expanded equations.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
open Set Quaternion Manifold MeasureTheory Module Filter

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {f b : M → C₇}
  {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- **Conjugation carries smooth solutions to solutions** of the field with the conjugate
direction. -/
theorem seibergWittenAt_conjugate {v : (x : M) → TangentSpace I x} {g : M → ℍ[ℝ]}
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1)
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ x, normSq (g x) = 1)
    (h : ∀ x, imQ (direction he v x) = star (g x) * imQ (direction he u x) * g x)
    (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
    (heq : ∀ x, seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x) = 0)
    {f' : M → C₇} (hf' : ∀ x, f' x = ((f x).1 * g x, (f x).2 + conjugationForm he u g x)) :
    ContMDiff I 𝓘(ℝ, C₇) ∞ f' ∧
      ∀ x, seibergWittenAt he v η x (f' x, fun i => frameDeriv e i f' x) = 0 := by
  obtain rfl : f' = fun x => ((f x).1 * g x, (f x).2 + conjugationForm he u g x) := funext hf'
  set p := ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)
  set q := ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)
  have h1 : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => (f x).1 * g x :=
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (p.contMDiff.comp hf) hg
  have h2 : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun x => (f x).2 + conjugationForm he u g x :=
    (q.contMDiff.comp hf).add (contMDiff_conjugationForm hdir hg)
  have hs := h1.prodMk_space h2
  refine ⟨hs, fun x => ?_⟩
  have hj : (((f x).1 * g x, (f x).2 + conjugationForm he u g x),
      fun i => frameDeriv e i (fun y => ((f y).1 * g y, (f y).2 + conjugationForm he u g y)) x) =
        conjugationJet he u g x (f x, fun i => frameDeriv e i f x) := by
    refine Prod.ext rfl (funext fun i => Prod.ext ?_ ?_)
    · refine ((frameDeriv_clm_apply e i p (hs.mdifferentiableAt (by simp))).symm).trans ?_
      show frameDeriv e i (fun y => (f y).1 * g y) x = _
      rw [frameDeriv_fun_mul e i (p := fun y => (f y).1)
        ((p.contMDiff.comp hf).mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))]
      rw [add_comm]
      show frameDeriv e i (fun y => p (f y)) x * _ + _ = _
      rw [frameDeriv_clm_apply e i p (hf.mdifferentiableAt (by simp))]
      rfl
    · refine ((frameDeriv_clm_apply e i q (hs.mdifferentiableAt (by simp))).symm).trans ?_
      show frameDeriv e i (fun y => q (f y) + conjugationForm he u g y) x = _
      rw [frameDeriv_fun_add e i (f := fun y => q (f y))
        ((q.contMDiff.comp hf).mdifferentiableAt (by simp))
        ((contMDiff_conjugationForm hdir hg).mdifferentiableAt (by simp))]
      show frameDeriv e i (fun y => q (f y)) x + _ = _
      rw [frameDeriv_clm_apply e i q (hf.mdifferentiableAt (by simp))]
      rfl
  show seibergWittenAt he v η x (((f x).1 * g x, (f x).2 + conjugationForm he u g x), _) = 0
  rw [hj, seibergWittenAt_conjugationJet hdir hn hg hg1 h η x, heq x]
  simp

variable [T2Space M] [SigmaCompactSpace M]
  (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)

include hu in
/-- **The smooth phase and the conjugate solution.**  If the value of `D` is the difference from
`b` of the translate of `f` by `k` and almost everywhere a smooth map, then `k` is the jet of a
smooth angle, and `D` that of the difference from `b` of the conjugate of `f` by its phase. -/
theorem exists_sliceMonopole (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
    (heq : ∀ x, seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x) = 0)
    (hb : ContMDiff I 𝓘(ℝ, C₇) ∞ b) (k : ↥(frameSobolevJets ℝ he))
    (D : ↥(frameSobolevJets V₈ he))
    (hD : ∀ᵐ x ∂frameVolume e, (D.1 x).1 =
      ((f x).1 * phaseQuat (direction he u x) (k.1 x).1 - (b x).1,
        (f x).2 - (b x).2 + (2 : ℝ) • (k.1 x).2, 0))
    {w : M → V₈} (hw : ContMDiff I 𝓘(ℝ, V₈) ∞ w)
    (hDw : ∀ᵐ x ∂frameVolume e, (D.1 x).1 = w x) :
    ∃ (φ : M → ℝ) (f₂ : M → C₇), ContMDiff I 𝓘(ℝ) ∞ φ ∧
      (∀ᵐ x ∂frameVolume e, k.1 x = (φ x, fun i => frameDeriv e i φ x)) ∧
      ContMDiff I 𝓘(ℝ, C₇) ∞ f₂ ∧ IsConjugate he (u, f) (u, f₂) ∧
      (∀ x, seibergWittenAt he u η x (f₂ x, fun i => frameDeriv e i f₂ x) = 0) ∧
      ∀ᵐ x ∂frameVolume e, D.1 x = (pairToTriple (f₂ x - b x),
        fun i => frameDeriv e i (fun y => pairToTriple (f₂ y - b y)) x) := by
  have hdir := contMDiff_direction he u hu.1 hu.2
  have hn1 : ∀ x, direction he u x ⬝ᵥ direction he u x = 1 := fun x => by
    rw [dotProduct_self_eq_sum_sq, Fin.sum_univ_three]
    exact direction_sq_add_sq_add_sq he u (hu.2 x)
  set dk : Fin 3 → M → ℝ := fun i x => (1 / 2 : ℝ) * ((w x).2.1 i - ((f x).2 i - (b x).2 i))
  have hdk : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (dk i) := fun i =>
    contMDiff_const.mul (((((ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
      ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)))).contMDiff.comp hw)).sub
      ((((ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))).contMDiff.comp hf).sub
      (((ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))).contMDiff.comp hb)))
  have hdk' : ∀ i, (fun x => (k.1 x).2 i) =ᵐ[frameVolume e] dk i := fun i => by
    filter_upwards [hD, hDw] with x h1 h2
    simp only [dk, ← h2, h1, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨φ, hφ, hkφ, hdφ⟩ := exists_contMDiff_ae_eq_of_isWeakFrameDeriv
    ((ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).comp_memLp' (Lp.memLp k.1)) hdk
    fun i => (k.2 i).congr (ae_eq_refl _) (hdk' i)
  have hk : ∀ᵐ x ∂frameVolume e, k.1 x = (φ x, fun i => frameDeriv e i φ x) := by
    filter_upwards [hkφ, ae_all_iff.2 hdk'] with x h1 h2
    exact Prod.ext h1 (funext fun i => (h2 i).trans (hdφ i x).symm)
  set g : M → ℍ[ℝ] := fun x => phaseQuat (direction he u x) (φ x) with hg
  set f₂ : M → C₇ := fun x => ((f x).1 * g x, (f x).2 + conjugationForm he u g x) with hf₂
  have hgs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g := contMDiff_phaseQuat hdir hφ
  have hg1 : ∀ x, normSq (g x) = 1 := fun x => normSq_phaseQuat (hn1 x) _
  have hfix : ∀ x, imQ (direction he u x) = star (g x) * imQ (direction he u x) * g x := fun x =>
    (star_phaseQuat_mul_imQ_mul (hn1 x) _).symm
  obtain ⟨hs, heq₂⟩ := seibergWittenAt_conjugate hdir hn1 hgs hg1 hfix hf heq (f' := f₂)
    fun _ => rfl
  refine ⟨φ, f₂, hφ, hk, hs, ⟨g, hgs, hg1, hfix, fun x => rfl⟩, heq₂, ?_⟩
  have hY : ContMDiff I 𝓘(ℝ, V₈) ∞ fun y => pairToTriple (f₂ y - b y) :=
    pairToTriple.contMDiff.comp (hs.sub hb)
  have hv : (fun x => (D.1 x).1) =ᵐ[frameVolume e] fun y => pairToTriple (f₂ y - b y) := by
    filter_upwards [hD, hk] with x h1 h2
    rw [h1, h2, hf₂]
    simp only [hg, conjugationForm_phaseQuat hdir hn1 (hφ.mdifferentiableAt (by simp))]
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
    simp only [pairToTriple_apply, Prod.snd_sub, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  filter_upwards [hv, ae_all_iff.2 fun i => ((D.2 i).congr hv (ae_eq_refl _)).ae_eq
    (isWeakFrameDeriv_frameDeriv he i (hY.of_le (by simp)))] with x h1 h2
  exact Prod.ext h1 (funext h2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- On pairs half the bilinear part is the part of degree two. -/
theorem half_smul_tripleCross_self (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) {v : V₈} (hv : v.2.2 = 0) :
    (1 / 2 : ℝ) • tripleCross he u x v v = endQuadratic (direction he u x) v v := by
  rw [endQuadratic_apply, tripleCross_apply, pairPotentialAt_apply]
  refine congrArg ((1 / 2 : ℝ) • ·) (congrArg tripleEquiv ?_)
  have hp : pairToTriple (tripleToPair v) = v := Prod.ext rfl (Prod.ext rfl hv.symm)
  rw [hp]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp [linearizationCross_apply, linearizationCrossFun, spinorInner, spinorSMul, imQ_re, imQ_imI,
    imQ_imJ, imQ_imK]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
include hu in
/-- The bilinear part is smooth. -/
theorem contMDiff_tripleCross :
    ContMDiff I 𝓘(ℝ, V₈ →L[ℝ] V₈ →L[ℝ] TripleSpace) ∞ (tripleCross he u) :=
  (contMDiff_bilin (ContinuousLinearMap.compL ℝ V₈ C₇ (V₈ →L[ℝ] TripleSpace))
    (contMDiff_potentialAt he hu) (contMDiff_const (c := tripleToPair))).congr fun _ => rfl

variable {c : M → C₇} {τ : M → ℝ} {s : ℝ}

include hu in
/-- **Solutions of the expanded equations.**  A slice solution `D` of
`T_c D + Q (B, D) + Q (D, D) / 2 + a = 0`, with `B` and `a` smooth, gives a smooth phase and a
conjugate solution. -/
theorem exists_sliceMonopole_of_equation (hE : finrank ℝ E = 3)
    (hend : IsCylindricalEnd he u τ) (hs : s ≠ 0)
    (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
    (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0)))
    {S : ℝ≥0} (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖)
    (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c) (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
    (heq : ∀ x, seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x) = 0)
    (hb : ContMDiff I 𝓘(ℝ, C₇) ∞ b) (B₀ : ↥(frameSobolevJets V₈ he))
    (hB₀ : ∀ᵐ x ∂frameVolume e, (B₀.1 x).1 = pairToTriple (b x - c x))
    (k : ↥(frameSobolevJets ℝ he)) (D : ↥(frameSobolevJets V₈ he))
    (hD : ∀ᵐ x ∂frameVolume e, (D.1 x).1 =
      ((f x).1 * phaseQuat (direction he u x) (k.1 x).1 - (b x).1,
        (f x).2 - (b x).2 + (2 : ℝ) • (k.1 x).2, 0))
    {a : M → TripleSpace} (ha : ContMDiff I 𝓘(ℝ, TripleSpace) ∞ a)
    (hDeq : ∀ᵐ x ∂frameVolume e, boundedLinearization he u c hc D x +
      tripleCross he u x (B₀.1 x).1 (D.1 x).1 +
        (1 / 2 : ℝ) • tripleCross he u x (D.1 x).1 (D.1 x).1 + a x = 0) :
    ∃ (φ : M → ℝ) (f₂ : M → C₇), ContMDiff I 𝓘(ℝ) ∞ φ ∧
      (∀ᵐ x ∂frameVolume e, k.1 x = (φ x, fun i => frameDeriv e i φ x)) ∧
      ContMDiff I 𝓘(ℝ, C₇) ∞ f₂ ∧ IsConjugate he (u, f) (u, f₂) ∧
      (∀ x, seibergWittenAt he u η x (f₂ x, fun i => frameDeriv e i f₂ x) = 0) ∧
      ∀ᵐ x ∂frameVolume e, D.1 x = (pairToTriple (f₂ x - b x),
        fun i => frameDeriv e i (fun y => pairToTriple (f₂ y - b y)) x) := by
  obtain ⟨Br, -, hBr⟩ := exists_norm_tripleCross_le he u
  obtain ⟨Bq, hBq⟩ := exists_norm_endQuadratic_le
  obtain ⟨w, hw, hDw⟩ := exists_contMDiff_of_endEquation hend hs hu hc hlim hsob
    (r := tripleCross he u)
    (fun x h p p' => inner_potentialAt he hu x (tripleToPair h) p p') hBr
    (q := fun x => endQuadratic (direction he u x)) (fun x => endQuadratic_comm _)
    (fun x h p p' => by
      rw [endQuadratic_apply, endQuadratic_apply, real_inner_smul_left, real_inner_smul_right,
        inner_pairPotentialAt he hu])
    (fun x v w => hBq _ (norm_direction_le_one he u x) v w)
    hE hcs (contMDiff_tripleCross hu) (contMDiff_endQuadratic hu) B₀ D
    (b₀ := fun x => pairToTriple (b x - c x)) (pairToTriple.contMDiff.comp (hb.sub hcs)) hB₀
    ha.neg (by
      filter_upwards [hDeq, hD] with x h1 h2
      rw [← half_smul_tripleCross_self he u x (v := (D.1 x).1) (by rw [h2])]
      exact eq_neg_of_add_eq_zero_left h1)
  exact exists_sliceMonopole hu hf heq hb k D hD hw (hDw.mono fun x hx => congrArg Prod.fst hx)

end SeibergWitten.Cylinder

end
