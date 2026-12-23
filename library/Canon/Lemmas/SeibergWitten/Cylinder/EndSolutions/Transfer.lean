/-
The kernel of the linearised operator is carried over by conjugations.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.ConjugationFlow
import Canon.Lemmas.SeibergWitten.Cylinder.EndGeneric.GaugeKernel
import Canon.Lemmas.SeibergWitten.Cylinder.EndRegularity
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions

/-!
# Injectivity under conjugations with unbounded derivatives

A conjugation whose derivatives need not be bounded does not act on jets of class `L²_1`, but it
acts on square integrable triples and on smooth triples with compact support.  So it carries the
kernel of the linearised operator to weak solutions.  On a cylindrical end weak solutions are
solutions, so injectivity at the conjugated monopole gives injectivity at the monopole.

## Main results

* `SeibergWitten.Cylinder.integral_inner_conjugated_kernel_eq_zero`: the rotated kernel is
  orthogonal to the range.
* `SeibergWitten.Cylinder.eq_zero_of_isConjugate`: injectivity goes over.
-/

open scoped Manifold ContDiff ENNReal Quaternion RealInnerProductSpace Topology
open Set Filter Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- Multiplication of both spinors by a unit quaternion keeps the inner product. -/
private theorem inner_tripleEquiv_mul {q : ℍ[ℝ]} (hq : normSq q = 1) (a b : ℍ[ℝ])
    (r r' : (Fin 3 → ℝ) × ℝ) :
    ⟪tripleEquiv ((a * q, r) : V₈), tripleEquiv ((b * q, r') : V₈)⟫ =
      ⟪tripleEquiv ((a, r) : V₈), tripleEquiv ((b, r') : V₈)⟫ := by
  have h : a * q * star (b * q) = a * star b := by
    rw [star_mul, mul_assoc a q, ← mul_assoc q (star q), Quaternion.self_mul_star, hq,
      Quaternion.coe_one, one_mul]
  have h' : ⟪a * q, b * q⟫ = ⟪a, b⟫ := by rw [Quaternion.inner_def, Quaternion.inner_def, h]
  simp [inner_tripleEquiv_eq_add, h']

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u v : (x : M) → TangentSpace I x} {f f' : M → C₇} {g : M → ℍ[ℝ]}

/-- A jet of the kernel is orthogonal to the values at compactly supported smooth triples. -/
private theorem integral_inner_linearizedValue_kernel_eq_zero
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (J : ↥(frameSobolevJets V₈ he))
    (hJ : ∀ᵐ x ∂frameVolume e, linearizationSymbol he u x (f x).1 (f x).2 (J.1 x) = 0)
    {q : M → V₈} (hq : ContMDiff I 𝓘(ℝ, V₈) ∞ q) (hqc : HasCompactSupport q) :
    ∫ x, ⟪tripleEquiv (linearizedValue he u f q x), tripleEquiv (J.1 x).1⟫ ∂frameVolume e = 0 := by
  set B : Fin 3 → V₈ →L[ℝ] V₈ →L[ℝ] ℝ := fun i =>
    (innerSL ℝ).bilinearComp (doubleFunction ∘L frameClifford i ∘L doubleFunction ∘L
      (tripleEquiv : V₈ →L[ℝ] TripleSpace)) (tripleEquiv : V₈ →L[ℝ] TripleSpace) with hB
  have hdiv := fun i => integral_bilin_eq_zero (B i) hq hqc J i
  refine Eq.trans (integral_congr_ae ?_)
    ((integral_finsetSum Finset.univ fun i _ => (hdiv i).1).trans
      (Finset.sum_eq_zero fun i _ => (hdiv i).2))
  filter_upwards [hJ] with x hx
  have h := linearizationSymbol_green he hu.2 (contMDiff_direction he u hu.1 hu.2) x (f x).1 (f x).2
    (q x, fun i => frameDeriv e i q x) (J.1 x)
  rw [hx, map_zero, inner_zero_right, sub_zero] at h
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  simp only [hB, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, linearizationSymbol_principal]

/-- **The rotated kernel is orthogonal to the range of the conjugated operator** on smooth
triples with compact support. -/
theorem integral_inner_conjugated_kernel_eq_zero
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ x, normSq (g x) = 1)
    (hconj : ∀ x, imQ (direction he v x) = star (g x) * imQ (direction he u x) * g x)
    (hf' : ∀ x, f' x = ((f x).1 * g x, (f x).2 + conjugationForm he u g x))
    (J : ↥(frameSobolevJets V₈ he))
    (hJ : ∀ᵐ x ∂frameVolume e, linearizationSymbol he u x (f x).1 (f x).2 (J.1 x) = 0)
    {q : M → V₈} (hq : ContMDiff I 𝓘(ℝ, V₈) ∞ q) (hqc : HasCompactSupport q) :
    ∫ x, ⟪tripleEquiv ((J.1 x).1.1 * g x, (J.1 x).1.2.1, (J.1 x).1.2.2),
      tripleEquiv (linearizedValue he v f' q x)⟫ ∂frameVolume e = 0 := by
  set pr := ContinuousLinearMap.fst ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)
  set sd := ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)
  set p : M → V₈ := fun x => ((q x).1 * star (g x), (q x).2) with hp
  have hp1 : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => (q x).1 * star (g x) :=
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (pr.contMDiff.comp hq)
      (contMDiff_star_quaternion hg)
  have hps : ContMDiff I 𝓘(ℝ, V₈) ∞ p := hp1.prodMk_space (sd.contMDiff.comp hq)
  have hpc : HasCompactSupport p := hqc.mono fun x hx h0 => hx (by simp [hp, h0])
  have hqp : ∀ x, (p x).1 * g x = (q x).1 := fun x => by
    simp [hp, mul_assoc, Quaternion.star_mul_self, hg1 x]
  have hjet : ∀ x, ((q x, fun i => frameDeriv e i q x) : V₈ × (Fin 3 → V₈)) =
      tripleMulJet (g x) (fun j => frameDeriv e j g x) (p x, fun i => frameDeriv e i p x) := by
    intro x
    refine Prod.ext (Prod.ext (hqp x).symm rfl) (funext fun i => Prod.ext ?_ ?_)
    · show pr (frameDeriv e i q x) = pr (frameDeriv e i p x) * g x + (p x).1 * frameDeriv e i g x
      rw [← frameDeriv_clm_apply e i pr (hq.mdifferentiableAt (by simp)),
        ← frameDeriv_clm_apply e i pr (hps.mdifferentiableAt (by simp)), add_comm]
      show frameDeriv e i (fun y => (q y).1) x = _
      simp only [← hqp]
      exact frameDeriv_fun_mul e i ((pr.contMDiff.comp hps).mdifferentiableAt (by simp))
        (hg.mdifferentiableAt (by simp))
    · show sd (frameDeriv e i q x) = sd (frameDeriv e i p x)
      rw [← frameDeriv_clm_apply e i sd (hq.mdifferentiableAt (by simp)),
        ← frameDeriv_clm_apply e i sd (hps.mdifferentiableAt (by simp))]
      rfl
  have hdir := contMDiff_direction he u hu.1 hu.2
  have hn := fun x => dotProduct_direction_self he u (hu.2 x)
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
    (integral_inner_linearizedValue_kernel_eq_zero hu J hJ hps hpc)
  show ⟪_, tripleEquiv (linearizationSymbol he v x (f' x).1 (f' x).2 _)⟫ = _
  rw [hf' x, hjet x, linearizationSymbol_conjugation hdir hn hg hg1 hconj,
    inner_tripleEquiv_mul (hg1 x), real_inner_comm]
  rfl

variable {τ : M → ℝ} {s : ℝ}

/-- **Injectivity goes over to conjugated monopoles**: if the linearised operator at a monopole
tending along the end to a constant spinor is injective, so is the one at each conjugate of it. -/
theorem eq_zero_of_isConjugate (h : IsConjugate he (u, f) (v, f'))
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hv : ContMDiff I I.tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M)) ∧ ∀ x, v x ≠ 0)
    (hend : IsCylindricalEnd he v τ) (hs : s ≠ 0)
    (hc : MemLp (linearizationField he v f') ∞ (frameVolume e))
    (hlim : Tendsto f' (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0)))
    (hinj : ∀ J, boundedLinearization he v f' hc J = 0 → J = 0)
    (J : ↥(frameSobolevJets V₈ he))
    (hJ : ∀ᵐ x ∂frameVolume e, linearizationSymbol he u x (f x).1 (f x).2 (J.1 x) = 0) :
    J = 0 := by
  obtain ⟨g, hg, hg1, hconj, hf'⟩ := h
  set W : M → TripleSpace := fun x =>
    tripleEquiv ((J.1 x).1.1 * g x, (J.1 x).1.2.1, (J.1 x).1.2.2)
  have hJ1 : MemLp (fun x => tripleEquiv (J.1 x).1) 2 (frameVolume e) :=
    ((tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L
      ContinuousLinearMap.fst ℝ V₈ (Fin 3 → V₈)).comp_memLp' (Lp.memLp J.1)
  have hnorm : ∀ x, ‖W x‖ = ‖tripleEquiv (J.1 x).1‖ := fun x => by
    simp only [W, @norm_eq_sqrt_real_inner TripleSpace, inner_tripleEquiv_mul (hg1 x)]
  have hWm : MemLp W 2 (frameVolume e) := by
    have hm := (Lp.aestronglyMeasurable J.1).fst
    refine hJ1.of_le ?_ (ae_of_all _ fun x => (hnorm x).le)
    exact tripleEquiv.continuous.comp_aestronglyMeasurable
      ((hm.fst.mul hg.continuous.aestronglyMeasurable).prodMk (hm.snd.fst.prodMk hm.snd.snd))
  set w := hWm.toLp W
  have hw : ∀ b, ⟪w, boundedLinearization he v f' hc b⟫ = 0 := by
    refine induction_on_smooth hend (P := fun b => ⟪w, boundedLinearization he v f' hc b⟫ = 0)
      (isClosed_eq (continuous_const.inner (ContinuousLinearMap.continuous _)) continuous_const)
      fun b q hq hqc hb => ?_
    rw [L2.inner_def]
    refine Eq.trans (integral_congr_ae ?_)
      (integral_inner_conjugated_kernel_eq_zero hu hg hg1 hconj hf' J hJ hq hqc)
    filter_upwards [hWm.coeFn_toLp, coeFn_boundedLinearization hc b, hb] with x h1 h2 h3
    rw [h1, h2, h3]
    rfl
  obtain ⟨a, haw, hTa⟩ := exists_jet_of_weakSolution hend hs hv hc hlim w 0 fun b => by
    rw [hw b, inner_zero_left]
  have hw0 : w = 0 := by rw [← haw, hinj a hTa, map_zero]
  refine frameSobolevJets_eq_zero_of_fst_ae_eq_zero he J ?_
  filter_upwards [hWm.coeFn_toLp, Lp.coeFn_zero TripleSpace 2 (frameVolume e)] with x h1 h2
  have hW0 : W x = 0 := by rw [← h1, show hWm.toLp W = 0 from hw0, h2]; rfl
  have h3 : ‖tripleEquiv (J.1 x).1‖ = 0 := by rw [← hnorm, hW0, norm_zero]
  exact tripleEquiv.map_eq_zero_iff.1 (norm_eq_zero.1 h3)

end SeibergWitten.Cylinder
