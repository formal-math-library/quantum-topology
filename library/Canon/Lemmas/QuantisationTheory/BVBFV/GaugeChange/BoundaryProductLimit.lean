/-
The differential of a form with the conditions on the parts is a limit of differentials of products.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.BoundaryKernel
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.ExactShift
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.PartsTerms
import Canon.Lemmas.FieldTheoryResults.BV.CrossPrimitive

/-!
# Limits of differentials of products up to the boundary

For a smooth form `ν` on pairs that pulls back to zero over the parts of the boundary, `d ν` is a
limit of differentials of sums of products of forms with the same conditions: approximate the
functions of the coordinates in its terms by sums of products with their first derivatives; the
traces of a product are products of traces.

## Main results

* `QuantisationTheory.BVBFV.extDeriv_comp_smul`
* `QuantisationTheory.BVBFV.isProductLimit_extDeriv_of_parts`
-/

open Set Filter Module
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Composite

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {κ : Type*} [Fintype κ]
  (B : Basis κ ℝ G) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] {k : ℕ}

/-- **The derivative of a function of a map times a form**, with the partial derivatives in
front. -/
theorem extDeriv_comp_smul {Z : X → G} (hZ : ContMDiff I 𝓘(ℝ, G) ∞ Z) {R : G → ℝ}
    (hR : ContDiff ℝ ∞ R) (L : G →L[ℝ] (κ → ℝ)) (hL : ∀ v, ∑ i, L v i • B i = v)
    {θ : (x : X) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hθ : IsSmoothForm I θ) (x : X) :
    Manifold.extDeriv I (fun y => R (Z y) • θ y) x =
      R (Z x) • Manifold.extDeriv I θ x + ∑ i, fderiv ℝ R (Z x) (B i) •
        wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (differential I fun y => L (Z y) i) θ x := by
  have hRZ : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun y => R (Z y) := hR.contMDiff.comp hZ
  refine (congrFun (extDeriv_fun_smul hRZ hθ) x).trans ((add_comm _ _).trans
    (congrArg (R (Z x) • Manifold.extDeriv I θ x + ·) (ContinuousAlternatingMap.ext fun v => ?_)))
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    wedgeOne_apply, ContinuousLinearMap.mul_apply', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hw : ∀ w, differential I (fun y => R (Z y)) x ![w] =
      ∑ i, fderiv ℝ R (Z x) (B i) * differential I (fun y => L (Z y) i) x ![w] := fun w => by
    have hZx : MDifferentiableAt I 𝓘(ℝ, G) Z x := hZ.mdifferentiableAt (by simp)
    have hd : ∀ {T : G → ℝ}, DifferentiableAt ℝ T (Z x) →
        differential I (fun y => T (Z y)) x ![w] =
          fderiv ℝ T (Z x) (mfderiv I 𝓘(ℝ, G) Z x w) := fun {T} hT => by
      rw [differential_apply (f := fun y => T (Z y)) (hT.mdifferentiableAt.comp x hZx)]
      refine (congrArg (fun A => A w) (mfderiv_comp x hT.mdifferentiableAt hZx)).trans ?_
      rw [mfderiv_eq_fderiv]
      rfl
    rw [hd ((hR.differentiable (by simp)) _)]
    have hi : ∀ i, differential I (fun y => L (Z y) i) x ![w] =
        L (mfderiv I 𝓘(ℝ, G) Z x w) i := fun i =>
      (hd (T := fun g => L g i) ((ContinuousLinearMap.proj i).comp L).differentiableAt).trans
        (congrArg (fun A => A (mfderiv I 𝓘(ℝ, G) Z x w))
          ((ContinuousLinearMap.proj i).comp L).fderiv)
    simp only [hi]
    conv_lhs => rw [← hL (mfderiv I 𝓘(ℝ, G) Z x w), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  rw [hw, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end Composite

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {m : ℕ}

/-- Traces are smooth. -/
theorem contDiff_heightTrace (w : Bool → ℝ) {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (heightTrace w g) :=
  ContDiff.sum fun k _ => contDiff_const.mul (hg.comp (heightProjection m k).contDiff)

/-- Weighted sums of traces are smooth. -/
theorem contDiff_heightDefect (w w' : Bool → ℝ)
    {φ : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (heightDefect w w' φ) :=
  ContDiff.sum fun k _ => ContDiff.sum fun l _ => contDiff_const.mul
    (hφ.comp ((heightProjection m k).prodMap (heightProjection m l)).contDiff)

/-- The derivative of a weighted sum of traces. -/
theorem fderiv_heightDefect (w w' : Bool → ℝ)
    {φ : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (u v : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) :
    fderiv ℝ (heightDefect w w' φ) u v = ∑ k, ∑ l, w k * w' l *
      fderiv ℝ φ (heightProjection m k u.1, heightProjection m l u.2)
        (heightProjection m k v.1, heightProjection m l v.2) := by
  have h : ∀ k l, HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)) =>
        w k * w' l * φ (heightProjection m k z.1, heightProjection m l z.2))
      ((w k * w' l) • (fderiv ℝ φ (heightProjection m k u.1, heightProjection m l u.2)).comp
        ((heightProjection m k).prodMap (heightProjection m l))) u := fun k l =>
    ((((hφ.differentiable (by simp)) _).hasFDerivAt).comp u
      ((heightProjection m k).prodMap (heightProjection m l)).hasFDerivAt).const_mul _
  show fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)) =>
    ∑ k, ∑ l, w k * w' l * φ (heightProjection m k z.1, heightProjection m l z.2)) u v = _
  rw [(HasFDerivAt.fun_sum fun k _ => HasFDerivAt.fun_sum fun l _ => h k l).fderiv]
  simp [Prod.map]

variable {P : PolarisedManifold (m + 1)} {ν : P.PairForm m}

/-- **The differential of a form with the conditions on the parts of the boundary is a limit of
differentials of products.** -/
theorem isProductLimit_extDeriv_of_parts
    (hν : IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) ν)
    (hparts : VanishesOnParts P univ ν) :
    IsProductLimit (Manifold.extDeriv ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) ν) := by
  classical
  set E := EuclideanSpace ℝ (Fin (m + 1 + 1))
  set I := 𝓡∂ (m + 1 + 1)
  obtain ⟨T, _, p, q, h, a, b, w, w', Z, Z', R, ha, hb, hA0, hB0, hZ, hZ', hR, hν'⟩ :=
    exists_partsTerms hν hparts
  set B : Basis (Fin (m + 1 + 1) ⊕ Fin (m + 1 + 1)) ℝ (E × E) :=
    (EuclideanSpace.basisFun (Fin (m + 1 + 1)) ℝ).toBasis.prod
      (EuclideanSpace.basisFun (Fin (m + 1 + 1)) ℝ).toBasis
  set L : E × E →L[ℝ] (Fin (m + 1 + 1) ⊕ Fin (m + 1 + 1) → ℝ) :=
    LinearMap.toContinuousLinearMap B.equivFun.toLinearMap
  have hL : ∀ v, ∑ i, L v i • B i = v := fun v => B.sum_equivFun v
  let ZZ : T → P.M × P.M → E × E := fun t z => (Z t z.1, Z' t z.2)
  have hZZ : ∀ t, ContMDiff (I.prod I) 𝓘(ℝ, E × E) ∞ (ZZ t) := fun t =>
    ((hZ t).comp contMDiff_fst).prodMk_space ((hZ' t).comp contMDiff_snd)
  let θ : T → P.PairForm m := fun t => castForm (h t) (externalWedge (a t) (b t))
  have hθ : ∀ t, IsSmoothForm (I.prod I) (θ t) := fun t =>
    isSmoothForm_castForm (h t) (isSmoothForm_externalWedge (ha t) (hb t))
  let Θ : T × (Fin (m + 1 + 1) ⊕ Fin (m + 1 + 1)) ⊕ T → P.PairForm (m + 1) := Sum.elim
    (fun ti => wedgeOne (I.prod I) (ContinuousLinearMap.mul ℝ ℝ)
      (differential (I.prod I) fun z => L (ZZ ti.1 z) ti.2) (θ ti.1))
    fun t => Manifold.extDeriv (I.prod I) (θ t)
  have hcoord : ∀ t i, ContMDiff (I.prod I) 𝓘(ℝ, ℝ) ∞ fun z => L (ZZ t z) i := fun t i =>
    ((ContinuousLinearMap.proj i).comp L).contMDiff.comp (hZZ t)
  refine ⟨_, inferInstance, Θ, fun j => isSmoothOnTwoPoints_of_isSmoothForm ?_, fun ε hε => ?_⟩
  · rcases j with ⟨t, i⟩ | t
    · exact (hθ t).differential_wedge (hcoord t i)
    · exact (hθ t).extDeriv
  -- the size of the projections and the weights
  let nrm : Bool → Bool → ℝ := fun k l =>
    1 + ∑ i, ‖(heightProjection (m + 1) k).prodMap (heightProjection (m + 1) l) (B i)‖
  set K : ℝ := ∑ t, ∑ k, ∑ l, |w t k * w' t l| * nrm k l
  have hnrm : ∀ k l, 1 ≤ nrm k l ∧ ∀ i,
      ‖(heightProjection (m + 1) k).prodMap (heightProjection (m + 1) l) (B i)‖ ≤ nrm k l :=
    fun k l => ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _), fun i =>
      (Finset.single_le_sum (f := fun i =>
        ‖(heightProjection (m + 1) k).prodMap (heightProjection (m + 1) l) (B i)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)⟩
  have hK0 : ∀ t, 0 ≤ ∑ k, ∑ l, |w t k * w' t l| * nrm k l := fun t =>
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (abs_nonneg _) (zero_le_one.trans (hnrm k l).1)
  have hK : 0 ≤ K := Finset.sum_nonneg fun t _ => hK0 t
  set δ := ε / (K + 1) with hδdef
  have hδ : δ * (K + 1) = ε := div_mul_cancel₀ ε (by positivity)
  have hδ0 : 0 ≤ δ := by positivity
  have hbound : ∀ t (f : Bool → Bool → ℝ), (∀ k l, |f k l| ≤ δ * nrm k l) →
      |∑ k, ∑ l, w t k * w' t l * f k l| ≤ ε := by
    intro t f hf
    calc |∑ k, ∑ l, w t k * w' t l * f k l|
        ≤ ∑ k, ∑ l, |w t k * w' t l| * (δ * nrm k l) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_))
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hf k l) (abs_nonneg _)
      _ = δ * ∑ k, ∑ l, |w t k * w' t l| * nrm k l := by
          simp only [Finset.mul_sum, mul_left_comm δ]
      _ ≤ δ * (K + 1) := mul_le_mul_of_nonneg_left ((Finset.single_le_sum
          (f := fun t => ∑ k, ∑ l, |w t k * w' t l| * nrm k l) (fun t _ => hK0 t)
            (Finset.mem_univ t)).trans (le_add_of_nonneg_right zero_le_one)) hδ0
      _ = ε := hδ
  -- approximation of the functions of the coordinates
  choose S hS g g' hg hg' hclose using fun t => exists_sum_mul_close (U := (univ : Set E))
    (V := (univ : Set E)) isOpen_univ isOpen_univ (hR t).1 (hR t).2 (by simp)
    (ε := δ) (by positivity)
  let ψ : T → E × E → ℝ := fun t u => ∑ i, g t i u.1 * g' t i u.2 - R t u
  have hsum : ∀ t, ContDiff ℝ ∞ fun u : E × E => ∑ i, g t i u.1 * g' t i u.2 := fun t =>
    ContDiff.sum fun i _ => ((hg t i).1.comp contDiff_fst).mul ((hg' t i).1.comp contDiff_snd)
  have hψ : ∀ t, ContDiff ℝ ∞ (ψ t) := fun t => (hsum t).sub (hR t).1
  let r : T → E × E → ℝ := fun t => heightDefect (w t) (w' t) (ψ t)
  have hr : ∀ t, ContDiff ℝ ∞ (r t) := fun t => contDiff_heightDefect _ _ (hψ t)
  let A : ∀ s : Σ t, S t, (x : P.M) → TangentSpace I x [⋀^Fin (p s.1)]→L[ℝ] ℝ :=
    fun s x => heightTrace (w s.1) (g s.1 s.2) (Z s.1 x) • a s.1 x
  let A' : ∀ s : Σ t, S t, (x : P.M) → TangentSpace I x [⋀^Fin (q s.1)]→L[ℝ] ℝ :=
    fun s x => heightTrace (w' s.1) (g' s.1 s.2) (Z' s.1 x) • b s.1 x
  have hA : ∀ s, IsSmoothForm I (A s) := fun s =>
    (ha s.1).fun_smul ((contDiff_heightTrace _ (hg s.1 s.2).1).contMDiff.comp (hZ s.1))
  have hA' : ∀ s, IsSmoothForm I (A' s) := fun s =>
    (hb s.1).fun_smul ((contDiff_heightTrace _ (hg' s.1 s.2).1).contMDiff.comp (hZ' s.1))
  have hpq : ∀ s : Σ t, S t, p s.1 + q s.1 + 1 = m + 1 := fun s => congrArg (· + 1) (h s.1)
  refine ⟨Σ t, S t, inferInstance, fun s => p s.1, fun s => q s.1, hpq, A, A',
    Sum.elim (fun ti z => fderiv ℝ (r ti.1) (ZZ ti.1 z) (B ti.2)) fun t z => r t (ZZ t z),
    hA, hA', fun s y hy => ?_, fun s y hy => ?_, fun j => ?_, fun j z => ?_, fun z => ?_⟩
  · refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply]
    simp only [A, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rcases hA0 s.1 y hy with h0 | h0
    · have h1 := DFunLike.congr_fun h0 v
      rw [pullback_apply] at h1
      rw [h1]
      exact mul_zero _
    · rw [h0, zero_mul]
      rfl
  · refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply]
    simp only [A', ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rcases hB0 s.1 y hy with h0 | h0
    · have h1 := DFunLike.congr_fun h0 v
      rw [pullback_apply] at h1
      rw [h1]
      exact mul_zero _
    · rw [h0, zero_mul]
      rfl
  · rcases j with ⟨t, i⟩ | t
    · exact (((hr t).continuous_fderiv (by simp)).clm_apply continuous_const).comp
        (hZZ t).continuous
    · exact (hr t).continuous.comp (hZZ t).continuous
  · rcases j with ⟨t, i⟩ | t
    · show |fderiv ℝ (r t) (ZZ t z) (B i)| ≤ ε
      rw [fderiv_heightDefect _ _ (hψ t)]
      refine hbound t _ fun k l => ?_
      set u := (heightProjection (m + 1) k (ZZ t z).1, heightProjection (m + 1) l (ZZ t z).2)
      obtain ⟨-, hd⟩ := hclose t u
      have hfd : fderiv ℝ (ψ t) u = fderiv ℝ (fun u => ∑ i, g t i u.1 * g' t i u.2) u
          - fderiv ℝ (R t) u := fderiv_fun_sub ((hsum t).differentiable (by simp) _)
            ((hR t).1.differentiable (by simp) _)
      rw [hfd, ← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_sub_rev]
      exact mul_le_mul hd ((hnrm k l).2 i) (norm_nonneg _) hδ0
    · show |∑ k, ∑ l, w t k * w' t l * ψ t (heightProjection (m + 1) k (ZZ t z).1,
        heightProjection (m + 1) l (ZZ t z).2)| ≤ ε
      refine hbound t _ fun k l => ?_
      rw [abs_sub_comm]
      exact (hclose t _).1.trans (le_mul_of_one_le_right hδ0 (hnrm k l).1)
  -- the two differentials
  let F : (Σ t, S t) → P.PairForm m := fun s => castForm (h s.1) (externalWedge (A s) (A' s))
  have hF : ∀ s, F s = fun z => (heightTrace (w s.1) (g s.1 s.2) (ZZ s.1 z).1 *
      heightTrace (w' s.1) (g' s.1 s.2) (ZZ s.1 z).2) • θ s.1 z :=
    fun s => funext fun z => by
      refine ContinuousAlternatingMap.ext fun v => ?_
      simp only [F, θ, castForm_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      rw [externalWedge_congr (z := z) (θ := A s)
          (θ' := heightTrace (w s.1) (g s.1 s.2) (ZZ s.1 z).1 • a s.1) rfl,
        externalWedge_congr_right (z := z) (φ := A' s)
          (φ' := heightTrace (w' s.1) (g' s.1 s.2) (ZZ s.1 z).2 • b s.1) rfl,
        externalWedge_smul_left, externalWedge_smul_right]
      simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      ring
  let Φ : T → P.PairForm m := fun t z => r t (ZZ t z) • θ t z
  have hΦ : ∀ t, IsSmoothForm (I.prod I) (Φ t) := fun t =>
    (hθ t).fun_smul ((hr t).contMDiff.comp (hZZ t))
  have hFs : ∀ s, IsSmoothForm (I.prod I) (F s) := fun s =>
    isSmoothForm_castForm (h s.1) (isSmoothForm_externalWedge (hA s) (hA' s))
  have heq : ∑ s, F s = ν + ∑ t, Φ t := by
    funext z
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_apply, congrFun hν' z,
      ← Finset.sum_add_distrib, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hF, Φ, θ, ← Finset.sum_smul]
    rw [← add_smul]
    refine congrArg (· • castForm (h t) (externalWedge (a t) (b t)) z) ?_
    rw [← heightDefect_sum_mul]
    simp only [r, ψ, ZZ, heightDefect, ← Finset.sum_add_distrib, ← mul_add, add_sub_cancel]
  have hd := congrArg (fun η => Manifold.extDeriv (I.prod I) η z) heq
  rw [extDeriv_sum_apply (U := univ) Finset.univ (fun s _ => (hFs s).isSmoothFormOn _) (mem_univ z),
    (hν.isSmoothFormOn univ).extDeriv_add (isSmoothFormOn_sum _ fun t _ => (hΦ t).isSmoothFormOn
        _)
      (mem_univ z),
    extDeriv_sum_apply (U := univ) Finset.univ (fun t _ => (hΦ t).isSmoothFormOn _) (mem_univ z)]
    at hd
  refine Eq.trans ?_ (hd.trans (congrArg₂ (· + ·) rfl ?_))
  · rw [pairDifferential, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show Manifold.extDeriv (I.prod I) (F s) =
      castForm (congrArg (· + 1) (h s.1)) (Manifold.extDeriv (I.prod I)
        (externalWedge (A s) (A' s))) from FieldTheoryResults.BV.extDeriv_castForm _ _]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact (extDeriv_comp_smul B (hZZ t) (hr t) L hL (hθ t) z).trans (add_comm _ _)

end QuantisationTheory.BVBFV
