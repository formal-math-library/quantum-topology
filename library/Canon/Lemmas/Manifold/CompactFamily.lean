/-
Smooth families of functions as maps to the continuous functions on a compact space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.CompactFamily
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Smooth families on compact spaces

The members of a smooth family of functions on a manifold, restricted to a compact space, are a
smooth map from the parameters to the continuous functions.  If the members are paths of
functions on a compact manifold, they are a map of class `C²` to the continuous paths in `L²`.

## Main results

* `ContinuousMap.hasFDerivAt_of_apply`: derivatives point by point.
* `Manifold.contDiff_of_contMDiff`: smooth families of functions.
* `Manifold.exists_contDiff_toLp`: smooth families of paths.
* `ContinuousMap.contDiff_integral_inner`: products of paths in a Hilbert space.
-/

open Manifold MeasureTheory Metric Topology
open FurtherTheory.Faithful (flipOperator)
open scoped ContDiff RealInnerProductSpace

noncomputable section

universe u v

variable {P : Type u} {V : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]

/-- A map to the continuous functions is differentiable if its values at all points are and their
derivatives depend continuously on the parameter and the point. -/
theorem ContinuousMap.hasFDerivAt_of_apply {g : P → C(Z, V)} {g' : P → C(Z, P →L[ℝ] V)}
    (hg' : Continuous g') (h : ∀ p z, HasFDerivAt (fun p => g p z) (g' p z) p) (p : P) :
    HasFDerivAt g (flipOperator (g' p)) p := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, h1⟩ := eventually_nhds_iff_ball.1 (hg'.continuousAt (ball_mem_nhds (g' p) hc))
  filter_upwards [ball_mem_nhds p hδ] with x hx
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun z => ?_
  have h2 := (convex_ball p δ).norm_image_sub_le_of_norm_hasFDerivWithin_le' (φ := g' p z) (C := c)
    (fun y _ => (h y z).hasFDerivWithinAt) (fun y hy => ?_) (mem_ball_self hδ) hx
  · simpa using h2
  · rw [← ContinuousMap.sub_apply]
    exact (ContinuousMap.norm_coe_le_norm _ z).trans (mem_ball_iff_norm.1 (h1 y hy)).le

/-- **Integrals of products of paths** in a Hilbert space are smooth functions of the paths. -/
theorem ContinuousMap.contDiff_integral_inner {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopologyEither Z X]
    (μ : Measure Z) [IsFiniteMeasure μ] {n : WithTop ℕ∞} {a b : P → C(Z, X)}
    (ha : ContDiff ℝ n a) (hb : ContDiff ℝ n b) :
    ContDiff ℝ n fun p => ∫ t, ⟪a p t, b p t⟫ ∂μ := by
  let L := ContinuousMap.toLp (E := X) 2 μ ℝ
  have h (f : C(Z, X)) : L f =ᵐ[μ] f := ContinuousMap.coeFn_toLp μ f
  have h1 : (fun p => ∫ t, ⟪a p t, b p t⟫ ∂μ) = fun p => ⟪L (a p), L (b p)⟫ := funext fun p => by
    refine integral_congr_ae ?_
    filter_upwards [h (a p), h (b p)] with t h1 h2
    rw [h1, h2]
  rw [h1]
  exact (L.contDiff.comp ha).inner ℝ (L.contDiff.comp hb)

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {f : P → M → V}
  (hf : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞ fun q : P × M => f q.1 q.2)
include hf

/-- The derivatives of a smooth family with respect to the parameter. -/
private theorem contMDiff_fderiv : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, P →L[ℝ] V) ∞
    fun q : P × M => fderiv ℝ (fun p => f p q.2) q.1 := fun q => by
  have h := ContMDiffAt.mfderiv (J := 𝓘(ℝ, P).prod I) (I := 𝓘(ℝ, P)) (I' := 𝓘(ℝ, V)) (n := ∞)
    (m := ∞) (x₀ := q) (fun q p => f p q.2) Prod.fst
    ((hf.comp (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst))) _) contMDiffAt_fst
    (by simp)
  refine h.congr_of_eventuallyEq (.of_forall fun p => mfderiv_eq_fderiv.symm.trans ?_)
  exact (congrFun (inTangentCoordinates_model_space (I := 𝓘(ℝ, P)) (I' := 𝓘(ℝ, V)) Prod.fst
    (fun x => f x.1 x.2) (fun x => mfderiv 𝓘(ℝ, P) 𝓘(ℝ, V) (fun p => f p x.2) x.1) q) p).symm

omit hf in
/-- In finite order; the universe of the values is that of their derivatives. -/
private theorem contDiff_nat_of_contMDiff {V : Type (max u v)} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (n : ℕ) {f : P → M → V}
    (hf : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞ fun q : P × M => f q.1 q.2) {φ : Z → M}
    (hφ : Continuous φ) {g : P → C(Z, V)} (hg : ∀ p z, g p z = f p (φ z)) : ContDiff ℝ n g := by
  induction n generalizing V with
  | zero =>
    exact contDiff_zero.2 (ContinuousMap.continuous_of_continuous_uncurry _
      ((hf.continuous.comp (continuous_fst.prodMk (hφ.comp continuous_snd))).congr fun q =>
        (hg q.1 q.2).symm))
  | succ n ih =>
    have h1 := contMDiff_fderiv hf
    let g' : P → C(Z, P →L[ℝ] V) := fun p => ⟨fun z => fderiv ℝ (fun p => f p (φ z)) p,
      h1.continuous.comp (continuous_const.prodMk hφ)⟩
    have h2 : ContDiff ℝ n g' := ih (f := fun p y => fderiv ℝ (fun p => f p y) p) h1 fun _ _ => rfl
    have h3 : ContDiff ℝ n (flipOperator : C(Z, P →L[ℝ] V) →L[ℝ] P →L[ℝ] C(Z, V)) :=
      ContinuousLinearMap.contDiff _
    refine contDiff_succ_iff_hasFDerivAt.2 ⟨fun p => flipOperator (g' p), h3.comp h2,
      ContinuousMap.hasFDerivAt_of_apply h2.continuous fun p z => ?_⟩
    simp only [hg]
    exact (mdifferentiableAt_iff_differentiableAt.1 ((hf.comp
      (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp))).hasFDerivAt

/-- **A smooth family of functions** gives a smooth map to the continuous functions on a compact
space. -/
theorem contDiff_of_contMDiff {φ : Z → M} (hφ : Continuous φ) {g : P → C(Z, V)}
    (hg : ∀ p z, g p z = f p (φ z)) : ContDiff ℝ ∞ g := by
  let U : ULift.{u} V ≃L[ℝ] V := ContinuousLinearEquiv.ulift
  have h : ContDiff ℝ ∞ fun p => (U.symm : V →L[ℝ] ULift.{u} V).compLeftContinuous ℝ Z (g p) :=
    contDiff_infty.2 fun n => contDiff_nat_of_contMDiff n (f := fun p x => U.symm (f p x))
      (U.symm.contDiff.contMDiff.comp hf) hφ fun p z => congrArg U.symm (hg p z)
  exact ((U : ULift.{u} V →L[ℝ] V).compLeftContinuous ℝ Z).contDiff.comp h

omit hf

/-- **A smooth family of paths** of functions on a compact manifold is a map of class `C²` to the
continuous paths in `L²`. -/
theorem exists_contDiff_toLp [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopologyEither M V] {f : P → ℝ → M → V}
    (hf : ContMDiff (𝓘(ℝ, P × ℝ).prod I) 𝓘(ℝ, V) ∞ fun q : (P × ℝ) × M => f q.1.1 q.1.2 q.2)
    (μ : Measure M) [IsFiniteMeasure μ] (K : Set ℝ) [CompactSpace K] :
    ∃ b : P → C(K, Lp V 2 μ), ContDiff ℝ 2 b ∧ ∀ p (t : K), b p t =ᵐ[μ] f p t := by
  have h : ContMDiff (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ).prod I)) (𝓘(ℝ, P × ℝ).prod I) ∞
      fun q : P × (ℝ × M) => ((q.1, q.2.1), q.2.2) :=
    (contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  have hs := hf.comp h
  let g (l : P) : C(K × M, V) :=
    ⟨fun q => f l q.1 q.2, hs.continuous.comp (f := fun q : K × M => (l, ((q.1 : ℝ), q.2)))
      (by fun_prop)⟩
  have hg : ContDiff ℝ ∞ g := contDiff_of_contMDiff (f := fun l (p : ℝ × M) => f l p.1 p.2) hs
    (φ := fun q : K × M => ((q.1 : ℝ), q.2)) (by fun_prop) fun _ _ => rfl
  let A : C(K × M, V) →L[ℝ] C(K, C(M, V)) :=
    ⟨⟨⟨ContinuousMap.curry, fun _ _ => rfl⟩, fun _ _ => rfl⟩, ContinuousMap.continuous_curry⟩
  let B := (ContinuousMap.toLp (E := V) 2 μ ℝ).compLeftContinuous ℝ K
  exact ⟨fun l => B (A (g l)), contDiff_infty.1 ((B ∘L A).contDiff.comp hg) 2, fun l t =>
    ContinuousMap.coeFn_toLp μ (A (g l) t)⟩

end Manifold
