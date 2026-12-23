/-
The Leibniz rule for weak derivatives along a frame: a smooth vector valued factor.
-/
import Canon.Lemmas.Manifold.WeakFrameLeibniz
import Canon.Lemmas.Manifold.WeakFrameDeriv
import Canon.Lemmas.Manifold.Divergence.WeakDerivative

/-!
# The Leibniz rule for weak derivatives: a smooth vector valued factor

Rules of calculus for the derivative along a frame field (`Manifold.frameDeriv`) of sums,
products and images under continuous linear maps, and the Leibniz rule for weak derivatives
(`Manifold.IsWeakFrameDeriv`) of a continuous bilinear map applied to a smooth function with
values in a finite dimensional space and to a weakly differentiable function.

## Main results

* `Manifold.frameDeriv_fun_add`, `Manifold.frameDeriv_clm_apply`, `Manifold.frameDeriv_fun_mul`,
  `Manifold.frameDeriv_fun_bilin`, `Manifold.frameDeriv_fun_const`: rules of calculus.
* `Manifold.contMDiff_bilin`: a bilinear map of two functions of class `C^n` is of class `C^n`.
* `Manifold.IsWeakFrameDeriv.bilin_left`: if `g` is a weak derivative of `f` and `A` is smooth,
  then `B (A, g) + B (e i A, f)` is a weak derivative of `B (A, f)`.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Module

namespace Manifold

section Rules

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (e : ι → (x : M) → TangentSpace I x) (i : ι)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The derivative of a constant function along a vector field vanishes. -/
theorem frameDeriv_fun_const (c : V) (x : M) : frameDeriv e i (fun _ : M => c) x = 0 := by
  unfold frameDeriv
  rw [mfderiv_const]
  rfl

/-- The derivative along a vector field of the sum of two differentiable functions. -/
theorem frameDeriv_fun_add {f g : M → V} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, V) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, V) g x) :
    frameDeriv e i (fun y => f y + g y) x = frameDeriv e i f x + frameDeriv e i g x := by
  have h := (hf.hasMFDerivAt.add hg.hasMFDerivAt).mfderiv
  exact congrArg (fun L : TangentSpace I x →L[ℝ] V => L (e i x)) h

/-- The derivative along a vector field commutes with continuous linear maps. -/
theorem frameDeriv_clm_apply (L : V →L[ℝ] W) {f : M → V} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f x) :
    frameDeriv e i (fun y => L (f y)) x = L (frameDeriv e i f x) := by
  have h := ((hasMFDerivAt_iff_hasFDerivAt.mpr L.hasFDerivAt).comp x hf.hasMFDerivAt).mfderiv
  exact congrArg (fun L : TangentSpace I x →L[ℝ] W => L (e i x)) h

/-- The Leibniz rule for the derivative along a vector field of a product in a normed algebra,
such as the complex numbers or the quaternions. -/
theorem frameDeriv_fun_mul {p q : M → A} {x : M} (hp : MDifferentiableAt I 𝓘(ℝ, A) p x)
    (hq : MDifferentiableAt I 𝓘(ℝ, A) q x) :
    frameDeriv e i (fun y => p y * q y) x =
      p x * frameDeriv e i q x + frameDeriv e i p x * q x := by
  have h := (hp.hasMFDerivAt.mul' hq.hasMFDerivAt).mfderiv
  exact congrArg (fun L : TangentSpace I x →L[ℝ] A => L (e i x)) h

/-- The Leibniz rule for the derivative along a vector field of a continuous bilinear map
applied to two differentiable functions. -/
theorem frameDeriv_fun_bilin {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : V →L[ℝ] W →L[ℝ] Z) {F : M → V} {G : M → W} {x : M}
    (hF : MDifferentiableAt I 𝓘(ℝ, V) F x) (hG : MDifferentiableAt I 𝓘(ℝ, W) G x) :
    frameDeriv e i (fun y => B (F y) (G y)) x =
      B (frameDeriv e i F x) (G x) + B (F x) (frameDeriv e i G x) := by
  have hFG : HasMFDerivAt I 𝓘(ℝ, V × W) (fun y => (F y, G y)) x
      ((mfderiv I 𝓘(ℝ, V) F x).prod (mfderiv I 𝓘(ℝ, W) G x)) :=
    ⟨hF.hasMFDerivAt.1.prodMk hG.hasMFDerivAt.1, hF.hasMFDerivAt.2.prodMk hG.hasMFDerivAt.2⟩
  have hB := B.isBoundedBilinearMap.hasFDerivAt (F x, G x)
  have h := ((hasMFDerivAt_iff_hasFDerivAt.mpr hB).comp x hFG).mfderiv
  have h2 := congrArg (fun L : TangentSpace I x →L[ℝ] Z => L (e i x)) h
  rw [add_comm]
  exact h2

/-- A continuous bilinear map applied to two functions of class `C^n` is of class `C^n`. -/
theorem contMDiff_bilin {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : WithTop ℕ∞}
    (B : V →L[ℝ] W →L[ℝ] Z) {f : M → V} {g : M → W} (hf : ContMDiff I 𝓘(ℝ, V) n f)
    (hg : ContMDiff I 𝓘(ℝ, W) n g) : ContMDiff I 𝓘(ℝ, Z) n (fun x => B (f x) (g x)) :=
  B.isBoundedBilinearMap.contDiff.comp_contMDiff (hf.prodMk_space hg)

end Rules

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  {V₃ : Type*} [NormedAddCommGroup V₃] [NormedSpace ℝ V₃] [CompleteSpace V₃]

variable {he : IsLocalFrameOn I E ∞ e univ} {i : ι}

/-- Weak derivatives along a frame field are additive over finite sums. -/
theorem isWeakFrameDeriv_finsetSum {κ : Type*} (s : Finset κ) {f g : κ → M → V}
    (h : ∀ k ∈ s, IsWeakFrameDeriv he i (f k) (g k)) :
    IsWeakFrameDeriv he i (fun x => ∑ k ∈ s, f k x) (fun x => ∑ k ∈ s, g k x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact isWeakFrameDeriv_zero he i
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- **The Leibniz rule for weak derivatives with a smooth vector valued factor.**  Let `B` be a
continuous bilinear map, `A` a smooth function with values in a finite dimensional space and `g`
a weak derivative along the frame field `e i` of the locally integrable function `f`.  Then
`B (A, g) + B (e i A, f)` is a weak derivative of `B (A, f)`. -/
theorem IsWeakFrameDeriv.bilin_left [T2Space M] (B : V₁ →L[ℝ] V →L[ℝ] V₃) {A : M → V₁}
    {f g : M → V} (h : IsWeakFrameDeriv he i f g) (hA : ContMDiff I 𝓘(ℝ, V₁) ∞ A)
    (hf : LocallyIntegrable f (frameVolume e)) :
    IsWeakFrameDeriv he i (fun x => B (A x) (f x))
      (fun x => B (A x) (g x) + B (frameDeriv e i A x) (f x)) := by
  set b := Module.finBasis ℝ V₁ with hb
  have hcoord : ∀ k, ContMDiff I 𝓘(ℝ) ∞ fun x => b.coord k (A x) := fun k =>
    (LinearMap.toContinuousLinearMap (b.coord k)).contMDiff.comp hA
  have hdcoord : ∀ k x, frameDeriv e i (fun y => b.coord k (A y)) x =
      b.coord k (frameDeriv e i A x) := fun k x =>
    frameDeriv_clm_apply e i (LinearMap.toContinuousLinearMap (b.coord k))
      (hA.mdifferentiableAt (by simp))
  have hterm : ∀ k, IsWeakFrameDeriv he i (fun x => b.coord k (A x) • B (b k) (f x))
      (fun x => b.coord k (A x) • B (b k) (g x)
        + frameDeriv e i (fun y => b.coord k (A y)) x • B (b k) (f x)) := fun k =>
    (h.clm_comp (B (b k))).smul_left (hcoord k)
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) (hcoord k)).continuous
      fun x => by
        obtain ⟨s, hs, hi⟩ := hf x
        exact ⟨s, hs, (B (b k)).integrable_comp hi⟩
  have hexp : ∀ (v : V₁) (w : V), B v w = ∑ k, b.coord k v • B (b k) w := fun v w => by
    have h1 : B v w = B (∑ k, b.repr v k • b k) w := by rw [b.sum_repr]
    rw [h1, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_apply]
    rfl
  refine (isWeakFrameDeriv_finsetSum Finset.univ fun k _ => hterm k).congr
    (ae_of_all _ fun x => (hexp _ _).symm) (ae_of_all _ fun x => ?_)
  simp only [hdcoord, Finset.sum_add_distrib]
  rw [← hexp, ← hexp]

end Manifold
