/-
Tests for weak derivatives along a frame and for the Sobolev classes of a frame.
-/
import Canon.Manifold.FrameSobolev
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.WeakDerivModel
import Canon.Lemmas.Manifold.CubeFrame
import Canon.Lemmas.Manifold.CubeSine
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Lemmas.Manifold.TorusSobolevFourier
import Canon.Lemmas.Manifold.FrameChange
import Canon.Lemmas.Manifold.FrameComparison.Sobolev
import Mathlib.Tactic

/-!
# Tests for weak derivatives and Sobolev classes in a frame

On a Hausdorff, σ-compact manifold weak derivatives along a frame field are unique almost
everywhere; they depend linearly on the function.  So there the choice of weak derivatives in
the definition of the Sobolev classes is harmless.  On such a manifold without boundary, for
every smooth frame, the derivative of a continuously differentiable function along a frame field
is a weak derivative of it (the divergence theorem for the frame), constants have the weak
derivative zero, and when the manifold is compact every smooth function lies in every class
`L²_k`.  Weak derivatives along the fields of a second smooth frame are the combinations of the
weak derivatives along the first, with the coefficients of the second frame in the first, and
the product of a function with weak derivatives and a smooth function has the weak derivatives
of the Leibniz rule.  Hence on a compact manifold the classes `L²_k` are stable under
multiplication by smooth functions and do not depend on the frame, nor therefore on the metric
for which the frame is orthonormal.  For the coordinate frame of `Fin 3 → ℝ` the
notion is the classical weak partial derivative for Lebesgue measure, and the class `L²_1` is
the classical Sobolev space: functions of class `C¹` have their partial derivatives as weak
derivatives, the coordinate `x j` has the weak derivative `1` along the `j`-th field and `0`
along the others, and no other function up to null sets.  Smooth functions with compact support
lie in every class `L²_k`; a non-zero constant lies in none of them on `Fin 3 → ℝ`, which has
infinite volume, and in all of them on the flat cube of finite volume, where the frame
`(1 + (x i) ^ 2) ∂/∂(x i)` differentiates `f` to `(1 + (x i) ^ 2) ∂ᵢ f`.  The Sobolev classes
are linear subspaces, and they do not change when the fields of the frame are replaced by their
combinations with an invertible constant matrix of coefficients.  The frame
`∂/∂(x 0), exp (x 0) ∂/∂(x 1), ∂/∂(x 2)`, whose first field has
divergence `-1`, tests the divergence term of the definition: there too the functions of class
`C¹` have their derivatives along the frame as weak derivatives, and constants have the weak
derivative zero.

On the flat cube the bounded function `sin (x 0)` is square integrable and not of class `L²_1`.
On the flat torus, a closed manifold, all functions of class `Cᵏ` are of class `L²_k`, and the
classes are those of Fourier analysis: a square integrable complex function is of class `L²_k`
exactly when `|n|^(2k) |f̂ n|²` is summable over `n ∈ ℤᵈ`.  On the circle there is, for every
`k`, a function of class `L²_m` exactly for `m ≤ k`.
-/

namespace Manifold

open scoped Manifold ContDiff
open MeasureTheory Set

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {he : IsLocalFrameOn I E ∞ e univ} {i : ι} {f f' g g' : M → V}

/-- Uniqueness: on a Hausdorff, σ-compact manifold two weak derivatives of a function along the
same frame field agree almost everywhere for the volume of the frame. -/
theorem isWeakFrameDeriv_ae_eq [T2Space M] [SigmaCompactSpace M]
    (h : IsWeakFrameDeriv he i f g) (h' : IsWeakFrameDeriv he i f g') :
    g =ᵐ[frameVolume e] g' :=
  h.ae_eq h'

/-- Weak derivatives depend linearly on the function. -/
theorem isWeakFrameDeriv_add_smul (h : IsWeakFrameDeriv he i f g)
    (h' : IsWeakFrameDeriv he i f' g') (c : ℝ) :
    IsWeakFrameDeriv he i (fun x => f x + c • f' x) (fun x => g x + c • g' x) :=
  h.add (h'.const_smul c)

/-- The class `L²_0` is the class of square integrable functions for the volume of the
frame. -/
theorem memFrameL2Sobolev_zero_iff :
    MemFrameL2Sobolev he 0 f ↔ MemLp f 2 (frameVolume e) :=
  Iff.rfl

/-- The class `L²_1`: the function and a weak derivative of it along each frame field are
square integrable. -/
theorem memFrameL2Sobolev_one_iff :
    MemFrameL2Sobolev he 1 f ↔ MemLp f 2 (frameVolume e) ∧
      ∃ g : ι → M → V, ∀ i, IsWeakFrameDeriv he i f (g i) ∧ MemLp (g i) 2 (frameVolume e) :=
  Iff.rfl

/-- The Sobolev classes are linear subspaces: the class `L²_k` is closed under sums and under
multiplication by constants. -/
theorem memFrameL2Sobolev_add_smul {k : ℕ} (h : MemFrameL2Sobolev he k f)
    (h' : MemFrameL2Sobolev he k f') (c : ℝ) :
    MemFrameL2Sobolev he k (fun x => f x + c • f' x) :=
  h.add (h'.const_smul c)

/-- The zero function lies in every Sobolev class, on every frame. -/
theorem memFrameL2Sobolev_zero_fun (he : IsLocalFrameOn I E ∞ e univ) (k : ℕ) :
    MemFrameL2Sobolev he k (fun _ => (0 : V)) :=
  memFrameL2Sobolev_zero he k

/-- The Sobolev classes decrease with the order: a function of class `L²_(k+1)` is of class
`L²_k`, and in particular square integrable. -/
theorem memFrameL2Sobolev_of_succ {k : ℕ} (h : MemFrameL2Sobolev he (k + 1) f) :
    MemFrameL2Sobolev he k f ∧ MemLp f 2 (frameVolume e) :=
  ⟨h.of_succ, h.memLp⟩

/-- The choice of weak derivatives in the definition of the Sobolev classes is harmless: on a
Hausdorff, σ-compact manifold every weak derivative of a function of class `L²_(k+1)` is of
class `L²_k`. -/
theorem memFrameL2Sobolev_of_isWeakFrameDeriv [T2Space M] [SigmaCompactSpace M] {k : ℕ}
    (hf : MemFrameL2Sobolev he (k + 1) f) (hg : IsWeakFrameDeriv he i f g) :
    MemFrameL2Sobolev he k g := by
  obtain ⟨-, g₀, hg₀⟩ := hf
  exact (hg₀ i).2.congr_ae ((hg₀ i).1.ae_eq hg)

/-- Membership in a Sobolev class depends on the function only up to equality almost
everywhere. -/
theorem memFrameL2Sobolev_congr_ae {k : ℕ} (h : MemFrameL2Sobolev he k f)
    (hf : f =ᵐ[frameVolume e] f') : MemFrameL2Sobolev he k f' :=
  h.congr_ae hf

/-- Independence of the frame under constant changes.  For an invertible constant matrix `A`
the fields `∑ j, A i j • e j` form a frame again, for instance a rescaled, reordered or sheared
one, and on every manifold this frame has the same functions of class `L²_k` as the frame `e`,
for every `k`. -/
theorem memFrameL2Sobolev_matrix_smul_frame_iff [DecidableEq ι]
    (he : IsLocalFrameOn I E ∞ e univ) {A : Matrix ι ι ℝ} (hA : IsUnit A.det) :
    ∃ he' : IsLocalFrameOn I E ∞ (fun i x => ∑ j, A i j • e j x) univ,
      ∀ (k : ℕ) (f : M → V), MemFrameL2Sobolev he' k f ↔ MemFrameL2Sobolev he k f :=
  ⟨isLocalFrameOn_matrix_smul he hA, memFrameL2Sobolev_matrix_smul_iff he hA⟩

/-- **Classical derivatives are weak derivatives.**  For every smooth frame on a Hausdorff,
σ-compact manifold without boundary, the derivative along a frame field of a continuously
differentiable function is a weak derivative of it: this is the divergence theorem for the
volume of the frame, with the divergences of the frame fields
(`Manifold.integral_frameDeriv_add_frameDivergence_smul`). -/
theorem isWeakFrameDeriv_frameDeriv_of_contMDiff [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (i : ι) (hf : ContMDiff I 𝓘(ℝ, V) 1 f) :
    IsWeakFrameDeriv he i f (frameDeriv e i f) :=
  isWeakFrameDeriv_frameDeriv he i hf

/-- For every smooth frame on a Hausdorff, σ-compact manifold without boundary, constants have
the weak derivative zero along every frame field. -/
theorem isWeakFrameDeriv_const_zero [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (i : ι) (c : V) :
    IsWeakFrameDeriv he i (fun _ => c) fun _ => 0 := by
  refine (isWeakFrameDeriv_frameDeriv he i (contMDiff_const (c := c))).congr (ae_eq_refl _)
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [frameDeriv, mfderiv_const]
  rfl

/-- On a compact Hausdorff manifold without boundary, as the closed manifolds of the source,
every smooth function is of Sobolev class `L²_k`, for every `k` and every smooth frame. -/
theorem memFrameL2Sobolev_of_contMDiff_of_compactSpace [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (k : ℕ) (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) :
    MemFrameL2Sobolev he k f :=
  memFrameL2Sobolev_of_contMDiff he k hf

/-- **Weak derivatives in another frame.**  Let `e` and `e'` be two smooth frames on a Hausdorff,
σ-compact manifold without boundary, with `e' i = ∑ j, A i j • e j` for the functions
`A i j = he.coeff j (e' i)`.  If `f` has the weak derivatives `g j` along the fields `e j`, for
the volume and the divergences of `e`, then `∑ j, A i j • g j` is a weak derivative of `f` along
`e' i`, for the volume and the divergences of `e'`: weak derivatives transform as derivatives
along vector fields do. -/
theorem isWeakFrameDeriv_sum_coeff_smul_of_frames [T2Space M] [SigmaCompactSpace M]
    {e' : ι → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {g : ι → M → V}
    (hg : ∀ j, IsWeakFrameDeriv he j f (g j)) (i : ι) :
    IsWeakFrameDeriv he' i f fun x => ∑ j, he.coeff j x (e' i x) • g j x :=
  IsWeakFrameDeriv.of_frames he he' hg i

/-- The Leibniz rule for weak derivatives: on a Hausdorff manifold without boundary, if the
locally integrable function `f` has the weak derivative `g` along `e i` and `a` is a smooth real
function, then `a • f` has the weak derivative `a • g + (e i a) • f`. -/
theorem isWeakFrameDeriv_smul_of_contMDiff [T2Space M] {a : M → ℝ}
    (ha : ContMDiff I 𝓘(ℝ) ∞ a) (h : IsWeakFrameDeriv he i f g)
    (hf : LocallyIntegrable f (frameVolume e)) :
    IsWeakFrameDeriv he i (fun x => a x • f x)
      fun x => a x • g x + frameDeriv e i a x • f x :=
  h.smul_left ha (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous
    ha (by simp)) hf

/-- On a compact Hausdorff manifold without boundary the Sobolev classes are modules over the
smooth functions: the product of a smooth real function and a function of class `L²_k` is of
class `L²_k`. -/
theorem memFrameL2Sobolev_smul_of_contMDiff_of_compactSpace [T2Space M] [CompactSpace M]
    {k : ℕ} {a : M → ℝ} (ha : ContMDiff I 𝓘(ℝ) ∞ a) (h : MemFrameL2Sobolev he k f) :
    MemFrameL2Sobolev he k fun x => a x • f x :=
  h.smul_of_contMDiff ha

/-- **The Sobolev classes do not depend on the frame.**  On a compact Hausdorff manifold without
boundary, as the closed manifolds of the source, any two smooth frames have the same functions
of Sobolev class `L²_k`, for every `k`.  The class is that of the manifold: it depends neither
on the frame nor on the metric for which the frame is orthonormal. -/
theorem memFrameL2Sobolev_iff_of_frames_of_compactSpace [T2Space M] [CompactSpace M]
    {e' : ι → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (k : ℕ) (f : M → V) :
    MemFrameL2Sobolev he k f ↔ MemFrameL2Sobolev he' k f :=
  memFrameL2Sobolev_iff_of_frames he he' k f

end General

section Flat

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The classical notion back: for the coordinate frame of `Fin 3 → ℝ` the function `g` is a
weak derivative of `f` along the `i`-th field if and only if, for every smooth real function `w`
with compact support, `w • g` and `∂ᵢ w • f` are integrable for Lebesgue measure and the
integral of `w • g` is minus the integral of `∂ᵢ w • f`. -/
theorem isWeakFrameDeriv_stdFrame_iff_classical {i : Fin 3} {f g : (Fin 3 → ℝ) → V} :
    IsWeakFrameDeriv isLocalFrameOn_stdFrame i f g ↔
      ∀ w : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w →
        Integrable (fun x => w x • g x) ∧
          Integrable (fun x => fderiv ℝ w x (Pi.single i 1) • f x) ∧
          ∫ x, w x • g x = -∫ x, fderiv ℝ w x (Pi.single i 1) • f x :=
  isWeakFrameDeriv_stdFrame_iff

/-- Classical derivatives are weak derivatives: a function of class `C¹` on `Fin 3 → ℝ` has
its `i`-th partial derivative as a weak derivative along the `i`-th coordinate field. -/
theorem isWeakFrameDeriv_stdFrame_fderiv {f : (Fin 3 → ℝ) → V} (hf : ContDiff ℝ 1 f)
    (i : Fin 3) :
    IsWeakFrameDeriv isLocalFrameOn_stdFrame i f fun x => fderiv ℝ f x (Pi.single i 1) :=
  isWeakFrameDeriv_stdFrame_of_contDiff hf i

/-- The coordinate function `x j` has the weak derivative `1` along the `j`-th coordinate field
and `0` along the others. -/
theorem isWeakFrameDeriv_stdFrame_coord (i j : Fin 3) :
    IsWeakFrameDeriv isLocalFrameOn_stdFrame i (fun x : Fin 3 → ℝ => x j)
      (fun _ => if i = j then (1 : ℝ) else 0) := by
  have hf : ContDiff ℝ 1 fun x : Fin 3 → ℝ => x j := contDiff_apply ℝ ℝ j
  have h := isWeakFrameDeriv_stdFrame_of_contDiff hf i
  have hfd : (fun x : Fin 3 → ℝ => fderiv ℝ (fun y : Fin 3 → ℝ => y j) x (Pi.single i 1)) =
      fun _ => if i = j then (1 : ℝ) else 0 := by
    funext x
    have h1 : fderiv ℝ (fun y : Fin 3 → ℝ => y j) x =
        (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt.fderiv
    rw [h1, ContinuousLinearMap.proj_apply, Pi.single_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  rwa [hfd] at h

/-- A wrong candidate: the zero function is not a weak derivative of the coordinate function
`x i` along the `i`-th coordinate field. -/
theorem not_isWeakFrameDeriv_stdFrame_coord_zero (i : Fin 3) :
    ¬ IsWeakFrameDeriv isLocalFrameOn_stdFrame i (fun x : Fin 3 → ℝ => x i)
      (fun _ => (0 : ℝ)) := by
  intro h
  have h1 := isWeakFrameDeriv_stdFrame_coord i i
  rw [if_pos rfl] at h1
  have hae := h1.ae_eq h
  rw [frameVolume_stdFrame] at hae
  have huniv : (volume : Measure (Fin 3 → ℝ)) univ = 0 := by
    have h0 := ae_iff.mp hae
    have hset : {a : Fin 3 → ℝ | ¬ ((1 : ℝ) = 0)} = univ := by
      ext a
      simp
    rwa [hset] at h0
  exact (NeZero.ne (volume : Measure (Fin 3 → ℝ))) (Measure.measure_univ_eq_zero.mp huniv)

/-- The classical Sobolev space back: for the coordinate frame of `Fin 3 → ℝ` a function is of
class `L²_1` if and only if it is square integrable for Lebesgue measure and has square
integrable weak partial derivatives `g i` in the classical sense: the integral of `w • g i` is
minus the integral of `∂ᵢ w • f` for every smooth real function `w` with compact support. -/
theorem memFrameL2Sobolev_stdFrame_one_iff_classical {f : (Fin 3 → ℝ) → V} :
    MemFrameL2Sobolev isLocalFrameOn_stdFrame 1 f ↔
      MemLp f 2 ∧ ∃ g : Fin 3 → (Fin 3 → ℝ) → V, ∀ i, MemLp (g i) 2 ∧
        ∀ w : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w →
          ∫ x, w x • g i x = -∫ x, fderiv ℝ w x (Pi.single i 1) • f x := by
  rw [memFrameL2Sobolev_one_iff, frameVolume_stdFrame]
  refine and_congr_right fun hf => exists_congr fun g => forall_congr' fun i => ?_
  rw [isWeakFrameDeriv_stdFrame_iff]
  constructor
  · rintro ⟨h, hg⟩
    exact ⟨hg, fun w hw hc => (h w hw hc).2.2⟩
  · rintro ⟨hg, h⟩
    refine ⟨fun w hw hc => ⟨?_, ?_, h w hw hc⟩, hg⟩
    · exact (hg.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
        hw.continuous hc
    · have hd : ContDiff ℝ ∞ fun x => fderiv ℝ w x (Pi.single i 1) :=
        (hw.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      exact (hf.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
        hd.continuous (hc.fderiv_apply (𝕜 := ℝ) (Pi.single i 1))

/-- Smooth functions with compact support on `Fin 3 → ℝ` lie in the Sobolev class `L²_k` of the
coordinate frame for every `k`. -/
theorem memFrameL2Sobolev_stdFrame_of_smooth (k : ℕ) {f : (Fin 3 → ℝ) → V}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    MemFrameL2Sobolev isLocalFrameOn_stdFrame k f :=
  memFrameL2Sobolev_stdFrame_of_contDiff k hf hc

/-- On `Fin 3 → ℝ` with the coordinate frame, whose volume is infinite, the constant function
`1` lies in none of the Sobolev classes: it is not square integrable. -/
theorem not_memFrameL2Sobolev_stdFrame_const (k : ℕ) :
    ¬ MemFrameL2Sobolev isLocalFrameOn_stdFrame k (fun _ : Fin 3 → ℝ => (1 : ℝ)) := by
  intro h
  have h2 := h.memLp
  rw [frameVolume_stdFrame, memLp_const_iff (by norm_num) (by norm_num)] at h2
  rcases h2 with h2 | h2
  · exact one_ne_zero h2
  · have htop : (volume : Measure (Fin 3 → ℝ)) univ = ⊤ :=
      measure_univ_of_isAddLeftInvariant volume
    rw [htop] at h2
    exact lt_irrefl _ h2

end Flat

section Cube

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- On the flat cube, the space `Fin 3 → ℝ` with the frame `(1 + (x i) ^ 2) ∂/∂(x i)`, a
function of class `C¹` has the weak derivative `(1 + (x i) ^ 2) ∂ᵢ f` along the `i`-th frame
field. -/
theorem isWeakFrameDeriv_cubeFrame_fderiv {f : (Fin 3 → ℝ) → V} (hf : ContDiff ℝ 1 f)
    (i : Fin 3) :
    IsWeakFrameDeriv isLocalFrameOn_cubeFrame i f
      fun x => (1 + x i ^ 2) • fderiv ℝ f x (Pi.single i 1) := by
  have h := isWeakFrameDeriv_cubeFrame hf i
  have h2 : frameDeriv cubeFrame i f = fun x => (1 + x i ^ 2) • fderiv ℝ f x (Pi.single i 1) :=
    funext fun x => frameDeriv_cubeFrame i f x
  rwa [h2] at h

/-- The flat cube has finite volume, and there the constant functions lie in every Sobolev
class. -/
theorem memFrameL2Sobolev_cubeFrame_const_all (k : ℕ) (c : V) :
    MemFrameL2Sobolev isLocalFrameOn_cubeFrame k fun _ : Fin 3 → ℝ => c :=
  memFrameL2Sobolev_cubeFrame_const k c

/-- A square integrable function which is not of class `L²_1`.  On the flat cube the bounded
function `sin (x 0)` is of Sobolev class `L²_k` only for `k = 0`: its weak derivative along the
first frame field is `(1 + (x 0) ^ 2) cos (x 0)`, and the square of this function has infinite
integral for the volume of the cube. -/
theorem memFrameL2Sobolev_cubeFrame_sin_iff (k : ℕ) :
    MemFrameL2Sobolev isLocalFrameOn_cubeFrame k (fun x : Fin 3 → ℝ => Real.sin (x 0)) ↔ k = 0 := by
  constructor
  · intro h
    by_contra hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have h1 : MemFrameL2Sobolev isLocalFrameOn_cubeFrame 1
        (fun x : Fin 3 → ℝ => Real.sin (x 0)) := by
      clear hk
      induction n with
      | zero => exact h
      | succ n ih => exact ih h.of_succ
    exact not_memFrameL2Sobolev_one_cubeFrame_sin h1
  · rintro rfl
    exact memLp_cubeFrame_sin

end Cube

section Torus

open FlatTorus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {d : ℕ}

/-- On the flat torus `ℝᵈ / ℤᵈ`, a closed manifold, the coordinate vector fields form a smooth
frame, and for it every function of class `Cᵏ` is of Sobolev class `L²_k`. -/
theorem memFrameL2Sobolev_torusFrame_of_contMDiff :
    ∃ he : IsLocalFrameOn (𝓡 d) (EuclideanSpace ℝ (Fin d)) ∞ (torusFrame (d := d)) univ,
      ∀ (k : ℕ) (f : FlatTorus d → V), ContMDiff (𝓡 d) 𝓘(ℝ, V) k f → MemFrameL2Sobolev he k f :=
  ⟨isLocalFrameOn_torusFrame, fun k f hf =>
    memFrameL2Sobolev_torusFrame k ((contMDiff_iff_contDiff_comp_proj f).1 hf)⟩

/-- On the flat torus with its coordinate frame, which has finite volume, the constant functions
lie in every Sobolev class, while on flat space a non-zero constant is not even square
integrable. -/
theorem memFrameL2Sobolev_torusFrame_const :
    ∃ he : IsLocalFrameOn (𝓡 d) (EuclideanSpace ℝ (Fin d)) ∞ (torusFrame (d := d)) univ,
      ∀ (k : ℕ) (c : V), MemFrameL2Sobolev he k fun _ : FlatTorus d => c :=
  ⟨isLocalFrameOn_torusFrame, fun k c => memFrameL2Sobolev_torusFrame k (contDiff_const (c := c))⟩

/-- The Sobolev classes of the flat torus in Fourier coefficients: for the coordinate frame, a
complex function is of class `L²_k` if and only if it is square integrable (class `L²_0`) and
the family `|n|^(2k) |f̂ n|²`, with `|n|² = ∑ j, (n j)²` and `f̂ n` the Fourier coefficients of
Mathlib, is summable over `n ∈ ℤᵈ`.  This is the classical definition of `L²_k` on the torus by
Fourier series. -/
theorem memFrameL2Sobolev_torusFrame_iff_summable :
    ∃ he : IsLocalFrameOn (𝓡 d) (EuclideanSpace ℝ (Fin d)) ∞ (torusFrame (d := d)) univ,
      ∀ (k : ℕ) (f : FlatTorus d → ℂ), MemFrameL2Sobolev he k f ↔
        MemFrameL2Sobolev he 0 f ∧ Summable fun n : Fin d → ℤ =>
          (∑ j, (n j : ℝ) ^ 2) ^ k * ‖UnitAddTorus.mFourierCoeff f n‖ ^ 2 := by
  refine ⟨isLocalFrameOn_torusFrame, fun k f => ?_⟩
  rw [FlatTorus.memFrameL2Sobolev_torusFrame_iff_summable k, memFrameL2Sobolev_zero_iff,
    frameVolume_torusFrame_eq_haar]

/-- The Sobolev classes of the circle `ℝ / ℤ` with its coordinate field are all different: for
every `k` there is a complex function on the circle which is of class `L²_m` exactly for
`m ≤ k` (the function with the Fourier coefficients `1 / n ^ (k + 1)`, `n ≠ 0`).  For `k = 0`
it is square integrable and has no square integrable weak derivative. -/
theorem exists_memFrameL2Sobolev_circle_iff_le :
    ∃ he : IsLocalFrameOn (𝓡 1) (EuclideanSpace ℝ (Fin 1)) ∞ (torusFrame (d := 1)) univ,
      ∀ k : ℕ, ∃ f : FlatTorus 1 → ℂ, ∀ m : ℕ, MemFrameL2Sobolev he m f ↔ m ≤ k :=
  ⟨isLocalFrameOn_torusFrame, fun k => exists_memFrameL2Sobolev_torusFrame_iff_le k⟩

end Torus

section Divergence

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- In a frame with divergence: on `Fin 3 → ℝ` with the frame
`∂/∂(x 0), exp (x 0) ∂/∂(x 1), ∂/∂(x 2)`, whose volume is `exp (-x 0) dx` and whose first field
has divergence `-1`, a function of class `C¹` has the weak derivatives `∂₀ f`,
`exp (x 0) ∂₁ f` and `∂₂ f` along the three fields. -/
theorem isWeakFrameDeriv_expFrame_fderiv {f : (Fin 3 → ℝ) → V} (hf : ContDiff ℝ 1 f)
    (i : Fin 3) :
    IsWeakFrameDeriv isLocalFrameOn_expFrame i f
      fun x => (if i = 1 then Real.exp (x 0) else 1) • fderiv ℝ f x (Pi.single i 1) := by
  have h := isWeakFrameDeriv_expFrame hf i
  have h2 : frameDeriv expFrame i f =
      fun x => (if i = 1 then Real.exp (x 0) else 1) • fderiv ℝ f x (Pi.single i 1) :=
    funext fun x => frameDeriv_expFrame_apply i f x
  rwa [h2] at h

/-- In that frame the constant functions have the weak derivative zero along every field.
Along the first field this is the divergence theorem for the volume `exp (-x 0) dx`: the
integral of `∂₀ w - w` vanishes, while the integral of `∂₀ w` alone does not, so the divergence
term in the definition is needed, with its sign. -/
theorem isWeakFrameDeriv_expFrame_const (c : V) (i : Fin 3) :
    IsWeakFrameDeriv isLocalFrameOn_expFrame i (fun _ : Fin 3 → ℝ => c) fun _ => 0 := by
  have h := isWeakFrameDeriv_expFrame_fderiv
    (contDiff_const : ContDiff ℝ 1 fun _ : Fin 3 → ℝ => c) i
  simpa using h

/-- The case that tests the divergence term: the constant function `1` has the weak derivative
zero along the first field `∂/∂(x 0)`, the field of divergence `-1`. -/
theorem isWeakFrameDeriv_expFrame_zero_one :
    IsWeakFrameDeriv isLocalFrameOn_expFrame 0 (fun _ : Fin 3 → ℝ => (1 : ℝ)) fun _ => 0 :=
  isWeakFrameDeriv_expFrame_const 1 0

/-- A value in that frame: the coordinate function `x 1` has the weak derivative `exp (x 0)`
along the second field `exp (x 0) ∂/∂(x 1)`. -/
theorem isWeakFrameDeriv_expFrame_coord_one :
    IsWeakFrameDeriv isLocalFrameOn_expFrame 1 (fun x : Fin 3 → ℝ => x 1)
      fun x => Real.exp (x 0) := by
  have h := isWeakFrameDeriv_expFrame_fderiv
    (contDiff_apply ℝ ℝ 1 : ContDiff ℝ 1 fun x : Fin 3 → ℝ => x 1) 1
  have h1 : ∀ x : Fin 3 → ℝ, fderiv ℝ (fun y : Fin 3 → ℝ => y 1) x =
      (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ) := fun x =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt.fderiv
  simpa [h1] using h

end Divergence

end Manifold
