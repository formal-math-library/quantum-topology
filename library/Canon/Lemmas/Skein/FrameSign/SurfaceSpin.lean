/-
The spin structure of a surface immersed in three-space.
-/
import Canon.Lemmas.Skein.FrameSign.Flag
import Canon.Surface.SpinStructure

/-!
# The spin structure of a surface immersed in three-space

Let `j` be an immersion of a surface `S` in `ℝ³` and let `N` be a continuous field of vectors of
`ℝ³` along `S` that is transverse to the surface.  Every nonzero tangent vector `w` of `S` at a
point `x` has a frame, the frame of the pair of the image of `w` under the differential of `j`
and of `N x` (`Skein.FrameSign.flagFrame`).  The frame depends continuously on the vector, and
the pull-back by this map of the homomorphism `Skein.FrameSign.spin` from the fundamental group
of the frames of `ℝ³` to `{1, -1}` is a spin structure on `S`: along a circle in a fibre the
first vector of the pair turns once around in the tangent plane, which is transverse to `N`, and
such a curve of frames has sign `-1` (`Skein.FrameSign.seg_flagFrame_turn`).

## Main definitions and results

* `Skein.FrameSign.spinPullback κ x₀`: the pull-back of `spin` by a continuous map `κ` to the
  frames.
* `Skein.FrameSign.spinPullback_eq_seg`: its value on the elements representing a free loop is
  the sign of the closed curve of frames along the loop.
* `Skein.FrameSign.immersionFrame I j N`: the frame of a tangent vector of the surface.
* `Skein.FrameSign.immersionSpin`: the spin structure of the immersed surface.
* `Skein.FrameSign.immersionSpin_eq_seg`: its value on the elements representing a free loop of
  nonzero tangent vectors.
-/

open Set Matrix FundamentalGroup

open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace FrameSign

section Pullback

variable {X : Type*} [TopologicalSpace X]

/-- The pull-back of the homomorphism `spin` by a continuous map `κ` from a space `X` to the
frames of `ℝ³`: the homomorphism from the fundamental group of `X` at `x₀` to `{1, -1}` that
sends a class to the value of `spin` on its image under `κ`, moved to the identity matrix along
the chosen path to `κ x₀`. -/
def spinPullback (κ : C(X, Frame)) (x₀ : X) : FundamentalGroup X x₀ →* ℤˣ :=
  spin.comp ((fundamentalGroupMulEquivOfPath (spider (κ x₀))).symm.toMonoidHom.comp
    (FundamentalGroup.map κ x₀))

/-- The value of the pull-back of `spin` on an element of the fundamental group that represents
a free loop `c` is the sign of the closed curve of the frames along `c`. -/
theorem spinPullback_eq_seg (κ : C(X, Frame)) {x₀ : X} {g : FundamentalGroup X x₀}
    {c : C(Circle, X)} (hg : RepresentsLoop g c) :
    spinPullback κ x₀ g = seg (fun t : ℝ => κ (c (Circle.exp (2 * Real.pi * t)))) 0 1 := by
  have h : RepresentsLoop ((fundamentalGroupMulEquivOfPath (spider (κ x₀))).symm
      (FundamentalGroup.map κ x₀ g)) (κ.comp c) := by
    rw [← representsLoop_mulEquivOfPath_iff (spider (κ x₀)), MulEquiv.apply_symm_apply]
    exact hg.map κ
  exact (segValue_circle (φ := spin) (η := spider) (κ.comp c) h).symm

end Pullback

section Linear

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- If the sum of a vector of the range of an injective linear map `A` and of a multiple of a
vector outside the range is zero, then both terms are zero. -/
theorem eq_zero_of_apply_add_smul_eq_zero {A : V →ₗ[ℝ] W} (hA : Function.Injective A) {n : W}
    (hn : n ∉ range A) {v : V} {b : ℝ} (h : A v + b • n = 0) : v = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    refine hn ⟨-(b⁻¹ • v), ?_⟩
    have h1 : b • n = -A v := eq_neg_of_add_eq_zero_right h
    rw [map_neg, map_smul, ← smul_neg, ← h1, smul_smul, inv_mul_cancel₀ hb, one_smul]
  rw [hb, zero_smul, add_zero] at h
  exact ⟨hA (h.trans (map_zero A).symm), hb⟩

/-- The image of a nonzero vector under an injective linear map and a vector outside the range
of the map are linearly independent. -/
theorem linearIndependent_apply_pair {A : V →ₗ[ℝ] W} (hA : Function.Injective A) {n : W}
    (hn : n ∉ range A) {w : V} (hw : w ≠ 0) : LinearIndependent ℝ ![A w, n] := by
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  rw [← map_smul] at h
  obtain ⟨h1, h2⟩ := eq_zero_of_apply_add_smul_eq_zero hA hn h
  exact ⟨(smul_eq_zero.1 h1).resolve_right hw, h2⟩

/-- The images of two linearly independent vectors under an injective linear map and a vector
outside the range of the map are linearly independent. -/
theorem linearIndependent_apply_triple {A : V →ₗ[ℝ] W} (hA : Function.Injective A) {n : W}
    (hn : n ∉ range A) {w e : V} (h : LinearIndependent ℝ ![w, e]) :
    LinearIndependent ℝ ![A w, A e, n] := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  rw [Fin.sum_univ_three] at hg
  have h0 : A (g 0 • w + g 1 • e) + g 2 • n = 0 := by
    rw [map_add, map_smul, map_smul]
    exact hg
  obtain ⟨h1, h2⟩ := eq_zero_of_apply_add_smul_eq_zero hA hn h0
  obtain ⟨h3, h4⟩ := LinearIndependent.pair_iff.1 h _ _ h1
  intro i
  fin_cases i
  · exact h3
  · exact h4
  · exact h2

end Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  (j N : S → EuclideanSpace ℝ (Fin 3))

/-- The differential at `x` of a map `j` from a manifold to `ℝ³`, with values in the vectors of
`ℝ³` written in coordinates. -/
def immersionDeriv (x : S) : TangentSpace I x →ₗ[ℝ] (Fin 3 → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap.comp
    (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x).toLinearMap

/-- The frame of a tangent vector `w` at `x` of a surface, for a map `j` to `ℝ³` and a field `N`
of vectors of `ℝ³` along the surface: the frame of the pair of the image of `w` under the
differential of `j` and of the vector `N x`.  It is the identity matrix when the pair is
linearly dependent. -/
def immersionFrame (v : TangentBundle I S) : Frame :=
  flagFrame (immersionDeriv I j v.1 v.2) (WithLp.ofLp (N v.1))

variable {I j N}

/-- The differential in coordinates of a map with injective differential is injective. -/
theorem injective_immersionDeriv {x : S}
    (hinj : Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x)) :
    Function.Injective (immersionDeriv I j x) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective.comp hinj

/-- A vector that is transverse to the differential of a map is not in the range of the
differential in coordinates. -/
theorem notMem_range_immersionDeriv {x : S}
    (htr : N x ∉ range (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x)) :
    WithLp.ofLp (N x) ∉ range (immersionDeriv I j x) := by
  rintro ⟨w, hw⟩
  exact htr ⟨w, (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective hw⟩

/-- The image of a nonzero tangent vector under the differential of an immersion and a
transverse vector have a nonzero cross product. -/
theorem immersionDeriv_cross_ne_zero {x : S}
    (hinj : Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (htr : N x ∉ range (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x)) {w : TangentSpace I x}
    (hw : w ≠ 0) : immersionDeriv I j x w ⨯₃ WithLp.ofLp (N x) ≠ 0 := by
  rw [crossProduct_ne_zero_iff_linearIndependent]
  exact linearIndependent_apply_pair (injective_immersionDeriv hinj)
    (notMem_range_immersionDeriv htr) hw

variable [IsManifold I ∞ S]

/-- The frame of a nonzero tangent vector of an immersed surface with a continuous transverse
field depends continuously on the vector. -/
theorem continuous_immersionFrame (hj : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ j)
    (hN : Continuous N)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (htr : ∀ x, N x ∉ range (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x)) :
    Continuous fun v : Manifold.PuncturedTangentBundle I S => immersionFrame I j N v.1 := by
  have h1 : Continuous fun v : TangentBundle I S => immersionDeriv I j v.1 v.2 := by
    have h := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))).continuous.comp
      (hj.continuous_tangentMap (by simp))
    exact (PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp h)
  have h2 : Continuous fun v : TangentBundle I S => WithLp.ofLp (N v.1) :=
    (PiLp.continuous_ofLp 2 _).comp
      (hN.comp (FiberBundle.continuous_proj E (TangentSpace I : S → Type _)))
  rw [← continuousOn_univ]
  exact continuousOn_flagFrame_comp (h1.comp continuous_subtype_val).continuousOn
    (h2.comp continuous_subtype_val).continuousOn
    fun v _ => immersionDeriv_cross_ne_zero (hinj v.1.1) (htr v.1.1) v.2

variable [Fact (Module.finrank ℝ E = 2)]

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

/-- **The spin structure of an immersed surface.**  Let `j` be an immersion of a connected
orientable surface `S` in `ℝ³` and `N` a continuous field of vectors of `ℝ³` along `S` that is
transverse to the surface.  The pull-back of the homomorphism `spin` by the map that sends a
nonzero tangent vector to its frame is a spin structure on `S`. -/
def immersionSpin (hj : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ j) (hN : Continuous N)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (htr : ∀ x, N x ∉ range (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    [ConnectedSpace S] (ho : Manifold.IsOrientableB I S)
    (v₀ : Manifold.PuncturedTangentBundle I S) : Surface.SpinStructureB I S v₀ where
  toMonoidHom := spinPullback ⟨_, continuous_immersionFrame hj hN hinj htr⟩ v₀
  map_fibreCircle v e h g hg := by
    rw [spinPullback_eq_seg _ hg]
    set F : ℝ → Frame := fun θ =>
      immersionFrame I j N (Surface.fibreCircle v e h (Circle.exp θ)).1
    have hFc : Continuous F :=
      (continuous_immersionFrame hj hN hinj htr).comp
        ((Surface.fibreCircle v e h).continuous.comp Circle.exp.continuous)
    have hFt : F = fun θ => flagFrame (Real.cos θ • immersionDeriv I j v.1.1 v.1.2 +
        Real.sin θ • immersionDeriv I j v.1.1 e) (WithLp.ofLp (N v.1.1)) := by
      funext θ
      have h1 : (Surface.fibreCircle v e h (Circle.exp θ)).1 =
          ⟨v.1.1, Real.cos θ • v.1.2 + Real.sin θ • e⟩ := by
        change (⟨v.1.1, ((Circle.exp θ : Circle) : ℂ).re • v.1.2 +
          ((Circle.exp θ : Circle) : ℂ).im • e⟩ : TangentBundle I S) = _
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      change immersionFrame I j N (Surface.fibreCircle v e h (Circle.exp θ)).1 = _
      rw [h1]
      change flagFrame (immersionDeriv I j v.1.1 (Real.cos θ • v.1.2 + Real.sin θ • e)) _ = _
      rw [map_add, map_smul, map_smul]
    have h2 := segValue_comp (φ := spin) (η := spider) (s := univ) (a := 0) (b := 1)
      ordConnected_univ hFc.continuousOn (θ := fun t : ℝ => 2 * Real.pi * t) (by fun_prop)
      (mapsTo_univ _ _)
    have h3 := seg_flagFrame_turn (linearIndependent_apply_triple
      (injective_immersionDeriv (hinj v.1.1)) (notMem_range_immersionDeriv (htr v.1.1)) h) 0
    rw [← hFt] at h3
    rw [mul_zero, mul_one] at h2
    rw [zero_add] at h3
    exact h2.trans h3
  isOrientable := ho

/-- The value of the spin structure of an immersed surface on an element of the fundamental
group of the bundle of nonzero tangent vectors that represents a free loop `c` is the sign of
the closed curve of the frames of the vectors of `c`. -/
theorem immersionSpin_eq_seg (hj : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ j)
    (hN : Continuous N)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (htr : ∀ x, N x ∉ range (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    [ConnectedSpace S] (ho : Manifold.IsOrientableB I S)
    {v₀ : Manifold.PuncturedTangentBundle I S}
    {g : FundamentalGroup (Manifold.PuncturedTangentBundle I S) v₀}
    {c : C(Circle, Manifold.PuncturedTangentBundle I S)} (hg : RepresentsLoop g c) :
    (immersionSpin hj hN hinj htr ho v₀).toMonoidHom g =
      seg (fun t : ℝ => immersionFrame I j N (c (Circle.exp (2 * Real.pi * t))).1) 0 1 :=
  spinPullback_eq_seg _ hg

end FrameSign

end Skein
