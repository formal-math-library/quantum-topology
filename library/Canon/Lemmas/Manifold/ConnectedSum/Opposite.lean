/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Geometry.Manifold.Bordism.Cobordism
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# Gluing by the inversion reverses the orientation of a ball chart

The inversion `z ↦ z / ‖z‖²` in the unit sphere has, at every point other than the origin, a
derivative of negative determinant: a positive multiple of a reflection.  Hence, when two oriented
manifolds are glued along punctured balls by the inversion, through maps that preserve
orientations, the two ball charts have opposite orientation characters.

## Main statements

* `Manifold.hasFDerivAt_unitInversion`, `Manifold.det_fderiv_unitInversion_neg`: the derivative of
  the inversion and the sign of its determinant.
* `Manifold.IsSmoothEmbedding.mfderiv_injective_of_opens`: a map that restricts to a smooth
  embedding of an open subset has injective differentials at the points of the subset.
* `Manifold.IsSmoothEmbedding.exists_basis_mfderiv`: the differential of a ball chart carries the
  standard basis to a basis.
* `Module.Basis.orientation_ne_iff_of_det_neg`: of two bases that differ by an endomorphism of
  negative determinant, exactly one has a given orientation.
* `Manifold.orientation_eq_iff_ne_of_inversion_glue`: the ball charts of a gluing by the
  inversion have opposite orientation characters.
-/

open Set Function Module TopologicalSpace
open scoped Topology Manifold ContDiff RealInnerProductSpace

namespace Manifold

section Inversion

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The inversion `z ↦ z / ‖z‖²` in the unit sphere about the origin is Mathlib's inversion. -/
theorem unitInversion_eq (z : V) : (‖z‖ ^ 2)⁻¹ • z = EuclideanGeometry.inversion 0 1 z := by
  simp [EuclideanGeometry.inversion, one_div]

/-- The derivative of the inversion `z ↦ z / ‖z‖²` at a point `x ≠ 0`: the reflection in the
hyperplane orthogonal to `x`, divided by `‖x‖²`. -/
theorem hasFDerivAt_unitInversion {x : V} (hx : x ≠ 0) :
    HasFDerivAt (fun z : V => (‖z‖ ^ 2)⁻¹ • z)
      ((‖x‖ ^ 2)⁻¹ • ((ℝ ∙ x)ᗮ.reflection : V →L[ℝ] V)) x := by
  have h := EuclideanGeometry.hasFDerivAt_inversion (c := (0 : V)) (R := 1) hx
  rw [sub_zero, dist_zero_right, one_div, inv_pow] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => unitInversion_eq z)

/-- The derivative of the inversion `z ↦ z / ‖z‖²` at a point `x ≠ 0` of a finite-dimensional
space has negative determinant: the inversion reverses orientations. -/
theorem det_fderiv_unitInversion_neg [FiniteDimensional ℝ V] {x : V} (hx : x ≠ 0) :
    LinearMap.det (fderiv ℝ (fun z : V => (‖z‖ ^ 2)⁻¹ • z) x : V →ₗ[ℝ] V) < 0 := by
  rw [(hasFDerivAt_unitInversion hx).fderiv, ContinuousLinearMap.toLinearMap_smul,
    LinearMap.det_smul]
  have h2 : LinearMap.det (((ℝ ∙ x)ᗮ.reflection : V →L[ℝ] V) : V →ₗ[ℝ] V) = -1 := by
    have := Submodule.det_reflection (𝕜 := ℝ) (ℝ ∙ x)ᗮ
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hx, pow_one] at this
    exact this
  rw [h2]
  have h3 : 0 < ((‖x‖ ^ 2)⁻¹) ^ Module.finrank ℝ V :=
    pow_pos (inv_pos.2 (pow_pos (norm_pos_iff.2 hx) 2)) _
  linarith

end Inversion

section OpenSubset

variable {EJ HJ : Type*} [NormedAddCommGroup EJ] [NormedSpace ℝ EJ] [FiniteDimensional ℝ EJ]
  [TopologicalSpace HJ] {J : ModelWithCorners ℝ EJ HJ} {W K : Type*} [TopologicalSpace W]
  [ChartedSpace HJ W] [IsManifold J ∞ W] [TopologicalSpace K] [ChartedSpace HJ K]
  [IsManifold J ∞ K]

set_option backward.isDefEq.respectTransparency false in
/-- A map whose restriction to an open subset is a smooth embedding, between manifolds of the same
finite dimension, is differentiable at the points of the subset, with injective differential. -/
theorem IsSmoothEmbedding.mfderiv_injective_of_opens {f : W → K} {U : Opens W}
    (hf : IsSmoothEmbedding J J ∞ (fun u : U => f u)) (p : U) :
    MDifferentiableAt J J f p ∧ Injective (mfderiv J J f p) := by
  have hd : MDifferentiableAt J J f p :=
    (contMDiffAt_subtype_iff.1 (hf.contMDiff p)).mdifferentiableAt (by simp)
  have hv : MDifferentiableAt J J (Subtype.val : U → W) p :=
    (contMDiff_subtype_val (n := ∞) p).mdifferentiableAt (by simp)
  have hg : Injective (mfderiv J J (fun u : U => f u) p) :=
    (hf.isImmersion.isImmersionAt p).mfderiv_injective (by simp)
  have hc : mfderiv J J (fun u : U => f u) p =
      (mfderiv J J f p).comp (mfderiv J J (Subtype.val : U → W) p) := mfderiv_comp p hd hv
  rw [hc] at hg
  let D : EJ →ₗ[ℝ] EJ :=
    show EJ →ₗ[ℝ] EJ from (mfderiv J J (Subtype.val : U → W) p).toLinearMap
  have hDi : Injective D := fun v w h => hg (congrArg (mfderiv J J f p) h)
  have hDs : Surjective D := LinearMap.injective_iff_surjective.1 hDi
  refine ⟨hd, fun v w h => ?_⟩
  obtain ⟨v', rfl⟩ := hDs v
  obtain ⟨w', rfl⟩ := hDs w
  exact congrArg D (hg h)

end OpenSubset

section Opposite

variable {EJ HJ : Type*} [NormedAddCommGroup EJ] [NormedSpace ℝ EJ] [FiniteDimensional ℝ EJ]
  [TopologicalSpace HJ] {J : ModelWithCorners ℝ EJ HJ} {W W' K : Type*} [TopologicalSpace W]
  [ChartedSpace HJ W] [IsManifold J ∞ W] [TopologicalSpace W'] [ChartedSpace HJ W']
  [IsManifold J ∞ W'] [TopologicalSpace K] [ChartedSpace HJ K] [IsManifold J ∞ K] {m : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- The differential of a smooth embedding of `ℝᵐ` into a manifold of dimension `m` carries the
standard basis to a basis of the tangent space. -/
theorem IsSmoothEmbedding.exists_basis_mfderiv (hdim : finrank ℝ EJ = m)
    {β : EuclideanSpace ℝ (Fin m) → W} (hβ : IsSmoothEmbedding (𝓡 m) J ∞ β)
    (x : EuclideanSpace ℝ (Fin m)) :
    ∃ b : Basis (Fin m) ℝ (TangentSpace J (β x)),
      ∀ i, b i = mfderiv (𝓡 m) J β x (EuclideanSpace.single i 1) := by
  have hinj : Injective (mfderiv (𝓡 m) J β x) :=
    (hβ.isImmersion.isImmersionAt x).mfderiv_injective (by simp)
  let L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EJ :=
    show EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EJ from (mfderiv (𝓡 m) J β x).toLinearMap
  let Λ : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] EJ :=
    LinearEquiv.ofInjectiveOfFinrankEq L hinj (by rw [finrank_euclideanSpace_fin, hdim])
  refine ⟨show Basis (Fin m) ℝ EJ from (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.map Λ,
    fun i => ?_⟩
  show Λ ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis i) = L (EuclideanSpace.single i 1)
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rfl

/-- Two bases of a real vector space, the images under a linear map `Φ` of a basis `s` and of
its image under an endomorphism `A` of negative determinant, have opposite orientations. -/
theorem _root_.Module.Basis.orientation_eq_neg_of_det_neg {ι V V' : Type*} [Fintype ι]
    [DecidableEq ι] [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
    (s : Basis ι ℝ V) (c c' : Basis ι ℝ V') (A : V →ₗ[ℝ] V) (Φ : V →ₗ[ℝ] V')
    (hA : LinearMap.det A < 0) (hc : ∀ i, c i = Φ (A (s i))) (hc' : ∀ i, c' i = Φ (s i)) :
    c.orientation = -c'.orientation := by
  have := Module.Finite.of_basis s
  let Ψ : V ≃ₗ[ℝ] V' := s.equiv c' (Equiv.refl ι)
  have hΨ : ∀ v, Φ v = Ψ v := fun v => by
    have : Φ = (Ψ : V →ₗ[ℝ] V') := s.ext fun i => by
      rw [← hc' i]; simp [Ψ]
    rw [this]; rfl
  let Aeq : V ≃ₗ[ℝ] V := LinearMap.equivOfDetNeZero A hA.ne
  have h1 : c = (s.map Aeq).map Ψ := Basis.eq_of_apply_eq fun i => by
    rw [hc i, hΨ]; simp [Aeq]
  have h2 : c' = s.map Ψ := Basis.eq_of_apply_eq fun i => by
    rw [hc' i, hΨ]; simp
  have h3 : (s.map Aeq).orientation = -s.orientation :=
    (s.orientation_comp_linearEquiv_eq_neg_iff_det_neg Aeq).2 (by simpa [Aeq] using hA)
  rw [h1, h2, Basis.orientation_map, h3, Orientation.map_neg, Basis.orientation_map]

/-- Of two bases of a real vector space, the images under a linear map `Φ` of a basis `s` and of
its image under an endomorphism `A` of negative determinant, exactly one has a given
orientation. -/
theorem _root_.Module.Basis.orientation_ne_iff_of_det_neg {ι V V' : Type*} [Fintype ι]
    [DecidableEq ι] [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
    (s : Basis ι ℝ V) (c c' : Basis ι ℝ V') (A : V →ₗ[ℝ] V) (Φ : V →ₗ[ℝ] V')
    (hA : LinearMap.det A < 0) (hc : ∀ i, c i = Φ (A (s i))) (hc' : ∀ i, c' i = Φ (s i))
    (σ : Orientation ℝ V' ι) : c'.orientation ≠ σ ↔ c.orientation = σ := by
  have := Module.Finite.of_basis c'
  rw [s.orientation_eq_neg_of_det_neg c c' A Φ hA hc hc', ne_comm,
    Orientation.ne_iff_eq_neg _ _ (finrank_eq_card_basis c').symm, eq_comm]

set_option backward.isDefEq.respectTransparency false in
/-- In a gluing of two manifolds along punctured balls by the inversion in the unit sphere, by
maps `e` and `e'` that preserve orientations, the two ball charts `β` and `β'` have opposite
orientation characters: at `x ≠ 0`, the differential of `β` at `x` carries the standard basis to
a positive basis exactly when the differential of `β'` at `x / ‖x‖²` carries it to a negative
one.  The inversion reverses orientations. -/
theorem orientation_eq_iff_ne_of_inversion_glue [T1Space W] [T1Space W']
    {o : TangentOrientation J W m} {o' : TangentOrientation J W' m}
    {oK : TangentOrientation J K m} {β : EuclideanSpace ℝ (Fin m) → W}
    {β' : EuclideanSpace ℝ (Fin m) → W'} {e : W → K} {e' : W' → K}
    (hβ : IsSmoothEmbedding (𝓡 m) J ∞ β) (hβ' : IsSmoothEmbedding (𝓡 m) J ∞ β')
    (he : IsSmoothEmbedding J J ∞
      (fun x : (⟨{β 0}ᶜ, isOpen_compl_singleton⟩ : Opens W) => e x))
    (he' : IsSmoothEmbedding J J ∞
      (fun x : (⟨{β' 0}ᶜ, isOpen_compl_singleton⟩ : Opens W') => e' x))
    (hglue : ∀ x ≠ 0, e (β x) = e' (β' ((‖x‖ ^ 2)⁻¹ • x)))
    (ho : o.IsPreservedBy oK e) (ho' : o'.IsPreservedBy oK e')
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0)
    (b : Basis (Fin m) ℝ (TangentSpace J (β x)))
    (b' : Basis (Fin m) ℝ (TangentSpace J (β' ((‖x‖ ^ 2)⁻¹ • x))))
    (hb : ∀ i, b i = mfderiv (𝓡 m) J β x (EuclideanSpace.single i 1))
    (hb' : ∀ i, b' i = mfderiv (𝓡 m) J β' ((‖x‖ ^ 2)⁻¹ • x) (EuclideanSpace.single i 1)) :
    b.orientation = o.toFun (β x) ↔ b'.orientation ≠ o'.toFun (β' ((‖x‖ ^ 2)⁻¹ • x)) := by
  have hy0 : (‖x‖ ^ 2)⁻¹ • x ≠ 0 :=
    smul_ne_zero (inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))) hx
  have hinj : Injective β := hβ.isEmbedding.injective
  have hinj' : Injective β' := hβ'.isEmbedding.injective
  -- the differentials of the four maps and of the inversion
  obtain ⟨hde, hDe⟩ := he.mfderiv_injective_of_opens ⟨β x, fun h => hx (hinj h)⟩
  obtain ⟨hde', hDe'⟩ :=
    he'.mfderiv_injective_of_opens ⟨β' ((‖x‖ ^ 2)⁻¹ • x), fun h => hy0 (hinj' h)⟩
  have hdβ : MDifferentiableAt (𝓡 m) J β x := (hβ.contMDiff x).mdifferentiableAt (by simp)
  have hdβ' : MDifferentiableAt (𝓡 m) J β' ((‖x‖ ^ 2)⁻¹ • x) :=
    (hβ'.contMDiff _).mdifferentiableAt (by simp)
  have hminv : MDifferentiableAt (𝓡 m) (𝓡 m)
      (fun z : EuclideanSpace ℝ (Fin m) => (‖z‖ ^ 2)⁻¹ • z) x :=
    (hasFDerivAt_unitInversion hx).differentiableAt.mdifferentiableAt
  -- the chain rule on the two sides of the gluing equation
  have heq : (e ∘ β) =ᶠ[𝓝 x] (e' ∘ (β' ∘ fun z => (‖z‖ ^ 2)⁻¹ • z)) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with z hz using hglue z hz
  have h1 : mfderiv (𝓡 m) J (e ∘ β) x = (mfderiv J J e (β x)).comp (mfderiv (𝓡 m) J β x) :=
    mfderiv_comp x hde hdβ
  have h2 : mfderiv (𝓡 m) J (β' ∘ fun z => (‖z‖ ^ 2)⁻¹ • z) x =
      (mfderiv (𝓡 m) J β' ((‖x‖ ^ 2)⁻¹ • x)).comp
        (mfderiv (𝓡 m) (𝓡 m) (fun z : EuclideanSpace ℝ (Fin m) => (‖z‖ ^ 2)⁻¹ • z) x) :=
    mfderiv_comp x hdβ' hminv
  have h3 : mfderiv (𝓡 m) J (e' ∘ (β' ∘ fun z => (‖z‖ ^ 2)⁻¹ • z)) x =
      (mfderiv J J e' (β' ((‖x‖ ^ 2)⁻¹ • x))).comp
        (mfderiv (𝓡 m) J (β' ∘ fun z => (‖z‖ ^ 2)⁻¹ • z) x) :=
    mfderiv_comp x hde' (MDifferentiableAt.comp (g := β') x hdβ' hminv)
  let De : EJ →ₗ[ℝ] EJ := show EJ →ₗ[ℝ] EJ from (mfderiv J J e (β x)).toLinearMap
  let De' : EJ →ₗ[ℝ] EJ := show EJ →ₗ[ℝ] EJ from (mfderiv J J e' (β' ((‖x‖ ^ 2)⁻¹ • x))).toLinearMap
  let Lβ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EJ :=
    show EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EJ from (mfderiv (𝓡 m) J β x).toLinearMap
  let Lβ' : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EJ :=
    show EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EJ from (mfderiv (𝓡 m) J β' ((‖x‖ ^ 2)⁻¹ • x)).toLinearMap
  let A : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin m) => (‖z‖ ^ 2)⁻¹ • z) x).toLinearMap
  have hA : LinearMap.det A < 0 := det_fderiv_unitInversion_neg hx
  have key : ∀ v, De (Lβ v) = De' (Lβ' (A v)) := fun v => by
    have h4 := congrArg (fun T => T v) (heq.mfderiv_eq (I := 𝓡 m) (I' := J))
    rw [h1, h3, h2, mfderiv_eq_fderiv] at h4
    exact h4
  -- the images of the two bases in the tangent space of `K`
  let cE : Basis (Fin m) ℝ EJ :=
    (show Basis (Fin m) ℝ EJ from b).map (LinearEquiv.ofInjectiveEndo De hDe)
  let cE' : Basis (Fin m) ℝ EJ :=
    (show Basis (Fin m) ℝ EJ from b').map (LinearEquiv.ofInjectiveEndo De' hDe')
  have hcE : ∀ i, cE i = De (Lβ (EuclideanSpace.single i 1)) := fun i => by
    show De (b i) = _
    rw [hb i]; rfl
  have hcE' : ∀ i, cE' i = De' (Lβ' (EuclideanSpace.single i 1)) := fun i => by
    show De' (b' i) = _
    rw [hb' i]; rfl
  have hne : ∀ σ : Orientation ℝ EJ (Fin m), cE'.orientation ≠ σ ↔ cE.orientation = σ :=
    Basis.orientation_ne_iff_of_det_neg (EuclideanSpace.basisFun (Fin m) ℝ).toBasis cE cE' A
      (De' ∘ₗ Lβ') hA
      (fun i => by
        rw [hcE i, key, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]; rfl)
      (fun i => by
        rw [hcE' i, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]; rfl)
  have hpt : ∀ (p q : K) (_ : p = q) (c : Basis (Fin m) ℝ EJ),
      ((show Basis (Fin m) ℝ (TangentSpace J p) from c).orientation = oK.toFun p ↔
        (show Basis (Fin m) ℝ (TangentSpace J q) from c).orientation = oK.toFun q) := by
    rintro p _ rfl c
    rfl
  rw [ho (β x) b (show Basis (Fin m) ℝ (TangentSpace J (e (β x))) from cE) fun i => rfl,
    hpt _ _ (hglue x hx) cE, Ne,
    ho' (β' ((‖x‖ ^ 2)⁻¹ • x)) b'
      (show Basis (Fin m) ℝ (TangentSpace J (e' (β' ((‖x‖ ^ 2)⁻¹ • x)))) from cE') fun i => rfl]
  exact (hne _).symm

end Opposite

end Manifold
