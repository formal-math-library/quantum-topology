/-
Coordinates near a transverse zero of a vector field.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Manifold.Intersection

/-!
# Transverse zeros of vector fields

Near a zero where a vector field is transverse to the zero section its components are coordinates of
the manifold.  With these coordinates, and the same components for all tangent vectors, the field
becomes the diagonal.

## Main results

* `Manifold.isLocalDiffeomorphAt_of_transverse_zero`: the components are coordinates.
* `Manifold.exists_diagonalChart`: a chart of the tangent bundle in which the field is the diagonal.
-/

open Bundle Function Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The components of tangent vectors near `z` are smooth functions. -/
theorem contMDiffAt_tangentComponents (z : M) {p : TangentBundle I M}
    (hp : p.1 ∈ (trivializationAt E (TangentSpace I) z).baseSet) :
    ContMDiffAt I.tangent 𝓘(ℝ, E) ∞
      (fun p : TangentBundle I M => (trivializationAt E (TangentSpace I) z p).2) p := by
  have : IsManifold I (∞ + 1) M := inferInstanceAs (IsManifold I ∞ M)
  exact ((trivializationAt E (TangentSpace I) z).contMDiffOn.contMDiffAt
    ((trivializationAt E (TangentSpace I) z).open_source.mem_nhds
      ((trivializationAt E (TangentSpace I) z).mem_source.2 hp))).snd

variable [FiniteDimensional ℝ E] {ξ : ∀ m : M, TangentSpace I m} {z : M}

/-- **Near a transverse zero of a vector field its components are coordinates** of the manifold. -/
theorem isLocalDiffeomorphAt_of_transverse_zero
    (hξ : ContMDiff I I.tangent ∞ fun m => (⟨m, ξ m⟩ : TangentBundle I M))
    (h : Transverse I I I.tangent (fun m => (⟨m, ξ m⟩ : TangentBundle I M)) fun m => ⟨m, 0⟩)
    (hi : I.IsInteriorPoint z) (hz : ξ z = 0) :
    IsLocalDiffeomorphAt I 𝓘(ℝ, E) ∞
      (fun m => (trivializationAt E (TangentSpace I) z ⟨m, ξ m⟩).2) z := by
  have : IsManifold I (∞ + 1) M := inferInstanceAs (IsManifold I ∞ M)
  let e := trivializationAt E (TangentSpace I) z
  have hz' : z ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) z
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hi (Filter.mem_of_superset
    (e.open_baseSet.mem_nhds hz') fun m hm => (contMDiffAt_tangentComponents z hm).comp m (hξ m)) ?_
  -- the derivative `D` of the components of tangent vectors
  let q : TangentBundle I M → E := fun p => (e p).2
  obtain ⟨D, hD⟩ : ∃ D : E × E →L[ℝ] E, HasMFDerivAt I.tangent 𝓘(ℝ, E) q ⟨z, 0⟩ D :=
    ⟨_, ((contMDiffAt_tangentComponents (I := I) z (p := ⟨z, 0⟩) hz').mdifferentiableAt
      (by simp)).hasMFDerivAt⟩
  let s (η : ∀ m : M, TangentSpace I m) : M → TangentBundle I M := fun m => ⟨m, η m⟩
  have hD' : HasMFDerivAt I.tangent 𝓘(ℝ, E) q (s ξ z) D := by
    rwa [show s ξ z = ⟨z, 0⟩ from congrArg (TotalSpace.mk z) hz]
  have h1 := (hD'.comp z ((hξ z).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  -- it vanishes on the zero section
  have h0 : ContMDiff I I.tangent ∞ (s 0) := contMDiff_zeroSection ℝ _
  have h2 := (hD.comp z ((h0 z).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have h3 : q ∘ s 0 =ᶠ[𝓝 z] fun _ => 0 := Filter.mem_of_superset (e.open_baseSet.mem_nhds hz')
    fun m hm => congrArg Prod.snd (e.zeroSection ℝ hm)
  rw [h3.mfderiv_eq, mfderiv_const] at h2
  -- and it is the identity on vertical vectors
  have hzt (v : E) : (z, v) ∈ e.target := e.mem_target.2 hz'
  let κ : E → TangentBundle I M := fun v => e.toOpenPartialHomeomorph.symm (z, v)
  have hκ : ContMDiffAt 𝓘(ℝ, E) I.tangent ∞ κ 0 :=
    (e.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds (hzt 0))).comp 0
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have hκ0 : κ 0 = ⟨z, 0⟩ :=
    (congrArg e.toOpenPartialHomeomorph.symm (e.zeroSection ℝ hz').symm).trans
      (e.left_inv (e.mem_source.2 hz'))
  have hDκ : HasMFDerivAt I.tangent 𝓘(ℝ, E) q (κ 0) D := by rwa [hκ0]
  have h4 := (hDκ.comp 0 (hκ.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  rw [show q ∘ κ = id from funext fun v => congrArg Prod.snd (e.apply_symm_apply (hzt v)),
    mfderiv_id] at h4
  have hs : Surjective (mfderiv I 𝓘(ℝ, E) (q ∘ s ξ) z) := fun v => by
    obtain ⟨⟨a, b⟩, hab⟩ := h z z (congrArg (TotalSpace.mk z) hz)
      (mfderiv 𝓘(ℝ, E) I.tangent κ 0 v)
    refine ⟨a, (DFunLike.congr_fun h1 a).trans ?_⟩
    have h5 : D (mfderiv I I.tangent (s ξ) z a) + D (mfderiv I I.tangent (s 0) z b) = v :=
      (map_add D _ _).symm.trans ((congrArg D hab).trans (DFunLike.congr_fun h4 v).symm)
    have h6 : D (mfderiv I I.tangent (s 0) z b) = 0 := (DFunLike.congr_fun h2 b).symm
    rwa [h6, add_zero] at h5
  exact ⟨(LinearMap.injective_iff_surjective (f := (show E →L[ℝ] E from
    mfderiv I 𝓘(ℝ, E) (q ∘ s ξ) z).toLinearMap)).2 hs, hs⟩

/-- **The tangent bundle near a transverse zero** of a vector field `ξ` has a chart in which the
field is the diagonal: with linear isomorphisms `L` from the tangent spaces, a tangent vector `v` at
`m` goes to `(L (ξ m), L v)`. -/
theorem exists_diagonalChart
    (hξ : ContMDiff I I.tangent ∞ fun m => (⟨m, ξ m⟩ : TangentBundle I M))
    (h : Transverse I I I.tangent (fun m => (⟨m, ξ m⟩ : TangentBundle I M)) fun m => ⟨m, 0⟩)
    (hi : I.IsInteriorPoint z) (hz : ξ z = 0) :
    ∃ κ : OpenPartialHomeomorph (TangentBundle I M) (E × E),
      (⟨z, 0⟩ : TangentBundle I M) ∈ κ.source ∧
      ∀ p ∈ κ.source, ∃ L : TangentSpace I p.1 ≃ₗ[ℝ] E, ∀ v : TangentSpace I p.1,
        (⟨p.1, v⟩ : TangentBundle I M) ∈ κ.source ∧ κ ⟨p.1, v⟩ = (L (ξ p.1), L v) := by
  obtain ⟨φ, hφz, hφ⟩ := isLocalDiffeomorphAt_of_transverse_zero hξ h hi hz
  let e := trivializationAt E (TangentSpace I) z
  have hes {m : M} (hm : m ∈ e.baseSet) (v : TangentSpace I m) :
      e ⟨m, v⟩ = (m, e.continuousLinearEquivAt ℝ m hm v) :=
    e.apply_eq_prod_continuousLinearEquivAt ℝ m hm v
  let κ := e.toOpenPartialHomeomorph.trans
    (φ.toOpenPartialHomeomorph.prod (OpenPartialHomeomorph.refl E))
  have hκ {m : M} (hm : m ∈ e.baseSet) (hm' : m ∈ φ.source) (v : TangentSpace I m) :
      (⟨m, v⟩ : TangentBundle I M) ∈ κ.source := by
    have h : e ⟨m, v⟩ ∈ φ.source ×ˢ (univ : Set E) := by
      rw [hes hm]
      exact ⟨hm', trivial⟩
    exact ⟨e.mem_source.2 hm, h⟩
  refine ⟨κ, hκ (mem_baseSet_trivializationAt E (TangentSpace I) z) hφz 0, fun p hp => ?_⟩
  have hp1 : p.1 ∈ e.baseSet := e.mem_source.1 hp.1
  have hp2 : p.1 ∈ φ.source := e.coe_fst (e.mem_source.2 hp1) ▸ (hp.2.1 : (e p).1 ∈ φ.source)
  refine ⟨(e.continuousLinearEquivAt ℝ p.1 hp1).toLinearEquiv, fun v => ⟨hκ hp1 hp2 v, ?_⟩⟩
  exact (congrArg (fun q : M × E => (φ q.1, q.2)) (hes hp1 v)).trans
    (Prod.ext ((hφ hp2).symm.trans (congrArg Prod.snd (hes hp1 _))) rfl)

end Manifold
