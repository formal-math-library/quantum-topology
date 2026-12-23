/-
Local systems with a section, and the bundle of nonzero tangent vectors of a vector space.
-/
import Canon.Lemmas.Covering.Equivariant
import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Canon.Lemmas.Manifold.PuncturedTangentProduct
import Canon.Lemmas.Topology.LocalSystem
import Canon.Surface.SpinStructure
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Lemmas for twisted local systems

Facts used by the tests of `Surface.TwistedLocalSystem`.

## Main results

* `Topology.LocalSystem.eq_of_section`: in a local system with a continuous section, every lift
  of a loop closes up.
* `Topology.LocalSystem.exists_section`: the product of a space with a discrete group is a local
  system with a continuous section.
* `Surface.circleLoop_fibreCircle_plane`: on the plane, the loop once around the fibre circle
  through the tangent vector `1` at the origin in the direction `i` is `t ↦ exp (2πit)`.
* `Manifold.PuncturedTangentBundle.locallyPathConnectedSpace_vectorSpace`,
  `Manifold.PuncturedTangentBundle.semilocallySimplyConnected_vectorSpace`: the bundle of nonzero
  tangent vectors of a real normed space is locally path-connected and semilocally simply
  connected.
* `Manifold.PuncturedTangentBundle.locallyPathConnectedSpace_of_hasGlobalChart`,
  `Manifold.PuncturedTangentBundle.semilocallySimplyConnected_of_hasGlobalChart`: the same for a
  manifold with a global chart that is an open subset of a normed space, such as the punctured
  plane.
* `Manifold.PuncturedTangentBundle.pathConnectedSpace_units_complex`: the punctured plane is
  path-connected.
-/

open scoped Manifold

universe u v

namespace Topology.LocalSystem

open MulOpposite

variable {H : Type v} [Group H] {X : Type u} [TopologicalSpace X]

/-- The group of a local system acts freely on its total space. -/
theorem eq_one_of_smul_eq (L : LocalSystem H X) {h : H} {p : L.TotalSpace}
    (hp : op h • p = p) : h = 1 :=
  op_injective (L.isQuotientCoveringMap_proj.eq_one_of_smul_eq hp)

/-- In a local system with a continuous section, every lift of a loop of the base closes up. -/
theorem eq_of_section (L : LocalSystem H X) {σ : X → L.TotalSpace} (hσ : Continuous σ)
    (hσp : ∀ x, L.proj (σ x) = x) (Γ : C(unitInterval, L.TotalSpace))
    (h : L.proj (Γ 1) = L.proj (Γ 0)) : Γ 1 = Γ 0 := by
  have hq := L.isQuotientCoveringMap_proj
  obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.mp (hσp (L.proj (Γ 0))).symm
  have hcont : Continuous fun t => g • σ (L.proj (Γ t)) :=
    (hq.toContinuousConstSMul.continuous_const_smul g).comp
      (hσ.comp (hq.continuous.comp Γ.continuous))
  have heq : (fun t => g • σ (L.proj (Γ t))) = Γ :=
    hq.isCoveringMap.eq_of_comp_eq hcont Γ.continuous
      (funext fun t => (hq.map_smul g).trans (hσp _)) 0 hg
  have h1 : g • σ (L.proj (Γ 1)) = Γ 1 := congrFun heq 1
  have h0 : g • σ (L.proj (Γ 0)) = Γ 0 := congrFun heq 0
  rw [← h1, h, h0]

variable (H X) in
/-- The product of a space with a discrete group is a local system with a continuous section. -/
theorem exists_section :
    ∃ (L : LocalSystem H X) (σ : X → L.TotalSpace), Continuous σ ∧ ∀ x, L.proj (σ x) = x := by
  let _ : TopologicalSpace H := ⊥
  refine ⟨ofPrincipalBundleB (@FiniteGauge.PrincipalBundleB.mk H _ X _ (X × H)
    (@instTopologicalSpaceProd X H _ ⊥) (IsQuotientCoveringMap.prodRightMulAction X H) Prod.fst
    (IsQuotientCoveringMap.fst_prodRightMulAction X H)), fun x => ((x, 1) : X × H), ?_,
    fun _ => rfl⟩
  exact continuous_id.prodMk continuous_const

end Topology.LocalSystem

namespace Manifold.PuncturedTangentBundle

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The bundle of nonzero tangent vectors of a normed space is an open subset of the product of
the space with itself. -/
theorem isOpenEmbedding_vectorSpace :
    Topology.IsOpenEmbedding fun v : PuncturedTangentBundle 𝓘(ℝ, E) E => (v.1.1, v.1.2) := by
  have h1 : IsOpen {p : E × E | p.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  exact h1.isOpenEmbedding_subtypeVal.comp
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).subtype fun _ => Iff.rfl).isOpenEmbedding

/-- The bundle of nonzero tangent vectors of a normed space is locally path-connected. -/
theorem locallyPathConnectedSpace_vectorSpace :
    LocallyPathConnectedSpace (PuncturedTangentBundle 𝓘(ℝ, E) E) :=
  (isOpenEmbedding_vectorSpace E).locallyPathConnectedSpace

/-- The bundle of nonzero tangent vectors of a normed space is semilocally simply connected. -/
theorem semilocallySimplyConnected_vectorSpace :
    SemilocallySimplyConnected (PuncturedTangentBundle 𝓘(ℝ, E) E) := by
  rcases isEmpty_or_nonempty (PuncturedTangentBundle 𝓘(ℝ, E) E) with h | h
  · exact fun x => (h.false x).elim
  · let _ : ChartedSpace (E × E) (PuncturedTangentBundle 𝓘(ℝ, E) E) :=
      (isOpenEmbedding_vectorSpace E).singletonChartedSpace
    exact ChartedSpace.semilocallySimplyConnected (E × E) _

section GlobalChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [HasGlobalChart H M]

/-- On a manifold with a global chart that is embedded as an open subset of a space `F`, the
bundle of nonzero tangent vectors is an open subset of the product of `F` with the model vector
space. -/
theorem isOpenEmbedding_of_hasGlobalChart {F : Type*} [TopologicalSpace F] {j : M → F}
    (hj : Topology.IsOpenEmbedding j) :
    Topology.IsOpenEmbedding fun v : PuncturedTangentBundle I M => (j v.1.1, vector v) := by
  let φ : TangentBundle I M ≃ₜ M × E :=
    { toFun := fun v => (v.1, v.2)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_tangentBundle_toProd
      continuous_invFun := continuous_tangentBundle_mk }
  have h1 : IsOpen {p : M × E | p.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have h2 : Topology.IsOpenEmbedding
      fun v : PuncturedTangentBundle I M => ((v.1.1, vector v) : M × E) :=
    h1.isOpenEmbedding_subtypeVal.comp (φ.subtype fun _ => Iff.rfl).isOpenEmbedding
  exact (hj.prodMap Topology.IsOpenEmbedding.id).comp h2

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {j : M → F}

/-- On a manifold with a global chart that is an open subset of a normed space, the bundle of
nonzero tangent vectors is locally path-connected. -/
theorem locallyPathConnectedSpace_of_hasGlobalChart (hj : Topology.IsOpenEmbedding j) :
    LocallyPathConnectedSpace (PuncturedTangentBundle I M) :=
  (isOpenEmbedding_of_hasGlobalChart (I := I) hj).locallyPathConnectedSpace

/-- On a manifold with a global chart that is an open subset of a normed space, the bundle of
nonzero tangent vectors is semilocally simply connected. -/
theorem semilocallySimplyConnected_of_hasGlobalChart (hj : Topology.IsOpenEmbedding j) :
    SemilocallySimplyConnected (PuncturedTangentBundle I M) := by
  rcases isEmpty_or_nonempty (PuncturedTangentBundle I M) with h | h
  · exact fun x => (h.false x).elim
  · let _ : ChartedSpace (F × E) (PuncturedTangentBundle I M) :=
      (isOpenEmbedding_of_hasGlobalChart (I := I) hj).singletonChartedSpace
    exact ChartedSpace.semilocallySimplyConnected (F × E) _

end GlobalChart

/-- The punctured plane `ℂˣ` is path-connected. -/
theorem pathConnectedSpace_units_complex : PathConnectedSpace ℂˣ := by
  have h1 : IsPathConnected ({0}ᶜ : Set ℂ) :=
    isPathConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0
  have h2 : PathConnectedSpace {z : ℂ // z ≠ 0} := isPathConnected_iff_pathConnectedSpace.1 h1
  exact (unitsHomeomorphNeZero (G₀ := ℂ)).symm.surjective.pathConnectedSpace
    (unitsHomeomorphNeZero (G₀ := ℂ)).symm.continuous

end Manifold.PuncturedTangentBundle

namespace Surface

/-- On the plane, the loop once around the fibre circle through the tangent vector `1` at the
origin, in the direction of `i`, is the loop `t ↦ exp (2πit)` of tangent vectors at the origin. -/
theorem circleLoop_fibreCircle_plane (h : LinearIndependent ℝ ![(1 : ℂ), Complex.I])
    (t : unitInterval) :
    (FundamentalGroup.circleLoop (fibreCircle (I := 𝓘(ℝ, ℂ)) (S := ℂ)
      ⟨⟨0, (1 : ℂ)⟩, (one_ne_zero : (1 : ℂ) ≠ 0)⟩ Complex.I h) t).1 =
      (⟨0, Complex.exp (2 * Real.pi * t * Complex.I)⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ) := by
  change (⟨0, ((Circle.exp (2 * Real.pi * t) : Circle) : ℂ).re • (1 : ℂ) +
    ((Circle.exp (2 * Real.pi * t) : Circle) : ℂ).im • Complex.I⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ) = _
  congr 1
  rw [Circle.coe_exp, Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  push_cast
  rfl

end Surface
