/-
Automorphisms of a compact bordered Riemann surface.
-/
import Canon.Lemmas.FundamentalGroup.InteriorPush
import Canon.Lemmas.StatementNotions.OpenModuli.Automorphisms.HalfPlaneLifts
import Canon.Lemmas.StatementNotions.OpenModuli.Automorphisms.InteriorSurface
import Canon.Lemmas.StatementNotions.OpenModuli.Automorphisms.Proofs.CompactCore
import Canon.Lemmas.Surface.InteriorModelUnoriented

/-!
# Automorphisms of bordered Riemann surfaces

Let `S` be a compact connected surface with boundary, neither a disc nor an annulus, with a smooth
complex structure on its tangent planes.  Its interior is covered by the upper half-plane.  So an
automorphism homotopic to the identity is the identity, and there are only finitely many
automorphisms.

## Main results

* `StatementNotions.OpenModuli.eq_of_homotopic_id`: automorphisms homotopic to the identity.
* `StatementNotions.OpenModuli.finite_holomorphic`: there are finitely many automorphisms.
-/

open Set Function Metric Topology Surface Bundle Module
open scoped Manifold ContDiff UpperHalfPlane

noncomputable section

namespace StatementNotions.OpenModuli

variable {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

omit [CompactSpace S] [T2Space S] [ConnectedSpace S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A homeomorphism preserves the interior. -/
theorem mem_interior_iff (f : S ≃ₜ S) (x : S) :
    x ∈ (𝓡∂ 2).interior S ↔ f x ∈ (𝓡∂ 2).interior S := by
  rw [interior_eq_setOf_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin, mem_ofPred_eq,
    mem_ofPred_eq, isPlanarAt_homeomorph_iff]

variable {J : ∀ x : S, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}

/-- The interior of a bordered surface, neither a disc nor an annulus, is covered by the upper
half-plane, and has two loops that do not commute. -/
theorem exists_covering_interior (o : Manifold.Orientation (𝓡∂ 2) S)
    (hb : ((𝓡∂ 2).boundary S).Nonempty) (hdisc : IsEmpty (S ≃ₜ closedBall (0 : ℂ) 1))
    (hann : IsEmpty (S ≃ₜ Circle × unitInterval)) (hJ2 : ∀ x v, J x (J x v) = -v)
    (hJ : ContMDiff (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2))) ∞ fun x => TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2)) (E := fun x : S => TangentSpace (𝓡∂ 2) x →L[ℝ]
          TangentSpace (𝓡∂ 2) x) x (J x)) :
    ∃ (_ : ChartedSpace ℂ ((𝓡∂ 2).interior S)) (_ : RiemannSurface ((𝓡∂ 2).interior S))
      (q : ℍ → (𝓡∂ 2).interior S) (x₀ : (𝓡∂ 2).interior S)
      (α β : FundamentalGroup ((𝓡∂ 2).interior S) x₀), IsCoveringMap q ∧
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q ∧ α * β ≠ β * α ∧
        ∀ (f : (𝓡∂ 2).interior S → (𝓡∂ 2).interior S) (F : S → S), (∀ x, (f x : S) = F x) →
          MDifferentiable (𝓡∂ 2) (𝓡∂ 2) F →
          (∀ x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) F x (J x v) = J (F x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) F x v)) →
          MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
  have : ConnectedSpace ((𝓡∂ 2).interior S) := Manifold.connectedSpace_interior
  have : SecondCountableTopology (EuclideanHalfSpace 2) := (𝓡∂ 2).secondCountableTopology
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S
  obtain ⟨_, hRS, hhol⟩ := exists_riemannSurface_interior finrank_euclideanSpace_fin hJ2 hJ
  obtain ⟨e, -, -⟩ := Manifold.exists_homotopyEquiv_interior (J := 𝓡∂ 2) (F := S)
  obtain ⟨x₀⟩ : Nonempty ((𝓡∂ 2).interior S) := inferInstance
  obtain ⟨a, b, hab⟩ := exists_not_commute o hb hdisc hann (e x₀)
  let E := FundamentalGroup.mulEquivOfHomotopyEquiv e x₀
  have hαβ : E.symm a * E.symm b ≠ E.symm b * E.symm a := fun h => hab (E.symm.injective (by
    rw [map_mul, map_mul, h]))
  have : NoncompactSpace ((𝓡∂ 2).interior S) := ⟨fun hc => by
    have h1 : IsCompact ((𝓡∂ 2).interior S) := isCompact_iff_isCompact_univ.2 hc
    have h2 := IsClopen.eq_univ ⟨h1.isClosed, (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)⟩
      (nonempty_coe_sort.1 ⟨x₀⟩)
    rw [← ModelWithCorners.compl_interior, h2, compl_univ] at hb
    exact not_nonempty_empty hb⟩
  obtain ⟨q, hq, hqd⟩ := exists_covering_upperHalfPlane hαβ
  exact ⟨_, hRS, q, x₀, _, _, hq, hqd, hαβ, hhol⟩

/-- **An automorphism homotopic to the identity is the identity**, on a compact bordered Riemann
surface which is neither a disc nor an annulus. -/
theorem eq_of_homotopic_id (o : Manifold.Orientation (𝓡∂ 2) S)
    (hb : ((𝓡∂ 2).boundary S).Nonempty) (hdisc : IsEmpty (S ≃ₜ closedBall (0 : ℂ) 1))
    (hann : IsEmpty (S ≃ₜ Circle × unitInterval)) (hJ2 : ∀ x v, J x (J x v) = -v)
    (hJ : ContMDiff (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2))) ∞ fun x => TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2)) (E := fun x : S => TangentSpace (𝓡∂ 2) x →L[ℝ]
          TangentSpace (𝓡∂ 2) x) x (J x)) (f : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S)
    (hfJ : ∀ x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) f x (J x v) = J (f x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x v))
    (hf : (ContinuousMap.id S).Homotopic (f.toHomeomorph : C(S, S))) (x : S) : f x = x := by
  obtain ⟨_, _, q, x₀, α, β, hq, hqd, hαβ, hhol⟩ :=
    exists_covering_interior o hb hdisc hann hJ2 hJ
  have : ConnectedSpace ((𝓡∂ 2).interior S) := Manifold.connectedSpace_interior
  have : LocallyPathConnectedSpace ((𝓡∂ 2).interior S) :=
    ChartedSpace.locallyPathConnectedSpace ℂ _
  have : PathConnectedSpace ((𝓡∂ 2).interior S) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨e, he, -⟩ := Manifold.exists_homotopyEquiv_interior (J := 𝓡∂ 2) (F := S)
  let φ : (𝓡∂ 2).interior S ≃ₜ (𝓡∂ 2).interior S :=
    f.toHomeomorph.subtype (mem_interior_iff f.toHomeomorph)
  have hφ : (ContinuousMap.id ((𝓡∂ 2).interior S)).Homotopic
      (φ : C((𝓡∂ 2).interior S, (𝓡∂ 2).interior S)) := by
    have h1 : e.toFun.comp (φ : C((𝓡∂ 2).interior S, (𝓡∂ 2).interior S)) =
        (f.toHomeomorph : C(S, S)).comp e.toFun := by
      ext y
      exact (he _).trans (congrArg f (he y)).symm
    have h2 := (ContinuousMap.Homotopic.refl e.invFun).comp
      (hf.comp (ContinuousMap.Homotopic.refl e.toFun))
    rw [ContinuousMap.id_comp, ← h1, ← ContinuousMap.comp_assoc] at h2
    exact e.left_inv.symm.trans (h2.trans (e.left_inv.comp (.refl _)))
  have key := eq_refl_of_homotopic hq hqd hαβ φ
    (hhol φ f (fun _ => rfl) (f.mdifferentiable (by simp)) hfJ) hφ
  exact congrFun (Continuous.ext_on ((𝓡∂ 2).dense_interior (M := S)) f.continuous continuous_id
    fun y hy => congrArg Subtype.val (key ⟨y, hy⟩)) x

/-- **Finitely many automorphisms** of a compact bordered Riemann surface which is neither a disc
nor an annulus. -/
theorem finite_holomorphic (o : Manifold.Orientation (𝓡∂ 2) S)
    (hb : ((𝓡∂ 2).boundary S).Nonempty) (hdisc : IsEmpty (S ≃ₜ closedBall (0 : ℂ) 1))
    (hann : IsEmpty (S ≃ₜ Circle × unitInterval)) (hJ2 : ∀ x v, J x (J x v) = -v)
    (hJ : ContMDiff (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2))) ∞ fun x => TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2)) (E := fun x : S => TangentSpace (𝓡∂ 2) x →L[ℝ]
          TangentSpace (𝓡∂ 2) x) x (J x)) :
    {f : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S | ∀ x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) f x (J x v) =
      J (f x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x v)}.Finite := by
  obtain ⟨_, _, q, x₀, α, β, hq, hqd, hαβ, hhol⟩ :=
    exists_covering_interior o hb hdisc hann hJ2 hJ
  have : ConnectedSpace ((𝓡∂ 2).interior S) := Manifold.connectedSpace_interior
  have : LocallyPathConnectedSpace ((𝓡∂ 2).interior S) :=
    ChartedSpace.locallyPathConnectedSpace ℂ _
  have : PathConnectedSpace ((𝓡∂ 2).interior S) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨K, hK, hKi, hKf⟩ := exists_core o hb hdisc hann
  have hKc : IsCompact (Subtype.val ⁻¹' K : Set ((𝓡∂ 2).interior S)) :=
    Subtype.isCompact_iff.2 (by rwa [Subtype.image_preimage_coe, inter_eq_right.2 hKi])
  refine Finite.of_injOn (f := fun f : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S =>
    f.toHomeomorph.subtype (mem_interior_iff f.toHomeomorph)) (fun f hf => ?_) (fun f _ g _ h => ?_)
    (finite_automorphisms hq hqd hαβ hKc)
  · obtain ⟨x, hx, hfx⟩ := hKf f.toHomeomorph
    exact ⟨hhol _ f (fun _ => rfl) (f.mdifferentiable (by simp)) hf, ⟨x, hKi hx⟩, hx, hfx⟩
  · refine Diffeomorph.ext fun x => congrFun (Continuous.ext_on ((𝓡∂ 2).dense_interior (M := S))
      f.continuous g.continuous fun y hy => ?_) x
    exact congrArg Subtype.val (DFunLike.congr_fun h (⟨y, hy⟩ : (𝓡∂ 2).interior S))

end StatementNotions.OpenModuli

end
