import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.HalfSpaceModel
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.Smoothing
import Canon.Other.Proofs.Lemmas.Manifold.IntervalBundle.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Isotopy
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralStructure
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Basic

/-!
# Transport to models

An isomorphism of fundamental groups, the homeomorphisms that induce it and their isotopies pass
to homeomorphic models, and a closed Haken manifold has a smooth model with a smooth surface.

## Main results

* `Canon.exists_homeomorph_inducing_of_model`
* `Canon.areIsotopic_of_model`
* `Canon.IsHaken.exists_surfaceModel`
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Canon

variable {M N M' N' X : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace M']
  [TopologicalSpace N'] [TopologicalSpace X] {y : N} {x : M}

/-- A Haken manifold is path connected. -/
theorem IsHaken.pathConnectedSpace (hM : IsHaken M) : PathConnectedSpace M :=
  have := hM.connectedSpace
  have := hM.isIrreducible.1.locallyPathConnectedSpace
  pathConnectedSpace_iff_connectedSpace.2 inferInstance

/-- The inverse of a homeomorphism induces the inverse isomorphism. -/
theorem InducesOnFundamentalGroup.symm {h : N ≃ₜ M}
    {φ : FundamentalGroup N y ≃* FundamentalGroup M x}
    (hφ : InducesOnFundamentalGroup (h : C(N, M)) φ.toMonoidHom) :
    InducesOnFundamentalGroup (h.symm : C(M, N)) φ.symm.toMonoidHom := by
  obtain ⟨q, -⟩ := _root_.id hφ
  let p : Path (h.symm x) y :=
    (q.symm.map h.symm.continuous).cast rfl (h.symm_apply_apply y).symm
  let ψ : FundamentalGroup M x →* FundamentalGroup N y :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom.comp
      (FundamentalGroup.map (h.symm : C(M, N)) x)
  have hψ : InducesOnFundamentalGroup (h.symm : C(M, N)) ψ := ⟨p, fun _ => rfl⟩
  have hid : (h.symm : C(M, N)).comp (h : C(N, M)) = ContinuousMap.id N :=
    ContinuousMap.ext h.symm_apply_apply
  have hψφ := hψ.comp hφ
  rw [hid] at hψφ
  obtain ⟨g, hg⟩ := (InducesOnFundamentalGroup.id y).exists_conj hψφ
  have key : φ.symm.toMonoidHom = (MulAut.conj g⁻¹).toMonoidHom.comp ψ := by
    ext a
    have ha := DFunLike.congr_fun hg (φ.symm a)
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
      MonoidHom.id_apply, MulAut.conj_apply] at ha ⊢
    rw [ha]
    group
  rw [key]
  exact hψ.conj g⁻¹

/-- Homeomorphisms that agree on fundamental groups up to inner automorphisms differ by one that
induces the identity. -/
theorem InducesOnFundamentalGroup.id_of_map {h h' : N ≃ₜ M}
    (hh : InducesOnFundamentalGroup (h : C(N, M)) (FundamentalGroup.map (h' : C(N, M)) y)) :
    InducesOnFundamentalGroup (h.trans h'.symm : C(N, N))
      (MonoidHom.id (FundamentalGroup N y)) := by
  let α := MulEquiv.ofBijective _ (bijective_fundamentalGroup_map_homeomorph h' y)
  have key : α.symm.toMonoidHom.comp (FundamentalGroup.map (h' : C(N, M)) y) = MonoidHom.id _ :=
    MonoidHom.ext α.symm_apply_apply
  have H := (InducesOnFundamentalGroup.symm (φ := α) (.of_map _ y)).comp hh
  rw [key] at H
  exact H

/-- A homeomorphism that induces the identity still does so in a model. -/
theorem InducesOnFundamentalGroup.id_conj (e : N ≃ₜ X) {f : N ≃ₜ N}
    (hf : InducesOnFundamentalGroup (f : C(N, N)) (MonoidHom.id (FundamentalGroup N y))) :
    InducesOnFundamentalGroup ((e.symm.trans f).trans e : C(X, X))
      (MonoidHom.id (FundamentalGroup X (e y))) := by
  let α := MulEquiv.ofBijective _ (bijective_fundamentalGroup_map_homeomorph e y)
  have key : (FundamentalGroup.map (e : C(N, X)) y).comp
      ((MonoidHom.id _).comp α.symm.toMonoidHom) = MonoidHom.id _ :=
    MonoidHom.ext α.apply_symm_apply
  have H := (InducesOnFundamentalGroup.of_map (e : C(N, X)) y).comp
    (hf.comp (InducesOnFundamentalGroup.symm (φ := α) (.of_map _ y)))
  rw [key] at H
  exact H

/-- An isomorphism that preserves peripheral structures is induced by a homeomorphism when those
of models are. -/
theorem exists_homeomorph_inducing_of_model {φ : FundamentalGroup N y ≃* FundamentalGroup M x}
    (hφ : PreservesPeripheralStructure φ) (eN : N ≃ₜ N') (eM : M ≃ₜ M')
    (hmodel : ∀ φ' : FundamentalGroup N' (eN y) ≃* FundamentalGroup M' (eM x),
      PreservesPeripheralStructure φ' →
        ∃ H : N' ≃ₜ M', InducesOnFundamentalGroup (H : C(N', M')) φ'.toMonoidHom) :
    ∃ h : N ≃ₜ M, InducesOnFundamentalGroup (h : C(N, M)) φ.toMonoidHom := by
  let α := MulEquiv.ofBijective _ (bijective_fundamentalGroup_map_homeomorph eN y)
  let β := MulEquiv.ofBijective _ (bijective_fundamentalGroup_map_homeomorph eM x)
  obtain ⟨H, hH⟩ := hmodel ((α.symm.trans φ).trans β)
    (((PreservesPeripheralStructure.of_homeomorph eN (φ := α) (.of_map _ y)).symm.trans hφ).trans
      (.of_homeomorph eM (φ := β) (.of_map _ x)))
  refine ⟨(eN.trans H).trans eM.symm, ?_⟩
  have key : (β.symm.toMonoidHom.comp ((α.symm.trans φ).trans β).toMonoidHom).comp
      (FundamentalGroup.map (eN : C(N, N')) y) = φ.toMonoidHom :=
    MonoidHom.ext fun a => (β.symm_apply_apply _).trans (congrArg φ (α.symm_apply_apply a))
  have h' := ((InducesOnFundamentalGroup.symm (φ := β) (.of_map _ x)).comp hH).comp
    (InducesOnFundamentalGroup.of_map (eN : C(N, N')) y)
  rw [key] at h'
  exact h'

/-- Homeomorphisms that agree on fundamental groups up to inner automorphisms are isotopic when
homeomorphisms of a model that induce the identity are isotopic to it. -/
theorem areIsotopic_of_model {h h' : N ≃ₜ M}
    (hh : InducesOnFundamentalGroup (h : C(N, M)) (FundamentalGroup.map (h' : C(N, M)) y))
    (e : N ≃ₜ X) (hX : ∀ f : X ≃ₜ X,
      InducesOnFundamentalGroup (f : C(X, X)) (MonoidHom.id (FundamentalGroup X (e y))) →
        AreIsotopic (Homeomorph.refl X) f) :
    AreIsotopic h h' := by
  have H := (((AreIsotopic.refl e).trans_congr (hX _ (hh.id_of_map.id_conj e))).trans_congr
    (AreIsotopic.refl e.symm)).trans_congr (AreIsotopic.refl h')
  convert H.symm using 1 <;> ext a <;> simp

/-- A homeomorphism carries the boundary onto the set that it matches with the boundary. -/
theorem manifoldBoundary_eq_of_homeomorph {n : ℕ} [NeZero n] (e : M ≃ₜ X) {p : X → Prop}
    (he : ∀ a, p (e a) ↔ a ∈ manifoldBoundary n M) : manifoldBoundary n X = {z | p z} := by
  rw [← image_manifoldBoundary e]
  ext z
  obtain ⟨a, rfl⟩ := e.surjective z
  rw [e.injective.mem_set_image, mem_ofPred, he]

/-- A closed Haken manifold has a closed oriented smooth model in which spheres bound balls, with
a connected smooth two-sided π₁-injective surface that is no sphere. -/
theorem IsHaken.exists_surfaceModel (hM : IsHaken M) (hb : manifoldBoundary 3 M = ∅) :
    ∃ N : ClosedOrientedManifold 3, ConnectedSpace N.carrier ∧ Nonempty (M ≃ₜ N.carrier) ∧
      Chartwise.SpheresBoundBalls (univ : Set N.carrier) ∧
      letI := spaceHalfCharts N.carrier
      haveI := isManifold_spaceHalfCharts N.carrier
      ∃ S : Set N.carrier, IsSmoothTwoSidedSurface S ∧ IsConnected S ∧ IsPi1Injective S ∧
        IsEmpty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨N, S, c, hNc, hψ, hNb, hSc, hS, hcd, hci, hinj⟩ := hM.exists_smoothModel hb
  have hemb : IsEmbedding fun p : S.carrier => c (p, 0) :=
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hcd.contMDiff.continuous hci
      hcd.isOpenMap).isEmbedding.comp (isEmbedding_prodMkLeft 0)
  exact ⟨N, hNc, hψ, hNb, _, isSmoothTwoSidedSurface_range_collar hcd hci,
    isConnected_range hemb.continuous, hinj,
    ⟨fun χ => hS.false (hemb.toHomeomorph.trans χ)⟩⟩

end Canon

end
