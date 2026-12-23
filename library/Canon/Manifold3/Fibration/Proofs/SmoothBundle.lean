/-
A bundle over the circle with surface fibres is homotopic to a smooth surface bundle.
-/
import Canon.Lemmas.CircleFibration.MappingTorus
import Canon.Lemmas.Manifold.HalfSpaceProdReal
import Canon.Lemmas.Manifold3.MappingTorus.Smooth
import Canon.Lemmas.Topology.MappingTorus.Isotopy
import Canon.Manifold3.SmoothSurfaceBundle
import Canon.Manifold3.ThurstonNorm.Proofs.SmoothBundle
import Canon.Manifold3.ThurstonNorm.Proofs.SmoothUpgrade
import Canon.Manifold3.ThurstonNorm.Proofs.SurfaceIsotopy

/-!
# Smoothing bundles over the circle

A bundle over the circle is the mapping torus of the first return to a component of its fibre.
When that component is homeomorphic to a smooth surface, orientable or not, the first return is
isotopic to a diffeomorphism, whose mapping torus is a smooth manifold homeomorphic to the given
one by a map that keeps the heights, so carrying the bundle to a multiple of the smooth
projection up to homotopy.  A diffeomorphism homotopic to that homeomorphism pulls the smooth
bundle back.

Route: homeomorphisms of surfaces and of three-manifolds with boundary are moved to
diffeomorphisms by isotopies and homotopies; no uniqueness of smooth structures is cited.

## Main result

* `Manifold3.exists_isSmoothSurfaceBundle_homotopic`
* `Manifold3.exists_isSmoothSurfaceBundle_isConnected_fiber`: the case of a connected fibre.
-/

open Set Filter Bundle Topology
open scoped Manifold ContDiff Real

namespace Manifold3

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
  {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- **Smoothing a bundle over the circle.**  A locally trivial map to the circle, a component of
whose fibre is homeomorphic to a smooth compact surface `S`, is homotopic to a smooth surface
bundle; if the fibre is connected, every fibre of the smooth bundle is homeomorphic to `S`. -/
theorem exists_isSmoothSurfaceBundle_homotopic (f : C(N, Circle))
    (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet) (x₀ : N)
    (θ : ↥(connectedComponent (⟨x₀, rfl⟩ : ↥(f ⁻¹' {f x₀}))) ≃ₜ S) :
    ∃ p : C(N, Circle), IsSmoothSurfaceBundle p ∧ p.Homotopic f ∧
      (IsPreconnected (f ⁻¹' {f x₀}) → ∀ b, Nonempty (S ≃ₜ ↥(p ⁻¹' {b}))) := by
  have : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) N
  obtain ⟨U, h, hU⟩ := Topology.CircleBundle.exists_isUnwrapping f hf x₀
  obtain ⟨T, hT⟩ := hf (f x₀)
  have : LocallyConnectedSpace ↥(f ⁻¹' {f x₀}) := T.locallyConnectedSpace_fiber hT
  have : CompactSpace ↥(f ⁻¹' {f x₀}) :=
    isCompact_iff_compactSpace.1 (isClosed_singleton.preimage f.continuous).isCompact
  let y₀ : ↥(f ⁻¹' {f x₀}) := ⟨x₀, rfl⟩
  have : Nonempty S := ⟨θ ⟨y₀, mem_connectedComponent⟩⟩
  obtain ⟨d, hd, hret⟩ := h.exists_ne_zero_forall_zpow_apply_mem_connectedComponent_iff_dvd y₀
  obtain ⟨ψ, -, hψ⟩ := hU.isPresentation.exists_isPresentation_firstReturn
    isOpen_connectedComponent hd hret
    (hU.isPresentation.exists_zpow_apply_mem_connectedComponent y₀)
  -- the smooth mapping torus of a diffeomorphism isotopic to the first return
  have hq := hψ.conj_homeomorph θ
  obtain ⟨Φ, hΦ⟩ := Manifold.exists_diffeomorph_isotopicB ((θ.symm.trans ψ).trans θ)
  obtain ⟨e, he⟩ :=
    hq.exists_homeomorph_of_isotopicB (MappingTorusB.isPresentation_mk Φ.toHomeomorph) hΦ
  let P := Manifold.HalfSpaceProdRealOverHalfSpace (k := 2) (n := 3) finSumFinEquiv rfl
    (MappingTorusB Φ.toHomeomorph)
  let D : MappingTorusB Φ.toHomeomorph ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), 𝓡∂ 3⟯ P :=
    Manifold.HalfSpaceProdRealOverHalfSpace.diffeomorph finSumFinEquiv rfl _ ∞
  have : IsManifold ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (MappingTorusB Φ.toHomeomorph) :=
    MappingTorusB.instIsManifold Φ
  have : IsManifold (𝓡∂ 3) ∞ P :=
    Manifold.HalfSpaceProdRealOverHalfSpace.instIsManifold finSumFinEquiv rfl _
  have : T2Space P := D.toHomeomorph.t2Space
  have : CompactSpace P := D.toHomeomorph.compactSpace
  let G : C(P, Circle) := ⟨fun y => MappingTorusB.proj Φ.toHomeomorph (D.symm y) ^ d,
    ((MappingTorusB.proj Φ.toHomeomorph).continuous.comp D.symm.continuous).zpow d⟩
  have hexp : ∀ t : ℝ, Circle.exp (2 * π * t) ^ d = Circle.exp (2 * π * ((d : ℝ) * t)) := fun t =>
      by
    rw [← Circle.exp_zsmul, zsmul_eq_mul, mul_left_comm]
  have hG : ∀ a, G (D (MappingTorusB.mk Φ.toHomeomorph a)) =
      Circle.exp (2 * π * ((d : ℝ) * a.2)) := fun a => by
    show MappingTorusB.proj _ (D.symm (D _)) ^ d = _
    rw [D.symm_apply_apply, ← hexp]
    rfl
  have hbundle := MappingTorusB.exists_smooth_trivialization
    ((MappingTorusB.isPresentation_mk Φ.toHomeomorph).homeomorph_comp D.toHomeomorph)
    (fun a => (MappingTorusB.isLocalDiffeomorph_mk Φ a).comp (K := 𝓡∂ 3) (P := P)
      (D.isLocalDiffeomorph _)) hd hG
  -- transport to the given manifold
  obtain ⟨δ, hδ⟩ := exists_diffeomorph_homotopic (e.trans D.toHomeomorph)
  let F : C(N, Circle) := G.comp (δ.toHomeomorph : C(N, P))
  refine ⟨F, fun b => ?_, ?_, fun hconn b => ?_⟩
  · obtain ⟨Y, tY, cY, mY, t, hb, ht, ht'⟩ := hbundle b
    let t' : Trivialization Y F :=
      { toOpenPartialHomeomorph :=
          δ.toHomeomorph.transOpenPartialHomeomorph t.toOpenPartialHomeomorph
        baseSet := t.baseSet
        open_baseSet := t.open_baseSet
        source_eq := by
          show δ ⁻¹' t.source = _
          rw [t.source_eq]
          rfl
        target_eq := t.target_eq
        proj_toFun := fun x hx => t.proj_toFun (δ x) hx }
    exact ⟨Y, tY, cY, mY, t', hb, ht.comp δ.contMDiff.contMDiffOn fun x hx => hx,
      δ.symm.contMDiff.comp_contMDiffOn ht'⟩
  · have hFe : F.Homotopic (G.comp ((e.trans D.toHomeomorph : N ≃ₜ P) : C(N, P))) :=
      (ContinuousMap.Homotopic.refl G).comp hδ.symm
    refine hFe.trans ⟨{
      toFun := fun a => G (D (e a.2)) * Circle.exp ((a.1 : ℝ) * Complex.arg (f x₀ : ℂ))
      continuous_toFun := by fun_prop
      map_zero_left := fun m => by simp
      map_one_left := fun m => ?_ }⟩
    obtain ⟨x, t, ht, rfl⟩ := hq.exists_mem_Icc m
    obtain ⟨y, hy⟩ := he x t ht
    set z := U.symm (Complex.arg (f x₀ : ℂ) + 2 * π * ((d : ℝ) * t), ((θ.symm x : _) : ↥(f ⁻¹' {f
        x₀})))
    have h1 : f z.1.1 = Circle.exp z.1.2 := z.2
    have h2 : z.1.2 = Complex.arg (f x₀ : ℂ) + 2 * π * ((d : ℝ) * t) := by
      rw [← hU.fst_apply, U.apply_symm_apply]
    show G (D (e _)) * Circle.exp ((1 : ℝ) * _) = f z.1.1
    rw [hy, hG, h1, h2, Circle.exp_add, one_mul, mul_comm]
  · have huniv : connectedComponent y₀ = univ :=
      eq_univ_of_univ_subset ((Subtype.preconnectedSpace hconn).isPreconnected_univ
        |>.subset_connectedComponent (mem_univ y₀))
    have hd1 : d = 1 ∨ d = -1 := Int.isUnit_iff.1 (isUnit_of_dvd_one
      ((hret 1 y₀ mem_connectedComponent).1 (huniv ▸ mem_univ _)))
    let pr : P → Circle := fun y => MappingTorusB.proj Φ.toHomeomorph (D.symm y)
    have hP := (MappingTorusB.isPresentation_mk Φ.toHomeomorph).homeomorph_comp D.toHomeomorph
    have hpr : ∀ a, pr (D (MappingTorusB.mk Φ.toHomeomorph a)) = Circle.exp (2 * π * a.2) :=
      fun a => by show MappingTorusB.proj _ (D.symm (D _)) = _; rw [D.symm_apply_apply]; rfl
    obtain ⟨s, hs⟩ := Circle.exp_surjective (b ^ d)
    have hfib : F ⁻¹' {b} = δ ⁻¹' range fun x => D (MappingTorusB.mk Φ.toHomeomorph
        (x, s / (2 * π))) := by
      refine Eq.trans ?_ (congrArg (δ ⁻¹' ·) (hP.preimage_singleton_exp hpr (s / (2 * π))))
      ext m
      show pr (δ m) ^ d = b ↔ pr (δ m) = Circle.exp _
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hs]
      rcases hd1 with rfl | rfl <;> simp [inv_eq_iff_eq_inv]
    exact ⟨(((hP.isEmbedding_slice (s / (2 * π))).toHomeomorph.trans
      (δ.symm.toHomeomorph.image _)).trans (Homeomorph.setCongr (by
        rw [hfib]
        exact δ.toHomeomorph.symm.toEquiv.image_eq_preimage_symm _)))⟩

/-- A locally trivial map to the circle whose fibres are homeomorphic to a connected compact smooth
surface is homotopic to a smooth surface bundle with connected fibres. -/
theorem exists_isSmoothSurfaceBundle_isConnected_fiber [ConnectedSpace S] (f : C(N, Circle))
    (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet)
    (hS : ∀ b, Nonempty (S ≃ₜ ↥(f ⁻¹' {b}))) :
    ∃ p : C(N, Circle), IsSmoothSurfaceBundle p ∧ p.Homotopic f ∧
      ∀ b, IsConnected (p ⁻¹' {b}) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty N)
  obtain ⟨ε⟩ := hS (f x₀)
  have : ConnectedSpace ↥(f ⁻¹' {f x₀}) := ε.surjective.connectedSpace ε.continuous
  obtain ⟨p, hp, hpf, hfib⟩ := exists_isSmoothSurfaceBundle_homotopic f hf x₀
    (((Homeomorph.setCongr (PreconnectedSpace.connectedComponent_eq_univ _)).trans
      (Homeomorph.Set.univ _)).trans ε.symm)
  refine ⟨p, hp, hpf, fun b => isConnected_iff_connectedSpace.2 ?_⟩
  obtain ⟨ι⟩ := hfib
    (isPreconnected_iff_preconnectedSpace.2 inferInstance) b
  exact ι.surjective.connectedSpace ι.continuous

end Manifold3
