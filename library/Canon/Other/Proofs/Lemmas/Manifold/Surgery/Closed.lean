import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.SphereComplementConnected
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DehnFilling
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Unique

/-!
# The result of surgery is a closed connected manifold

A manifold with a surgery gluing on a link is Hausdorff, compact and connected, though none of
this is asked of it.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Metric

namespace Canon.Link.IsSurgeryGluing

open IsOpenTubeFamily

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {L : Link} {o : ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- The result of surgery is Hausdorff. -/
theorem t2Space (g : L.IsSurgeryGluing o τ ψ σ) : T2Space M := by
  have hcl : IsClosed L.sphereImage := by
    have : L.sphereImage = ⋃ i, range fun a : Circle => sphereTube τ i (a, 0) := by
      ext q
      simp [g.tubes.mem_sphereImage_iff]
    rw [this]
    exact (isCompact_iUnion fun i => isCompact_range
      ((isOpenEmbedding_sphereTube g.tubes i).continuous.comp (by fun_prop))).isClosed
  have hψ : ∀ W, IsOpen W → W ⊆ L.sphereImageᶜ → IsOpen (ψ '' W) := fun W hW hsub =>
    isOpen_iff_mem_nhds.2 fun x ⟨q, hq, hqx⟩ => by
      subst hqx
      obtain ⟨Φ, hqΦ, hΦ⟩ := g.exterior_localDiffeomorph q (hsub hq)
      refine Filter.mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        (hW.inter Φ.open_source) inter_subset_right).mem_nhds ⟨q, ⟨hq, hqΦ⟩, (hΦ hqΦ).symm⟩) ?_
      rintro _ ⟨y, ⟨hy, hyΦ⟩, rfl⟩
      exact ⟨y, hy, hΦ hyΦ⟩
  have hσ : ∀ i, IsOpenMap (onSolidTorus (σ i)) := fun i U hU => by
    have : onSolidTorus (σ i) '' U = σ i '' (tubeCover ⁻¹' U) := by
      rw [← surjective_tubeCover.image_preimage U, image_image,
        surjective_tubeCover.image_preimage]
      exact image_congr fun p _ => onSolidTorus_tubeCover (g.solid_periodic i) p
    rw [this]
    exact (IsLocalDiffeomorph.isLocalHomeomorph
      (fun p => g.solid_localDiffeomorph i p)).isOpenMap _
      (hU.preimage (by unfold tubeCover; fun_prop))
  have hcore : ∀ i a q, q ∉ L.sphereImage → ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧
      onSolidTorus (σ i) (a, 0) ∈ U ∧ ψ q ∈ V ∧ Disjoint U V := fun i a q hq => by
    obtain ⟨ε, hε, hεq⟩ : ∃ ε : ℝ, 0 < ε ∧
        q ∉ sphereTube τ i '' (univ ×ˢ closedBall 0 ε) := by
      by_cases h : ∃ p, sphereTube τ i p = q
      · obtain ⟨⟨b, z⟩, rfl⟩ := h
        have hz : z ≠ 0 := fun h0 => hq (g.tubes.mem_sphereImage_iff.2 ⟨i, b, by rw [h0]⟩)
        refine ⟨‖z‖ / 2, by positivity, fun ⟨p, hp, e⟩ => ?_⟩
        obtain ⟨-, rfl⟩ := g.tubes.sphereTube_eq e
        have := norm_pos_iff.2 hz
        linarith [mem_closedBall_zero_iff.1 hp.2]
      · exact ⟨1, one_pos, fun ⟨p, _, e⟩ => h ⟨p, e⟩⟩
    have hK : IsClosed (sphereTube τ i '' (univ ×ˢ closedBall 0 ε)) :=
      ((isCompact_univ.prod (isCompact_closedBall _ _)).image
        (isOpenEmbedding_sphereTube g.tubes i).continuous).isClosed
    refine ⟨_, _, hσ i _ (isOpen_univ.prod (isOpen_ball (x := (0 : ℂ)) (ε := ε))),
      hψ _ (hcl.isOpen_compl.inter hK.isOpen_compl) inter_subset_left,
      ⟨_, ⟨mem_univ _, mem_ball_self hε⟩, rfl⟩, ⟨q, ⟨hq, hεq⟩, rfl⟩, ?_⟩
    refine disjoint_left.2 ?_
    rintro _ ⟨⟨a', z'⟩, ⟨-, hz'⟩, rfl⟩ ⟨q', ⟨hq', hqK⟩, e⟩
    by_cases h0 : z' = 0
    · subst h0
      exact g.core_notMem i _ ⟨q', hq', e⟩
    · obtain ⟨r, b, hr, rfl⟩ := exists_polar h0
      rw [g.onSolidTorus_eq i a' b hr] at e
      refine hqK ⟨(b, r * a'), ⟨mem_univ _, ?_⟩,
        (g.exterior_injective hq' (g.tubes.sphereTube_notMem
          (by simp [hr.ne', Circle.coe_ne_zero])) e).symm⟩
      have : r < ε := by
        simpa [abs_of_pos hr, Circle.norm_coe] using mem_ball_zero_iff.1 hz'
      simpa [abs_of_pos hr, Circle.norm_coe] using this.le
  have hmem : ∀ x, (∃ q, q ∉ L.sphereImage ∧ ψ q = x) ∨ ∃ i a, onSolidTorus (σ i) (a, 0) = x := by
    intro x
    rcases g.cover x with ⟨q, hq, h⟩ | ⟨i, t, h⟩
    · exact .inl ⟨q, hq, h⟩
    · exact .inr ⟨i, (tubeCover (t, 0)).1,
        (onSolidTorus_tubeCover (g.solid_periodic i) (t, 0)).trans h⟩
  refine ⟨fun x y hxy => ?_⟩
  rcases hmem x with ⟨q, hq, rfl⟩ | ⟨i, a, rfl⟩ <;>
    rcases hmem y with ⟨q', hq', rfl⟩ | ⟨j, a', rfl⟩
  · obtain ⟨U, V, hU, hV, hqU, hqV, hUV⟩ := t2_separation fun e => hxy (congrArg ψ e)
    refine ⟨_, _, hψ _ (hU.inter hcl.isOpen_compl) inter_subset_right,
      hψ _ (hV.inter hcl.isOpen_compl) inter_subset_right, ⟨q, ⟨hqU, hq⟩, rfl⟩,
      ⟨q', ⟨hqV, hq'⟩, rfl⟩, ?_⟩
    refine disjoint_left.2 ?_
    rintro _ ⟨p, ⟨hp, hpc⟩, rfl⟩ ⟨p', ⟨hp', hpc'⟩, e⟩
    exact disjoint_left.1 hUV hp (g.exterior_injective hpc' hpc e ▸ hp')
  · obtain ⟨U, V, hU, hV, hqU, hqV, hUV⟩ := hcore j a' q hq
    exact ⟨V, U, hV, hU, hqV, hqU, hUV.symm⟩
  · exact hcore i a q' hq'
  · by_cases hij : i = j
    · subst hij
      obtain ⟨U, V, hU, hV, haU, haV, hUV⟩ :=
        t2_separation (x := (a, (0 : ℂ))) (y := (a', (0 : ℂ))) fun e => hxy (by rw [e])
      refine ⟨_, _, hσ i U hU, hσ i V hV, ⟨_, haU, rfl⟩, ⟨_, haV, rfl⟩, ?_⟩
      exact disjoint_image_of_injective (fun p p' e => Prod.ext
        (g.onSolidTorus_injective (z := p.2) (z' := p'.2) e).2.1
        (g.onSolidTorus_injective (z := p.2) (z' := p'.2) e).2.2) hUV
    · refine ⟨_, _, (hσ i).isOpen_range, (hσ j).isOpen_range, ⟨_, rfl⟩, ⟨_, rfl⟩, ?_⟩
      exact disjoint_left.2 fun _ ⟨p, hp⟩ ⟨p', hp'⟩ =>
        hij (g.onSolidTorus_injective (z := p.2) (z' := p'.2) (hp.trans hp'.symm)).1

/-- The result of surgery is compact. -/
theorem compactSpace (g : L.IsSurgeryGluing o τ ψ σ) : CompactSpace M := by
  have := g.t2Space
  obtain ⟨hT, j, f, hf⟩ := g.isLinkSurgery
  have hc : IsCompact (tubeExterior (closedTube τ)) := by
    refine IsClosed.isCompact ?_
    refine (isOpen_iUnion fun i => ?_).isClosed_compl
    have : closedTube τ i '' SolidTorus.openPart = sphereTube τ i '' (univ ×ˢ ball 0 1) := by
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨_, ⟨mem_univ _, mem_ball_zero_iff.2 (show ‖(p.2 : ℂ)‖ < 1 from hp)⟩, rfl⟩
      · rintro ⟨p, ⟨-, hp⟩, rfl⟩
        exact ⟨(p.1, ⟨p.2, ball_subset_closedBall hp⟩), (mem_ball_zero_iff.1 hp : ‖p.2‖ < 1), rfl⟩
    rw [this]
    exact (isOpenEmbedding_sphereTube g.tubes i).isOpenMap _ (isOpen_univ.prod isOpen_ball)
  have := isCompact_iff_compactSpace.1 hc
  exact ⟨hf.union_eq_univ ▸ IsCompact.union (isCompact_range hf.isClosedEmbedding.continuous)
    (isCompact_iUnion fun i => isCompact_range (hf.isClosedEmbedding_solidTorus i).continuous)⟩

/-- The result of surgery is connected. -/
theorem connectedSpace (g : L.IsSurgeryGluing o τ ψ σ) : ConnectedSpace M := by
  have hc : ContinuousOn ψ L.sphereImageᶜ := fun q hq =>
    (g.exterior_localDiffeomorph q hq).contMDiffAt.continuousAt.continuousWithinAt
  have hU : IsConnected L.sphereImageᶜ := by
    have := L.pathConnectedSpace_compl_sphereImage
    exact isConnected_iff_connectedSpace.2 inferInstance
  have hd : Dense (ψ '' L.sphereImageᶜ) := by
    refine g.dense_image.mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, fun ⟨y, hy, e⟩ => hx (toSphereThree_injective e ▸ hy), rfl⟩
  exact connectedSpace_iff_univ.2 (hd.closure_eq ▸ (hU.image ψ hc).closure)

end Canon.Link.IsSurgeryGluing
