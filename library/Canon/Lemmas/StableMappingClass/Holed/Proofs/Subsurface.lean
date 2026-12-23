/-
A subsurface of full genus with one circle.
-/
import Canon.Lemmas.Manifold.InwardPush
import Canon.Lemmas.StableMappingClass.Holed.DiscStraighten
import Canon.Lemmas.StableMappingClass.Holed.Proofs.FillingExistence
import Canon.Lemmas.StableMappingClass.Holed.Proofs.MarkingExistence

/-!
# Subsurfaces with one circle

A bordered surface of genus `h` contains, away from its boundary, a surface of genus `h` with one
circle.

Route: for one circle push the surface into its interior; otherwise take one in the surface with
a hole filled and move the disc off it.

## Main results

* `StableMappingClass.exists_interior_subsurface`.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

/-- A compact surface is carried into its interior by an orientation-preserving embedding. -/
theorem exists_embedding_interior {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S]
    (o : Manifold.Orientation (𝓡∂ 2) S) :
    ∃ A : S → S, IsClosedEmbedding A ∧ ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ A ∧ o.Preserves o A ∧
      Disjoint (range A) ((𝓡∂ 2).boundary S) := by
  have : IsManifold (𝓡∂ 2) 1 S := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨φ, hφ, hφ0, hφi, hφint⟩ :=
    Manifold.exists_inward_push (I := 𝓡∂ 2) (M := S) isCompact_univ
  have hA : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (φ 1) := hφ.comp (contMDiff_const.prodMk contMDiff_id)
  have key : ∀ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      Injective L → Bijective L := fun L hL =>
    ⟨hL, LinearMap.surjective_of_injective (f := L.toLinearMap) hL⟩
  refine ⟨φ 1, hA.continuous.isClosedEmbedding (hφi 1).1, hA,
    Manifold.Orientation.preserves_of_family o hφ
      (fun t p => key _ ((hφi t).2.1 p))
      (by rw [show φ 0 = id from funext hφ0]; exact Manifold.Orientation.Preserves.id o) 1, ?_⟩
  rw [disjoint_left]
  rintro _ ⟨x, rfl⟩ hb
  exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 hb
    (hφint 1 one_pos x (mem_univ x))

namespace DiscFilling

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S'] {o' : Manifold.Orientation (𝓡∂ 2) S'} (Φ : DiscFilling o o')
  [T2Space S] [CompactSpace S] [T2Space S'] [CompactSpace S'] [PreconnectedSpace S']

omit [T2Space S] [CompactSpace S] in
/-- A diffeomorphism takes the closed disc off a closed set missing a boundary point. -/
theorem exists_moved_disc {K : Set S'} (hK : IsClosed K) {b : S'} (hbK : b ∉ K) :
    ∃ D : Surface.diffeoGroup o' (∅ : Set S'), ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ≤ 1 →
      (D : S' ≃ₜ S') (Φ.disc z) ∉ K := by
  obtain ⟨φ, hφ, hφ0, hφi, hφint⟩ :=
    Manifold.exists_inward_push (I := 𝓡∂ 2) (M := S') isCompact_univ
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), φ u b ∉ K :=
    ((hφ.continuous.comp (continuous_id.prodMk continuous_const)).tendsto' 0 b (hφ0 b)).eventually
      (hK.isOpen_compl.mem_nhds hbK)
  obtain ⟨s, hsK, hs⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have : ConnectedSpace S' := { toNonempty := ⟨b⟩ }
  have : LocallyPathConnectedSpace S' :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S'
  have : PathConnectedSpace S' := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let q₀ := PathConnectedSpace.somePath Φ.centre b
  let q₁ : Path Φ.centre (φ s Φ.centre) :=
    { toFun := fun t => φ (s * t) Φ.centre
      continuous_toFun := hφ.continuous.comp
        ((continuous_const.mul continuous_subtype_val).prodMk continuous_const)
      source' := by simp [hφ0]
      target' := by simp }
  let q₂ : Path (φ s Φ.centre) (φ s b) :=
    q₀.map (hφ.continuous.comp (continuous_const.prodMk continuous_id))
  have hq : ∀ t, (𝓡∂ 2).IsInteriorPoint ((q₁.trans q₂) t) := fun t => by
    simp only [Path.trans_apply]
    split_ifs
    · exact (hφi _).2.2 _ Φ.isInteriorPoint_centre
    · exact hφint s hs _ (mem_univ _)
  obtain ⟨L, p, hL, -, -, hp, -⟩ := Surface.exists_isotopy_tracking o' (q₁.trans q₂) hq
  have hL1 : L 1 Φ.centre = φ s b := by
    have := hp 1
    rw [p.target] at this
    exact this.symm
  obtain ⟨ρ, hρ, hρK⟩ := Metric.isOpen_iff.1
    (hK.isOpen_compl.preimage ((L 1).continuous.comp Φ.contMDiff_disc.continuous)) 0
    (show L 1 Φ.centre ∈ Kᶜ by rw [hL1]; exact hsK)
  have hr : 0 < min 1 (ρ / 2) := lt_min one_pos (half_pos hρ)
  obtain ⟨Θ, hΘ, hΘr⟩ := exists_supportedFamily_smul (E := EuclideanSpace ℝ (Fin 2)) hr
    (min_le_left _ _) one_lt_two
  obtain ⟨Q, -, -, hQd, -⟩ := Φ.exists_isotopy_implant hΘ
  refine ⟨⟨L 1, hL 1⟩ * Q 1, fun z hz => ?_⟩
  show L 1 ((Q 1 : S' ≃ₜ S') (Φ.disc z)) ∉ K
  rw [hQd, hΘr.self_of_nhdsSet z (mem_closedBall_zero_iff.2 hz)]
  refine hρK (mem_ball_zero_iff.2 ?_)
  rw [norm_smul, Real.norm_of_nonneg hr.le]
  nlinarith [norm_nonneg z, min_le_right (1 : ℝ) (ρ / 2)]

include Φ in
/-- An embedded surface away from the boundary of the filled surface gives one in the surface. -/
theorem exists_embedding_of_filled {S₀ : Type} [TopologicalSpace S₀]
    [ChartedSpace (EuclideanHalfSpace 2) S₀] [IsManifold (𝓡∂ 2) ∞ S₀] [CompactSpace S₀]
    {o₀ : Manifold.Orientation (𝓡∂ 2) S₀} {A : S₀ → S'} (hcl : IsClosedEmbedding A)
    (hes : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ A) (heo : o₀.Preserves o' A)
    (hd : Disjoint (range A) ((𝓡∂ 2).boundary S')) (hne : ((𝓡∂ 2).boundary S').Nonempty) :
    ∃ B : S₀ → S, IsClosedEmbedding B ∧ ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ B ∧ o₀.Preserves o B ∧
      Disjoint (range B) ((𝓡∂ 2).boundary S) := by
  obtain ⟨b, hb⟩ := hne
  obtain ⟨D, hD⟩ := Φ.exists_moved_disc hcl.isClosed_range (disjoint_right.1 hd hb)
  set A' : S₀ → S' := (D : S' ≃ₜ S').symm ∘ A with hA'
  have hDs := Surface.contMDiff_symm_of_mem_diffeoGroup D.2
  have hA's : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ A' := hDs.comp hes
  have hdisc : ∀ x z, ‖z‖ ≤ 1 → A' x ≠ Φ.disc z := fun x z hz h =>
    hD z hz ⟨x, by rw [← h, hA']; exact ((D : S' ≃ₜ S').apply_symm_apply _).symm⟩
  have hmem : ∀ x, A' x ∈ range Φ.map := fun x => by
    rw [Φ.range_map]
    rintro ⟨z, hz, hzx⟩
    exact hdisc x z (mem_ball_zero_iff.1 hz).le hzx.symm
  have := Φ.nonempty
  set B : S₀ → S := invFun Φ.map ∘ A' with hB
  have hBA : Φ.map ∘ B = A' := funext fun x => invFun_eq (hmem x)
  have hBs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ B :=
    (contMDiffOn_invFun Φ.contMDiff_map Φ.injective_map Φ.bijective_mfderiv_map).comp_contMDiff
      hA's hmem
  have hBi : Injective B := fun x y hxy => hcl.injective ((D : S' ≃ₜ S').symm.injective (by
    have := congrArg Φ.map hxy
    rwa [show Φ.map (B x) = A' x from congrFun hBA x,
      show Φ.map (B y) = A' y from congrFun hBA y] at this))
  refine ⟨B, hBs.continuous.isClosedEmbedding hBi, hBs, fun x => ?_, disjoint_left.2 ?_⟩
  · refine Manifold.Orientation.PreservesAt.of_comp_left (Φ.preserves (B x)) ?_
      ((Φ.contMDiff_map _).mdifferentiableAt (by simp)) ((hBs _).mdifferentiableAt (by simp))
    rw [hBA]
    exact ((D⁻¹).2.1.1.2.2 (A x)).comp (heo x) ((hDs _).mdifferentiableAt (by simp))
      ((hes _).mdifferentiableAt (by simp))
  · rintro _ ⟨x, rfl⟩ hbx
    have h : A' x ∈ Φ.map '' (𝓡∂ 2).boundary S := ⟨B x, hbx, congrFun hBA x⟩
    rw [Φ.image_boundary] at h
    rcases h with h | ⟨z, hz, hzx⟩
    · have hfix : (D : S' ≃ₜ S') (A' x) = A' x := D.2.1.2 _ h
      rw [hA', comp_apply, Homeomorph.apply_symm_apply] at hfix
      exact disjoint_left.1 hd (mem_range_self x) (by rw [hfix]; exact h)
    · exact hdisc x z (mem_sphere_zero_iff_norm.1 hz).le hzx.symm

end DiscFilling

/-- **Subsurfaces with one circle.**  A surface of type `(h, p + 1)` contains a surface of type
`(h, 1)` away from its boundary. -/
theorem exists_interior_subsurface {h : ℕ} : ∀ (p : ℕ) {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (_ : Surface.IsOfType S h (p + 1) 0),
    ∃ (S₀ : Type) (_ : TopologicalSpace S₀) (_ : ChartedSpace (EuclideanHalfSpace 2) S₀)
      (_ : IsManifold (𝓡∂ 2) ∞ S₀) (o₀ : Manifold.Orientation (𝓡∂ 2) S₀) (A : S₀ → S),
      Surface.IsOfType S₀ h 1 0 ∧ IsClosedEmbedding A ∧ ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ A ∧
        o₀.Preserves o A ∧ Disjoint (range A) ((𝓡∂ 2).boundary S) := by
  intro p
  induction p with
  | zero =>
    intro S _ _ _ o hS
    have := hS.compactSpace
    have := hS.t2Space
    obtain ⟨A, hA⟩ := exists_embedding_interior o
    exact ⟨S, _, _, inferInstance, o, A, hS, hA⟩
  | succ q ih =>
    intro S _ _ _ o hS
    have := hS.compactSpace
    have := hS.t2Space
    obtain ⟨γ, hγi, -, hγc⟩ := HoledMarking.exists_circles o hS
    obtain ⟨S', iT, iC, iM, o', Φ, hS', -, -⟩ := DiscFilling.exists_filling o (n := q + 1) hS
      (γ 0) (hγi 0) (hγc ▸ subset_iUnion (fun j => range (γ j)) 0)
    have := hS'.compactSpace
    have := hS'.t2Space
    have := hS'.pathConnectedSpace
    obtain ⟨γ', -, -, hγ'⟩ := HoledMarking.exists_circles o' hS'
    obtain ⟨S₀, jT, jC, jM, o₀, A, hS₀, hcl, hes, heo, hd⟩ := ih o' hS'
    have := hS₀.compactSpace
    obtain ⟨B, hB⟩ := Φ.exists_embedding_of_filled hcl hes heo hd
      ⟨γ' 0 1, hγ' ▸ mem_iUnion_of_mem 0 (mem_range_self 1)⟩
    exact ⟨S₀, jT, jC, jM, o₀, B, hS₀, hB⟩

end StableMappingClass
