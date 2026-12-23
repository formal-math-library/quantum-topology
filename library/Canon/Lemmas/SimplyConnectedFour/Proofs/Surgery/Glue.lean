import Canon.Bordism.Ends
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.Bordism.StableInvariance.Puncture
import Canon.Lemmas.SimplyConnectedFour.Proofs.Surgery.Dual
import Canon.Lemmas.SimplyConnectedFour.Proofs.Surgery.Smooth
import Mathlib.Geometry.Manifold.Metrizable

/-!
# Surgeries of a bordism on dual families, relative to the ends

Let `X` and `Y` be simultaneous surgeries of one bordism `M`, and let a homeomorphism of `M`,
fixed outside a closed set in the interior, carry the spheres of the second surgery to a family
dual to the spheres of the first.  Then `X` and `Y` are homeomorphic by a map fixing the ends
which is a positive diffeomorphism near some point.

## Main results

* `TopManifold.SphereSurgery.exists_homeomorph_of_dual_systems`: the homeomorphism.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (CircleModel SphereModel)
open SimplyConnectedFour (IsSurgerySystem IsSphereTubeIn IsCircleTubeIn circleCores)
open scoped Manifold ContDiff

noncomputable section

namespace TopManifold.SphereSurgery

/-- The complement of finitely many cores of topological sphere tubes is dense. -/
theorem dense_compl_spheres {ι M : Type*} [Finite ι] [TopologicalSpace M] [T2Space M]
    [CompactSpace M] {F : ι → SphereModel → M} (hF : ∀ i, IsOpenEmbedding (F i)) :
    Dense (spheres F)ᶜ := by
  have hcore : {q : SphereModel | q.2 = 0} = univ ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext q; simp
  have hcl : ∀ i, IsClosed (F i '' {q | q.2 = 0}) := fun i => by
    rw [hcore]
    exact ((isCompact_univ.prod isCompact_singleton).image (hF i).continuous).isClosed
  rw [spheres, compl_iUnion]
  refine dense_iInter_of_isOpen (fun i => (hcl i).isOpen_compl) fun i => ?_
  rw [← interior_eq_empty_iff_dense_compl, eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨⟨s, v⟩, -, rfl⟩ := interior_subset hy
  have h1 : (s, v) ∈ interior (F i ⁻¹' (F i '' {q | q.2 = 0})) :=
    preimage_interior_subset_interior_preimage (hF i).continuous hy
  rw [(hF i).injective.preimage_image, hcore, interior_prod_eq, interior_univ,
    interior_singleton] at h1
  exact notMem_empty _ h1.2

variable {A B : BordismB.ClosedOrientedManifold 3} {X Y W : BordismB A B}

/-- A sphere tube of a bordism misses its boundary. -/
theorem notMem_boundary_of_isSphereTubeIn {F : SphereModel → W.carrier} (hF : IsSphereTubeIn W F)
    (q : SphereModel) : F q ∉ (𝓡∂ 4).boundary W.carrier := fun hb =>
  ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1
    (((hF.isLocalDiffeomorph q).isInteriorPoint_iff (by simp)).1
      BoundarylessManifold.isInteriorPoint) hb

/-- A circle tube of a bordism misses its boundary. -/
theorem notMem_boundary_of_isCircleTubeIn {T : CircleModel → W.carrier} (hT : IsCircleTubeIn W T)
    (p : CircleModel) : T p ∉ (𝓡∂ 4).boundary W.carrier := fun hb =>
  ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1
    (((hT.isLocalDiffeomorph p).isInteriorPoint_iff (by simp)).1
      BoundarylessManifold.isInteriorPoint) hb

/-- **Surgeries on dual families, relative to the ends.**  The homeomorphism `ψ` is fixed outside
the closed set `C`, which misses the ends and is not everything. -/
theorem exists_homeomorph_of_dual_systems {n : ℕ} {U : Fin n → CircleModel → X.carrier}
    {G : Fin n → SphereModel → W.carrier} {K : X.carrier → W.carrier}
    (hX : IsSurgerySystem X W U G K) {U' : Fin n → CircleModel → Y.carrier}
    {G' : Fin n → SphereModel → W.carrier} {K' : Y.carrier → W.carrier}
    (hY : IsSurgerySystem Y W U' G' K') (ψ : W.carrier ≃ₜ W.carrier) {C : Set W.carrier}
    (hC : IsClosed C) (hψ : EqOn ψ id Cᶜ) (hCin : ∀ a, W.inEnd a ∉ C)
    (hCout : ∀ b, W.outEnd b ∉ C) (hCne : C ≠ univ)
    (hcross : ∀ i, CrossesOnce (G i) (ψ ∘ G' i)) (hcross' : ∀ i, CrossesOnce (ψ ∘ G' i) (G i))
    (hoff : Pairwise fun i j =>
      Disjoint (G i '' {q | q.2 = 0}) (ψ ∘ G' j '' {q | q.2 = 0})) :
    ∃ f : X.carrier ≃ₜ Y.carrier, (∀ a, f (X.inEnd a) = Y.inEnd a) ∧
      (∀ b, f (X.outEnd b) = Y.outEnd b) ∧
      ∃ x, MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) f x ∧
        X.orientation.PreservesAt Y.orientation f x := by
  have hEX := isExchange_of_isSurgerySystem hX
  have hEY := (isExchange_of_isSurgerySystem hY).trans_homeomorph ψ
  have : TopologicalSpace.MetrizableSpace X.carrier := Manifold.metrizableSpace (𝓡∂ 4) X.carrier
  have : TopologicalSpace.MetrizableSpace Y.carrier := Manifold.metrizableSpace (𝓡∂ 4) Y.carrier
  set S := spheres G ∪ spheres (fun i => ψ ∘ G' i) with hS
  have hSc : IsClosed S := hEX.isClosed_spheres.union hEY.isClosed_spheres
  -- a point off the spheres and off the support
  obtain ⟨m, hm⟩ : (Cᶜ ∩ Sᶜ).Nonempty := by
    refine Dense.inter_open_nonempty ?_ _ hC.isOpen_compl (nonempty_compl.2 hCne)
    rw [hS, compl_union]
    exact (dense_compl_spheres hEX.sphereTube).inter_of_isOpen_left
      (dense_compl_spheres hEY.sphereTube) hEX.isClosed_spheres.isOpen_compl
  obtain ⟨N, hN, hNc, hNsub⟩ := exists_mem_nhds_isClosed_subset
    ((hC.isOpen_compl.inter hSc.isOpen_compl).mem_nhds hm)
  -- the ends miss the spheres
  have hend : ∀ y ∈ (𝓡∂ 4).boundary W.carrier, ∀ (_ : ψ y = y),
      y ∉ SimplyConnectedFour.sphereCores G ∧ y ∉ SimplyConnectedFour.sphereCores G' ∧ y ∉ S := by
    intro y hy hfix
    have h1 : y ∉ spheres G := fun hc => by
      obtain ⟨i, q, -, rfl⟩ := mem_iUnion.1 hc
      exact notMem_boundary_of_isSphereTubeIn (hX.sphereTube i) q hy
    have h2 : y ∉ spheres G' := fun hc => by
      obtain ⟨i, q, -, rfl⟩ := mem_iUnion.1 hc
      exact notMem_boundary_of_isSphereTubeIn (hY.sphereTube i) q hy
    refine ⟨spheres_eq_sphereCores G ▸ h1, spheres_eq_sphereCores G' ▸ h2, ?_⟩
    rintro (hc | hc)
    · exact h1 hc
    · obtain ⟨i, q, hq, he⟩ := mem_iUnion.1 hc
      exact h2 (mem_iUnion.2 ⟨i, q, hq, ψ.injective (he.trans hfix.symm)⟩)
  have hin : ∀ a, W.inEnd a ∉ S := fun a =>
    (hend _ (BordismB.inEnd_mem_boundary W a) (hψ (hCin a))).2.2
  have hout : ∀ b, W.outEnd b ∉ S := fun b =>
    (hend _ (BordismB.outEnd_mem_boundary W b) (hψ (hCout b))).2.2
  set U₀ : Set W.carrier := (range W.inEnd ∪ range W.outEnd ∪ N)ᶜ with hU₀
  have hU₀o : IsOpen U₀ :=
    (((isCompact_range (BordismB.contMDiff_inEnd W).continuous).isClosed.union
      (isCompact_range (BordismB.contMDiff_outEnd W).continuous).isClosed).union hNc).isOpen_compl
  have hSU : S ⊆ U₀ := fun y hy => by
    simp only [hU₀, mem_compl_iff, mem_union, mem_range, not_or, not_exists]
    exact ⟨⟨fun a ha => hin a (ha ▸ hy), fun b hb => hout b (hb ▸ hy)⟩,
      fun hc => (hNsub hc).2 hy⟩
  obtain ⟨f, hf⟩ := exists_homeomorph_of_dual hEX hEY hcross hcross' hoff hU₀o
    (subset_union_left.trans hSU) (subset_union_right.trans hSU)
  rw [circles_eq_circleCores, circles_eq_circleCores] at hf
  have hval : ∀ x, x ∉ circleCores U → K x ∉ U₀ → K x ∉ C →
      f x ∉ circleCores U' ∧ K' (f x) = K x := fun x hx hxU hxC => by
    obtain ⟨h1, h2⟩ := hf x hx hxU
    exact ⟨h1, ψ.injective (h2.trans (hψ hxC).symm)⟩
  have hboundX : ∀ x ∈ (𝓡∂ 4).boundary X.carrier, x ∉ circleCores U := fun x hx hc => by
    obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 hc
    exact notMem_boundary_of_isCircleTubeIn (hX.circleTube i) _ hx
  have hboundY : ∀ x ∈ (𝓡∂ 4).boundary Y.carrier, x ∉ circleCores U' := fun x hx hc => by
    obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 hc
    exact notMem_boundary_of_isCircleTubeIn (hY.circleTube i) _ hx
  refine ⟨f, fun a => ?_, fun b => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hval _ (hboundX _ (BordismB.inEnd_mem_boundary X a))
      (by rw [hX.map_inEnd]; simp [hU₀]) (by rw [hX.map_inEnd]; exact hCin a)
    exact hY.injOn h1 (hboundY _ (BordismB.inEnd_mem_boundary Y a))
      (h2.trans ((hX.map_inEnd a).trans (hY.map_inEnd a).symm))
  · obtain ⟨h1, h2⟩ := hval _ (hboundX _ (BordismB.outEnd_mem_boundary X b))
      (by rw [hX.map_outEnd]; simp [hU₀]) (by rw [hX.map_outEnd]; exact hCout b)
    exact hY.injOn h1 (hboundY _ (BordismB.outEnd_mem_boundary Y b))
      (h2.trans ((hX.map_outEnd b).trans (hY.map_outEnd b).symm))
  -- the point where the map is a diffeomorphism
  have hmG : m ∉ SimplyConnectedFour.sphereCores G := by
    rw [← spheres_eq_sphereCores]
    exact fun hc => hm.2 (Or.inl hc)
  have hmG' : m ∉ SimplyConnectedFour.sphereCores G' := by
    rw [← spheres_eq_sphereCores]
    intro hc
    obtain ⟨i, q, hq, he⟩ := mem_iUnion.1 hc
    exact hm.2 (Or.inr (mem_iUnion.2 ⟨i, q, hq, (congrArg ψ he).trans (hψ hm.1)⟩))
  obtain ⟨x, hx, hKx⟩ := hX.image_eq.symm.subset hmG
  obtain ⟨y, hy, -⟩ := hY.image_eq.symm.subset hmG'
  have : Nonempty Y.carrier := ⟨y⟩
  obtain ⟨k, hk⟩ := hY.exists_inverse
  obtain ⟨-, -, hkd, hkp⟩ := hk m hmG'
  have hd := hX.isLocalDiffeomorphAt x hx
  have hxc : (circleCores U)ᶜ ∈ 𝓝 x := by
    rw [← circles_eq_circleCores]
    exact hEX.isClosed_circles.isOpen_compl.mem_nhds (circles_eq_circleCores U ▸ hx)
  have hG'c : (SimplyConnectedFour.sphereCores G')ᶜ ∈ 𝓝 m := by
    rw [← spheres_eq_sphereCores]
    exact (isExchange_of_isSurgerySystem hY).isClosed_spheres.isOpen_compl.mem_nhds
      (spheres_eq_sphereCores G' ▸ hmG')
  have hev : f =ᶠ[𝓝 x] k ∘ K := by
    have hNK : ∀ᶠ z in 𝓝 x, K z ∈ N ∧ K z ∈ (SimplyConnectedFour.sphereCores G')ᶜ :=
      hd.contMDiffAt.continuousAt.eventually_mem (hKx.symm ▸ inter_mem hN hG'c)
    filter_upwards [hxc, hNK] with z hz hzN
    obtain ⟨h1, h2⟩ := hval z hz (fun hc => hc (Or.inr hzN.1)) (hNsub hzN.1).1
    obtain ⟨h3, h4, -⟩ := hk (K z) hzN.2
    exact hY.injOn h1 h3 (h2.trans h4.symm)
  rw [← hKx] at hkd hkp
  exact ⟨x,
    ((hkd.contMDiffAt.mdifferentiableAt (by simp)).comp x
      (hd.contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq hev,
    (Manifold.Orientation.PreservesAt.comp hkp (hX.preservesAt x hx)
      (hkd.contMDiffAt.mdifferentiableAt (by simp))
      (hd.contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq hev.symm⟩

end TopManifold.SphereSurgery
