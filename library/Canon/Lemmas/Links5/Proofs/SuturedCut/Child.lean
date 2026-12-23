/-
The children of a sheet cut are components of the decomposition.
-/
import Canon.Bridge.Proofs.Sutured.PieceBridge.OfSide
import Canon.Lemmas.Links5.Proofs.SuturedCut.Components
import Canon.Lemmas.Links5.Proofs.SuturedCut.Decomposition
import Canon.Lemmas.Links5.Proofs.SuturedCut.Width
import Canon.Published5.SuturedDecomposition

/-!
# Children are pieces of the decomposition

A sutured manifold that is a copy of a piece decomposes along each sheet of the piece, and each
child of the sheet cut is a component of the result.

## Main results

* `Links5.SuturedCut.DecomposesIntoCuts.exists_isPiece`
-/

open scoped Manifold ContDiff Topology
open Set Function Sutured Canon.Sutured Published5.SuturedDecomposition

noncomputable section

namespace Links5.SuturedCut

/-- An embedding carries the component of a point onto that of its image in the range. -/
theorem image_connectedComponent {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Topology.IsEmbedding f) (x : X) :
    f '' connectedComponent x = connectedComponentIn (range f) (f x) := by
  have hC : f '' (f ⁻¹' connectedComponentIn (range f) (f x)) =
      connectedComponentIn (range f) (f x) :=
    image_preimage_eq_of_subset (connectedComponentIn_subset _ _)
  refine ((isPreconnected_connectedComponent.image f
    hf.continuous.continuousOn).subset_connectedComponentIn ⟨x, mem_connectedComponent, rfl⟩
      (image_subset_range _ _)).antisymm (hC ▸ image_mono ?_)
  refine IsPreconnected.subset_connectedComponent ?_
    (mem_connectedComponentIn (mem_range_self x) : f x ∈ _)
  rw [← hf.isInducing.isPreconnected_image, hC]
  exact isPreconnected_connectedComponentIn

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {h s h' s' : N → ℝ} {f : M → N}

/-- Copies are carried along by diffeomorphisms that preserve the orientation. -/
theorem isSideCopy_comp_diffeomorph (hf : γ.IsSideCopy oN h s f) {D : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
    (hD : oN.Preserves oN D)
    (hh : ∀ x, (0 < h' (D x) ↔ 0 < h x) ∧ (h' (D x) = 0 ↔ h x = 0)) :
    γ.IsSideCopy oN h' (s ∘ D.symm) (D ∘ f) where
  contMDiff := D.contMDiff.comp hf.contMDiff
  injective_mfderiv x := by
    rw [mfderiv_comp x (D.mdifferentiable (by simp) _) (hf.contMDiff.mdifferentiable (by simp) x)]
    exact (D.mfderivToContinuousLinearEquiv (by simp) (f x)).injective.comp (hf.injective_mfderiv x)
  isEmbedding := D.toHomeomorph.isEmbedding.comp hf.isEmbedding
  range_eq := by
    rw [range_comp, hf.range_eq, show {y | 0 ≤ h y} = D ⁻¹' {y | 0 ≤ h' y} from ext fun x => by
      simp only [mem_preimage, mem_ofPred_eq, le_iff_lt_or_eq, (hh x).1, eq_comm (a := (0 : ℝ)),
        (hh x).2]]
    exact image_preimage_eq _ D.surjective
  image_boundary := by
    rw [image_comp, hf.image_boundary,
      show {y | h y = 0} = D ⁻¹' {y | h' y = 0} from ext fun x => (hh x).2.symm]
    exact image_preimage_eq _ D.surjective
  preservesAt x hx := (hD (f x)).comp (hf.preservesAt x hx) (D.mdifferentiable (by simp) _)
    (hf.contMDiff.mdifferentiable (by simp) x)
  tori_eq := hf.tori_eq
  exists_width := by simpa using hf.exists_width

variable {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ' : SuturedManifold o'}

/-- A component of a copy of a side is a copy of the component of the side. -/
theorem isSideCopy_comp_component (hf : γ.IsSideCopy oN h s f) {j : M' → M}
    {a : Fin γ'.numAnnuli → Fin γ.numAnnuli} (hj : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ j)
    (hji : Injective j) (hjo : o'.Preserves o j)
    (hjc : ∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1, ∃ z', j (γ'.collar i (z, t)) = γ.collar (a i) (z', t))
    (hjt : j ⁻¹' γ.tori = γ'.tori)
    (hjp : j ⁻¹' γ.rPlus = γ'.rPlus) (hjm : j ⁻¹' γ.rMinus = γ'.rMinus)
    (hr : range (f ∘ j) = {y | 0 ≤ h' y})
    (hh : ∀ y, 0 ≤ h' y → (h' y = 0 ↔ h y = 0) ∧ s' y = s y) :
    γ'.IsSideCopy oN h' s' (f ∘ j) where
  contMDiff := hf.contMDiff.comp hj.contMDiff
  injective_mfderiv x := by
    rw [mfderiv_comp x (hf.contMDiff.mdifferentiable (by simp) _)
      (hj.contMDiff.mdifferentiable (by simp) x)]
    exact (hf.injective_mfderiv _).comp
      ((hj x).mfderivToContinuousLinearEquiv (by simp)).injective
  isEmbedding := hf.isEmbedding.comp (hj.contMDiff.continuous.isClosedEmbedding hji).isEmbedding
  range_eq := hr
  image_boundary := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hh _ (hr.subset ⟨x, rfl⟩)).1.2 <| hf.image_boundary.subset
        ⟨j x, ((hj x).isBoundaryPoint_iff (by simp)).1 hx, rfl⟩
    · intro hy
      have hy' : 0 ≤ h' y := (show h' y = 0 from hy).ge
      obtain ⟨x, rfl⟩ := hr.superset hy'
      obtain ⟨z, hz, e⟩ := hf.image_boundary.superset ((hh _ hy').1.1 hy)
      exact ⟨x, ((hj x).isBoundaryPoint_iff (by simp)).2 (hf.isEmbedding.injective e ▸ hz), rfl⟩
  preservesAt x hx := (hf.preservesAt _ (((hj x).isInteriorPoint_iff (by simp)).1 hx)).comp (hjo x)
    (hf.contMDiff.mdifferentiable (by simp) _) (hj.contMDiff.mdifferentiable (by simp) x)
  tori_eq := by rw [← hjt, hf.tori_eq, preimage_empty]
  exists_width := by
    obtain ⟨δ, hδ, h1, h2, h3⟩ := hf.exists_width
    have hs : ∀ x, s' (f (j x)) = s (f (j x)) := fun x => (hh _ (hr.subset ⟨x, rfl⟩)).2
    refine ⟨δ, hδ, fun i z t ht => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨z', hz'⟩ := hjc i z t ht
      show s' (f (j _)) = _
      rw [hs, hz', h1 _ _ _ ht]
    · exact (h2 _ (hjp.superset hx)).trans_eq (hs x).symm
    · exact (hs x).trans_le (h3 _ (hjm.superset hx))

variable [T2Space N] [SigmaCompactSpace N]

/-- Two suture functions with the same signs are glued: the one on some components of the side, a
multiple of the other on the rest. -/
theorem exists_gluedSign {σ s₀ : N → ℝ} (hh : Canon.Chartwise.IsCompactSide h)
    (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ σ)
    (hσt : ∀ x, h x = 0 → σ x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, σ y)) x))
    (hs₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s₀) {U : Set N} (hU : IsOpen U)
    (hA : IsClosed ({x | 0 ≤ h x} ∩ U))
    (hs₀t : ∀ x ∈ U, h x = 0 → |s₀ x| ≤ 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, s₀ y)) x))
    (hσs : ∀ x ∈ U, h x = 0 → (0 < s₀ x ↔ 0 < σ x) ∧ (s₀ x = 0 ↔ σ x = 0)) :
    ∃ s : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s ∧ (∀ x ∈ U, 0 ≤ h x → s x = s₀ x) ∧
      (∀ x, h x = 0 → (0 < s x ↔ 0 < σ x) ∧ (s x = 0 ↔ σ x = 0)) ∧
      ∀ x, h x = 0 → |s x| ≤ 1 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, s y)) x) := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hB : IsClosed ({x | 0 ≤ h x} ∩ Uᶜ) := hh.isCompact.isClosed.inter hU.isClosed_compl
  obtain ⟨θ, hθ, hθC⟩ := FarFloer.FibredDetection.exists_pos_subset
    (V := interior {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, σ y)) x)})
    isOpen_interior (hh.isCompact.of_isClosed_subset
      (isClosed_eq hh.contMDiff.continuous continuous_const) fun x (hx : h x = 0) => hx.ge)
    hσ.continuous.abs fun x hx h' => mem_interior_iff_mem_nhds.2
      (Canon.Sutured.eventually_surjective_mfderiv_prod hh.contMDiff hσ
        (hσt x hx (abs_nonpos_iff.1 h')))
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := (⊤ : ℕ∞)) hB
    hA
    (disjoint_left.2 fun x h1 h2 => h1.2 h2.2)
  let s : N → ℝ := fun x => χ x * s₀ x + (1 - χ x) * (θ⁻¹ * σ x)
  have h1 : ∀ x ∈ U, 0 ≤ h x → s =ᶠ[𝓝 x] s₀ := fun x hx hx' => by
    filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet (show x ∈ {x | 0 ≤ h x} ∩ U from ⟨hx', hx⟩))]
      with y hy
    simp [s, hy]
  have h0 : ∀ x ∉ U, 0 ≤ h x → s =ᶠ[𝓝 x] fun y => θ⁻¹ * σ y := fun x hx hx' => by
    filter_upwards [hχ0.filter_mono (nhds_le_nhdsSet (show x ∈ {x | 0 ≤ h x} ∩ Uᶜ from ⟨hx', hx⟩))]
      with y hy
    simp [s, hy]
  refine ⟨s, ?_, fun x hx hx' => (h1 x hx hx').eq_of_nhds, fun x hx => ?_, fun x hx hx' => ?_⟩
  · exact (χ.contMDiff.mul hs₀).add
      ((contMDiff_const.sub χ.contMDiff).mul (contMDiff_const.mul hσ))
  · by_cases hxU : x ∈ U
    · rw [(h1 x hxU hx.ge).eq_of_nhds]
      exact hσs x hxU hx
    · rw [(h0 x hxU hx.ge).eq_of_nhds]
      exact ⟨mul_pos_iff_of_pos_left (inv_pos.2 hθ), by simp [hθ.ne']⟩
  · by_cases hxU : x ∈ U
    · have e : (fun y => (h y, s y)) =ᶠ[𝓝 x] fun y => (h y, s₀ y) :=
        (h1 x hxU hx.ge).mono fun y hy => Prod.ext rfl hy
      rw [e.mfderiv_eq]
      exact hs₀t x hxU hx (by rwa [← (h1 x hxU hx.ge).eq_of_nhds])
    · let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.id ℝ ℝ).prodMap
        (θ⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      have e : (fun y => (h y, s y)) =ᶠ[𝓝 x] L ∘ fun y => (h y, σ y) :=
        (h0 x hxU hx.ge).mono fun y hy => Prod.ext rfl hy
      rw [(h0 x hxU hx.ge).eq_of_nhds, abs_mul, abs_of_pos (inv_pos.2 hθ), inv_mul_le_iff₀ hθ,
        mul_one] at hx'
      rw [e.mfderiv_eq, mfderiv_comp x L.mdifferentiableAt
        ((hh.contMDiff.prodMk_space hσ).mdifferentiable (by simp) x), L.mfderiv_eq]
      exact Surjective.comp (g := L)
        (fun p => ⟨(p.1, θ * p.2), Prod.ext rfl (inv_mul_cancel_left₀ hθ.ne' p.2)⟩)
        (interior_subset (hθC x hx hx'))

/-- **Children are pieces**: every child of the sheet cut is a copy of a component of the
decomposition along the sheet. -/
theorem DecomposesIntoCuts.exists_isPiece {S : DecomposingSurface γ} {P P' : Piece N} {φ : N → ℂ}
    (H : DecomposesIntoCuts S oN P φ) (hφ : P.IsSheet φ) (hP' : P.IsChild φ P') :
    ∃ (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanHalfSpace 3) M')
      (_ : IsManifold (𝓡∂ 3) ∞ M') (_ : CompactSpace M') (_ : T2Space M')
      (o' : Manifold.Orientation (𝓡∂ 3) M') (γ' : SuturedManifold o') (f : M' → N),
      γ'.IsSideCopy oN P'.height P'.sign f ∧ IsPiece S γ' := by
  obtain ⟨ε₀, hε₀, H⟩ := H
  obtain ⟨ε, hε, ⟨x₀, hx₀, hside⟩, ⟨U, hU, hPU, hUh⟩, hsign, -⟩ := hP'
  have hsideU : {x | 0 ≤ P.cutHeight φ ε x} ∩ U = P'.side := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      exact (h1.trans_eq (hUh h2).symm : 0 ≤ P'.height x)
    · exact fun hx => ⟨(show 0 ≤ P'.height x from hx).trans_eq (hUh (hPU hx)), hPU hx⟩
  -- the suture function of the child, continued to the other components
  obtain ⟨s, hs, hsU, hsσ, hst⟩ := exists_gluedSign (hε.2 ε ⟨hε.1, le_rfl⟩).1
    (Piece.contMDiff_cutSign hφ.contMDiff) (hε.2 ε ⟨hε.1, le_rfl⟩).2 P'.contMDiff_sign hU
    (hsideU ▸ P'.isCompactSide.isCompact.isClosed)
    (fun x hx hx' h1 => by
      have e : (fun y => (P.cutHeight φ ε y, P'.sign y)) =ᶠ[𝓝 x]
          fun y => (P'.height y, P'.sign y) :=
        Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => Prod.ext (hUh hy).symm rfl
      rw [e.mfderiv_eq]
      exact P'.transverse x ((hUh hx).trans hx') h1)
    fun x hx hx' => hsign x ((hUh hx).trans hx')
  obtain ⟨M₂, _, _, _, _, _, o₂, γ₂, f₂, hf₂⟩ :=
    exists_sideCopy oN (hε.2 ε ⟨hε.1, le_rfl⟩).1 hs hst
  -- the same manifold is a copy of a thinner cut
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min hε.1 hε₀)
  obtain ⟨D, hD, hDP⟩ := exists_diffeomorph_cut hφ hε ⟨hδ, (lt_min_iff.1 hδ').1.le⟩
  have hdec : S.IsDecomposition γ₂ := H δ ⟨hδ, (lt_min_iff.1 hδ').2⟩ _ (hs.comp D.symm.contMDiff)
    (fun x hx => by
      have h1 := hDP (D.symm x)
      rw [D.apply_symm_apply] at h1
      have hy := h1.2.1.1 hx
      exact ⟨(hsσ _ hy).1.trans (h1.2.2 hy).1.symm, (hsσ _ hy).2.trans (h1.2.2 hy).2.symm⟩)
    M₂ o₂ γ₂ (D ∘ f₂)
    (isSideCopy_comp_diffeomorph hf₂ (hD oN) fun x => ⟨(hDP x).1, (hDP x).2.1⟩)
  -- its component over the child
  obtain ⟨x₂, hx₂⟩ := hf₂.range_eq.superset hx₀
  obtain ⟨M', _, _, _, _, _, o', γ', j, a, hj, hji, hjo, hjr, hjc, hja, hjt, hjp, hjm⟩ :=
    exists_component γ₂ x₂
  refine ⟨M', _, _, ‹_›, ‹_›, ‹_›, o', γ', f₂ ∘ j,
    isSideCopy_comp_component hf₂ hj hji hjo (fun i z t _ => ⟨z, hjc i (z, t)⟩) hjt hjp hjm ?_
      fun y hy => ?_,
    M₂, _, _, ‹_›, ‹_›, ‹_›, o₂, γ₂, hdec, j, a, hj, hji, hjo, ⟨x₂, hjr⟩, hjc, hja, hjt, hjp, hjm⟩
  · rw [range_comp, hjr, image_connectedComponent hf₂.isEmbedding, hf₂.range_eq, hx₂, ← hside]
    rfl
  · have hyU : y ∈ U := hPU hy
    rw [hUh hyU]
    exact ⟨.rfl, (hsU y hyU (hy.trans_eq (hUh hyU))).symm⟩

end Links5.SuturedCut

end
