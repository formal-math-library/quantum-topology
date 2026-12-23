/-
The components of the decomposition along a sheet are children of the sheet cut.
-/
import Canon.Bridge.Proofs.Sutured.DecomposedDiagram.BandUniqueness
import Canon.Bridge.Proofs.Sutured.DecomposedDiagram.Transfer
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Cut
import Canon.Lemmas.Links5.Proofs.SuturedCut.Child

/-!
# Pieces of the decomposition are children

All decompositions along one surface have the same components.  So the components of the
decomposition along a sheet are the children of the sheet cut, up to diffeomorphisms.

## Main results

* `Links5.SuturedCut.DecomposesIntoCuts.exists_isChild`
* `Links5.SuturedCut.exists_children`: the children of a sheet cut are the pieces of the
  decomposition along the sheet.
-/

open scoped Manifold ContDiff Topology
open Set Function Sutured Canon.Sutured Published5.SuturedDecomposition

noncomputable section

namespace Links5.SuturedCut

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ' : SuturedManifold o'}

/-- A component of one decomposition is diffeomorphic to a component of every other one along the
same surface, if there are sutures in all components of its boundary. -/
theorem exists_component_map {S : DecomposingSurface γ} (hT : γ.tori = ∅) (h : IsPiece S γ')
    (hB : ∀ x ∈ (𝓡∂ 3).boundary M',
      (connectedComponentIn ((𝓡∂ 3).boundary M') x ∩ γ'.annuli).Nonempty)
    {M₂ : Type} [TopologicalSpace M₂] [ChartedSpace (EuclideanHalfSpace 3) M₂]
    [IsManifold (𝓡∂ 3) ∞ M₂] [CompactSpace M₂] [T2Space M₂] {o₂ : Manifold.Orientation (𝓡∂ 3) M₂}
    {γ₂ : SuturedManifold o₂} (h₂ : S.IsDecomposition γ₂) :
    ∃ (J : M' → M₂) (a : Fin γ'.numAnnuli → Fin γ₂.numAnnuli),
      IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ J ∧ Injective J ∧ o'.Preserves o₂ J ∧
        (∃ x, range J = connectedComponent x) ∧
        (∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1, ∃ z', J (γ'.collar i (z, t)) = γ₂.collar (a i) (z', t)) ∧
        J ⁻¹' γ₂.tori = γ'.tori ∧ J ⁻¹' γ₂.rPlus = γ'.rPlus ∧ J ⁻¹' γ₂.rMinus = γ'.rMinus := by
  obtain ⟨M₁, _, _, _, _, _, o₁, γ₁, h₁, h, b, hl, hi, ho, ⟨x, hr⟩, -, hA, ht, hP, hM⟩ := h
  obtain ⟨F, hFA, hFP, hFM, hF⟩ := S.exists_homeomorph_of_isDecomposition hT h₁ h₂
  obtain ⟨M₃, _, _, _, _, _, o₃, γ₃, j, a, hjl, hji, hjo, hjr, hjc, hjA, hjt, hjP, hjM⟩ :=
    exists_component γ₂ (F x)
  have hje := (hjl.contMDiff.continuous.isClosedEmbedding hji).isEmbedding
  have hFr : F '' connectedComponent x = connectedComponent (F x) := by
    rw [← connectedComponentIn_univ, F.image_connectedComponentIn (mem_univ x), image_univ,
      F.surjective.range_eq, connectedComponentIn_univ]
  -- the homeomorphism of the components
  choose f hf using fun z => hjr.superset (hFr.subset (mem_image_of_mem F (hr.subset ⟨z, rfl⟩)))
  have hjf : j ∘ f = F ∘ h := funext hf
  have hfc : Continuous f := hje.continuous_iff.2 (hjf ▸ F.continuous.comp hl.contMDiff.continuous)
  have hfb : Bijective f := by
    refine ⟨.of_comp (f := j) (hjf ▸ F.injective.comp hi), fun w => ?_⟩
    obtain ⟨y, hy, hyw⟩ := hFr.superset (hjr.subset ⟨w, rfl⟩)
    obtain ⟨z, rfl⟩ := hr.superset hy
    exact ⟨z, hji ((hf z).trans hyw)⟩
  let f' : M' ≃ₜ M₃ := hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb)
  have himg : ∀ {A : Set M₁} {B : Set M₂}, F '' A = B → f' '' (h ⁻¹' A) = j ⁻¹' B := by
    rintro A _ rfl
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨h z, hz, (hf z).symm⟩
    · intro hw
      obtain ⟨z, rfl⟩ := hfb.2 w
      refine ⟨z, ?_, rfl⟩
      rwa [mem_preimage, hf, F.injective.mem_set_image] at hw
  have hT' : γ'.tori = ∅ := by
    obtain ⟨p, -, -⟩ := BandUniqueness.exists_picture h₁
    rw [← ht, p.tori_eq_empty hT, preimage_empty]
  have hT₂ : γ₂.tori = ∅ := by
    obtain ⟨p, -, -⟩ := BandUniqueness.exists_picture h₂
    exact p.tori_eq_empty hT
  have hT₃ : γ₃.tori = ∅ := by rw [← hjt, hT₂, preimage_empty]
  have hconn : IsPreconnected (univ : Set M') := by
    have he := (hl.contMDiff.continuous.isClosedEmbedding hi).isEmbedding
    rw [← he.isInducing.isPreconnected_image, image_univ, hr]
    exact isPreconnected_connectedComponent
  obtain ⟨Φ, π, ρ, -, hΦo, hΦP, hΦM, -, hΦc⟩ := SuturedManifold.exists_diffeomorph_of_homeomorph hT'
    hT₃ hB f' (by rw [← hA, himg hFA, hjA]) (by rw [← hP, himg hFP, hjP])
    (by rw [← hM, himg hFM, hjM]) fun z => by
      obtain ⟨y, hy, hyi, hyl, hyo⟩ := hF (h z)
      rw [← connectedComponent_eq (hr.subset ⟨z, rfl⟩), ← hr] at hy
      obtain ⟨w, rfl⟩ := hy
      have h1 : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ (j ∘ f') w := hjf ▸ (hl w).comp _ _ hyl
      have h2 : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ f' w :=
        Manifold.isLocalDiffeomorphAt_of_comp_left hji (hjl _) h1
      refine ⟨w, hconn.subset_connectedComponent (mem_univ z) (mem_univ w),
        ((hl w).isInteriorPoint_iff (by simp)).2 hyi, h2, ?_⟩
      refine Manifold.Orientation.PreservesAt.of_comp_left (g := j) (hjo _) ?_
        (hjl.contMDiff.mdifferentiable (by simp) _) (h2.mdifferentiableAt (by simp))
      exact hjf ▸ hyo.comp (ho w) (hyl.mdifferentiableAt (by simp))
        (hl.contMDiff.mdifferentiable (by simp) _)
  have hΦs : Surjective Φ := Φ.surjective
  have hΦi : Injective Φ := Φ.injective
  refine ⟨j ∘ Φ, a ∘ π, fun z => (Φ.isLocalDiffeomorph z).comp _ _ (hjl _),
    hji.comp hΦi, fun z => (hjo _).comp (hΦo z) (hjl.contMDiff.mdifferentiable (by simp) _)
      (Φ.mdifferentiable (by simp) _), ⟨F x, by rw [hΦs.range_comp, hjr]⟩,
    fun i z t ht => ⟨ρ i z, ?_⟩, by rw [hT', hT₂, preimage_empty], ?_, ?_⟩
  · rw [comp_apply, hΦc i z t ((abs_le.2 ht).trans (by norm_num)), hjc]
    rfl
  · rw [preimage_comp, hjP, ← hΦP, preimage_image_eq _ hΦi]
  · rw [preimage_comp, hjM, ← hΦM, preimage_image_eq _ hΦi]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {oN : Manifold.Orientation (𝓡 3) N}

/-- **Pieces are children**: every component of the decomposition along a sheet, with sutures in all
components of its boundary, is a copy of a child of the sheet cut. -/
theorem DecomposesIntoCuts.exists_isChild {S : DecomposingSurface γ} {P : Piece N} {φ : N → ℂ}
    (H : DecomposesIntoCuts S oN P φ) (hφ : P.IsSheet φ) (hT : γ.tori = ∅)
    (h : IsPiece S γ') (hB : ∀ x ∈ (𝓡∂ 3).boundary M',
      (connectedComponentIn ((𝓡∂ 3).boundary M') x ∩ γ'.annuli).Nonempty) :
    ∃ P' : Piece N, P.IsChild φ P' ∧ ∃ f : M' → N, γ'.IsSideCopy oN P'.height P'.sign f := by
  obtain ⟨ε₀, hε₀, H⟩ := H
  obtain ⟨ε₁, -, hε₁⟩ := hφ.exists_isAdmissibleWidth one_pos
  obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min hε₁.1 hε₀)
  rw [lt_min_iff] at hε'
  have ha : P.IsAdmissibleWidth φ ε := ⟨hε, fun δ hδ => hε₁.2 δ ⟨hδ.1, hδ.2.trans hε'.1.le⟩⟩
  obtain ⟨hh, ht⟩ := ha.2 ε ⟨hε, le_rfl⟩
  obtain ⟨s, hs, -, hsσ, hst⟩ := exists_gluedSign hh (Piece.contMDiff_cutSign hφ.contMDiff) ht
    (s₀ := 0) contMDiff_const (U := ∅) isOpen_empty (by simp) (by simp) (by simp)
  obtain ⟨M₂, _, _, _, _, _, o₂, γ₂, f₂, hf₂⟩ := exists_sideCopy oN hh hs hst
  obtain ⟨J, a, hJ, hJi, hJo, ⟨x, hJr⟩, hJc, hJt, hJP, hJM⟩ := exists_component_map hT h hB
    (H ε ⟨hε, hε'.2⟩ s hs hsσ M₂ o₂ γ₂ f₂ hf₂)
  obtain ⟨P₁, hP₁, hside⟩ := hφ.exists_isChildOfWidth ha (x := f₂ x)
    (hf₂.range_eq.subset (mem_range_self x))
  -- the child with the suture function of the copy
  have h0 : ∀ y, P₁.height y = 0 → P.cutHeight φ ε y = 0 := fun y hy =>
    (hP₁.height_eq hy.ge).symm.trans hy
  have hset : {y | P₁.height y = 0 ∧ s y = 0} = P₁.sutures := by
    rw [hP₁.sutures_eq]
    exact ext fun y => and_congr_right fun hy => (hsσ y (h0 y hy)).2
  let P' : Piece N := { P₁ with
    sign := s
    contMDiff_sign := hs
    transverse := fun y hy hy' => by
      obtain ⟨U, hU, hPU, hUh⟩ := hP₁.2.2.1
      have e : (fun z => (P₁.height z, s z)) =ᶠ[𝓝 y] fun z => (P.cutHeight φ ε z, s z) :=
        Filter.eventually_of_mem (hU.mem_nhds (hPU hy.ge)) fun z hz => Prod.ext (hUh hz) rfl
      rw [e.mfderiv_eq]
      exact hst y (h0 y hy) hy'
    filled_subset := hset ▸ P₁.filled_subset
    filled_components := hset ▸ P₁.filled_components }
  refine ⟨P', ⟨ε, hP₁.1, hP₁.2.1, hP₁.2.2.1, fun y hy => hsσ y (h0 y hy),
    fun y hy => hP₁.2.2.2.2 y (hset.subset hy)⟩, f₂ ∘ J,
    isSideCopy_comp_component hf₂ hJ hJi hJo hJc hJt hJP hJM ?_ fun y hy => ⟨?_, rfl⟩⟩
  · rw [range_comp, hJr, image_connectedComponent hf₂.isEmbedding, hf₂.range_eq]
    exact hside.symm
  · rw [show P'.height y = P.cutHeight φ ε y from hP₁.height_eq hy]

/-- **The children of a sheet cut are the pieces of the decomposition along the sheet.**  The sheet
is a decomposing surface of every sutured manifold that is a copy of the piece. -/
theorem exists_children {P : Piece N} {φ : N → ℂ} (hφ : P.IsSheet φ) {e₀ : M → N}
    (he₀ : γ.IsSideCopy oN P.height P.sign e₀) :
    ∃ (S : DecomposingSurface γ) (e : M → N), γ.IsSideCopy oN P.height P.sign e ∧
      e '' S.carrier = P.sheet φ ∧
      (∀ P', P.IsChild φ P' →
        ∃ (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanHalfSpace 3) M')
          (_ : IsManifold (𝓡∂ 3) ∞ M') (_ : CompactSpace M') (_ : T2Space M')
          (o' : Manifold.Orientation (𝓡∂ 3) M') (γ' : SuturedManifold o') (f : M' → N),
          γ'.IsSideCopy oN P'.height P'.sign f ∧ IsPiece S γ') ∧
      ∀ (M' : Type) [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
        [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
        (o' : Manifold.Orientation (𝓡∂ 3) M') (γ' : SuturedManifold o'), IsPiece S γ' →
        (∀ x ∈ (𝓡∂ 3).boundary M',
          (connectedComponentIn ((𝓡∂ 3).boundary M') x ∩ γ'.annuli).Nonempty) →
        ∃ P', P.IsChild φ P' ∧ ∃ f : M' → N, γ'.IsSideCopy oN P'.height P'.sign f := by
  obtain ⟨S, e, he, hS, H⟩ := exists_isDecomposition hφ he₀
  exact ⟨S, e, he, hS, fun P' hP' => H.exists_isPiece hφ hP',
    fun M' _ _ _ _ _ o' γ' h hB => H.exists_isChild hφ he₀.tori_eq h hB⟩

end Links5.SuturedCut

end
