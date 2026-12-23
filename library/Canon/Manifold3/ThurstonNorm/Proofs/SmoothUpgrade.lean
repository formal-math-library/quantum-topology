/-
A homeomorphism of smooth three-manifolds with boundary is homotopic to a diffeomorphism.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.Smoothing.InteriorBand

/-!
# Homeomorphisms of three-manifolds with boundary are homotopic to diffeomorphisms

A homeomorphism of compact smooth three-manifolds with boundary is made a product with its
boundary map along collars, the boundary map is moved to a diffeomorphism by an isotopy, and the
interior is smoothed by an isotopy fixed near the boundary.

Route: the smoothing of homeomorphisms of surfaces and three-manifolds by isotopies; no
uniqueness of smooth structures is cited.

## Main results

* `Manifold3.exists_diffeomorph_homotopic`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Manifold3

variable {M N : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] [T2Space N] [CompactSpace N]
  [IsManifold (𝓡∂ 3) ∞ N] in
/-- A homeomorphism carries the boundary onto the boundary. -/
theorem mem_boundary_iff_of_homeomorph (e : M ≃ₜ N) (x : M) :
    e x ∈ (𝓡∂ 3).boundary N ↔ x ∈ (𝓡∂ 3).boundary M := by
  rw [← Canon.manifoldBoundary_eq_boundary, ← Canon.manifoldBoundary_eq_boundary,
    Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding e.isOpenEmbedding]

/-- A homeomorphism is homotopic to one that is a local diffeomorphism near the boundary. -/
theorem exists_homeomorph_regular_near_boundary (e : M ≃ₜ N) :
    ∃ (e₁ : M ≃ₜ N) (O : Set M), IsOpen O ∧ (𝓡∂ 3).boundary M ⊆ O ∧
      (∀ x ∈ O, IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ e₁ x) ∧
      ContinuousMap.Homotopic (e : C(M, N)) (e₁ : C(M, N)) := by
  let BM := (𝓡∂ 3).boundary M
  let BN := (𝓡∂ 3).boundary N
  let csM : ChartedSpace (EuclideanSpace ℝ (Fin 2)) BM :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 M
  let csN : ChartedSpace (EuclideanSpace ℝ (Fin 2)) BN :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 N
  have : IsManifold (𝓡 2) ∞ BM := Manifold.BoundaryChart.isManifold_boundary 3 M
  have : IsManifold (𝓡 2) ∞ BN := Manifold.BoundaryChart.isManifold_boundary 3 N
  have : CompactSpace BM := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)).isCompact
  have : CompactSpace BN := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := N) (n := ∞) (by simp)).isCompact
  obtain ⟨cM, hcM, hcMe, hcM0, -⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := M)
  obtain ⟨cN, hcN, hcNe, hcN0, -⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := N)
  let b : BM ≃ₜ BN := e.subtype (p := (· ∈ (𝓡∂ 3).boundary M)) (q := (· ∈ (𝓡∂ 3).boundary N))
    fun x => (mem_boundary_iff_of_homeomorph e x).symm
  obtain ⟨Φ, F, hF, hF0, hF1⟩ := Canon.exists_diffeomorph_areIsotopic b
  obtain ⟨e₁, hret, hprod⟩ := Manifold.exists_homeomorph_collarPush hcMe hcNe e b.toEquiv
    fun x => by rw [hcM0, hcN0]; rfl
  obtain ⟨QM, hQM, hQMid⟩ := Manifold.exists_collarRetract_homotopy hcMe
  obtain ⟨QN, hQN, hQNid⟩ := Manifold.exists_collarRetract_homotopy hcNe
  have h₁ : ContinuousMap.Homotopic (e : C(M, N)) (e₁ : C(M, N)) := by
    have hM : ContinuousMap.Homotopic (e : C(M, N)) ((e : C(M, N)).comp QM) :=
      (ContinuousMap.Homotopic.refl (e : C(M, N))).comp hQMid
    have hN : ContinuousMap.Homotopic (e₁ : C(M, N)) (QN.comp (e₁ : C(M, N))) :=
      hQNid.comp (ContinuousMap.Homotopic.refl (e₁ : C(M, N)))
    have heq : QN.comp (e₁ : C(M, N)) = (e : C(M, N)).comp QM := ContinuousMap.ext fun x => by
      show QN (e₁ x) = e (QM x)
      rw [hQN, hQM, hret]
    exact hM.trans (heq ▸ hN).symm
  obtain ⟨G, hG, hGc⟩ := exists_isotopicToId_collarShift hcNe
    (H := fun s y => (F (s, b.symm y)).2)
    (continuous_snd.comp (F.continuous.comp
      (continuous_fst.prodMk (b.symm.continuous.comp continuous_snd))))
    (fun s => ⟨fun y y' h => b.symm.injective (congrArg Prod.snd (F.injective
        (Prod.ext ((hF (s, b.symm y)).trans (hF (s, b.symm y')).symm) h))), fun z => by
      obtain ⟨⟨s', w⟩, hw⟩ := F.surjective (s, z)
      obtain rfl : s' = s := (hF (s', w)).symm.trans (congrArg Prod.fst hw)
      exact ⟨b w, by simpa using congrArg Prod.snd hw⟩⟩)
    fun y => by simp [hF0]
  refine ⟨e₁.trans G, cM '' {p | Manifold.halfLineCoord p.1 < 1},
    hcMe.isOpenMap _ (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
      continuous_const),
    fun x hx => ⟨(Manifold.halfLineMk 0, ⟨x, hx⟩), by simp, hcM0 _⟩, ?_, ?_⟩
  · rintro _ ⟨⟨r, y⟩, hr, rfl⟩
    have hB : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞
        (cN ∘ Prod.map id Φ) (r, y) :=
      (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph r).prodMap
        (Φ.isLocalDiffeomorph y)).comp (K := 𝓡∂ 3) (P := N) (hcN _)
    refine (hcM (r, y)).of_comp_right (hB.congr_of_eventuallyEq ?_)
    filter_upwards [(isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
      continuous_const).mem_nhds hr] with q hq
    show G (e₁ (cM (q.1, q.2))) = cN (q.1, Φ q.2)
    rw [hprod _ _ (le_of_lt hq), hGc _ _ (le_of_lt hq)]
    show cN (q.1, (F (1, b.symm (b q.2))).2) = _
    rw [b.symm_apply_apply, hF1]
    rfl
  · obtain ⟨K, -, -⟩ := hG.exists_homotopy
    exact h₁.trans ((show ContinuousMap.Homotopic (ContinuousMap.id N) (G : C(N, N)) from ⟨K⟩).comp
      (ContinuousMap.Homotopic.refl (e₁ : C(M, N))))

/-- **A homeomorphism of smooth three-manifolds with boundary is homotopic to a
diffeomorphism.** -/
theorem exists_diffeomorph_homotopic (e : M ≃ₜ N) :
    ∃ d : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ N,
      ContinuousMap.Homotopic (e : C(M, N)) (d.toHomeomorph : C(M, N)) := by
  obtain ⟨e₁, O, hO, hbd, hreg, hhom⟩ := exists_homeomorph_regular_near_boundary e
  obtain ⟨X, _, _, _, _, ιM, hιM, hιMe, hιMr⟩ := Canon.exists_interiorManifold_of_equiv (𝓡∂ 3) M
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
  obtain ⟨Y, _, _, _, _, ιN, hιN, hιNe, hιNr⟩ := Canon.exists_interiorManifold_of_equiv (𝓡∂ 3) N
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
  have hint : ∀ {x : M}, x ∈ range ιM ↔ x ∉ (𝓡∂ 3).boundary M := fun {x} => by
    rw [hιMr, ← ModelWithCorners.compl_boundary, mem_compl_iff]
  have hint' : ∀ {y : N}, y ∈ range ιN ↔ y ∉ (𝓡∂ 3).boundary N := fun {y} => by
    rw [hιNr, ← ModelWithCorners.compl_boundary, mem_compl_iff]
  have hrange : range (e₁ ∘ ιM) = range ιN := ext fun y => by
    obtain ⟨x, rfl⟩ := e₁.surjective y
    rw [range_comp, e₁.injective.mem_set_image, hint, hint', mem_boundary_iff_of_homeomorph]
  let f : X ≃ₜ Y := (e₁.isOpenEmbedding.comp hιMe).isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr hrange).trans hιNe.isEmbedding.toHomeomorph.symm)
  have hf : ∀ x, ιN (f x) = e₁ (ιM x) := fun x =>
    congrArg Subtype.val (hιNe.isEmbedding.toHomeomorph.apply_symm_apply _)
  have hbdc : IsClosed ((𝓡∂ 3).boundary M) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)
  obtain ⟨O₁, hO₁, hbd₁, hO₁O⟩ := normal_exists_closure_subset hbdc hO hbd
  obtain ⟨O₂, hO₂, hbd₂, hO₂O₁⟩ := normal_exists_closure_subset hbdc hO₁ hbd₁
  have hcpt : ∀ W : Set M, IsOpen W → (𝓡∂ 3).boundary M ⊆ W → IsCompact (ιM ⁻¹' Wᶜ) :=
    fun W hW hbW => hιMe.isInducing.isCompact_preimage' hW.isClosed_compl.isCompact
      fun p hp => hint.2 fun h => hp (hbW h)
  have hK : ιM ⁻¹' closure O₁ ⊆ Canon.Smoothing.regularSet f := fun x hx =>
    (hιN (f x)).of_comp f.continuous.continuousAt
      (((hιM x).comp (K := 𝓡∂ 3) (P := N) (hreg _ (hO₁O hx))).congr_of_eventuallyEq
        (Eventually.of_forall hf))
  obtain ⟨φ, hφ, -, hφreg⟩ := Canon.Smoothing.exists_isIsotopicToIdRel_regular f
    (hcpt O₁ hO₁ hbd₁) (isClosed_closure.preimage hιMe.continuous) hK
    (U := ιM ⁻¹' (closure O₂)ᶜ) (isClosed_closure.isOpen_compl.preimage hιMe.continuous)
    fun x hx h => hx (hO₂O₁ h)
  obtain ⟨T, hT, hTj, hTout⟩ := hφ.exists_extend hιMe (hcpt O₂ hO₂ hbd₂)
    fun x hx => .inl fun h => hx fun h' => h (subset_closure h')
  have hall : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ (T.trans e₁) := fun x => by
    by_cases hx : x ∈ (𝓡∂ 3).boundary M
    · refine (hreg x (hbd hx)).congr_of_eventuallyEq ?_
      have hcl : IsClosed (ιM '' (ιM ⁻¹' O₂ᶜ)) :=
        ((hcpt O₂ hO₂ hbd₂).image hιMe.continuous).isClosed
      filter_upwards [hcl.isOpen_compl.mem_nhds fun ⟨y, _, h⟩ => hint.1 ⟨y, h⟩ hx] with z hz
      show e₁ (T z) = e₁ z
      rw [hTout z hz]
    · obtain ⟨y, rfl⟩ := hint.2 hx
      refine (hιM y).of_comp_right ?_
      have hy : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (φ.trans f) y := hφreg (by
        by_cases h : ιM y ∈ O₁
        · exact .inr (subset_closure h)
        · exact .inl h)
      refine (hy.comp (K := 𝓡∂ 3) (P := N) (hιN _)).congr_of_eventuallyEq
        (Eventually.of_forall fun z => ?_)
      show e₁ (T (ιM z)) = ιN (f (φ z))
      rw [hTj, hf]
  obtain ⟨K, -, -⟩ := (hT.mono (empty_subset _)).exists_homotopy
  exact ⟨hall.diffeomorphOfBijective (T.trans e₁).bijective, hhom.trans
    ((ContinuousMap.Homotopic.refl (e₁ : C(M, N))).comp
      (show ContinuousMap.Homotopic (ContinuousMap.id M) (T : C(M, M)) from ⟨K⟩))⟩

end Manifold3
