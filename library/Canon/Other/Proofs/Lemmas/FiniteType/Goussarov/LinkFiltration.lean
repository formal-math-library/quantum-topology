import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Filtration
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.SecondHomology
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryHomology
import Canon.Other.Proofs.Lemmas.Manifold.TwoComplements

/-!
# The filtrations by algebraically split links and by boundary links decrease

A two-cycle of a homology sphere bounds, so a curve null-homologous off each of two knots is
null-homologous off both. Hence surgery on one component of an algebraically split unit-framed
link leaves the rest such a link, and likewise for boundary links.
-/

noncomputable section

open Topology Module Set
open scoped Manifold ContDiff

namespace Canon

/-- A boundary link with embedded components is algebraically split: each component bounds its
surface away from the other components. -/
theorem IsBoundaryLink.isAlgebraicallySplit {M ι : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {τ : ι → Circle × ℂ → M} (h : IsBoundaryLink τ)
    (hc : ∀ i, IsEmbedding fun z : Circle => τ i (z, 0)) : IsAlgebraicallySplit τ := by
  obtain ⟨S, hd, hS⟩ := h
  intro i j hij
  obtain ⟨F, _, _, _, _, _, _, o, f, hf, -, -, hr, hb⟩ := hS i
  have hj : coreCircle (τ j) ⊆ S j := by
    obtain ⟨G, _, _, _, _, _, _, _, g, -, -, -, hrg, hbg⟩ := hS j
    exact hbg ▸ hrg ▸ Set.image_subset_range _ _
  let γ : C(Circle, F) :=
    ⟨fun z => hf.toHomeomorph.symm ⟨τ i (z, 0), Set.image_subset_range _ _
      (hb.symm.subset ⟨z, rfl⟩)⟩,
      hf.toHomeomorph.symm.continuous.comp ((hc i).continuous.subtype_mk _)⟩
  have hγ : ∀ z, f (γ z) = τ i (z, 0) := fun z =>
    congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply _)
  have hγi : Function.Injective γ := fun z w e => (hc i).injective (by
    simp only [← hγ, e])
  have hγr : Set.range γ = ModelWithCorners.boundary (I := (𝓡 1).prod (𝓡∂ 1)) F := by
    refine (Set.image_eq_image hf.injective).1 ?_
    rw [hb, ← Set.range_comp]
    exact congrArg Set.range (funext hγ)
  let g : C(F, ↥(coreCircle (τ j))ᶜ) := ⟨fun x => ⟨f x, fun hx =>
      Set.disjoint_left.1 (hd hij) (hr.subset ⟨x, rfl⟩) (hj hx)⟩,
    hf.continuous.subtype_mk _⟩
  refine ⟨g.comp γ, hγ, ?_⟩
  have h0 : abelianizedClass (curveClass γ) = 0 :=
    SurfaceBoundary.isNullHomologousCurve_boundary o γ hγi hγr
  exact (congrArg (AbelianizedFundamentalGroup.map g (γ 1)) h0).trans (map_zero _)

/-- The core of a tube is embedded. -/
theorem IsFramedLinkTubes.isEmbedding_core {M ι : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M} {τ : ι → Circle × ℂ → M} (h : IsFramedLinkTubes o τ)
    (i : ι) : IsEmbedding fun z : Circle => τ i (z, 0) :=
  (h.tube i).isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℂ))

variable {M : OrientedHomologySphere} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o₁ : ManifoldOrientation (𝓡 3) N} {κ : Type*} {τ : κ → Circle × ℂ → M.carrier}
  {σ : κ → Circle × ℂ → N} {ψ : M.carrier → N}

/-- Every two-cycle of an oriented homology sphere bounds. -/
theorem OrientedHomologySphere.exists_boundary_eq (M : OrientedHomologySphere)
    (z : singularChains M.carrier 2) (hz : singularBoundary M.carrier 1 z = 0) :
    ∃ a, singularBoundary M.carrier 2 a = z :=
  have : IsManifold (𝓡 3) 1 M.carrier := IsManifold.of_le (n := ∞) (by simp)
  have := M.isIntegralHomologySphere.connectedSpace
  have : LocallyPathConnectedSpace M.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.carrier
  have : PathConnectedSpace M.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  exists_boundary_eq_of_oriented M.orientation
    M.isIntegralHomologySphere.subsingleton_firstHomology hz

namespace IsFramedSurgeryGluing

variable (h₁ : IsFramedSurgeryGluing M.orientation o₁ τ σ ψ) {K : Set M.carrier}

include h₁

theorem image_notMem {p : M.carrier} (hp : p ∈ (⋃ a, coreCircle (τ a))ᶜ)
    (hK : K ⊆ (⋃ a, coreCircle (τ a))ᶜ) (hpK : p ∉ K) : ψ p ∉ ψ '' K := by
  rintro ⟨q, hq, e⟩
  exact hpK (h₁.injOn (hK hq) hp e ▸ hq)

/-- A curve null-homologous off a knot and off the cores of a surgery link is carried to a curve
null-homologous off the image of the knot. -/
theorem isNullHomologousCurve_image (hKc : IsClosed K) (hK : K ⊆ (⋃ a, coreCircle (τ a))ᶜ)
    {u : Circle → M.carrier} (hu : ∃ γ : C(Circle, ↥Kᶜ), (∀ z, (γ z : M.carrier) = u z) ∧
      IsNullHomologousCurve γ)
    (hu' : ∃ γ : C(Circle, ↥(⋃ a, coreCircle (τ a))ᶜ), (∀ z, (γ z : M.carrier) = u z) ∧
      IsNullHomologousCurve γ) :
    ∃ γ : C(Circle, ↥(ψ '' K)ᶜ), (∀ z, (γ z : N) = ψ (u z)) ∧ IsNullHomologousCurve γ := by
  obtain ⟨γ, hγ, hn⟩ := hu
  obtain ⟨γ', hγ', hn'⟩ := hu'
  have he : ∀ z, (γ z : M.carrier) = γ' z := fun z => (hγ z).trans (hγ' z).symm
  let δ : C(Circle, ↥(Kᶜ ∩ (⋃ a, coreCircle (τ a))ᶜ)) :=
    ⟨fun z => ⟨γ z, (γ z).2, he z ▸ (γ' z).2⟩,
      (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
  have hδ : IsNullHomologousCurve δ := by
    refine isNullHomologousCurve_inter hKc.isOpen_compl h₁.isOpen_compl_core ?_
      M.exists_boundary_eq δ hn ?_
    · rw [eq_univ_iff_forall]
      exact fun p => (em (p ∈ K)).elim (fun hp => .inr (hK hp)) .inl
    · convert hn' using 1
      exact ContinuousMap.ext fun z => Subtype.ext (he z)
  let q : C(↥(Kᶜ ∩ (⋃ a, coreCircle (τ a))ᶜ), ↥(ψ '' K)ᶜ) :=
    ⟨fun p => ⟨ψ p.1, h₁.image_notMem p.2.2 hK p.2.1⟩,
      (h₁.contMDiffOn.continuousOn.comp_continuous continuous_subtype_val
        fun p => p.2.2).subtype_mk _⟩
  exact ⟨q.comp δ, fun z => congrArg ψ (hγ z), hδ.comp q⟩

omit h₁ [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
theorem coreCircle_comp (t : Circle × ℂ → M.carrier) : coreCircle (ψ ∘ t) = ψ '' coreCircle t :=
  range_comp ψ fun z : Circle => t (z, 0)

variable {ι : Type*} {τ' : ι → Circle × ℂ → M.carrier}
  (hl : IsFramedLinkTubes M.orientation τ') (hsub : ∀ i, range (τ' i) ⊆ (⋃ a, coreCircle (τ a))ᶜ)
  (hnull : ∀ i, ∃ γ : C(Circle, ↥(⋃ a, coreCircle (τ a))ᶜ),
    (∀ z, (γ z : M.carrier) = τ' i (z, 0)) ∧ IsNullHomologousCurve γ)

include hl hsub hnull

/-- An algebraically split link whose components are null-homologous off a surgery link stays
algebraically split in the result of the surgery. -/
theorem isAlgebraicallySplit_image (h : IsAlgebraicallySplit τ') :
    IsAlgebraicallySplit fun i => ψ ∘ τ' i := fun i j hij => by
  show ∃ γ : C(Circle, ↥(coreCircle (ψ ∘ τ' j))ᶜ), _
  rw [coreCircle_comp]
  exact h₁.isNullHomologousCurve_image (isCompact_range (hl.isEmbedding_core j).continuous).isClosed
    ((coreCircle_subset_range _).trans (hsub j)) (h i j hij) (hnull i)

omit hl hsub hnull in
/-- A Seifert-framed tube off a surgery link whose core is null-homologous off the surgery link is
carried to a Seifert-framed tube. -/
theorem isSeifertFramedTube_image {t : Circle × ℂ → M.carrier}
    (h : IsSeifertFramedTube M.orientation K t) (hts : range t ⊆ (⋃ a, coreCircle (τ a))ᶜ)
    (hnull : ∃ γ : C(Circle, ↥(⋃ a, coreCircle (τ a))ᶜ),
      (∀ z, (γ z : M.carrier) = t (z, 0)) ∧ IsNullHomologousCurve γ) :
    IsSeifertFramedTube o₁ (ψ '' K) (ψ ∘ t) := by
  obtain ⟨ht, hn⟩ := h
  have hcore : coreCircle t = K := ht.range_core
  have ht' : IsOrientedTube o₁ (ψ '' K) (ψ ∘ t) := by
    rw [← hcore, ← coreCircle_comp]
    exact ht.comp_of_subset hts h₁.injOn (fun _ hp => h₁.isLocalDiffeomorphAt hp)
      fun _ hp => h₁.preservesOrientationAt hp
  refine ⟨ht', ?_⟩
  obtain ⟨γ₀, hγ₀, hn₀⟩ := hnull
  -- the longitude is homotopic to the core inside the tube
  let T : C(Circle × ℂ, ↥(⋃ a, coreCircle (τ a))ᶜ) :=
    ⟨fun p => ⟨t p, hts (mem_range_self p)⟩, ht.isOpenEmbedding.continuous.subtype_mk _⟩
  let γ₁ : C(Circle, ↥(⋃ a, coreCircle (τ a))ᶜ) := T.comp ⟨fun z => (z, 1), by fun_prop⟩
  have hn₁ : IsNullHomologousCurve γ₁ := hn₀.of_homotopic
    ⟨{ toFun := fun p => T (p.2, ((p.1 : ℝ) : ℂ))
       continuous_toFun := T.continuous.comp (by fun_prop)
       map_zero_left := fun z => Subtype.ext (by simp [T, hγ₀])
       map_one_left := fun z => by simp [γ₁] }⟩
  have hKc : IsCompact K := hcore ▸ isCompact_range
    (ht.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨γ, hγ, hγn⟩ := h₁.isNullHomologousCurve_image hKc.isClosed
    (hcore ▸ (coreCircle_subset_range t).trans hts) (u := fun z => t (z, 1))
    ⟨ht.longitude, fun _ => rfl, hn⟩ ⟨γ₁, fun _ => rfl, hn₁⟩
  rwa [show ht'.longitude = γ from ContinuousMap.ext fun z => Subtype.ext (hγ z).symm]

omit hl in
/-- Such a link stays unit-framed. -/
theorem isUnitFramed_image (h : IsUnitFramed M.orientation τ') :
    IsUnitFramed o₁ fun i => ψ ∘ τ' i := fun i => by
  obtain ⟨ε, ht⟩ := h i
  refine ⟨ε, ?_⟩
  rw [coreCircle_comp]
  exact h₁.isSeifertFramedTube_image ht (fun _ ⟨p, hp⟩ => hsub i (hp ▸ mem_range_self _))
    (by simpa using hnull i)

omit hl hsub hnull in
/-- A boundary link whose surfaces miss a surgery link stays a boundary link. -/
theorem isBoundaryLink_image [T2Space N] {S : ι → Set M.carrier}
    (hS : ∀ i, S i ⊆ (⋃ a, coreCircle (τ a))ᶜ) (hd : Pairwise fun i j => Disjoint (S i) (S j))
    (h : ∀ i, ∃ (F : Type) (_ : TopologicalSpace F)
      (_ : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) F)
      (_ : IsManifold ((𝓡 1).prod (𝓡∂ 1)) ∞ F) (_ : T2Space F) (_ : CompactSpace F)
      (_ : ConnectedSpace F) (_ : ManifoldOrientation ((𝓡 1).prod (𝓡∂ 1)) F) (f : F → M.carrier),
      IsEmbedding f ∧ ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡 3) ∞ f ∧
        (∀ x, Function.Injective (differential ((𝓡 1).prod (𝓡∂ 1)) (𝓡 3) f x)) ∧
        Set.range f = S i ∧
        f '' ModelWithCorners.boundary (I := (𝓡 1).prod (𝓡∂ 1)) F = coreCircle (τ' i)) :
    IsBoundaryLink fun i => ψ ∘ τ' i := by
  refine ⟨fun i => ψ '' S i, fun i j hij => ?_, fun i => ?_⟩
  · exact disjoint_image_image fun p hp q hq e =>
      disjoint_left.1 (hd hij) hp (h₁.injOn (hS i hp) (hS j hq) e ▸ hq)
  obtain ⟨F, _, _, _, _, _, _, o, f, hf, hfs, hfd, hr, hb⟩ := h i
  have hfU : ∀ x, f x ∈ (⋃ a, coreCircle (τ a))ᶜ := fun x => hS i (hr ▸ mem_range_self x)
  have hc : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡 3) ∞ (ψ ∘ f) :=
    h₁.contMDiffOn.comp_contMDiff hfs hfU
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, o, ψ ∘ f, (hc.continuous.isClosedEmbedding fun x y e =>
      hf.injective (h₁.injOn (hfU x) (hfU y) e)).isEmbedding, hc, fun x => ?_, ?_, ?_⟩
  · rw [differential_comp ((h₁.isLocalDiffeomorphAt (hfU x)).mdifferentiableAt (by simp))
      ((hfs x).mdifferentiableAt (by simp))]
    exact (bijective_differential (h₁.isLocalDiffeomorphAt (hfU x)) (by simp)).1.comp (hfd x)
  · rw [range_comp, hr]
  · rw [image_comp, hb, coreCircle_comp]

end IsFramedSurgeryGluing

variable {R : Type} [CommRing R]

/-- An alternating sum over the sublinks of a link with `d + 1` components lies in a submodule
holding those of the links with `d` components left by removing a component and by surgery on
it. -/
theorem surgeryAlternatingSum_succ_mem {d : ℕ} {M : OrientedHomologySphere}
    {τ : Fin (d + 1) → Circle × ℂ → M.carrier}
    {N : Finset (Fin (d + 1)) → OrientedHomologySphere}
    (hN : ∀ S, IsFramedSurgery M.orientation (N S).orientation fun i : S => τ i)
    {P : Submodule R (HomologySphereClass →₀ R)}
    (hdel : ∀ N' : Finset (Fin d) → OrientedHomologySphere,
      (∀ S, IsFramedSurgery M.orientation (N' S).orientation fun i : S => τ i.1.succ) →
      surgeryAlternatingSum R N' ∈ P)
    (hdone : ∀ (σ : ↥({0} : Finset (Fin (d + 1))) → Circle × ℂ → (N {0}).carrier)
      (ψ : M.carrier → (N {0}).carrier),
      IsFramedSurgeryGluing M.orientation (N {0}).orientation
        (fun i : ↥({0} : Finset (Fin (d + 1))) => τ i) σ ψ →
      ∀ N' : Finset (Fin d) → OrientedHomologySphere,
      (∀ S, IsFramedSurgery (N {0}).orientation (N' S).orientation
        fun i : S => ψ ∘ τ i.1.succ) →
      surgeryAlternatingSum R N' ∈ P) :
    surgeryAlternatingSum R N ∈ P := by
  classical
  rw [surgeryAlternatingSum_succ]
  refine sub_mem (hdel _ fun S => ?_) ?_
  · let f : S → ↥(S.map (Fin.succEmb d)) := fun c => ⟨c.1.succ, Finset.mem_map_of_mem _ c.2⟩
    have hf : Function.Bijective f := by
      refine ⟨fun a b h => ?_, fun ⟨j, hj⟩ => ?_⟩
      · exact Subtype.ext (Fin.succ_injective d (congrArg Subtype.val h :))
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
        exact ⟨⟨i, hi⟩, rfl⟩
    exact (hN _).reindex (Equiv.ofBijective f hf)
  obtain ⟨σ₁, ψ, h₁⟩ := hN {0}
  refine hdone σ₁ ψ h₁ _ fun S => ?_
  let f : ↥({0} : Finset (Fin (d + 1))) ⊕ S → ↥(insert 0 (S.map (Fin.succEmb d))) :=
    Sum.elim (fun c => ⟨c.1, Finset.mem_insert.2 (.inl (Finset.mem_singleton.1 c.2))⟩)
      fun c => ⟨c.1.succ, Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ c.2)⟩
  have hf : Function.Bijective f := by
    refine ⟨Function.Injective.sumElim (fun a b h => Subtype.ext (congrArg Subtype.val h :))
      (fun a b h => Subtype.ext (Fin.succ_injective d (congrArg Subtype.val h :))) fun a b h => ?_,
          fun ⟨j, hj⟩ => ?_⟩
    · exact Fin.succ_ne_zero b.1
        ((congrArg Subtype.val h).symm.trans (Finset.mem_singleton.1 a.2))
    · rcases Finset.mem_insert.1 hj with h | h
      · exact ⟨.inl ⟨j, Finset.mem_singleton.2 h⟩, Subtype.ext rfl⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 h
        exact ⟨.inr ⟨i, hi⟩, rfl⟩
  obtain ⟨σ₂, ψ₂, h₂⟩ := (hN (insert 0 (S.map (Fin.succEmb d)))).reindex (Equiv.ofBijective f hf)
  have he₂ : (fun c : ↥(insert (0 : Fin (d + 1)) (S.map (Fin.succEmb d))) => τ c) ∘
      Equiv.ofBijective f hf = Sum.elim (fun c => τ c.1) fun c : S => τ c.1.succ := by
    funext c
    cases c <;> rfl
  rw [he₂] at h₂
  obtain ⟨φ, hφ⟩ := h₁.sublink h₂
  exact ⟨_, φ, hφ⟩

section Components

variable {d : ℕ} {M : OrientedHomologySphere} {τ : Fin (d + 1) → Circle × ℂ → M.carrier}

/-- The cores of the single component `0`. -/
theorem iUnion_coreCircle_zero :
    (⋃ a : ↥({0} : Finset (Fin (d + 1))), coreCircle (τ a)) = coreCircle (τ 0) :=
  le_antisymm (iUnion_subset fun a =>
      (congrArg (fun j => coreCircle (τ j)) (Finset.mem_singleton.1 a.2)).le)
    (subset_iUnion (fun a : ↥({0} : Finset (Fin (d + 1))) => coreCircle (τ a))
      ⟨0, Finset.mem_singleton_self _⟩)

theorem IsFramedLinkTubes.range_succ_subset (hl : IsFramedLinkTubes M.orientation τ) (i : Fin d) :
    range (τ i.succ) ⊆ (⋃ a : ↥({0} : Finset (Fin (d + 1))), coreCircle (τ a))ᶜ := by
  rw [iUnion_coreCircle_zero]
  exact fun p hp hm =>
    disjoint_left.1 (hl.disjoint (Fin.succ_ne_zero i)) hp (coreCircle_subset_range _ hm)

theorem IsFramedLinkTubes.comp_succ (hl : IsFramedLinkTubes M.orientation τ) :
    IsFramedLinkTubes M.orientation fun i : Fin d => τ i.succ :=
  ⟨fun i => hl.tube i.succ, fun _ _ hij => hl.disjoint ((Fin.succ_injective d).ne hij),
    inferInstance⟩

theorem IsAlgebraicallySplit.exists_null_off_zero (hs : IsAlgebraicallySplit τ) (i : Fin d) :
    ∃ γ : C(Circle, ↥(⋃ a : ↥({0} : Finset (Fin (d + 1))), coreCircle (τ a))ᶜ),
      (∀ z, (γ z : M.carrier) = τ i.succ (z, 0)) ∧ IsNullHomologousCurve γ := by
  rw [iUnion_coreCircle_zero]
  exact hs i.succ 0 (Fin.succ_ne_zero i)

variable {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) ∞ M'] {o' : ManifoldOrientation (𝓡 3) M'}
  {σ : ↥({0} : Finset (Fin (d + 1))) → Circle × ℂ → M'} {ψ : M.carrier → M'}

theorem IsFramedSurgeryGluing.isFramedLinkTubes_succ
    (h₁ : IsFramedSurgeryGluing M.orientation o'
      (fun i : ↥({0} : Finset (Fin (d + 1))) => τ i) σ ψ)
    (hl : IsFramedLinkTubes M.orientation τ) :
    IsFramedLinkTubes o' fun i : Fin d => ψ ∘ τ i.succ where
  tube i := (hl.tube i.succ).comp_of_subset (hl.range_succ_subset i) h₁.injOn
    (fun _ hp => h₁.isLocalDiffeomorphAt hp) fun _ hp => h₁.preservesOrientationAt hp
  disjoint i j hij := by
    simp only [range_comp]
    exact disjoint_image_image fun p hp q hq e =>
      disjoint_left.1 (hl.disjoint ((Fin.succ_injective d).ne hij)) hp
        (h₁.injOn (hl.range_succ_subset i hp) (hl.range_succ_subset j hq) e ▸ hq)
  finite := inferInstance

end Components

/-- Each step of the filtration by algebraically split links contains the next one. -/
theorem algebraicallySplitFiltration_succ_le (d : ℕ) :
    algebraicallySplitFiltration R (d + 1) ≤ algebraicallySplitFiltration R d := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨M, τ, N, ⟨hl, hu, hs⟩, hN, rfl⟩
  refine surgeryAlternatingSum_succ_mem hN (fun N' hN' => Submodule.subset_span
    ⟨M, fun i => τ i.succ, N', ⟨hl.comp_succ, fun i => hu i.succ,
      fun i j hij => hs _ _ ((Fin.succ_injective d).ne hij)⟩, hN', rfl⟩)
    fun σ ψ h₁ N' hN' => Submodule.subset_span
      ⟨N {0}, fun i => ψ ∘ τ i.succ, N', ⟨h₁.isFramedLinkTubes_succ hl,
        h₁.isUnitFramed_image hl.range_succ_subset hs.exists_null_off_zero
          fun i => hu i.succ,
        h₁.isAlgebraicallySplit_image hl.comp_succ hl.range_succ_subset hs.exists_null_off_zero
          fun i j hij => hs _ _ ((Fin.succ_injective d).ne hij)⟩,
        hN', rfl⟩

/-- Each step of the filtration by boundary links contains the next one. -/
theorem boundaryLinkFiltration_succ_le (d : ℕ) :
    boundaryLinkFiltration R (d + 1) ≤ boundaryLinkFiltration R d := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨M, τ, N, ⟨hl, hu, hb⟩, hN, rfl⟩
  have hs := hb.isAlgebraicallySplit hl.isEmbedding_core
  obtain ⟨S, hd, hS⟩ := hb
  refine surgeryAlternatingSum_succ_mem hN (fun N' hN' => Submodule.subset_span
    ⟨M, fun i => τ i.succ, N', ⟨hl.comp_succ, fun i => hu i.succ,
      ⟨fun i => S i.succ, fun _ _ hij => hd ((Fin.succ_injective d).ne hij), fun i => hS i.succ⟩⟩,
      hN', rfl⟩)
    fun σ ψ h₁ N' hN' => ?_
  have h0 : coreCircle (τ 0) ⊆ S 0 := by
    obtain ⟨F, _, _, _, _, _, _, _, f, -, -, -, hr, hf⟩ := hS 0
    exact hf ▸ hr ▸ Set.image_subset_range _ _
  have hsub : ∀ i : Fin d,
      S i.succ ⊆ (⋃ a : ↥({0} : Finset (Fin (d + 1))), coreCircle (τ a))ᶜ := fun i => by
    rw [iUnion_coreCircle_zero]
    exact fun p hp hm => disjoint_left.1 (hd (Fin.succ_ne_zero i)) hp (h0 hm)
  exact Submodule.subset_span ⟨N {0}, fun i => ψ ∘ τ i.succ, N', ⟨h₁.isFramedLinkTubes_succ hl,
    h₁.isUnitFramed_image hl.range_succ_subset hs.exists_null_off_zero
      fun i => hu i.succ,
    h₁.isBoundaryLink_image hsub
      (fun _ _ hij => hd ((Fin.succ_injective d).ne hij)) fun i => hS i.succ⟩,
    hN', rfl⟩

/-- The filtration by algebraically split links decreases. -/
theorem antitone_algebraicallySplitFiltration : Antitone (algebraicallySplitFiltration R) :=
  antitone_nat_of_succ_le algebraicallySplitFiltration_succ_le

/-- The filtration by boundary links decreases. -/
theorem antitone_boundaryLinkFiltration : Antitone (boundaryLinkFiltration R) :=
  antitone_nat_of_succ_le boundaryLinkFiltration_succ_le

end Canon

end
