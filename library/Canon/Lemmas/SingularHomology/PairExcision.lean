import Canon.AlgebraicTopology.RelativeHomology
import Canon.Lemmas.SingularHomology.Augmentation
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.MayerVietoris
import Canon.Lemmas.SingularHomology.PairBoundary
import Canon.Lemmas.SingularHomology.RelativeFunctor

/-!
# Excision, the five lemma and the sequence of a triple for relative singular homology

For the relative singular homology `AlgebraicTopology.relativeHomology R A B h n` of a pair of
subsets `B ⊆ A` of a topological space, this file proves:

* `AlgebraicTopology.relativeHomology.isIso_map_of_quasiIso`: a map of pairs which induces
  isomorphisms on the homology of both members induces isomorphisms on relative homology (five
  lemma);
* `AlgebraicTopology.relativeHomology.isIso_map_excision`: **excision**.  If the closure of `Z`
  in `A` lies in the interior of `B` in `A`, then the inclusion `(A \ Z, B \ Z) → (A, B)` induces
  isomorphisms on relative homology.

Both are stated first for the relative singular chain complexes, as quasi-isomorphisms.  Excision
rests on the theorem on small simplices, in the form
`SingularHomology.quasiIso_cokernel_map_singularChainComplexFunctor`.

The hypotheses of the five lemma are supplied by homotopy equivalences and by maps between
contractible spaces (`AlgebraicTopology.quasiIso_singularChainMap_of_homotopyEquiv`,
`AlgebraicTopology.quasiIso_singularChainMap_of_contractibleSpace`), also for subsets that are
images of model subsets under a topological embedding.

For a triple of subsets `B₂ ⊆ B₁ ⊆ A` the file constructs the short exact sequence
`0 → S_*(B₁, B₂) → S_*(A, B₂) → S_*(A, B₁) → 0` and its connecting map
`AlgebraicTopology.relativeHomology.tripleBoundary`, which is an isomorphism when the homology of
`(A, B₂)` vanishes, and computes it on the class of a singular simplex.
-/

open CategoryTheory Limits Set

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The chain map induced by the inclusion of a subset is a monomorphism. -/
instance mono_inclusionChainMap (A B : Set X) (h : B ⊆ A) : Mono (inclusionChainMap R A B h) :=
  (pairShortComplex_shortExact R A B h).mono_f

/-- **Five lemma for pairs, on chains.**  A continuous map of pairs `(A, B) → (A', B')` which
induces quasi-isomorphisms `S_*(A) → S_*(A')` and `S_*(B) → S_*(B')` induces a quasi-isomorphism
of relative singular chain complexes. -/
theorem quasiIso_relativeChainMap (f : C(X, Y)) {A B : Set X} {A' B' : Set Y} (h : B ⊆ A)
    (h' : B' ⊆ A') (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B')
    (hqA : QuasiIso (singularChainMap R (restrictPair f hA)))
    (hqB : QuasiIso (singularChainMap R (restrictPair f hB))) :
    QuasiIso (relativeChainMap R f h h' hA hB) := by
  unfold relativeChainMap
  exact SingularHomology.quasiIso_cokernel_map _ _ _ _ _ hqB hqA

/-- **Five lemma for pairs.**  A continuous map of pairs `(A, B) → (A', B')` which induces
isomorphisms on the singular homology of `A` and of `B` in all degrees induces isomorphisms
`H_n(A, B; R) → H_n(A', B'; R)` on relative homology. -/
theorem relativeHomology.isIso_map_of_quasiIso (f : C(X, Y)) {A B : Set X} {A' B' : Set Y}
    (h : B ⊆ A) (h' : B' ⊆ A') (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B')
    (hqA : QuasiIso (singularChainMap R (restrictPair f hA)))
    (hqB : QuasiIso (singularChainMap R (restrictPair f hB))) (n : ℕ) :
    IsIso (relativeHomology.map R f h h' hA hB n) := by
  have := quasiIso_relativeChainMap R f h h' hA hB hqA hqB
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).1 inferInstance

/-- The inclusion of a subset into a larger subset is a topological embedding. -/
theorem isEmbedding_restrictPair_id {A B : Set X} (h : Set.MapsTo (ContinuousMap.id X) B A) :
    Topology.IsEmbedding (restrictPair (ContinuousMap.id X) h) :=
  Topology.IsEmbedding.of_comp (restrictPair (ContinuousMap.id X) h).continuous
    continuous_subtype_val Topology.IsEmbedding.subtypeVal

/-- **Excision, on chains.**  Let `B ⊆ A` be subsets of a space and let `Z` be a set whose
closure in `A` lies in the interior of `B` in `A`, in the form: an open set `O` contains the
part in `A` of the closure of `Z`, and its part in `A` lies in `B`.  Then the inclusion of pairs
`(A \ Z, B \ Z) → (A, B)` induces a quasi-isomorphism of relative singular chain complexes. -/
theorem quasiIso_relativeChainMap_excision {A B Z O : Set X} (h : B ⊆ A) (hO : IsOpen O)
    (hZO : closure Z ∩ A ⊆ O) (hOB : O ∩ A ⊆ B) :
    QuasiIso (relativeChainMap R (ContinuousMap.id X)
      (Set.sdiff_subset_sdiff_left h : B \ Z ⊆ A \ Z) h (fun _ hx => hx.1) (fun _ hx => hx.1)) := by
  refine SingularHomology.quasiIso_cokernel_map_singularChainComplexFunctor
    (ModuleCat.of R (ULift.{u} R))
    (TopCat.ofHom (restrictPair (ContinuousMap.id X)
      (fun _ hx => Set.sdiff_subset_sdiff_left h hx : Set.MapsTo (ContinuousMap.id X) (B \ Z) (A \ Z))))
    (TopCat.ofHom (restrictPair (ContinuousMap.id X)
      (fun _ hx => hx.1 : Set.MapsTo (ContinuousMap.id X) (B \ Z) B)))
    (TopCat.ofHom (restrictPair (ContinuousMap.id X)
      (fun _ hx => hx.1 : Set.MapsTo (ContinuousMap.id X) (A \ Z) A)))
    (TopCat.ofHom (restrictPair (ContinuousMap.id X)
      (fun _ hx => h hx : Set.MapsTo (ContinuousMap.id X) B A)))
    rfl (isEmbedding_restrictPair_id _) (isEmbedding_restrictPair_id _)
    (isEmbedding_restrictPair_id _) ?_ ?_
  · rintro ⟨x, hxA, hxZ⟩ ⟨y, hyB⟩ hxy
    obtain rfl : x = y := congrArg Subtype.val hxy
    exact ⟨⟨x, hyB, hxZ⟩, rfl, rfl⟩
  · rw [Set.eq_univ_iff_forall]
    rintro ⟨x, hxA⟩
    by_cases hx : x ∈ closure Z
    · refine Or.inr (mem_interior.2 ⟨Subtype.val ⁻¹' O, ?_, hO.preimage continuous_subtype_val,
        hZO ⟨hx, hxA⟩⟩)
      rintro ⟨y, hyA⟩ hy
      exact ⟨⟨y, hOB ⟨hy, hyA⟩⟩, rfl⟩
    · refine Or.inl (mem_interior.2 ⟨Subtype.val ⁻¹' (closure Z)ᶜ, ?_,
        isClosed_closure.isOpen_compl.preimage continuous_subtype_val, hx⟩)
      rintro ⟨y, hyA⟩ hy
      exact ⟨⟨y, hyA, fun hyZ => hy (subset_closure hyZ)⟩, rfl⟩

/-- **Excision.**  Let `B ⊆ A` be subsets of a space and let `Z` be a set whose closure in `A`
lies in the interior of `B` in `A`, in the form: an open set `O` contains the part in `A` of the
closure of `Z`, and its part in `A` lies in `B`.  Then the inclusion of pairs
`(A \ Z, B \ Z) → (A, B)` induces isomorphisms `H_n(A \ Z, B \ Z; R) → H_n(A, B; R)`. -/
theorem relativeHomology.isIso_map_excision {A B Z O : Set X} (h : B ⊆ A) (hO : IsOpen O)
    (hZO : closure Z ∩ A ⊆ O) (hOB : O ∩ A ⊆ B) (n : ℕ) :
    IsIso (relativeHomology.map R (ContinuousMap.id X)
      (Set.sdiff_subset_sdiff_left h : B \ Z ⊆ A \ Z) h (fun _ hx => hx.1) (fun _ hx => hx.1) n) := by
  have := quasiIso_relativeChainMap_excision R (Z := Z) h hO hZO hOB
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).1 inferInstance

/-- A continuous map which is the underlying map of a homotopy equivalence induces a
quasi-isomorphism of singular chain complexes. -/
theorem quasiIso_singularChainMap_of_homotopyEquiv (f : C(X, Y))
    (e : ContinuousMap.HomotopyEquiv X Y) (hf : ∀ x, e x = f x) :
    QuasiIso (singularChainMap R f) := by
  have hef : e.toFun = f := ContinuousMap.ext hf
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h := (singularHomologyIsoOfHomotopyEquiv (C := ModuleCat.{max u v} R)
    (ModuleCat.of R (ULift.{u} R)) n e).isIso_hom
  rw [← hef]
  exact h

/-- A continuous map between contractible spaces induces a quasi-isomorphism of singular chain
complexes. -/
theorem quasiIso_singularChainMap_of_contractibleSpace [ContractibleSpace X] [ContractibleSpace Y]
    (f : C(X, Y)) : QuasiIso (singularChainMap R f) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isIso_singularHomologyFunctor_zero_map (C := ModuleCat.{max u v} R)
      (TopCat.ofHom f) (ModuleCat.of R (ULift.{u} R))
  · have hX := isZero_singularHomologyFunctor_of_contractibleSpace (C := ModuleCat.{max u v} R)
      (ModuleCat.of R (ULift.{u} R)) hn.ne' X
    have hY := isZero_singularHomologyFunctor_of_contractibleSpace (C := ModuleCat.{max u v} R)
      (ModuleCat.of R (ULift.{u} R)) hn.ne' Y
    exact ⟨⟨0, hX.eq_of_src _ _, hY.eq_of_src _ _⟩⟩

/-- The chain map induced by the inclusion of a subset into itself is a quasi-isomorphism. -/
theorem quasiIso_singularChainMap_restrictPair_id_self {A : Set X}
    (hA : Set.MapsTo (ContinuousMap.id X) A A) :
    QuasiIso (singularChainMap R (restrictPair (ContinuousMap.id X) hA)) := by
  have h : singularChainMap R (restrictPair (ContinuousMap.id X) hA) = 𝟙 _ := singularChainMap_id R
  rw [h]
  infer_instance

/-- Composition of maps on relative homology induced by inclusions of pairs. -/
theorem relativeHomology.map_id_comp_map_id {A B A' B' A'' B'' : Set X} (h : B ⊆ A)
    (h' : B' ⊆ A') (h'' : B'' ⊆ A'') (hA : Set.MapsTo (ContinuousMap.id X) A A')
    (hB : Set.MapsTo (ContinuousMap.id X) B B') (hA' : Set.MapsTo (ContinuousMap.id X) A' A'')
    (hB' : Set.MapsTo (ContinuousMap.id X) B' B'') (hA'' : Set.MapsTo (ContinuousMap.id X) A A'')
    (hB'' : Set.MapsTo (ContinuousMap.id X) B B'') (n : ℕ) :
    relativeHomology.map R (ContinuousMap.id X) h h' hA hB n ≫
        relativeHomology.map R (ContinuousMap.id X) h' h'' hA' hB' n =
      relativeHomology.map R (ContinuousMap.id X) h h'' hA'' hB'' n :=
  (relativeHomology.map_comp R (ContinuousMap.id X) (ContinuousMap.id X) h h' h'' hA hB hA' hB'
    n).symm

/-- **Excision**, for a pair given as `(A', B')` with `A' = A \ Z` and `B' = B \ Z`. -/
theorem relativeHomology.isIso_map_excision' {A B Z O A' B' : Set X} (h : B ⊆ A) (h' : B' ⊆ A')
    (hA' : A' = A \ Z) (hB' : B' = B \ Z) (hO : IsOpen O) (hZO : closure Z ∩ A ⊆ O)
    (hOB : O ∩ A ⊆ B) (hA : Set.MapsTo (ContinuousMap.id X) A' A)
    (hB : Set.MapsTo (ContinuousMap.id X) B' B) (n : ℕ) :
    IsIso (relativeHomology.map R (ContinuousMap.id X) h' h hA hB n) := by
  subst hA' hB'
  exact relativeHomology.isIso_map_excision R h hO hZO hOB n

section Embedding

variable {K : Type*} [TopologicalSpace K] {σ : K → X}

/-- The image under a topological embedding of a contractible subspace is contractible. -/
theorem contractibleSpace_image (hσ : Topology.IsEmbedding σ) (S : Set K) [ContractibleSpace S]
    {S' : Set X} (hS : S' = σ '' S) : ContractibleSpace S' := by
  subst hS
  exact (hσ.homeomorphImage S).symm.contractibleSpace

/-- If the inclusion of a subset `S` into a subset `T` of a space `K` is a homotopy equivalence,
then for a topological embedding `σ` of `K` the inclusion of `σ(S)` into `σ(T)` induces a
quasi-isomorphism of singular chain complexes. -/
theorem quasiIso_singularChainMap_restrictPair_of_image (hσ : Topology.IsEmbedding σ)
    {S T : Set K} (e : ContinuousMap.HomotopyEquiv S T) (he : ∀ x, (e x : K) = x)
    {S' T' : Set X} (hS : S' = σ '' S) (hT : T' = σ '' T)
    (hST : Set.MapsTo (ContinuousMap.id X) S' T') :
    QuasiIso (singularChainMap R (restrictPair (ContinuousMap.id X) hST)) := by
  subst hS hT
  refine quasiIso_singularChainMap_of_homotopyEquiv R _
    ((hσ.homeomorphImage S).symm.toHomotopyEquiv.trans
      (e.trans (hσ.homeomorphImage T).toHomotopyEquiv)) ?_
  rintro ⟨_, a, ha, rfl⟩
  have h1 : (hσ.homeomorphImage S).symm ⟨σ a, a, ha, rfl⟩ = ⟨a, ha⟩ :=
    (hσ.homeomorphImage S).symm_apply_eq.2 (Subtype.ext rfl)
  apply Subtype.ext
  change σ ((e ((hσ.homeomorphImage S).symm ⟨σ a, a, ha, rfl⟩) : T) : K) = σ a
  rw [h1, he]

/-- For an inducing map `σ` of a `T₁` space `K`, a closed subset `Z` of `K` and a point `c` of `K`
outside `Z`, some open set contains the closure of `σ(Z)` within the range of `σ` and misses
`σ(c)`. -/
theorem exists_isOpen_closure_image_inter_range_subset [T1Space K] (hσ : Topology.IsInducing σ)
    {Z : Set K} (hZ : IsClosed Z) {c : K} (hc : c ∉ Z) :
    ∃ O : Set X, IsOpen O ∧ closure (σ '' Z) ∩ range σ ⊆ O ∧ σ c ∉ O := by
  obtain ⟨O, hO, hOc⟩ := hσ.isOpen_iff.1 (isOpen_compl_singleton (x := c))
  refine ⟨O, hO, ?_, fun h => ?_⟩
  · rintro _ ⟨hx, a, rfl⟩
    have ha : a ∈ closure Z := by
      rw [hσ.closure_eq_preimage_closure_image]
      exact hx
    rw [hZ.closure_eq] at ha
    have : a ∈ σ ⁻¹' O := by
      rw [hOc]
      exact fun hac => hc (hac ▸ ha)
    exact this
  · have : c ∈ σ ⁻¹' O := h
    rw [hOc] at this
    exact this rfl

end Embedding

section Triple

variable (A B₁ B₂ : Set X) (h₁ : B₁ ⊆ A) (h₂ : B₂ ⊆ B₁)

/-- The short complex `S_*(B₁, B₂; R) → S_*(A, B₂; R) → S_*(A, B₁; R)` of relative singular chain
complexes of a triple of subsets `B₂ ⊆ B₁ ⊆ A`, with the maps induced by the inclusions. -/
noncomputable def tripleShortComplex : ShortComplex (ChainComplex (ModuleCat.{max u v} R) ℕ) :=
  ShortComplex.mk
    (relativeChainMap R (ContinuousMap.id X) h₂ (h₂.trans h₁) (fun _ hx => h₁ hx)
      (fun _ hx => hx))
    (relativeChainMap R (ContinuousMap.id X) (h₂.trans h₁) h₁ (fun _ hx => hx)
      (fun _ hx => h₂ hx))
    (by
      unfold relativeChainMap
      exact SingularHomology.cokernel_map_comp_cokernel_map_eq_zero _ _ _ _ _
        (singularChainMap_id R) _ _)

/-- The sequence `0 → S_*(B₁, B₂; R) → S_*(A, B₂; R) → S_*(A, B₁; R) → 0` of a triple is short
exact. -/
theorem tripleShortComplex_shortExact : (tripleShortComplex R A B₁ B₂ h₁ h₂).ShortExact := by
  have hk : inclusionChainMap R B₁ B₂ h₂ ≫ inclusionChainMap R A B₁ h₁ =
      inclusionChainMap R A B₂ (h₂.trans h₁) := by
    unfold inclusionChainMap
    rw [← singularChainMap_comp]
    rfl
  exact SingularHomology.shortExact_cokernel_map (inclusionChainMap R B₁ B₂ h₂)
    (inclusionChainMap R A B₁ h₁) (inclusionChainMap R A B₂ (h₂.trans h₁)) hk _
    (singularChainMap_id R) _ (singularChainMap_id R)
    (by rw [hk, singularChainMap_id, Category.id_comp])
    (by rw [hk, singularChainMap_id, Category.comp_id])

/-- The connecting map `∂ : H_{n+1}(A, B₁; R) → H_n(B₁, B₂; R)` of the long exact homology
sequence of a triple of subsets `B₂ ⊆ B₁ ⊆ A`. -/
noncomputable def relativeHomology.tripleBoundary (n : ℕ) :
    relativeHomology R A B₁ h₁ (n + 1) ⟶ relativeHomology R B₁ B₂ h₂ n :=
  (tripleShortComplex_shortExact R A B₁ B₂ h₁ h₂).δ (n + 1) n rfl

/-- If the relative homology of `(A, B₂)` vanishes in all degrees, the connecting map
`H_{n+1}(A, B₁; R) → H_n(B₁, B₂; R)` of the triple is an isomorphism. -/
theorem relativeHomology.isIso_tripleBoundary
    (hz : ∀ k, IsZero (relativeHomology R A B₂ (h₂.trans h₁) k)) (n : ℕ) :
    IsIso (relativeHomology.tripleBoundary R A B₁ B₂ h₁ h₂ n) :=
  (tripleShortComplex_shortExact R A B₁ B₂ h₁ h₂).isIso_δ (n + 1) n rfl (hz _) (hz _)

/-- If `H_0(A, B₂; R)` vanishes then so does `H_0(A, B₁; R)`, for `B₂ ⊆ B₁ ⊆ A`. -/
theorem relativeHomology.isZero_zero_of_triple
    (hz : IsZero (relativeHomology R A B₂ (h₂.trans h₁) 0)) :
    IsZero (relativeHomology R A B₁ h₁ 0) := by
  exact @IsZero.of_epi _ _ _ _ _
    (HomologicalComplex.homologyMap (tripleShortComplex R A B₁ B₂ h₁ h₂).g 0)
    (tripleShortComplex_shortExact R A B₁ B₂ h₁ h₂).epi_homologyMap_g_zero hz

/-- The connecting map of a triple on elements: if, modulo chains of `B₂`, the boundary of a chain
`x₂` of `A` is the image of a chain `x₁` of `B₁`, then the connecting map
`H_{n+1}(A, B₁) → H_n(B₁, B₂)` sends the class of `x₂` modulo `B₁` to the class of `x₁` modulo
`B₂`. -/
theorem relativeHomology.tripleBoundary_cycleClass (n : ℕ)
    (x₂ : (singularChainComplexB R A).X (n + 1)) (x₁ : (singularChainComplexB R B₁).X n)
    (hx : ((toRelativeChainComplex R A B₂ (h₂.trans h₁)).f n).hom
        (((inclusionChainMap R A B₁ h₁).f n).hom x₁) =
      ((toRelativeChainComplex R A B₂ (h₂.trans h₁)).f n).hom
        (((singularChainComplexB R A).d (n + 1) n).hom x₂)) :
    (relativeHomology.tripleBoundary R A B₁ B₂ h₁ h₂ n).hom
        (cycleClass R (relativeChainComplex R A B₁ h₁) (n + 1)
          (((toRelativeChainComplex R A B₁ h₁).f (n + 1)).hom x₂)) =
      cycleClass R (relativeChainComplex R B₁ B₂ h₂) n
        (((toRelativeChainComplex R B₁ B₂ h₂).f n).hom x₁) := by
  have hg : ((tripleShortComplex R A B₁ B₂ h₁ h₂).g.f (n + 1)).hom
      (((toRelativeChainComplex R A B₂ (h₂.trans h₁)).f (n + 1)).hom x₂) =
        ((toRelativeChainComplex R A B₁ h₁).f (n + 1)).hom x₂ := by
    have hid : singularChainMap R (restrictPair (ContinuousMap.id X)
        (fun _ hx => hx : Set.MapsTo (ContinuousMap.id X) A A)) = 𝟙 _ := singularChainMap_id R
    have h := congrArg (fun φ => (φ.f (n + 1)).hom x₂)
      (toRelativeChainComplex_relativeChainMap R (ContinuousMap.id X) (h₂.trans h₁) h₁
        (fun _ hx => hx) (fun _ hx => h₂ hx))
    rw [hid, Category.id_comp] at h
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h
  have hf : ((tripleShortComplex R A B₁ B₂ h₁ h₂).f.f n).hom
      (((toRelativeChainComplex R B₁ B₂ h₂).f n).hom x₁) =
        ((toRelativeChainComplex R A B₂ (h₂.trans h₁)).f n).hom
          (((inclusionChainMap R A B₁ h₁).f n).hom x₁) := by
    have h := congrArg (fun φ => (φ.f n).hom x₁)
      (toRelativeChainComplex_relativeChainMap R (ContinuousMap.id X) h₂ (h₂.trans h₁)
        (fun _ hx => h₁ hx) (fun _ hx => hx))
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h
  have hd : ((relativeChainComplex R A B₂ (h₂.trans h₁)).d (n + 1) n).hom
      (((toRelativeChainComplex R A B₂ (h₂.trans h₁)).f (n + 1)).hom x₂) =
        ((toRelativeChainComplex R A B₂ (h₂.trans h₁)).f n).hom
          (((singularChainComplexB R A).d (n + 1) n).hom x₂) := by
    have h := congrArg (fun φ => φ.hom x₂)
      ((toRelativeChainComplex R A B₂ (h₂.trans h₁)).comm (n + 1) n)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h
  have key := δ_cycleClass R (tripleShortComplex_shortExact R A B₁ B₂ h₁ h₂) n
    (((toRelativeChainComplex R A B₂ (h₂.trans h₁)).f (n + 1)).hom x₂)
    (((toRelativeChainComplex R B₁ B₂ h₂).f n).hom x₁) (hf.trans (hx.trans hd.symm))
  rw [hg] at key
  exact key

/-- The connecting map of a triple `B₂ ⊆ B₁ ⊆ A` sends the class of a singular simplex of `A`
whose `0`-th face lies in `B₁` and whose other faces lie in `B₂` to the class of its `0`-th
face. -/
theorem relativeHomology.tripleBoundary_ofSimplex (n : ℕ)
    (σ : C(stdSimplex ℝ (Fin (n + 2)), X)) (hσ : ∀ x, σ x ∈ A)
    (h0 : ∀ x, σ (stdFace 0 x) ∈ B₁)
    (hface : ∀ i : Fin (n + 2), i ≠ 0 → ∀ x, σ (stdFace i x) ∈ B₂) :
    (relativeHomology.tripleBoundary R A B₁ B₂ h₁ h₂ n).hom
        (relativeHomology.ofSimplex R A B₁ h₁ (n + 1) σ) =
      relativeHomology.ofSimplex R B₁ B₂ h₂ n (σ.comp (stdFace 0)) := by
  rw [relativeHomology.ofSimplex_of_mem R A B₁ h₁ (n + 1) σ hσ,
    relativeHomology.ofSimplex_of_mem R B₁ B₂ h₂ n (σ.comp (stdFace 0)) h0]
  refine relativeHomology.tripleBoundary_cycleClass R A B₁ B₂ h₁ h₂ n _ _ ?_
  rw [inclusionChainMap_ofSimplex, singularChainComplexB.d_ofSimplex, map_sum,
    Fin.sum_univ_succ]
  have hrest : ∀ j : Fin (n + 1),
      ((toRelativeChainComplex R A B₂ (h₂.trans h₁)).f n).hom
        ((-1 : ℤ) ^ ((j.succ : Fin (n + 2)) : ℕ) •
          singularChainComplexB.ofSimplex R n ((corestrict σ A hσ).comp (stdFace j.succ))) = 0 := by
    intro j
    have h1 := inclusionChainMap_ofSimplex R A B₂ (h₂.trans h₁) n (σ.comp (stdFace j.succ))
      (hface j.succ (Fin.succ_ne_zero j))
    have h2 : corestrict (σ.comp (stdFace j.succ)) A
        (fun x => (h₂.trans h₁) (hface j.succ (Fin.succ_ne_zero j) x)) =
          (corestrict σ A hσ).comp (stdFace j.succ) := rfl
    rw [map_zsmul, ← h2, ← h1, toRelativeChainComplex_inclusionChainMap_apply, smul_zero]
  rw [Finset.sum_eq_zero (fun j _ => hrest j), add_zero]
  simp only [Fin.val_zero, pow_zero, one_smul]
  rfl

end Triple

end AlgebraicTopology
