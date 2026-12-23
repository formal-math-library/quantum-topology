import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Proofs.PrimeSum
import Canon.Published3.Manifold3.PrimeDecomposition
import Canon.TopManifold.PrimeDecomposition.Proofs.Irreducible

/-!
# The numbers of prime summands

The proofs of the universal pairing theorem cut a closed oriented three-manifold along disjoint
spheres into pieces which are capped by irreducible manifolds, and count the pieces.  Officially
the summands of a prime decomposition of the manifold are counted.  The numbers agree: each prime
decomposition gives a cut along spheres with its numbers.

The proofs count the summands `S¹ × S²` apart from the irreducible ones, so the first number is zero
at `S¹ × S²`, where the official divisor counts them, too.

## Main results

* `Published3.Links.PrimeSummands.pieceCount_eq`, `Published3.Links.PrimeSummands.summandCount_eq`:
  the number of the summands of each class.
* `Published3.Links.PrimeSummands.handleNumber_eq`: the number of the summands `S¹ × S²`.
-/

open Set Metric Function Topology TopManifold BordismB KneserMilnor UniversalPairing

universe u

namespace Published3.Links.PrimeSummands

open Published3.Manifold3

/-- The three-sphere. -/
private abbrev S3 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- The two-sphere. -/
private abbrev S2 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

section Parts

variable {ι : Type*} {A : ι → OrientedManifold.{u} 3} {M : OrientedManifold.{u} 3}
  {f : ∀ c, (A c).carrier → M.carrier}

/-- The points of one part that lie in a family of sets in the parts. -/
theorem mem_sUnion_iUnion_image (hf : ∀ c, IsOpenEmbedding (f c))
    (hd : Pairwise (Disjoint on fun c => range (f c))) (T : ∀ c, Set (Set (A c).carrier)) {c : ι}
    {y : (A c).carrier} : f c y ∈ ⋃₀ ⋃ c, (f c '' ·) '' T c ↔ y ∈ ⋃₀ T c := by
  constructor
  · rintro ⟨_, hS, hy⟩
    obtain ⟨d, S, hT, rfl⟩ := mem_iUnion.1 hS
    obtain ⟨z, hz, e⟩ := hy
    obtain rfl : d = c := by_contra fun h => disjoint_left.1 (hd h) ⟨z, rfl⟩ ⟨y, e.symm⟩
    exact ⟨S, hT, (hf _).injective e ▸ hz⟩
  · rintro ⟨S, hS, hy⟩
    exact ⟨_, mem_iUnion.2 ⟨c, S, hS, rfl⟩, mem_image_of_mem _ hy⟩

/-- Families of disjoint sets in the parts. -/
theorem pairwiseDisjoint_iUnion_image (hf : ∀ c, IsOpenEmbedding (f c))
    (hd : Pairwise (Disjoint on fun c => range (f c))) {T : ∀ c, Set (Set (A c).carrier)}
    (hT : ∀ c, (T c).PairwiseDisjoint id) : (⋃ c, (f c '' ·) '' T c).PairwiseDisjoint id := by
  intro S hS S' hS' hne
  obtain ⟨c, S, h1, rfl⟩ := mem_iUnion.1 hS
  obtain ⟨d, S', h2, rfl⟩ := mem_iUnion.1 hS'
  by_cases hcd : c = d
  · subst hcd
    exact disjoint_image_of_injective (hf c).injective
      (hT c h1 h2 fun e => hne (congrArg (f c '' ·) e))
  · exact (hd hcd).mono (image_subset_range _ _) (image_subset_range _ _)

variable [Finite ι]

/-- The number of nonempty sets in disjoint parts. -/
theorem ncard_iUnion_image (hf : ∀ c, IsOpenEmbedding (f c))
    (hd : Pairwise (Disjoint on fun c => range (f c))) {T : ∀ c, Set (Set (A c).carrier)}
    (hT : ∀ c, ∀ S ∈ T c, S.Nonempty) (hTf : ∀ c, (T c).Finite) :
    (⋃ c, (f c '' ·) '' T c).ncard = ∑ᶠ c, (T c).ncard := by
  rw [ncard_iUnion_of_finite fun c => (hTf c).image _]
  · exact finsum_congr fun c => ncard_image_of_injective _ (image_injective.2 (hf c).injective)
  · refine fun c d hcd => disjoint_left.2 ?_
    rintro _ ⟨S, hS, rfl⟩ ⟨T', -, hT'⟩
    have h := (hd hcd).mono (image_subset_range (f c) S) (image_subset_range (f d) T')
    rw [show f d '' T' = f c '' S from hT'] at h
    exact ((hT c S hS).image (f c)).ne_empty (disjoint_self.1 h)

/-- **Decompositions of disjoint parts** give one of the whole. -/
theorem exists_isDecomposition_parts (hf : ∀ c, IsOpenEmbedding (f c))
    (ho : ∀ c, (A c).orientation.PreservesOn M.orientation (f c) univ)
    (hd : Pairwise (Disjoint on fun c => range (f c))) (hc : ⋃ c, range (f c) = univ)
    {F : ∀ c, Set (Set (A c).carrier)} (hF : ∀ c, IsDecomposition (F c))
    (hFf : ∀ c, (cutComponents (F c)).Finite) :
    ∃ G : Set (Set M.carrier), IsDecomposition G ∧
      excess G - 1 = ∑ᶠ c, (excess (F c) - 1) ∧
      ∀ Y : OrientedManifold.{u} 3, capCount G Y = ∑ᶠ c, capCount (F c) Y := by
  have hT2 (c : ι) := (A c).isTopologicalManifold.t2Space
  have hlc (c : ι) := (A c).isTopologicalManifold.locallyPathConnectedSpace
  have hopen {c : ι} {P : Set (A c).carrier} (hP : P ∈ cutComponents (F c)) : IsOpen P :=
    (hF c).isSphereFamily.isOpen_of_mem hP
  have hcomp : cutComponents (⋃ c, (f c '' ·) '' F c) =
      ⋃ c, (f c '' ·) '' cutComponents (F c) := by
    refine cutComponents_eq_of_partition ?_ ?_ ?_ (pairwiseDisjoint_iUnion_image hf hd fun c =>
      pairwiseDisjoint_cutComponents) ?_
    · intro P hPc
      obtain ⟨c, P, hP, rfl⟩ := mem_iUnion.1 hPc
      exact (hf c).isOpenMap P (hopen hP)
    · intro P hPc
      obtain ⟨c, P, hP, rfl⟩ := mem_iUnion.1 hPc
      exact (cutComponents_spec hP).1.image _ (hf c).continuous.continuousOn
    · intro P hPc
      obtain ⟨c, P, hP, rfl⟩ := mem_iUnion.1 hPc
      exact (cutComponents_spec hP).2.1.image _
    · ext x
      obtain ⟨c, y, rfl⟩ := mem_iUnion.1 (hc ▸ mem_univ x)
      rw [mem_sUnion_iUnion_image hf hd, sUnion_cutComponents, cut, cut, mem_compl_iff,
        mem_compl_iff, mem_sUnion_iUnion_image hf hd]
  refine ⟨⋃ c, (f c '' ·) '' F c, ⟨⟨finite_iUnion fun c =>
    (hF c).isSphereFamily.finite.image _, pairwiseDisjoint_iUnion_image hf hd fun c =>
      (hF c).isSphereFamily.pairwiseDisjoint, fun S hSc => ?_⟩, fun P hPc => ?_⟩, ?_, fun Y => ?_⟩
  · obtain ⟨c, S, hS, rfl⟩ := mem_iUnion.1 hSc
    obtain ⟨k, hk, rfl⟩ := (hF c).isSphereFamily.isBicollared S hS
    exact ⟨f c ∘ k, (hf c).comp hk, range_comp (f c) fun x => k (x, (0 : ℝ))⟩
  · rw [hcomp] at hPc
    obtain ⟨c, P, hP, rfl⟩ := mem_iUnion.1 hPc
    obtain ⟨k, hk⟩ := exists_isPuncturedCopy_of_image (hf c) (ho c) (hopen hP)
      (cutComponents_spec hP).2.1
    exact hk.isGoodPiece (hopen hP) ((hF c).isGoodPiece P hP)
  · have := Fintype.ofFinite ι
    rw [excess, hcomp, ncard_iUnion_image hf hd (fun c S hS =>
      ((hF c).isSphereFamily.isBicollared S hS).isConnected.nonempty) fun c =>
        (hF c).isSphereFamily.finite, ncard_iUnion_image hf hd (fun c P hP =>
          (cutComponents_spec hP).2.1) hFf]
    simp only [finsum_eq_sum_of_fintype, excess, add_sub_cancel_right, Finset.sum_sub_distrib]
    push_cast
    rfl
  · have hset : {P ∈ cutComponents (⋃ c, (f c '' ·) '' F c) | CapsTo P Y} =
        ⋃ c, (f c '' ·) '' {P ∈ cutComponents (F c) | CapsTo P Y} := by
      rw [hcomp]
      ext P
      constructor
      · rintro ⟨hPc, hY⟩
        obtain ⟨c, P, hP, rfl⟩ := mem_iUnion.1 hPc
        exact mem_iUnion.2 ⟨c, P, ⟨hP, (isPuncturedCopy_image (hf c) (ho c) (hopen hP)).capsTo
          ((hf c).isOpenMap P (hopen hP)) hY⟩, rfl⟩
      · intro hPc
        obtain ⟨c, P, ⟨hP, hY⟩, rfl⟩ := mem_iUnion.1 hPc
        obtain ⟨k, hk⟩ := exists_isPuncturedCopy_of_image (hf c) (ho c) (hopen hP)
          (cutComponents_spec hP).2.1
        exact ⟨mem_iUnion.2 ⟨c, P, hP, rfl⟩, hk.capsTo (hopen hP) hY⟩
    rw [capCount, hset, ncard_iUnion_image hf hd (fun c P hP => (cutComponents_spec hP.1).2.1)
      fun c => (hFf c).subset fun P hP => hP.1]
    rfl

end Parts

/-- The summands of a compact connected sum are compact. -/
theorem compactSpace_of_mem : ∀ (L : List (OrientedManifold.{u} 3)) (N : OrientedManifold.{u} 3)
    [CompactSpace N.carrier] [ConnectedSpace N.carrier], IsIteratedConnectedSum L N →
      ∀ P ∈ L, CompactSpace P.carrier
  | [], _, _, _, _, _, hP => absurd hP List.not_mem_nil
  | [Q], _, _, _, ⟨e, _⟩, P, hP => by
    obtain rfl := List.mem_singleton.1 hP
    exact e.symm.compactSpace
  | Q :: Q' :: L, _, _, _, ⟨K, hK, h⟩, P, hP => by
    obtain ⟨⟨h1, -⟩, h2, h3⟩ := compactSpace_connectedSpace_summands h
    obtain rfl | hP := List.mem_cons.1 hP
    · exact h1
    · exact compactSpace_of_mem (Q' :: L) K hK P hP

variable {N : OrientedManifold.{0} 3} [CompactSpace N.carrier] [ConnectedSpace N.carrier]

/-- The product of a circle and a sphere is not irreducible. -/
theorem not_isIrreducible (Φ : N.carrier ≃ₜ Circle × S2) :
    ¬ Manifold3.IsIrreducible N.carrier := by
  intro h
  obtain ⟨F, hF, he, -⟩ := exists_decomposition_of_circle_prod_sphere Φ
  have h0 : IsDecomposition (∅ : Set (Set N.carrier)) := isDecomposition_empty (.inr ⟨N,
    ⟨‹_›, id, ⟨isOpen_univ.isOpenEmbedding_subtypeVal, by simp⟩,
      preservesOn_id N.isTopologicalManifold _ isOpen_univ⟩, h⟩)
  have h1 := he.symm.trans (hF.isEquivalent h0).1
  simp [excess, cutComponents_empty] at h1

open scoped Classical in
/-- **A connected sum of primes** has a decomposition which counts them. -/
theorem exists_isDecomposition (L : List (OrientedManifold.{0} 3)) (hL : ∀ P ∈ L, IsPrime P)
    (h : IsIteratedConnectedSum L N) : ∃ F : Set (Set N.carrier), IsDecomposition F ∧
      excess F = L.countP (fun P => Nonempty (P.carrier ≃ₜ Circle × S2)) ∧
      ∀ Y : OrientedManifold.{0} 3, ¬ Nonempty (Y.carrier ≃ₜ S3) →
        ¬ Nonempty (Y.carrier ≃ₜ Circle × S2) →
          capCount F Y = L.countP fun P => P.Homeomorphic Y := by
  obtain rfl | hL0 := eq_or_ne L []
  · obtain ⟨Φ⟩ := h
    have ht : IsTrivialPiece (univ : Set N.carrier) := isTrivialPiece_univ Φ
    refine ⟨∅, isDecomposition_empty (.inl ht), by simp [excess, cutComponents_empty],
      fun Y hY _ => ?_⟩
    rw [capCount, cutComponents_empty, List.countP_nil]
    refine (ncard_eq_zero ((finite_singleton univ).subset fun U hU => hU.1)).2
      (eq_empty_of_forall_notMem ?_)
    rintro _ ⟨rfl, hc⟩
    exact hY (hc.nonempty_homeomorph_of_trivial ht)
  · have key (P) (hP : P ∈ L) : Manifold3.IsIrreducible P.carrier ∨
        Nonempty (P.carrier ≃ₜ Circle × S2) := by
      have := compactSpace_of_mem L N h P hP
      have := (hL P hP).1
      exact isIrreducible_or_homeomorph_circle_prod_sphere_of_isPrime_proved P (hL P hP)
    obtain ⟨F, hF, he, hc⟩ := exists_decomposition_of_isIterated L N hL0 key h
    refine ⟨F, hF, he.trans (congrArg Nat.cast (List.countP_congr fun P hP => ?_)),
      fun Y hY hY' => (hc Y hY).trans (List.countP_congr fun P hP => ?_)⟩
    · have := compactSpace_of_mem L N h P hP
      have := (hL P hP).1
      simp only [decide_eq_true_eq]
      exact ⟨(key P hP).resolve_left, fun ⟨Φ⟩ => not_isIrreducible Φ⟩
    · simp only [decide_eq_true_eq]
      refine and_iff_right_of_imp fun ⟨Φ, _⟩ => (key P hP).resolve_right fun ⟨Ψ⟩ => hY' ?_
      exact ⟨Φ.symm.trans Ψ⟩

omit [CompactSpace N.carrier] [ConnectedSpace N.carrier]

/-- **A prime decomposition** gives a decomposition by spheres which has its numbers. -/
theorem exists_isDecomposition_of_primeDecomposition {M : OrientedManifold.{0} 3}
    [CompactSpace M.carrier] (D : PrimeDecomposition M) :
    ∃ F : Set (Set M.carrier), IsDecomposition F ∧
      excess F - 1 + Nat.card (ConnectedComponents M.carrier) = D.circleSphereNumber ∧
      ∀ Y : OrientedManifold.{0} 3, ¬ Nonempty (Y.carrier ≃ₜ S3) →
        ¬ Nonempty (Y.carrier ≃ₜ Circle × S2) → capCount F Y = D.divisor Y := by
  classical
  have := M.isTopologicalManifold.t2Space
  have := M.isTopologicalManifold.locallyPathConnectedSpace
  have : Finite (ConnectedComponents M.carrier) := finite_of_compact_of_discrete
  choose N f hf hr ho hs using D.isSum
  have hN (c) : CompactSpace (N c).carrier ∧ ConnectedSpace (N c).carrier := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    have h1 : f x '' univ = connectedComponent x :=
      image_univ.trans ((hr x).trans connectedComponents_preimage_singleton)
    refine ⟨isCompact_univ_iff.1 ((hf x).isInducing.isCompact_iff.2 ?_),
      connectedSpace_iff_univ.2 ⟨?_, (hf x).isInducing.isPreconnected_image.1 ?_⟩⟩
    · exact h1 ▸ isClosed_connectedComponent.isCompact
    · exact image_nonempty.1 (h1.symm ▸ isConnected_connectedComponent.nonempty)
    · exact h1 ▸ isPreconnected_connectedComponent
  have hNc (c) := (hN c).1
  have hNp (c) := (hN c).2
  have hT2 (c) := (N c).isTopologicalManifold.t2Space
  have hlc (c) := (N c).isTopologicalManifold.locallyPathConnectedSpace
  choose F hF he hc using fun c =>
    exists_isDecomposition (D.summands c) (fun P hP => (D.isPrime c P hP).1) (hs c)
  obtain ⟨G, hG, h1, h2⟩ := exists_isDecomposition_parts hf ho (fun c d hcd => by
    simp only [Function.onFun, hr]
    exact (disjoint_singleton.2 hcd).preimage _) (iUnion_eq_univ_iff.2 fun x =>
      ⟨ConnectedComponents.mk x, by rw [hr]; rfl⟩) hF
        fun c => (hF c).isSphereFamily.finite_cutComponents
  refine ⟨G, hG, ?_, fun Y hY hY' => (h2 Y).trans (finsum_congr fun c => hc c Y hY hY')⟩
  have := Fintype.ofFinite (ConnectedComponents M.carrier)
  rw [h1, PrimeDecomposition.circleSphereNumber]
  simp [finsum_eq_sum_of_fintype, he, Finset.sum_sub_distrib]

variable {X : ClosedOrientedManifold 3} (D : PrimeDecomposition (toTopological X))

/-- The sphere is no summand. -/
theorem divisor_eq_zero {Y : OrientedManifold.{0} 3} (hY : Nonempty (Y.carrier ≃ₜ S3)) :
    D.divisor Y = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun c => List.countP_eq_zero.2 fun P hP => ?_
  simp only [decide_eq_true_eq]
  exact fun ⟨Φ, _⟩ => (D.isPrime c P hP).2 (hY.map Φ.trans)

/-- **The number of products of a circle and a sphere.** -/
theorem handleNumber_eq : handleNumber (DiffeoClass.mk X) = D.circleSphereNumber := by
  have : CompactSpace (toTopological X).carrier := X.compactSpace
  obtain ⟨F, hF, h, -⟩ := exists_isDecomposition_of_primeDecomposition D
  exact (handleNumber_mk X hF).trans h

/-- The pieces of a decomposition are not capped by the product of a circle and a sphere. -/
theorem capCount_eq_zero {M Y : OrientedManifold.{0} 3} {F : Set (Set M.carrier)}
    (hF : IsDecomposition F) (hS : ¬ Nonempty (Y.carrier ≃ₜ S3)) (Φ : Y.carrier ≃ₜ Circle × S2) :
    capCount F Y = 0 := by
  have := M.isTopologicalManifold.t2Space
  have := M.isTopologicalManifold.locallyPathConnectedSpace
  by_contra h
  obtain ⟨U, hU, hc⟩ := nonempty_of_ncard_ne_zero h
  obtain ⟨hUc, hUn, -⟩ := cutComponents_spec hU
  have := hc.1
  have : ConnectedSpace Y.carrier := by
    obtain ⟨-, g, hg, -⟩ := hc
    have : PreconnectedSpace Y.carrier := hg.preconnectedSpace Y.isTopologicalManifold hUc
    exact ⟨⟨g hUn.some⟩⟩
  obtain ht | ⟨Z, hZ, hi⟩ := hF.isGoodPiece U hU
  · exact hS (hc.nonempty_homeomorph_of_trivial ht)
  · obtain ⟨Ψ, -⟩ := hZ.unique (hF.isSphereFamily.isOpen_of_mem hU) hUc hUn hc
    exact not_isIrreducible Φ (Manifold3.forall_bicollar_exists_ball_of_homeomorph Ψ hi)

variable (P : ClosedOrientedManifold 3)

open scoped Classical in
/-- **The number of summands of each class.**  The proofs do not count the products of a circle and
a sphere. -/
theorem summandCount_eq : summandCount (DiffeoClass.mk X) (DiffeoClass.mk P) =
    if Nonempty (P.carrier ≃ₜ Circle × S2) then 0 else D.divisor (toTopological P) := by
  have : CompactSpace (toTopological X).carrier := X.compactSpace
  obtain ⟨F, hF, -, h⟩ := exists_isDecomposition_of_primeDecomposition D
  rw [summandCount_mk_apply X P hF]
  split_ifs with hS hP hP
  · rfl
  · exact (divisor_eq_zero D hS).symm
  · exact capCount_eq_zero hF hS hP.some
  · exact h _ hS hP

open scoped Classical in
/-- **The number of pieces** which a closed manifold caps. -/
theorem pieceCount_eq : pieceCount X P =
    if Nonempty (P.carrier ≃ₜ Circle × S2) then 0 else D.divisor (toTopological P) := by
  rw [← summandCount_eq D, summandCount_mk_apply X P (isDecomposition_decomposition X), pieceCount]

end Published3.Links.PrimeSummands
