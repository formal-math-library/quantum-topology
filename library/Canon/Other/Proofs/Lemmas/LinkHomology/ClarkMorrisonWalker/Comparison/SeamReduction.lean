import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SeamAnnulus

/-!
# Dotted cobordisms exhaust markless diagrams

Modulo the dotted relations every surface between markless diagrams is a combination of surfaces
without seams: cut the seams off one by one as seamed annuli and replace these by dotted discs.

## Main results

* `ClarkMorrisonWalker.plainHom_surjective`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory BarNatan ComponentData Sum DisorientedSurface LocalPictures DottedDescent

variable {R : Type} [CommRing R] {ω : Rˣ} {S T : DisorientedSmoothing}
  [IsEmpty S.Mark] [IsEmpty T.Mark]

/-- A surface without seams between markless diagrams is that of a cobordism. -/
theorem exists_isHomeomorphic_plainSurface (f : DisorientedSurface S T) [IsEmpty f.Seam] :
    ∃ g : Cobordism (Smoothing.ofCircles S.Circle) (Smoothing.ofCircles T.Circle),
      f.IsHomeomorphic (plainSurface g) := by
  classical
  have hF : IsClosedFamily ∅ (f.seamRegions.map (ComponentData.map flatAtom)) := by
    have hf := f.isClosedFamily_seamRegions
    refine ⟨fun a => ?_, fun p hp => ?_⟩
    · rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter, if_neg (by simp)]
      obtain ⟨b, rfl⟩ : ∃ b, flatAtom (S := S) (T := T) (Z := f.Seam) b = a := by
        rcases a with a | a
        exacts [⟨inl a, rfl⟩, ⟨inr (inl a), rfl⟩]
      refine (Multiset.countP_congr rfl fun p _ => propext ?_).trans
        ((hf.countP_eq b).trans (if_neg (Finset.notMem_empty _)))
      exact flatAtom_injective.mem_finset_image
    · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
      obtain ⟨g, hg⟩ := hf.hasGenus q hq
      refine ⟨g, ?_⟩
      rw [map_degree, map_boundary, Finset.card_image_of_injective _ flatAtom_injective]
      exact hg
  refine ⟨familyCobordism hF, isHomeomorphic_of_flat ?_⟩
  rw [flat_plainSurface, flat, ← map_scale_seamRegions f]
  simp only [familyCobordism, Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ => ComponentData.ext ?_ rfl rfl
  show p.boundary.image flatAtom =
    ((p.boundary.image flatAtom).image (Sum.map id inl)).image circleAtom
  rw [Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun a _ => ?_
  rcases a with a | a | ⟨z, -⟩
  exacts [rfl, rfl, isEmptyElim z]

/-- A picture without seams glued beside a product is in the image of the dotted cobordisms. -/
theorem ofSurface_insertPicture_mem_range {M : DisorientedSmoothing}
    [IsEmpty M.Mark] (Q : DisorientedSurface M DisorientedSmoothing.empty) [IsEmpty Q.Seam] :
    (DisorientedLocalCob.ofSurface (insertPicture T Q) :
      (DisorientedLocalCob.of _ : DottedSurfaceCob R ω) ⟶ DisorientedLocalCob.of T) ∈
      LinearMap.range (plainHom R ω (S := DisorientedSmoothing.disjointUnion T M) (T := T)) := by
  obtain ⟨P, hP⟩ := exists_isHomeomorphic_plainSurface Q
  exact ⟨_, (plainHom_localClass _).trans (ofSurface_congr (isHomeomorphic_insertPicture hP).symm)⟩

/-- The class of a surface between markless diagrams is a combination of seamless ones. -/
theorem ofSurface_mem_range (n : ℕ) :
    ∀ {S T : DisorientedSmoothing} [IsEmpty S.Mark] [IsEmpty T.Mark]
      (f : DisorientedSurface S T), Fintype.card f.Seam = n →
        (DisorientedLocalCob.ofSurface f :
          (DisorientedLocalCob.of S : DottedSurfaceCob R ω) ⟶ DisorientedLocalCob.of T) ∈
          LinearMap.range (plainHom R ω (S := S) (T := T)) := by
  induction n with
  | zero =>
    intro S T _ _ f hf
    have : IsEmpty f.Seam := Fintype.card_eq_zero_iff.1 hf
    obtain ⟨g, hg⟩ := exists_isHomeomorphic_plainSurface f
    exact ⟨_, (plainHom_localClass _).trans (ofSurface_congr hg.symm)⟩
  | succ n ih =>
    intro S T _ _ f hf
    obtain ⟨z⟩ : Nonempty f.Seam := Fintype.card_pos_iff.1 (by omega)
    have : IsEmpty (DisorientedSmoothing.disjointUnion T
        (DisorientedSmoothing.ofCircles Bool)).Mark :=
      inferInstanceAs (IsEmpty (T.Mark ⊕ Empty))
    obtain ⟨u, hu⟩ := ih (openSeam f z) (by
      show Fintype.card {w : f.Seam // w ≠ z} = n
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      omega)
    have key : ∀ b, (DisorientedLocalCob.ofSurface (openSeam f z) :
        (DisorientedLocalCob.of S : DottedSurfaceCob R ω) ⟶ DisorientedLocalCob.of _) ≫
          DisorientedLocalCob.ofSurface (insertPicture T (dottedPair b)) ∈
        LinearMap.range (plainHom R ω (S := S) (T := T)) := fun b => by
      obtain ⟨v, hv⟩ := ofSurface_insertPicture_mem_range (R := R) (ω := ω) (T := T)
        (M := DisorientedSmoothing.ofCircles Bool) (dottedPair b)
      exact ⟨localComp u v, by rw [plainHom_localComp, hu, hv]⟩
    rw [← ofSurface_congr (isHomeomorphic_openSeam_stack f z),
      ← DisorientedLocalCob.ofSurface_comp, ofSurface_insertPicture_seamAnnulus R ω
        (rels := dottedDisorientedRelations R ω) (Set.subset_insert _ _) T,
      Preadditive.comp_add, Linear.comp_smul, Linear.comp_smul]
    exact add_mem (Submodule.smul_mem _ _ (key true)) (Submodule.smul_mem _ _ (key false))

omit [IsEmpty S.Mark] [IsEmpty T.Mark] in
/-- A submodule with the classes of all surfaces has those of all combinations. -/
theorem ofCombination_mem {p : Submodule R
    ((DisorientedLocalCob.of S : DottedSurfaceCob R ω) ⟶ DisorientedLocalCob.of T)}
    (h : ∀ f, DisorientedLocalCob.ofSurface f ∈ p) (a : DottedDisorientedCobordism S T →₀ R) :
    DisorientedLocalCob.ofCombination a ∈ p := by
  induction a using Finsupp.induction with
  | zero => exact p.zero_mem
  | single_add c r a _ _ ih =>
    rw [ofCombination_add]
    refine Submodule.add_mem p ?_ ih
    induction c using Quotient.ind with
    | _ f =>
      exact (congrArg (fun x => DisorientedLocalCob.ofCombination x ∈ p)
        (Finsupp.smul_single_one (DottedDisorientedCobordism.mk f) r)).mp
          (Submodule.smul_mem p r (h f))

variable (R ω S T) in
/-- Between markless diagrams dotted cobordisms span all surfaces modulo the dotted relations. -/
theorem plainHom_surjective : Function.Surjective (plainHom R ω (S := S) (T := T)) := by
  intro z
  obtain ⟨a, rfl⟩ := (CategoryTheory.Quotient.functor
    (relationHom (dottedDisorientedRelations R ω))).map_surjective z
  exact LinearMap.mem_range.1 (ofCombination_mem (S := S) (T := T)
    (fun f => ofSurface_mem_range _ f rfl) a)

end Canon.ClarkMorrisonWalker

end
