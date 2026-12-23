import Canon.AlgebraicGeometry.EtaleCohomology.DirectImage.Sanity
import Canon.NumberTheory.ArithmeticDuality.Constructible

universe u v' u'

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme

set_option backward.isDefEq.respectTransparency.types false

namespace EtaleGluingSanity

variable {U X Z : Scheme.{u}} (A : Type u') [Category.{v'} A]
  (j : U ⟶ X) (i : Z ⟶ X) [IsOpenImmersion j] [IsClosedImmersion i]
  (h : IsCompl (Set.range j.base) (Set.range i.base))
  [HasZeroMorphisms A] [HasLimitsOfShape WalkingParallelPair A]
  [HasWeakSheafify (smallEtaleTopology Z) A] [HasWeakSheafify (smallEtaleTopology X) A]
  [∀ P : X.Etaleᵒᵖ ⥤ A, i.etaleBaseChange.op.HasLeftKanExtension P]
  [∀ P : U.Etaleᵒᵖ ⥤ A, j.etaleCompose.op.HasLeftKanExtension P]
  [i.etaleBaseChange.IsContinuous (smallEtaleTopology X) (smallEtaleTopology Z)]
  [j.etaleBaseChange.IsContinuous (smallEtaleTopology X) (smallEtaleTopology U)]
  [j.etaleCompose.IsContinuous (smallEtaleTopology U) (smallEtaleTopology X)]

/-- `j_*` is the direct image, `(j_* G)(V) = G(V ×_X U)`, not the extension by zero. -/
theorem etaleGluingFunctors_jLowerStar_obj_obj (G : Sheaf (smallEtaleTopology U) A)
    (V : X.Etale) :
    ((etaleGluingFunctors A j i h).jLowerStar.obj G).obj.obj (op V) =
      G.obj.obj (op (j.etaleBaseChange.obj V)) :=
  rfl

/-- `j_! ⊣ j^*`: `Hom(j_! F, G) ≃ Hom(F, j^* G)`. -/
theorem nonempty_jLowerShriek_homEquiv (F : Sheaf (smallEtaleTopology U) A)
    (G : Sheaf (smallEtaleTopology X) A) :
    Nonempty (((etaleGluingFunctors A j i h).jLowerShriek.obj F ⟶ G) ≃
      (F ⟶ (etaleGluingFunctors A j i h).jUpperStar.obj G)) :=
  ⟨((sheafificationAdjunction _ _).homEquiv _ _).trans <|
    ((j.etaleCompose.op.lanAdjunction A).homEquiv _ _).trans <|
    ((fullyFaithfulSheafToPresheaf _ _).homEquiv (X := F)
      (Y := (etaleGluingFunctors A j i h).jUpperStar.obj G)).symm⟩

/-- `i^* ⊣ i_*`: `Hom(i^* F, G) ≃ Hom(F, i_* G)`. -/
theorem nonempty_iUpperStar_homEquiv (F : Sheaf (smallEtaleTopology X) A)
    (G : Sheaf (smallEtaleTopology Z) A) :
    Nonempty (((etaleGluingFunctors A j i h).iUpperStar.obj F ⟶ G) ≃
      (F ⟶ (etaleGluingFunctors A j i h).iLowerStar.obj G)) :=
  ⟨((sheafificationAdjunction _ _).homEquiv _ _).trans <|
    ((i.etaleBaseChange.op.lanAdjunction A).homEquiv _ _).trans <|
    ((fullyFaithfulSheafToPresheaf _ _).homEquiv (X := F)
      (Y := (etaleGluingFunctors A j i h).iLowerStar.obj G)).symm⟩

/-- `i^!` kills a sheaf with no sections supported on `Z`: if `F → j'_* j'^* F` is a
monomorphism (`j'` the open complement of `i(Z)`), then `i^! F` is initial (`= 0`). -/
theorem isInitial_iUpperShriek_of_mono (F : Sheaf (smallEtaleTopology X) A)
    [Mono (((MorphismProperty.Over.mapPullbackAdj @AlgebraicGeometry.Etale ⊤
      (Scheme.Opens.ι (⟨Set.range i.base, i.isClosedEmbedding.isClosed_range⟩ :
        TopologicalSpace.Closeds X).compl) inferInstance trivial).op.whiskerLeft A).unit.app
          F.obj)] :
    Nonempty (IsInitial ((etaleGluingFunctors A j i h).iUpperShriek.obj F)) := by
  have h0 := isZero_kernel_of_mono (((MorphismProperty.Over.mapPullbackAdj
    @AlgebraicGeometry.Etale ⊤ (Scheme.Opens.ι (⟨Set.range i.base,
      i.isClosedEmbedding.isClosed_range⟩ : TopologicalSpace.Closeds X).compl) inferInstance
        trivial).op.whiskerLeft A).unit.app F.obj)
  have hK : IsZero ((X.etaleSectionsWithSupport A
      ⟨Set.range i.base, i.isClosedEmbedding.isClosed_range⟩).obj F.obj) :=
    h0.of_iso (PreservesKernel.iso ((CategoryTheory.evaluation _ _).obj F.obj) _)
  have : (i.etaleInverseImagePresheaf A).IsLeftAdjoint :=
    (i.etaleBaseChange.op.lanAdjunction A).isLeftAdjoint
  exact ⟨IsInitial.isInitialObj (presheafToSheaf _ A) _
    (IsInitial.isInitialObj (i.etaleInverseImagePresheaf A) _ hK.isInitial)⟩

/-- Degenerate decomposition `U = ∅` (`Z = X`): `j_* G` is terminal for every `G`, since
`(j_* G)(V) = G(V ×_X ∅)` and `V ×_X ∅` is empty. -/
theorem nonempty_isTerminal_jLowerStar_of_isEmpty [IsEmpty U]
    (G : Sheaf (smallEtaleTopology U) A) :
    Nonempty (IsTerminal ((etaleGluingFunctors A j i h).jLowerStar.obj G)) :=
  ⟨IsTerminal.isTerminalOfObj (sheafToPresheaf _ A) _ (Functor.isTerminal fun V ↦
    have : IsEmpty (j.etaleBaseChange.obj V.unop).left :=
      ⟨fun p ↦ isEmptyElim (show U from (j.etaleBaseChange.obj V.unop).hom.base p)⟩
    Sheaf.isTerminalOfBotCover G _ (bot_mem_smallEtaleTopology _))⟩

/-- Degenerate decomposition `Z = ∅` (`U = X`): `i_* G` is terminal for every `G`, since
`(i_* G)(V) = G(V ×_X ∅)` and `V ×_X ∅` is empty. -/
theorem nonempty_isTerminal_iLowerStar_of_isEmpty [IsEmpty Z]
    (G : Sheaf (smallEtaleTopology Z) A) :
    Nonempty (IsTerminal ((etaleGluingFunctors A j i h).iLowerStar.obj G)) :=
  ⟨IsTerminal.isTerminalOfObj (sheafToPresheaf _ A) _ (Functor.isTerminal fun V ↦
    have : IsEmpty (i.etaleBaseChange.obj V.unop).left :=
      ⟨fun p ↦ isEmptyElim (show Z from (i.etaleBaseChange.obj V.unop).hom.base p)⟩
    Sheaf.isTerminalOfBotCover G _ (bot_mem_smallEtaleTopology _))⟩

end EtaleGluingSanity

namespace EtaleGluingSanity

noncomputable section
section Continuity

variable {X Y : Scheme.{u}}

/-- Base change along any `π : Y ⟶ X` sends étale coverings to étale coverings. -/
theorem coverPreserving_etaleBaseChange (π : Y ⟶ X) :
    CoverPreserving (smallEtaleTopology X) (smallEtaleTopology Y) π.etaleBaseChange where
  cover_preserve {V S} hS := by
    rw [mem_smallEtaleTopology_iff_forall_exists] at hS ⊢
    intro y
    obtain ⟨W, g, hg, w, hw⟩ := hS (pullback.fst V.hom π y)
    refine ⟨_, π.etaleBaseChange.map g, S.image_mem_functorPushforward _ hg, ?_⟩
    have e : (π.etaleBaseChange.map g).left =
        pullback.map W.hom π V.hom π g.left (𝟙 Y) (𝟙 X)
          (by simp only [Functor.id_obj, Functor.const_obj_obj, Category.comp_id, Over.w])
          (by simp only [Functor.const_obj_obj, Category.comp_id, Category.id_comp]) := by
      apply pullback.hom_ext
      · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
      · exact (pullback.lift_snd _ _ _).trans
          ((pullback.lift_snd _ _ _).trans (Category.comp_id _)).symm
    rw [e]
    have : Mono (𝟙 X) := inferInstance
    exact (Pullback.range_map W.hom π V.hom π g.left (𝟙 Y) (𝟙 X)
      (by simp only [Functor.id_obj, Functor.const_obj_obj, Category.comp_id, Over.w])
      (by simp only [Functor.const_obj_obj, Category.comp_id, Category.id_comp])).ge
      ⟨⟨w, hw⟩, ⟨pullback.snd V.hom π y, by
        simp only [Hom.id_base, TopCat.hom_id, Functor.id_obj, Functor.const_obj_obj,
          ContinuousMap.id_apply]⟩⟩

/-- Base change along any `π : Y ⟶ X` preserves compatible families (it preserves finite
limits, so it is representably flat). -/
theorem compatiblePreserving_etaleBaseChange (π : Y ⟶ X) :
    CompatiblePreserving (smallEtaleTopology Y) π.etaleBaseChange :=
  have : PreservesFiniteLimits π.etaleBaseChange :=
    inferInstanceAs (PreservesFiniteLimits (MorphismProperty.Over.pullback _ ⊤ π))
  have : RepresentablyFlat π.etaleBaseChange := flat_of_preservesFiniteLimits _
  compatiblePreservingOfFlat _ _

/-- Base change `X_et → Y_et`, `V ↦ V ×_X Y`, is continuous for the étale topologies. -/
instance isContinuous_etaleBaseChange (π : Y ⟶ X) :
    π.etaleBaseChange.IsContinuous (smallEtaleTopology X) (smallEtaleTopology Y) :=
  Functor.isContinuous_of_coverPreserving (compatiblePreserving_etaleBaseChange π)
    (coverPreserving_etaleBaseChange π)

end Continuity

section SpecInt

/-- `X = Spec ℤ`. -/
abbrev specInt : Scheme.{0} := Spec (CommRingCat.of ℤ)

/-- `U = Spec ℤ[1/2]`. -/
abbrev specIntHalf : Scheme.{0} := Spec (CommRingCat.of (Localization.Away (2 : ℤ)))

/-- `Z = Spec 𝔽₂ = Spec ℤ/(2)`. -/
abbrev specIntModTwo : Scheme.{0} := Spec (CommRingCat.of (ℤ ⧸ Ideal.span {(2 : ℤ)}))

/-- The open immersion `j : Spec ℤ[1/2] → Spec ℤ`. -/
abbrev jHalf : specIntHalf ⟶ specInt :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ (Localization.Away (2 : ℤ))))

/-- The closed immersion `i : Spec 𝔽₂ → Spec ℤ`. -/
abbrev iTwo : specIntModTwo ⟶ specInt :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)})))

instance isOpenImmersion_jHalf : IsOpenImmersion jHalf :=
  IsOpenImmersion.of_isLocalization (2 : ℤ)

instance isClosedImmersion_iTwo : IsClosedImmersion iTwo :=
  IsClosedImmersion.spec_of_quotient_mk (R := CommRingCat.of ℤ) _

/-- `Spec ℤ = D(2) ⊔ V(2)`: the images of `j` and `i` are complementary. -/
theorem isCompl_range_jHalf_iTwo : IsCompl (Set.range jHalf.base) (Set.range iTwo.base) := by
  change IsCompl (Set.range (PrimeSpectrum.comap (algebraMap ℤ (Localization.Away (2 : ℤ)))))
    (Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}))))
  rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (2 : ℤ)) (2 : ℤ),
    range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
    Ideal.mk_ker, PrimeSpectrum.zeroLocus_span, PrimeSpectrum.basicOpen_eq_zeroLocus_compl]
  exact isCompl_compl.symm

/-- `AddCommGrpCat.{1}` has the colimits over the large index categories of the Kan extensions
defining `i^*` and `j_!`. -/
instance hasColimitsOfSize_addCommGrpCat_one :
    HasColimitsOfSize.{0, 1} AddCommGrpCat.{1} :=
  hasColimitsOfSizeShrink.{0, 1, 1, 1} _

/-- Milne's glueing functors (ADT II §0, p. 140) for
`Spec ℤ = Spec ℤ[1/2] ⊔ Spec 𝔽₂`, on abelian sheaves: `i^*, i_*, i^!` between
`S(Spec ℤ_et)` and `S(Spec 𝔽₂,et)`, `j_!, j^*, j_*` between `S(Spec ℤ[1/2]_et)` and
`S(Spec ℤ_et)`; the canonical bundle `etaleGluingFunctors`. This is the source's setting
`X = Spec O_K = U ⊔ Z` with `K = ℚ`, `U = Spec ℤ[1/2]`, `Z = {(2)}`. -/
def etaleGluingFunctorsSpecInt :
    EtaleGluingFunctors AddCommGrpCat.{1} specIntHalf specInt specIntModTwo :=
  etaleGluingFunctors AddCommGrpCat.{1} jHalf iTwo isCompl_range_jHalf_iTwo

end SpecInt

end

end EtaleGluingSanity

