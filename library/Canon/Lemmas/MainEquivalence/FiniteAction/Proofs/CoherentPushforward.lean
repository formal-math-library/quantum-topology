import Canon.Lemmas.MainEquivalence.Coherent.Proofs.SmoothPoints
import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.FinitePushforward
import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.SmoothPointValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LocalDuals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.StructureSheafMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Affine pushforwards of coherent sheaves

Let `f : U ⟶ V` be an affine map to a smooth stack such that the pushforward of the structure sheaf
has a dual, as for closed and for finite maps.  Then the homology of this pushforward at a smooth
point of `V` is finitely generated.  So the pushforward of a coherent sheaf is coherent there, hence
perfect, and it has a dual, too.

## Main results

* `SatakeTheory.MainEquivalence.isDualisable_affinePushforward`: left fibrations.
* `SatakeTheory.MainEquivalence.exists_exactPairing_pushforward`: affine maps.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SSet InfinityCat InfinityCat.Operators
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory
open SSet.Truncated (HomotopyCategory)
open SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Affine pushforwards of coherent sheaves** to a smooth stack have duals as soon as the
pushforward of the structure sheaf has one. -/
theorem isDualisable_affinePushforward {W V : Prestack k} (hV : IsArtinStack V)
    (hs : IsSmoothStack V) (π : W ⟶ V) (hπ : leftFibrations (Hom.points π))
    (haff : IsAffineMorphism (dgPointsMap π))
    {hV' : Quasicategory (QCoh V : SSet.{u + 1})} {hW' : Quasicategory (QCoh W : SSet.{u + 1})}
    {G : (⟨_, hW'⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hV'⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback π)) G)
    (hO : InfinityCat.IsDualisable (qcohProj V) (G.hom.app _ (structureSheaf W)))
    {M : (QCoh W : SSet.{u + 1}) _⦋0⦌}
    (hM : M ∈ (supportedCoherent W ⊤).obj (op ⦋0⦌)) :
    InfinityCat.IsDualisable (qcohProj V) (G.hom.app _ M) := by
  have := pointSlice.quasicategory_base V
  have := pointSlice.quasicategory_base W
  have := quasicategory_smoothPoints V
  have := quasicategory_smoothPoints W
  refine isDualisable_of_descends_along (fun _ _ h => h.isDualisable) V (smoothPoints V).ι
    (descends_smoothPoints V
      (isEquivalence_diagramRestriction_smoothAffinesSmoothMaps_of_isArtinStack V hV)) fun y => ?_
  have hy := isSmoothPoint_of_mem_smoothPoints y
  obtain ⟨w, hw⟩ := (exists_isStronglyInitial_pointFibreProduct_iff (dgPointsMap π) y.1).1
    (haff y.1)
  have hx := isSmoothPoint_of_isStronglyInitial π hπ hy hw
  let x := (Limits.pullback.fst (dgPointsMap π) (altSlice.forget _)).app _ w
  have hMx := mem_supportedCoherent_top_iff.1 hM ⟨x, mem_smoothPoints_of_isSmoothPoint hx⟩
  have hOy := isPerfectObject_of_isDualisable _ hO y.1
  have hπ' := leftFibrations_dgPointsMap π hπ
  obtain ⟨⟨l, m, hb⟩, hf⟩ := isCoherent_valueTuple_iff.1 hMx
  refine (isPerfect_valueTuple_iff hs hy).2 (isCoherent_valueTuple_iff.2
    ⟨⟨l, m, fun n hn => ?_⟩, fun n => ?_⟩)
  · exact @Function.Injective.subsingleton _ _ _
      (bijective_counitHomologyIn π hπ' haff adj hw n (HomotopyCategory.mk M)).1 (hb n hn)
  · exact finite_counitHomologyIn π hπ' haff adj hw
      ((isCoherent_valueTuple_iff.1 ((isPerfect_valueTuple_iff hs hy).1 hOy)).2 0) n
      (HomotopyCategory.mk M) (hf n)

variable [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {U V : Prestack k}

/-- Pushforward in the homotopy category and in the monoidal one. -/
theorem nonempty_pushforward_iso {f : U ⟶ V} {G : ColoursQCoh hm U ⥤ ColoursQCoh hm V}
    (adj : pullbackColourMap hm f ⊣ G)
    {R : StableHomotopy (isStableCategory_qcoh U) ⥤ StableHomotopy (isStableCategory_qcoh V)}
    (a : hoPull f ⊣ R) : Nonempty (R ⋙ toColours hm V ≅ toColours hm U ⋙ G) := by
  let E := (toColours hm U).asEquivalence
  let E' := (toColours hm V).asEquivalence
  let i : E.inverse ⋙ R ≅ G ⋙ E'.inverse := ((a.comp E.toAdjunction).ofNatIsoLeft
    (toColoursPull hm f)).rightAdjointUniq (E'.toAdjunction.comp adj)
  exact ⟨Functor.isoWhiskerRight ((Functor.leftUnitor R).symm ≪≫
      Functor.isoWhiskerRight E.unitIso R ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ i) _ ≪≫ Functor.isoWhiskerLeft (E.functor ⋙ G) E'.counitIso ≪≫
          Functor.rightUnitor _⟩

omit [Quasicategory (DGAlgebra k)] in
/-- Coherent sheaves pull back to coherent sheaves along equivalences. -/
theorem mem_supportedCoherent_pullback {s : U ⟶ V} (hs : InfinityCat.IsEquivalence (Hom.points s))
    {M : (QCoh V : SSet.{u + 1}) _⦋0⦌}
    (hM : M ∈ (supportedCoherent V ⊤).obj (op ⦋0⦌)) :
    (underlyingPullback s).app _ M ∈ (supportedCoherent U ⊤).obj (op ⦋0⦌) := by
  have := pointSlice.quasicategory_base U
  have := pointSlice.quasicategory_base V
  refine mem_supportedCoherent_top_iff.2 fun y => ?_
  have hy : IsSmoothPoint V ((dgPoints.point V).app _ ((dgPointsMap s).app _ y.1)) :=
    (isSmoothPoint_of_mem_smoothPoints y).app_of_isEquivalence s.hom hs
  exact (congrArg (fun T : SemifreeTuple k => ∀ a, (T.obj a).toDGModule.IsCoherent)
    (valueTuple_pullback s M y.1)).mpr (mem_supportedCoherent_top_iff.1 hM
      ⟨_, mem_smoothPoints_of_isSmoothPoint hy⟩)

/-- **Affine pushforwards of coherent sheaves** to a smooth stack have duals as soon as the
pushforward of the structure sheaf has one. -/
theorem exists_exactPairing_pushforward (hV : IsArtinStack V) (hs : IsSmoothStack V) {f : U ⟶ V}
    (hf : IsAffineMorphism (Hom.points f)) {R : ColoursQCoh hm U ⥤ ColoursQCoh hm V}
    (adj : pullbackColourMap hm f ⊣ R) {P₀ : ColoursQCoh hm V} [ExactPairing (R.obj (𝟙_ _)) P₀]
    {M : StableHomotopy (isStableCategory_qcoh U)}
    (hM : M.as.as ∈ (supportedCoherent U ⊤).obj (op ⦋0⦌)) :
    ∃ P, Nonempty (ExactPairing (R.obj ((toColours hm U).obj M)) P) := by
  have : InnerFibration (moduleFamilyProj k) := hm.1.1
  have := quasicategory_moduleFamily k
  have := pointSlice.quasicategory_base U
  have := pointSlice.quasicategory_base (pathReplacement f)
  have := quasicategory_smoothPoints U
  let j := pathReplacement.proj f
  have hj : leftFibrations (Hom.points j) := pathReplacement.leftFibrations_points f
  have haff : IsAffineMorphism (dgPointsMap j) := (isAffineMorphism_pathReplacement_iff f).2 hf
  obtain ⟨G, adj₀, -⟩ := exists_affinePushforward j (leftFibrations_dgPointsMap j hj) haff
    (isStableCategory_qcoh V).quasicategory (isStableCategory_qcoh _).quasicategory
  let I := sheafPullback (pathReplacement.incl f)
  have : I.IsEquivalence := isEquivalence_qcohHo_map_incl f
  let s := fibreProduct.snd (𝟙 V) f
  let S := sheafPullback s
  let G₀ : qcohHo.obj (op (pathReplacement f)) ⥤ qcohHo.obj (op V) :=
    (hoFunctor.map G.hom).toFunctor
  let a : sheafPullback j ⊣ G₀ := adj₀.homotopyCategoryAdjunction
  have eS : S ⋙ I = 𝟭 _ := (sheafPullback_comp _ _).symm.trans
    ((congrArg sheafPullback (pathReplacement.incl_snd f)).trans (sheafPullback_id U))
  have eI : sheafPullback j ⋙ I = sheafPullback f :=
    (sheafPullback_comp _ _).symm.trans (congrArg sheafPullback (pathReplacement.incl_proj f))
  let i : I.inv ≅ S := (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (eqToIso eS.symm) I.inv ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft S I.asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor S
  let a' : sheafPullback f ⊣ S ⋙ G₀ :=
    (a.comp (I.asEquivalence.toAdjunction.ofNatIsoRight i)).ofNatIsoLeft (eqToIso eI)
  obtain ⟨φ⟩ := nonempty_pushforward_iso adj a'
  obtain ⟨e⟩ := nonempty_toColours_unitObject_iso hm U
  have hO := (isDualisable_iff_exactPairing (C := qcohMonoidal hm V)
    (x := G.hom.app _ ((underlyingPullback s).app _ (structureSheaf U)))).2
      ⟨P₀, ⟨exactPairingCongrLeft (φ.app (unitObject U) ≪≫ R.mapIso e)⟩⟩
  rw [underlyingPullback_structureSheaf] at hO
  have hs' : InfinityCat.IsEquivalence (Hom.points s) := isEquivalence_of_trivialFibration _
    fun _ => pathFibreProduct.trivialFibrations_snd_id f.hom V.property _ inferInstance
  obtain ⟨P, ⟨p⟩⟩ := (isDualisable_iff_exactPairing (C := qcohMonoidal hm V)).1
    (isDualisable_affinePushforward hV hs j hj haff adj₀ hO (mem_supportedCoherent_pullback hs' hM))
  exact ⟨P, ⟨@exactPairingCongrLeft _ _ _ _ _ _ p (φ.app M).symm⟩⟩

end SatakeTheory.MainEquivalence

end
