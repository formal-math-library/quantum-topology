import Canon.Lemmas.LanglandsSpectral.SL.Proofs.StrictSwap
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PerfectFibresBaseChange
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PerfectImages
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PushedClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.RepresentedMaps

/-!
# Direct images of homology along a factor

Let `P` be the product of two perfect Artin stacks `Y₁` and `Y₂`.  Direct images along the
projection to `Y₁` commute with homology along another factor `T`.  So the direct image of the
homology of a product of sheaves on `Y₁ × T` and on `Y₂ × T` is the homology of the product of the
first one with a sheaf on `T`.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_baseChange_of_isPullback`: base change in strict squares.
* `SatakeTheory.MainEquivalence.exists_isPushedClass_directImage`: the theorem.
-/

universe u

open CategoryTheory MonoidalCategory Limits Simplicial Opposite SSet InfinityCat
  InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  InfinityCat.SymmetricMonoidalInfinityCategory SatakeTheory.CoarseFunctor SatakeTheory.Tori
  _root_.MainEquivalence

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Base change of direct images** along maps with perfect fibres, in strict squares. -/
theorem nonempty_baseChange_of_isPullback {X U V Q : Prestack k} {f : X ⟶ V}
    (hf : SSet.leftFibrations (Hom.points f)) {g : U ⟶ V} (hg : HasPerfectFibres g) {a : Q ⟶ X}
    {b : Q ⟶ U} (h : IsPullback (Hom.points a) (Hom.points b) (Hom.points f) (Hom.points g))
    {G} (adj : LanglandsSpectral.colourPullback g ⊣ G) {G'}
    (adj' : LanglandsSpectral.colourPullback a ⊣ G') :
    Nonempty (G ⋙ LanglandsSpectral.colourPullback f ≅
      LanglandsSpectral.colourPullback b ⋙ G') := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hq.1.1
  have := quasicategory_moduleFamily k
  have w : a ≫ f = b ≫ g := ObjectProperty.hom_ext _ (Over.OverMorphism.ext h.w)
  let κ := fibreProduct.lift a b w
  have := (isPointwiseEquivalence_lift_left hf h w).isEquivalence_qcohHo_map
  have := isEquivalence_colourPullback hq κ
  obtain ⟨G₁, ⟨a₁⟩⟩ := LanglandsSpectral.exists_adjunction_colourPullback hq g hg f
  obtain ⟨i⟩ := nonempty_baseChange_of_perfect_fibres hq g hg f adj a₁
  let E := (Prestack.colourPullback hq κ).asEquivalence
  let j : Prestack.colourPullback hq (fibreProduct.fst f g) ⋙ E.functor ≅
      Prestack.colourPullback hq a :=
    colourMapComp _ _ (Prestack.isSymmetricMonoidalFunctor_pullback hq a)
      ((pullback_comp _ _).symm.trans (congrArg Prestack.pullback (fibreProduct.lift_fst a b w)))
  let l : Prestack.colourPullback hq (fibreProduct.snd f g) ⋙ E.functor ≅
      Prestack.colourPullback hq b :=
    colourMapComp _ _ (Prestack.isSymmetricMonoidalFunctor_pullback hq b)
      ((pullback_comp _ _).symm.trans (congrArg Prestack.pullback (fibreProduct.lift_snd a b w)))
  let r : G' ≅ E.inverse ⋙ G₁ := Adjunction.rightAdjointUniq adj'
    ((a₁.comp E.toAdjunction).ofNatIsoLeft j)
  exact ⟨i ≪≫ (Functor.isoWhiskerLeft _ ((Functor.leftUnitor G₁).symm ≪≫
    Functor.isoWhiskerRight E.unitIso G₁ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ r.symm)) ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight l G'⟩

omit [CharZero k] in
/-- Products with `T` of the two factors of a product. -/
theorem isPullback_prodMap_prodMap {P Y₁ Y₂ : Prestack k} {p₁ : P ⟶ Y₁} {p₂ : P ⟶ Y₂}
    (sq : IsPullback (Hom.points p₁) (Hom.points p₂) Y₁.proj Y₂.proj) (T : Prestack k) :
    IsPullback (Hom.points (prod.map p₁ (𝟙 T))) (Hom.points (prod.map p₂ (𝟙 T)))
      (Hom.points (prod.snd Y₁ T)) (Hom.points (prod.snd Y₂ T)) := by
  have h := (isPullback_prodMap_fst p₂ T).paste_vert sq.flip
  rw [Hom.points_proj] at h
  refine LanglandsTheory.isPullback_points_of_bases (IsPullback.of_hasPullback _ _).flip
    (c' := prod.fst P T ≫ p₁) h ?_ (Prestack.prod.map_fst _ _)
  rw [Prestack.prod.map_snd, Prestack.prod.map_snd]

/-- **Direct images along one factor of products** of the homology along a third factor. -/
theorem exists_isPushedClass_directImage {P Y₁ Y₂ T : Prestack k} {p₁ : P ⟶ Y₁} {p₂ : P ⟶ Y₂}
    (sq : IsPullback (Hom.points p₁) (Hom.points p₂) Y₁.proj Y₂.proj) (hP : IsPerfectArtinStack P)
    (h₁ : IsPerfectArtinStack Y₁) (h₂ : IsPerfectArtinStack Y₂)
    (hT : IsUniversallyLeftAdjointable (prod.fst Y₁ T)) {R : sheafColours P ⥤ sheafColours Y₁}
    (adj : LanglandsSpectral.colourPullback p₁ ⊣ R) {a : SheafClasses (prod Y₁ T)}
    {b : SheafClasses (prod Y₂ T)} {E : sheafColours P}
    (h : IsPushedClass (prod.fst P T) (pullbackClass (prod.map p₁ (𝟙 T)) a *
      pullbackClass (prod.map p₂ (𝟙 T)) b) (toSkeleton E)) :
    ∃ d : SheafClasses T, IsPushedClass (prod.fst Y₁ T) (a * pullbackClass (prod.snd Y₁ T) d)
      (toSkeleton (R.obj E)) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hq.1.1
  have := quasicategory_moduleFamily k
  have hf := hasPerfectFibres_prodSnd h₂ T
  have hs : SSet.leftFibrations (Hom.points (prod.snd Y₁ T)) :=
    MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) Y₁.proj T.proj Y₁.property
  have sq' := isPullback_prodMap_prodMap sq T
  have hf₀ : HasPerfectFibres (prod.map p₁ (𝟙 T)) := hasPerfectFibres_of_isPullback hf hs sq'
  obtain ⟨R', adjR, hR⟩ := exists_colourPullback_adjunction _ hf₀
  obtain ⟨Γ, adjΓ, -⟩ := exists_colourPullback_adjunction _ hf
  have hl := leftFibrations_points_prodFst Y₁ T
  have hT' := hT.of_isPullback hl (isPullback_prodMap_fst p₁ T)
  have := isRightAdjoint_colourPullback hq hT
  have := isRightAdjoint_colourPullback hq hT'
  let aL := Adjunction.ofIsRightAdjoint (LanglandsSpectral.colourPullback (prod.fst Y₁ T))
  let aL' := Adjunction.ofIsRightAdjoint (LanglandsSpectral.colourPullback (prod.fst P T))
  obtain ⟨i⟩ := nonempty_pushforward_swap hq p₁ hP h₁ _ hl hT _ _ (isPullback_prodMap_fst p₁ T) adj
    adjR aL aL'
  obtain ⟨j⟩ := nonempty_baseChange_of_isPullback hs hf sq' adjΓ adjR
  obtain ⟨A, rfl⟩ : ∃ A : sheafColours _, toSkeleton A = a := Quotient.exists_rep a
  obtain ⟨B, rfl⟩ : ∃ B : sheafColours _, toSkeleton B = b := Quotient.exists_rep b
  rw [mul_comm, ← toSkeleton_colourPullback, ← toSkeleton_colourPullback,
    ← Skeleton.toSkeleton_tensorObj] at h
  obtain ⟨η, hη⟩ := h.exists_isUniversalArrowTo
  have := hR ((LanglandsSpectral.colourPullback (prod.map p₂ (𝟙 T))).obj B) A
  refine ⟨toSkeleton (Γ.obj B), ?_⟩
  rw [mul_comm, ← toSkeleton_colourPullback, ← Skeleton.toSkeleton_tensorObj]
  let e := whiskerRightIso (j.app B) A ≪≫ asIso (adjR.projectionMapRight _ A)
  obtain ⟨l⟩ := nonempty_iso_of_isUniversalArrowTo (.refl _) (aL'.isUniversalArrowTo_unit _) hη
  obtain ⟨ζ, hζ⟩ := (exists_isUniversalArrowTo_iff e.symm (i.app _ ≪≫ R.mapIso l)).1
    ⟨_, aL.isUniversalArrowTo_unit _⟩
  exact ⟨_, _, ζ, hζ, rfl, rfl⟩

end SatakeTheory.MainEquivalence
