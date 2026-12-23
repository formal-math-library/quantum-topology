import Canon.Lemmas.MainEquivalence.HorizontalSections.CurriedLifts
import Canon.Lemmas.MainEquivalence.HorizontalSections.LeftPostcomposition
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.SectionEvaluation
import Canon.Lemmas.MainEquivalence.HorizontalSections.RepresentingLifts

/-!
# Lifts of maps are sections of a pullback

Let `f : W ⟶ V` be a left fibration of left fibrations over `S`.  Over a family of maps `N ⟶ V` over
`S`, the maps `N ⟶ W` that lift it are the sections over `N` of the pullback of `f` along the values
of the family.

## Main definitions and results

* `LanglandsSpectral.valueOfMaps`, `LanglandsSpectral.liftValue`: the values.
* `LanglandsSpectral.exists_isEquivalenceOver_lifts`: the comparison.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat SSet.ArrowRetraction

noncomputable section

namespace InfinityCat.mappingFibration

variable {S : SSet.{u}} {N W V T : Over S}

/-- The values of a cylinder of maps at the points of `N`. -/
theorem constTriple_cylinderAdjunct {A : SSet.{u}} (c : cylinderOver T A ⟶ mappingFibration N W)
    {l : pullback T.hom N.hom ⊗ A ⟶ pullback (mappingFibration N W).hom N.hom}
    (h₁ : l ≫ pullback.fst _ _ = pullback.fst T.hom N.hom ▷ A ≫ c.left)
    (h₂ : l ≫ pullback.snd _ _ = fst _ A ≫ pullback.snd T.hom N.hom) :
    constTriple T.hom N.hom ▷ A ≫ cylinderAdjunct c = l ≫ evalMap N W := by
  have h₃ := constTriple_cylinderTriple T.hom N.hom A
  have h₄ : constTriple (cylinderOver T A).hom N.hom ≫ adjunctMap c = _ := constTriple_adjunctMap c
  rw [cylinderAdjunct, reassoc_of% h₃]
  refine (congrArg (_ ≫ ·) h₄).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ evalMap N W) ?_)
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((cylinderPair_fst c).trans (Eq.trans ?_ h₁.symm))
    refine congrArg (· ≫ c.left) ?_
    apply CartesianMonoidalCategory.hom_ext <;> simp
  · exact (Category.assoc _ _ _).trans ((cylinderPair_snd c).trans h₂.symm)

/-- Restriction along the constant triples is a weak equivalence on lifts along a left fibration of
left fibrations. -/
theorem isWeakEquivalence_precomp_constTriple_lift {f : W ⟶ V} (hT : SSet.leftFibrations T.hom)
    (hW : SSet.leftFibrations W.hom) (hV : SSet.leftFibrations V.hom)
    (hf : SSet.leftFibrations f.left) {b : arrowTriples T.hom N.hom ⟶ V.left}
    (hb : b ≫ V.hom = arrowTriples.hom T.hom N.hom) {b' : pullback T.hom N.hom ⟶ V.left}
    (hb' : constTriple T.hom N.hom ≫ b = b') :
    HigherCat.IsWeakEquivalence (mapOver.precomp (constTriple T.hom N.hom) hb' f.left) := by
  subst hb'
  have h (U : Over S) (hU : SSet.leftFibrations U.hom) : SSet.IsLocalAlong
      (Over.homMk (constTriple T.hom N.hom) (constTriple_hom T.hom N.hom) :
        Over.mk (pullback.snd T.hom N.hom ≫ N.hom) ⟶ Over.mk (arrowTriples.hom T.hom N.hom)) U := by
    have := hU.kanComplex_mapOver (Over.mk (pullback.snd T.hom N.hom ≫ N.hom)).hom
    have := hU.kanComplex_mapOver (Over.mk (arrowTriples.hom T.hom N.hom)).hom
    rw [SSet.isLocalAlong_iff_isEquivalence_precomp, SSet.isEquivalence_iff_isWeakEquivalence]
    exact isWeakEquivalence_precomp_constTriple T.hom hT N.hom U.hom
  exact (h V hV).isWeakEquivalence_precomp_lift hV hW f hf (h W hW) (Over.homMk b hb)

/-- Evaluation commutes with maps of targets. -/
theorem comp_evalMap_postcomp (f : W ⟶ V) {Γ : SSet.{u}}
    {l : Γ ⟶ pullback (mappingFibration N W).hom N.hom}
    {l' : Γ ⟶ pullback (mappingFibration N V).hom N.hom}
    (h₁ : l' ≫ pullback.fst _ _ = (l ≫ pullback.fst _ _) ≫ (postcomp N f).left)
    (h₂ : l' ≫ pullback.snd _ _ = l ≫ pullback.snd _ _) :
    l' ≫ evalMap N V = (l ≫ evalMap N W) ≫ f.left := by
  have h : (uncurry (postcomp N f)).left = (uncurry (𝟙 (mappingFibration N W))).left ≫ f.left := by
    rw [← constTriple_adjunctMap, ← constTriple_adjunctMap, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    exact congrArg CommaMorphism.left ((congrArg adjunct (Category.id_comp _).symm).trans
      (adjunct_postcomp (𝟙 _) f))
  have e₁ : l' = l ≫ pullback.lift (pullback.fst (mappingFibration N W).hom N.hom ≫
      (postcomp N f).left) (pullback.snd _ _) (by
        rw [Category.assoc, Over.w (postcomp N f), pullback.condition]) := by
    refine pullback.hom_ext ?_ ?_
    · rw [h₁, Category.assoc, Category.assoc, pullback.lift_fst]
    · rw [h₂, Category.assoc, pullback.lift_snd]
  have e₂ : (uncurry (𝟙 (mappingFibration N W))).left = evalMap N W := by
    refine (congrArg (· ≫ evalMap N W) (pullback.hom_ext ?_ ?_ : _ = 𝟙 _)).trans
      (Category.id_comp _)
    · exact (pullback.lift_fst _ _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
    · exact (pullback.lift_snd _ _ _).trans (Category.id_comp _).symm
  rw [e₁]
  exact (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) (Eq.trans h
    (congrArg (· ≫ f.left) e₂))).trans (Category.assoc _ _ _).symm)

end InfinityCat.mappingFibration

/-- Restriction of lifts along an isomorphism is an isomorphism. -/
theorem InfinityCat.mapOver.isIso_precomp {A A' B E : SSet.{u}} (e : A' ≅ A) {q : A ⟶ B}
    {q' : A' ⟶ B} (h : e.hom ≫ q = q') (p : E ⟶ B) : IsIso (mapOver.precomp e.hom h p) :=
  ⟨mapOver.precomp e.inv ((Iso.inv_comp_eq _).2 h.symm) p,
    (SSet.ArrowRetraction.precomp_comp p _ _ _ _).trans
      (SSet.ArrowRetraction.precomp_id p _ _ (Iso.inv_hom_id _)),
    (SSet.ArrowRetraction.precomp_comp p _ _ _ _).trans
      (SSet.ArrowRetraction.precomp_id p _ _ (Iso.hom_inv_id _))⟩

namespace LanglandsSpectral

open InfinityCat.mappingFibration

variable {S : SSet.{u}} {N W V K : Over S} {f : W ⟶ V} (τ : K ⟶ mappingFibration N V)
  {A Γ : SSet.{u}} {u : A ⟶ (mappingFibration N W).left} {a : A ⟶ K.left}
  (sq : IsPullback u a (mappingFibration.postcomp N f).left τ.left) {z : Γ ⟶ K.left}
  {n : Γ ⟶ N.left} (w : z ≫ K.hom = n ≫ N.hom)

/-- The value of a family of maps at points of `N`. -/
abbrev valueOfMaps : Γ ⟶ V.left :=
  pullback.lift (z ≫ τ.left) n (by rw [Category.assoc, Over.w τ, w]) ≫ evalMap N V

include sq in
/-- A family of lifts lies over the family. -/
theorem lifts_hom : u ≫ (mappingFibration N W).hom = a ≫ K.hom := by
  rw [← Over.w (postcomp N f), ← Category.assoc, sq.w, Category.assoc, Over.w τ]

/-- The values of lifts at points of `N`. -/
def liftValue : pullback a z ⟶ pullback f.left (valueOfMaps τ w) :=
  pullback.lift (pullback.lift (pullback.fst a z ≫ u) (pullback.snd a z ≫ n) (by
      rw [Category.assoc, lifts_hom τ sq, pullback.condition_assoc, w, Category.assoc]) ≫
        evalMap N W)
    (pullback.snd a z) (by
      refine (comp_evalMap_postcomp f ?_ ?_).symm.trans (Category.assoc _ _ _)
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.assoc, sq.w,
          pullback.condition_assoc]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd])

/-- The values of a cylinder of lifts. -/
theorem value_cylinderLift {T : Over S} {t : T.left ⟶ K.left} {e : T ⟶ mappingFibration N V}
    {A' : SSet.{u}} (x : T.left ⊗ A' ⟶ A)
    (hx : (x ≫ u) ≫ (postcomp N f).left = fst _ _ ≫ e.left)
    {j : pullback t z ⟶ pullback T.hom N.hom} (hj₁ : j ≫ pullback.fst _ _ = pullback.fst t z)
    (hj₂ : j ≫ pullback.snd _ _ = pullback.snd t z ≫ n) {l : pullback t z ⊗ A' ⟶ pullback a z}
    (h₁ : l ≫ pullback.fst _ _ = pullback.fst t z ▷ A' ≫ x)
    (h₂ : l ≫ pullback.snd _ _ = fst _ _ ≫ pullback.snd t z) :
    (j ≫ constTriple T.hom N.hom) ▷ A' ≫ cylinderAdjunct (cylinderLift (f := f) (x ≫ u) hx) =
      l ≫ liftValue τ sq w ≫ pullback.fst _ _ := by
  have hc := constTriple_cylinderAdjunct (N := N) (cylinderLift (f := f) (x ≫ u) hx)
    (l := pullback.lift (pullback.fst T.hom N.hom ▷ A' ≫ x ≫ u)
      (fst _ _ ≫ pullback.snd T.hom N.hom) (by
        have h := Over.w (cylinderLift (f := f) (x ≫ u) hx)
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
        refine (whiskerRight_fst_assoc _ _ _).trans ?_
        rw [pullback.condition, Category.assoc]))
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  rw [comp_whiskerRight, Category.assoc, hc, liftValue, pullback.lift_fst]
  refine (Category.assoc _ _ _).symm.trans
    (Eq.trans (congrArg (· ≫ evalMap N W) (pullback.hom_ext ?_ ?_)) (Category.assoc _ _ _))
  · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst, reassoc_of% h₁,
      ← comp_whiskerRight_assoc, hj₁]
  · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd, reassoc_of% h₂,
      whiskerRight_fst_assoc, hj₂]

/-- Lifts of maps to the mapping object are determined by their values. -/
theorem bijective_mapπ₀_liftsAlong_liftValue (hN : IsPullback z n K.hom N.hom)
    (hW : SSet.leftFibrations W.hom) (hV : SSet.leftFibrations V.hom)
    (hf : SSet.leftFibrations f.left) {T : Over S} (t : T ⟶ K) (hT : SSet.leftFibrations T.hom) :
    Function.Bijective (SSet.mapπ₀ (liftsAlong (IsPullback.of_hasPullback a z)
      (liftValue τ sq hN.w) (pullback.lift_snd _ _ _) (z := t.left) (z' := pullback.snd t.left z)
      (g := pullback.fst t.left z) pullback.condition.symm)) := by
  obtain ⟨j, hj₁, hj₂⟩ : ∃ j : pullback t.left z ≅ pullback T.hom N.hom,
      j.hom ≫ pullback.fst _ _ = pullback.fst t.left z ∧
        j.hom ≫ pullback.snd _ _ = pullback.snd t.left z ≫ n := by
    have h := ((IsPullback.of_hasPullback t.left z).flip.paste_horiz hN.flip).flip
    rw [Over.w t] at h
    exact ⟨h.isoPullback, h.isoPullback_hom_fst, h.isoPullback_hom_snd⟩
  let e : T ⟶ mappingFibration N V := t ≫ τ
  have hj : (j.hom ≫ constTriple T.hom N.hom) ≫ adjunctMap e =
      pullback.snd t.left z ≫ valueOfMaps τ hN.w := by
    refine (Category.assoc _ _ _).trans ((congrArg (j.hom ≫ ·) (constTriple_adjunctMap e)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ evalMap N V) (pullback.hom_ext ?_ ?_)).trans (Category.assoc _ _ _))
    · refine (Category.assoc _ _ _).trans
        ((congrArg (j.hom ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      rw [Category.assoc, pullback.lift_fst, ← pullback.condition_assoc, ← hj₁, Category.assoc]
      rfl
    · refine (Category.assoc _ _ _).trans
        ((congrArg (j.hom ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      rw [Category.assoc, pullback.lift_snd, hj₂]
  have hP : Function.Bijective (SSet.mapπ₀ (mapOver.precomp _ hj f.left)) := by
    have h₁ := isWeakEquivalence_precomp_constTriple_lift (N := N) hT hW hV hf
      (adjunctMap_hom e) rfl
    have := mapOver.isIso_precomp j ((Category.assoc _ _ _).symm.trans hj) f.left
    have h₂ := bijective_mapπ₀_comp h₁.bijective_mapπ₀ (bijective_mapπ₀_of_isIso
      (mapOver.precomp j.hom ((Category.assoc _ _ _).symm.trans hj) f.left))
    rwa [precomp_comp] at h₂
  refine bijective_mapπ₀_of_square (l := (mapOverIsoOfIsPullback sq t.left).hom)
    (r := (mapOverIsoOfIsPullback (IsPullback.of_hasPullback f.left (valueOfMaps τ hN.w))
      (pullback.snd t.left z)).hom) (b := curriedLifts f e ≫ mapOver.precomp _ hj f.left) ?_
    (bijective_mapπ₀_of_isIso _) (bijective_mapπ₀_of_isIso _)
    (bijective_mapπ₀_comp (bijective_mapπ₀_of_isIso (curriedLifts f e)) hP)
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
  refine (mapOverIsoOfIsPullback_hom_app_val _ _ _).trans ?_
  refine (congrArg (· ≫ pullback.fst _ _) (liftsAlong_app_val _ _ _ _ x)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  have hx : (x.1 ≫ u) ≫ (postcomp N f).left = fst _ _ ≫ e.left := by
    rw [Category.assoc, sq.w, ← Category.assoc, x.2, Category.assoc]
    rfl
  have hy : (mapOverIsoOfIsPullback sq t.left).hom.app m x = ⟨x.1 ≫ u, hx⟩ :=
    Subtype.ext (mapOverIsoOfIsPullback_hom_app_val _ _ _)
  refine (value_cylinderLift τ sq hN.w x.1 hx hj₁ hj₂ (IsPullback.lift_fst _ _ _ _)
    (IsPullback.lift_snd _ _ _ _)).symm.trans ?_
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hy]
  rfl

include sq in
/-- **Maps to a target over another are sections of a pullback.**  Let `f : W ⟶ V` be a left
fibration of left fibrations over `S`.  Over a family of maps `N ⟶ V` the maps `N ⟶ W` that lift it
are the sections over `N` of the pullback of `f` along the values of the family. -/
theorem exists_isEquivalenceOver_lifts [SSet.Quasicategory S] (hN : IsPullback z n K.hom N.hom)
    (hW : SSet.leftFibrations W.hom) (hV : SSet.leftFibrations V.hom)
    (hf : SSet.leftFibrations f.left) (hK : SSet.leftFibrations K.hom) :
    ∃ x, IsEquivalenceOver a (relativeSections z (valueOfMaps τ hN.w) f.left).hom x := by
  have := hK.innerFibration
  have : SSet.Quasicategory K.left := SSet.quasicategory_of_innerFibration K.hom
  have ha : SSet.leftFibrations a := MorphismProperty.of_isPullback
    (P := SSet.leftHornInclusions.rlp) sq (leftFibrations_postcomp hf)
  have hR : SSet.leftFibrations (relativeSections z (valueOfMaps τ hN.w) f.left).hom :=
    relativeSections.leftFibrations_hom hf
  have h {T : SSet.{u}} (t : T ⟶ K.left) (ht : SSet.leftFibrations t) :=
    bijective_mapπ₀_liftsAlong_liftValue τ sq hN hW hV hf (T := Over.mk (t ≫ K.hom))
      (Over.homMk t rfl) (MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _ ht hK)
  have h' {T : SSet.{u}} (t : T ⟶ K.left) (ht : SSet.leftFibrations t) :=
    relativeSections.bijective_mapπ₀_liftsAlong_evaluation z (valueOfMaps τ hN.w) f.left hf ht
  obtain ⟨x, hx, -⟩ := exists_isEquivalenceOver_of_liftsAlong _ _ _ _ ha hR (h a ha).1 (h _ hR).2
    (h' a ha).2 (h' _ hR).1
  exact ⟨_, hx⟩

end LanglandsSpectral

end
