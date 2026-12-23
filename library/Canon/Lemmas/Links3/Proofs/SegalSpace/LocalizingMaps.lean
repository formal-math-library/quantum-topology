/-
The localising maps of complete n-fold Segal spaces: the two families have the same local objects.
-/
import Canon.Lemmas.Links3.Proofs.HigherCategory.RezkLocalization
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AllDirections
import Canon.Published3.SegalSpace.LocalizingMaps

/-!
# Localising maps of complete `n`-fold Segal spaces

The proofs list maps along which restriction into a complete `n`-fold Segal space is a weak
equivalence by the shapes `Canon.MultiSimplicialSpace.EquivalenceShape`.  The official localising
maps are different: the globular maps run the other way, completeness uses the walking isomorphism
instead of a chain of invertible edges, and it is asked at all indices.  But an injectively fibrant
`n`-fold simplicial space is local for the one family exactly when it is local for the other, and
these are the complete `n`-fold Segal spaces.

## Main results

* `Published3.Links.LocalizingMaps.isLocal_iff`: the local objects are the complete `n`-fold Segal
  spaces.
* `Published3.Links.LocalizingMaps.isLocal_arrow_iff`: the two families have the same local objects.
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite SimplicialPresheaf MonoidalCategory
open Canon Canon.SimplicialSpace Canon.MultiSimplicialSpace

namespace Published3.Links.LocalizingMaps

variable {n : ℕ}

section Along

variable (i : Fin n) (k : MultiSimplex n)

/-- Spreading a simplicial space along a direction commutes with products with a simplicial set. -/
def alongTensorIso (S : SimplicialSpace.{0}) (L : SSet.{0}) :
    (alongDirection i k).obj (S ⋙ tensorRight L) ≅ (alongDirection i k).obj S ⋙ tensorRight L :=
  NatIso.ofComponents (fun b => (α_ (discreteSSet (ULift.{0} (OtherCoordinates i k b.unop)))
    (S.obj (op (b.unop i))) L).symm) fun _ =>
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- Mapping spaces out of a spread simplicial space are mapping spaces into the direction. -/
def alongIso (S : SimplicialSpace.{0}) (Y : MultiSimplicialSpace.{0} n) :
    mapSpace ((alongDirection i k).obj S) Y ≅ mapSpace S (Y.direction i k) :=
  NatIso.ofComponents (fun l => Equiv.toIso
    ((alongTensorIso i k S (SSet.stdSimplex.obj l.unop)).symm.homFromEquiv.trans
      (alongDirectionHomEquiv i k _ Y))) fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => NatTrans.ext (funext fun _ => SSet.hom_ext fun _ => rfl)

variable {i k}

/-- Restriction along a spread map is a weak equivalence exactly when restriction along the map is
one in the direction. -/
theorem isWeakEquivalence_precomp_alongDirection_iff {S T : SimplicialSpace.{0}} (c : S ⟶ T)
    (Y : MultiSimplicialSpace.{0} n) :
    IsWeakEquivalence (mapSpace.precomp ((alongDirection i k).map c) Y) ↔
      IsWeakEquivalence (mapSpace.precomp c (Y.direction i k)) := by
  have e : mapSpace.precomp ((alongDirection i k).map c) Y ≫ (alongIso i k S Y).hom =
      (alongIso i k T Y).hom ≫ mapSpace.precomp c (Y.direction i k) := by
    refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun φ =>
      NatTrans.ext (funext fun a => SSet.hom_ext fun m => ?_)
    ext ⟨x, t⟩
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (c.naturality (eqToHom (directionFunctor_obj_self (i := i) (k := k) a.unop)).op) m) x
    exact congrArg (fun z => (φ.app (op ((directionFunctor i k).obj a.unop))).app m
      ((ULift.up (otherId i k a.unop), z), t)) h
  rw [← IsWeakEquivalence.comp_iff_left (f := mapSpace.precomp ((alongDirection i k).map c) Y)
    (.of_isIso (alongIso i k S Y).hom), e]
  exact IsWeakEquivalence.comp_iff_right (.of_isIso _)

/-- The official form of a spread simplicial space. -/
def productIso (i : Fin n) (k : MultiSimplex n) (S : SimplicialSpace.{0}) :
    (alongDirection i k).obj S ≅
      (Multisimplex.restrict ({i}ᶜ : Set (Fin n))).op.prod'
          (Pi.eval (fun _ => SimplexCategory) i).op ⋙
        (externalProductBifunctor _ _ SSet.{0}).obj
          (discreteCorepr (op fun j : ({i}ᶜ : Set (Fin n)) => k j.1), S) :=
  NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun z := (Quiver.Hom.op (fun j => z.1.down j), z.2)
      invFun z := (⟨fun j => z.1.unop j⟩, z.2)
      left_inv _ := rfl
      right_inv _ := rfl }) fun _ => rfl) fun _ => rfl

/-- Isomorphic maps restrict to weak equivalences together. -/
theorem isWeakEquivalence_precomp_congr {J : Type} [SmallCategory J] {A A' B B' : J ⥤ SSet.{0}}
    {f : A ⟶ A'} {g : B ⟶ B'} (e : A ≅ B) (e' : A' ≅ B') (w : f ≫ e'.hom = e.hom ≫ g)
    (Y : J ⥤ SSet.{0}) :
    IsWeakEquivalence (mapSpace.precomp f Y) ↔ IsWeakEquivalence (mapSpace.precomp g Y) := by
  have h {P Q : J ⥤ SSet.{0}} (e : P ≅ Q) : IsIso (mapSpace.precomp e.hom Y) :=
    ⟨mapSpace.precomp e.inv Y, by rw [← mapSpace.precomp_comp, e.inv_hom_id, mapSpace.precomp_id],
      by rw [← mapSpace.precomp_comp, e.hom_inv_id, mapSpace.precomp_id]⟩
  have := h e
  have := h e'
  rw [← IsWeakEquivalence.comp_iff_right (f := mapSpace.precomp e'.hom Y) (.of_isIso _),
    ← mapSpace.precomp_comp, w, mapSpace.precomp_comp]
  exact IsWeakEquivalence.comp_iff_left (.of_isIso _)

/-- The official product of a representable with a map in one direction. -/
abbrev productMap (i : Fin n) (k : MultiSimplex n) {S T : SimplicialSpace.{0}} (s : S ⟶ T) :=
  ((Multisimplex.restrict ({i}ᶜ : Set (Fin n))).op.prod'
    (Pi.eval (fun _ => SimplexCategory) i).op).whiskerLeft
      ((externalProductBifunctor _ _ SSet.{0}).map
        (Prod.mkHom (𝟙 (discreteCorepr (op fun j : ({i}ᶜ : Set (Fin n)) => k j.1))) s))

/-- The products with the localising maps of complete Segal spaces are localising maps. -/
theorem localizingMaps_productMap (i : Fin n) (k : MultiSimplex n) {S T : SimplicialSpace.{0}}
    (s : S ⟶ T) (hs : rezkLocalizingMaps s) : SegalSpace.localizingMaps n (productMap i k s) :=
  Or.inl ((MorphismProperty.iSup_iff _ _).2 ⟨i, MorphismProperty.ofHoms.mk
    (⟨op fun j => k j.1, ⟨Arrow.mk s, hs⟩⟩ : (↥({i}ᶜ : Set (Fin n)) → SimplexCategory)ᵒᵖ ×
      {f : Arrow (SimplexCategoryᵒᵖ ⥤ SSet.{0}) // rezkLocalizingMaps f.hom})⟩)

/-- Restriction along the official product of a representable with a map in one direction. -/
theorem weakEquivalences_productMap_iff (i : Fin n) (k : MultiSimplex n) {S T : SimplicialSpace.{0}}
    (s : S ⟶ T) (Y : MultiSimplicialSpace.{0} n) :
    SSet.weakEquivalences (mappingSpacePrecomp (productMap i k s) Y) ↔
      SSet.weakEquivalences (mappingSpacePrecomp s (Y.direction i k)) := by
  rw [RezkLocalization.weakEquivalences_mappingSpacePrecomp_iff,
    RezkLocalization.weakEquivalences_mappingSpacePrecomp_iff,
    ← isWeakEquivalence_precomp_alongDirection_iff]
  exact (isWeakEquivalence_precomp_congr (productIso i k S) (productIso i k T) rfl Y).symm

end Along

section Globular

open Multisimplex

variable (Y : MultiSimplicialSpace.{0} n)

/-- Restriction along a globular map is the map of levels. -/
theorem weakEquivalences_globularMap_iff (m : MultiSimplex n) :
    SSet.weakEquivalences (mappingSpacePrecomp (globularMap m) Y) ↔
      IsWeakEquivalence (Y.map (toGlobularize m).op) := by
  rw [RezkLocalization.weakEquivalences_mappingSpacePrecomp_iff,
    ← IsWeakEquivalence.comp_iff_left (f := mapSpace.precomp (globularMap m) Y)
      (.of_isIso (mapSpace.evalCorep (op m) Y).hom),
    show mapSpace.precomp (globularMap m) Y ≫ _ = _ from
      mapSpace.precomp_corepMap (toGlobularize m).op Y]
  exact IsWeakEquivalence.comp_iff_right (.of_isIso _)

/-- Two maps of multi-indices agree if they agree where the target does not vanish. -/
theorem hom_ext_of_zero {k l : MultiSimplex n} {f g : k ⟶ l}
    (h : ∀ j, l j ≠ ⦋0⦌ → f j = g j) : f = g := funext fun j => by
  by_cases hj : l j = ⦋0⦌
  · have : Subsingleton (k j ⟶ l j) := by
      rw [hj]
      infer_instance
    exact Subsingleton.elim _ _
  · exact h j hj

/-- Zeros above a vanishing entry do not change where a vanishing entry comes before. -/
theorem exists_len_zeroAbove_iff {i : Fin n} {k : MultiSimplex n} (hk : k i = ⦋0⦌) (j : Fin n) :
    (∃ l < j, (zeroAbove i k l).len = 0) ↔ ∃ l < j, (k l).len = 0 := by
  constructor
  · rintro ⟨l, hl, h⟩
    by_cases hil : i < l
    · exact ⟨i, hil.trans hl, by rw [hk]⟩
    · rw [zeroAbove, if_neg hil] at h
      exact ⟨l, hl, h⟩
  · rintro ⟨l, hl, h⟩
    refine ⟨l, hl, ?_⟩
    rw [zeroAbove]
    split_ifs
    exacts [rfl, h]

/-- The globular maps see the essentially constant multi-simplicial spaces. -/
theorem isWeakEquivalence_toGlobularize_iff :
    (∀ m : MultiSimplex n, IsWeakEquivalence (Y.map (toGlobularize m).op)) ↔
      ∀ (i : Fin n) (k : MultiSimplex n), k i = ⦋0⦌ →
        IsWeakEquivalence (Y.map (toZeroAbove i k).op) := by
  constructor
  · intro h i k hk
    have hij {j : Fin n} (hj : ¬ ∃ l < j, (k l).len = 0) : ¬ i < j := fun h =>
      hj ⟨i, h, by rw [hk]⟩
    have e : globularize k = globularize (zeroAbove i k) := funext fun j => by
      by_cases hj : ∃ l < j, (k l).len = 0
      · exact (if_pos hj).trans (if_pos ((exists_len_zeroAbove_iff hk j).2 hj)).symm
      · exact (if_neg hj).trans ((if_neg (hij hj)).symm.trans
          (if_neg fun h => hj ((exists_len_zeroAbove_iff hk j).1 h)).symm)
    have w : toZeroAbove i k ≫ toGlobularize (zeroAbove i k) = toGlobularize k ≫ eqToHom e := by
      refine hom_ext_of_zero fun j hj => ?_
      have hj' : ¬ ∃ l < j, (zeroAbove i k l).len = 0 := fun h => hj (if_pos h)
      have hj'' := fun h => hj' ((exists_len_zeroAbove_iff hk j).2 h)
      change toZeroAbove i k j ≫ toGlobularize (zeroAbove i k) j = toGlobularize k j ≫ eqToHom e j
      rw [toZeroAbove, dif_neg (hij hj''), toGlobularize, dif_neg hj', toGlobularize, dif_neg hj'',
        Functor.eqToHom_proj]
      exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm
    refine (IsWeakEquivalence.comp_iff_right (h (zeroAbove i k))).1 ?_
    rw [← Y.map_comp, ← op_comp, w, op_comp, Y.map_comp]
    exact (IsWeakEquivalence.of_isIso _).comp (h k)
  · intro h m
    by_cases h0 : ∃ i, (m i).len = 0
    · obtain ⟨i, hi, hmin⟩ : ∃ i, (m i).len = 0 ∧ ∀ l < i, (m l).len ≠ 0 := by
        obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min {i | (m i).len = 0} h0
        exact ⟨i, hi, fun l hl h => hmin l h hl⟩
      have hj (j : Fin n) : (∃ l < j, (m l).len = 0) ↔ i < j :=
        ⟨fun ⟨l, hl, h⟩ => lt_of_le_of_lt (not_lt.1 fun h' => hmin l h' h) hl, fun h => ⟨i, h, hi⟩⟩
      have e : zeroAbove i m = globularize m := funext fun j => (if_congr (hj j) rfl rfl).symm
      have w : toGlobularize m = toZeroAbove i m ≫ eqToHom e := by
        refine hom_ext_of_zero fun j h => ?_
        have h' : ¬ ∃ l < j, (m l).len = 0 := fun h' => h (if_pos h')
        change toGlobularize m j = toZeroAbove i m j ≫ eqToHom e j
        rw [toZeroAbove, dif_neg fun h => h' ((hj j).2 h), toGlobularize, dif_neg h',
          Functor.eqToHom_proj]
        exact (eqToHom_trans _ _).symm
      rw [w, op_comp, Y.map_comp]
      exact (IsWeakEquivalence.of_isIso _).comp (h i m (congrArg SimplexCategory.mk hi))
    · have h' (j : Fin n) : ¬ ∃ l < j, (m l).len = 0 := fun ⟨l, _, h⟩ => h0 ⟨l, h⟩
      have : IsIso (toGlobularize m) := (isIso_pi_iff _).2 fun j => by
        rw [toGlobularize, dif_neg (h' j)]
        exact (eqToIso (if_neg (h' j)).symm).isIso_hom
      exact .of_isIso _

end Globular

/-! ### Local objects -/

variable {Z : MultiSimplicialSpace.{0} n} (hZ : IsInjectivelyFibrant Z)

include hZ

/-- **Local objects.**  An injectively fibrant `n`-fold simplicial space is local for the official
localising maps exactly when it is a complete `n`-fold Segal space. -/
theorem isLocal_iff : IsLocal (SegalSpace.localizingMaps n) Z ↔ Z.IsCompleteNFoldSegalSpace := by
  have hD := isInjectivelyFibrant_direction hZ
  constructor
  · intro h
    have hc (i : Fin n) (k : MultiSimplex n) : (Z.direction i k).IsCompleteSegalSpace :=
      (RezkLocalization.isLocal_iff (hD i k)).1
        ⟨RezkLocalization.injectiveFibrations_iff.2 (hD i k), fun _ _ s hs =>
          (weakEquivalences_productMap_iff i k s Z).1
            (h.2 _ (localizingMaps_productMap i k s hs))⟩
    exact
      { isKan := fun k => hZ.kanComplex_obj k
        isSegal := fun i k => (hc i k).toIsSegalSpace
        essentiallyConstant := (isWeakEquivalence_toGlobularize_iff Z).1 fun m =>
          (weakEquivalences_globularMap_iff Z m).1 (h.2 _ (Or.inr (MorphismProperty.ofHoms.mk m)))
        isComplete := fun i k _ => hc i k }
  · intro h
    refine ⟨RezkLocalization.injectiveFibrations_iff.2 hZ, ?_⟩
    rintro A B s (hs | ⟨⟨m⟩⟩)
    · obtain ⟨i, ⟨⟨c, f⟩⟩⟩ := (MorphismProperty.iSup_iff _ _).1 hs
      obtain ⟨k, rfl⟩ : ∃ k : MultiSimplex n, op (fun j : ({i}ᶜ : Set (Fin n)) => k j.1) = c :=
        ⟨fun j => if h : j = i then ⦋0⦌ else c.unop ⟨j, h⟩,
          congrArg op (funext fun j => dif_neg j.2)⟩
      exact (weakEquivalences_productMap_iff i k f.1.hom Z).2
        (((RezkLocalization.isLocal_iff (hD i k)).2
          (h.isCompleteSegalSpace_direction hZ i k)).2 f.1.hom f.2)
    · exact (weakEquivalences_globularMap_iff Z m).2
        ((isWeakEquivalence_toGlobularize_iff Z).2 h.essentiallyConstant m)

/-- Restriction along a map of simplicial sets in one direction. -/
theorem weakEquivalences_alongDirection_iff (i : Fin n) (k : MultiSimplex n) {K L : SSet.{0}}
    (c : K ⟶ L) [Mono c] :
    SSet.weakEquivalences
        (mappingSpacePrecomp ((alongDirection i k).map (discreteSpaceMap c)) Z) ↔
      (Z.direction i k).restrictionEquivalences c := by
  have := mono_discreteSpaceMap c
  rw [RezkLocalization.weakEquivalences_mappingSpacePrecomp_iff,
    isWeakEquivalence_precomp_alongDirection_iff,
    ← RezkLocalization.weakEquivalences_mappingSpacePrecomp_iff,
    RezkLocalization.weakEquivalences_iff_rlp (isInjectivelyFibrant_direction hZ i k)]
  rfl

/-- **The localising maps agree.**  An injectively fibrant `n`-fold simplicial space is local for
the maps given by the shapes of the Segal condition, of constancy and of completeness exactly when
it is local for the official localising maps. -/
theorem isLocal_arrow_iff :
    IsLocal (MorphismProperty.ofHoms fun s : EquivalenceShape n => s.arrow.hom) Z ↔
      IsLocal (SegalSpace.localizingMaps n) Z := by
  let P (s : EquivalenceShape n) := SSet.weakEquivalences (mappingSpacePrecomp s.arrow.hom Z)
  have hF (i : Fin n) (k : MultiSimplex n) := isDiscretelyFibrant_direction hZ i k
  have hK (i : Fin n) (k : MultiSimplex n) (a) : SSet.KanComplex ((Z.direction i k).obj a) :=
    hZ.kanComplex_obj _
  have hS (i : Fin n) (k : MultiSimplex n) :
      (Z.direction i k).IsSegalSpace ↔ ∀ m l, P (.spine i k m l) := by
    have key (m l : ℕ) := ((weakEquivalences_alongDirection_iff hZ i k _).trans
      ((MorphismProperty.rlp _).arrow_mk_iso_iff (nonempty_arrowIso_spineMap _ m l).some)).trans
        ((hF i k).isHomotopyPullback_iff (hK i k) m l).symm
    exact ⟨fun h m l => (key m l).2 (h.segal m l),
      fun h => ⟨hK i k, fun m l => (key m l).1 (h m l)⟩⟩
  have hC (i : Fin n) (k : MultiSimplex n) (hk : k i = ⦋0⦌) :
      P (.constant i k hk) ↔ IsWeakEquivalence (Z.map (toZeroAbove i k).op) := by
    have h : IsWeakEquivalence (Z.map (toZeroAbove i k).op ≫ Z.map (fromZeroAbove i k).op) := by
      rw [← Z.map_comp, ← op_comp, fromZeroAbove_toZeroAbove, op_id, Z.map_id]
      exact .id _
    refine (RezkLocalization.weakEquivalences_mappingSpacePrecomp_iff _).trans
      ((RezkLocalization.isWeakEquivalence_congr (nonempty_arrowIso_constant Z i k).some).trans ?_)
    exact ⟨fun h' => (IsWeakEquivalence.comp_iff_left h').1 h,
      fun h' => (IsWeakEquivalence.comp_iff_right h').1 h⟩
  have hE (i : Fin n) (k : MultiSimplex n) (hk : ∀ j, i < j → k j = ⦋0⦌)
      (h : (Z.direction i k).IsSegalSpace) :
      P (.complete i k hk) ↔ (Z.direction i k).IsCompleteSegalSpace :=
    (weakEquivalences_alongDirection_iff hZ i k _).trans ((hF i k).isCompleteSegalSpace_iff h).symm
  rw [isLocal_iff hZ]
  constructor
  · intro h
    have hP (s : EquivalenceShape n) : P s := h.2 _ (MorphismProperty.ofHoms.mk s)
    have hSeg (i : Fin n) (k : MultiSimplex n) := (hS i k).2 fun m l => hP _
    exact
      { isKan := fun k => hZ.kanComplex_obj k
        isSegal := hSeg
        essentiallyConstant := fun i k hk => (hC i k hk).1 (hP _)
        isComplete := fun i k hk => (hE i k hk (hSeg i k)).1 (hP _) }
  · intro h
    refine ⟨RezkLocalization.injectiveFibrations_iff.2 hZ, ?_⟩
    rintro _ _ _ ⟨⟨i, k, m, l⟩ | ⟨i, k, hk⟩ | ⟨i, k, hk⟩⟩
    · exact (hS i k).1 (h.isSegal i k) m l
    · exact (hC i k hk).2 (h.essentiallyConstant i k hk)
    · exact (hE i k hk (h.isSegal i k)).2 (h.isComplete i k hk)

end Published3.Links.LocalizingMaps
