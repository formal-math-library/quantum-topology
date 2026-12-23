import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SplitSpaces
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordComparisons
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.PointValues

/-!
# Values of words on all tuples of points

The first label of a word stands for a fixed point `x`.  The crystal of the word has a universal map
to a crystal on all tuples of points.  So the maps from the exterior products of a sheaf with the
crystal of the word to the values of the word are maps to the values at all tuples.

## Main definitions and results

* `SatakeTheory.MainEquivalence.fullCrystal`: the universal crystal on all tuples.
* `SatakeTheory.MainEquivalence.PointedSpaces.Splitting.fullMaps`: maps to the values at all tuples.
* `SatakeTheory.MainEquivalence.PointedSpaces.Splitting.restrictFull`: their restriction to the tuples
  that begin with `x`.
* `SatakeTheory.MainEquivalence.PointedSpaces.Splitting.bijective_restrictFull`: it is bijective.
-/

noncomputable section

universe u

open CategoryTheory Function MonoidalCategory AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral SatakeTheory.CoarseFunctor
open MainEquivalence (LabelWord colourPullback_of_id colourPullback_obj_of_id prodMap_eq_id)
open SatakeTheory.Tori (entryPoint)

namespace SatakeTheory.MainEquivalence

section Squares

variable {P P' S S' : Type*} [Category* P] [Category* P'] [Category* S] [Category* S']

/-- Restriction of an arrow at two places, in either order. -/
private theorem comp_map_comp_eqToHom {A : S ⥤ P} {A' : S' ⥤ P'} {R : S' ⥤ S} {F : P' ⥤ P}
    {J : S' ⥤ P} (h₁ : R ⋙ A = J) (h₂ : A' ⋙ F = J) {i : P ⥤ P} {i' : P' ⥤ P'} (hi : i = 𝟭 P)
    (hi' : i' = 𝟭 P') (w : i' ⋙ F = F ⋙ i) {q : P} {q' : P'} {m : S} {m' n' : S'} {n : S}
    {c : q ⟶ A.obj m} {c' : q' ⟶ A'.obj m'} {p : m ⟶ R.obj m'} {e : q ⟶ F.obj q'}
    (h : c ≫ restrictArrow A h₁ p = e ≫ restrictArrow F h₂ c') (r : m' ⟶ n') (g : R.obj n' ⟶ n)
    (e₁ : A.obj n = i.obj (A.obj n)) (e₂ : A'.obj n' = i'.obj (A'.obj n'))
    (e₃ : F.obj (A'.obj n') = A.obj (R.obj n')) :
    c ≫ A.map (p ≫ R.map r ≫ g) ≫ eqToHom e₁ =
      e ≫ squareArrow w (c' ≫ A'.map r ≫ eqToHom e₂) ≫ i.map (eqToHom e₃ ≫ A.map g) := by
  subst hi hi' h₁
  have h' := Functor.congr_hom h₂ r
  simp only [Functor.comp_map] at h'
  simp only [restrictArrow, squareArrow, eqToHom_refl, Category.comp_id, Functor.map_comp,
    Functor.id_map, Category.assoc, h'] at h ⊢
  rw [reassoc_of% h]
  simp

/-- Restriction of an arrow along the identity. -/
private theorem eqToHom_comp_restrictArrow_id {i : P ⥤ P} (hi : i = 𝟭 P) {F : S ⥤ P}
    (h : F ⋙ i = F) {q : P} {m : S} (e : q = i.obj q) (c : q ⟶ F.obj m) :
    eqToHom e ≫ restrictArrow i h c = c := by
  subst hi
  simp [restrictArrow]

/-- Restriction of a composite, along the identity. -/
private theorem comp_map_comp_comp_eqToHom_id {A : S ⥤ P} {i F : P ⥤ P} (hi : i = 𝟭 P)
    (hF : F = 𝟭 P) (h₁ : A ⋙ F = A) (w : i ⋙ F = F ⋙ i) {q : P} {m n n' : S} {c : q ⟶ A.obj m}
    {e : q ⟶ F.obj q} (h : e ≫ restrictArrow F h₁ c = c) (r : m ⟶ n) (f : n ⟶ n')
    (e₁ : A.obj n' = i.obj (A.obj n')) (e₂ : A.obj n = i.obj (A.obj n))
    (e₃ : F.obj (A.obj n) = A.obj n) : c ≫ A.map (r ≫ f) ≫ eqToHom e₁ =
      e ≫ squareArrow w (c ≫ A.map r ≫ eqToHom e₂) ≫ i.map (eqToHom e₃ ≫ A.map f) := by
  subst hi hF
  simp only [restrictArrow, squareArrow, eqToHom_refl, Category.comp_id, Functor.map_comp,
    Functor.id_map, Category.assoc] at h ⊢
  rw [reassoc_of% h]
  simp

/-- Restriction of a composite. -/
private theorem comp_map_comp_comp_eqToHom {A : S ⥤ P} {i : P ⥤ P} (hi : i = 𝟭 P) {q : P}
    {m n n' : S} (c : q ⟶ A.obj m) (r : m ⟶ n) (f : n ⟶ n') (e : A.obj n = i.obj (A.obj n))
    (e' : A.obj n' = i.obj (A.obj n')) :
    c ≫ A.map (r ≫ f) ≫ eqToHom e' = (c ≫ A.map r ≫ eqToHom e) ≫ i.map (A.map f) := by
  subst hi
  simp

/-- Arrows from a universal one to the values of a further functor. -/
theorem existsUnique_restrictArrow {F : S ⥤ P} {q : P} {m : S} {η : q ⟶ F.obj m}
    (hη : F.IsUniversalArrowTo η) {R : S' ⥤ S} {J : S' ⥤ P} (h : R ⋙ F = J) {m' : S'}
    (ζ : q ⟶ J.obj m') : ∃! p : m ⟶ R.obj m', η ≫ restrictArrow F h p = ζ := by
  subst h
  simpa [restrictArrow] using (hη (R.obj m')).existsUnique ζ

end Squares

section Points

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} (hx : IsUniversallyLeftAdjointable x)
  (hx' : SSet.leftFibrations (Hom.points x))

include hx hx'

/-- The tuples that begin with a fixed point are a part with homology if the point is. -/
theorem isUniversallyLeftAdjointable_prependPoint (n : ℕ) :
    IsUniversallyLeftAdjointable (prependPoint x n) ∧
      SSet.leftFibrations (Hom.points (prependPoint x n)) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have : IsIso (point k).proj := inferInstanceAs (IsIso (𝟙 _))
  have sq : IsPullback (Hom.points (toPoint (pointTuples X (n + 1)))) (Hom.points (𝟙 _))
      (point k).proj (pointTuples X (n + 1)).proj :=
    have : IsIso (Hom.points (𝟙 (pointTuples X (n + 1)))) := inferInstanceAs (IsIso (𝟙 _))
    IsPullback.of_vert_isIso ⟨(Hom.points_proj _).trans (Category.id_comp _).symm⟩
  have h₁ := isPullback_tuple_succ sq
  have h₂ : IsPullback (Hom.points (prod.fst (point k) (schemeDeRham X)))
      (Hom.points (prod.snd (point k) (schemeDeRham X))) (point k).proj (schemeDeRham X).proj :=
    IsPullback.of_hasPullback _ _
  have : IsIso (Hom.points (prod.snd (point k) (schemeDeRham X))) :=
    MorphismProperty.of_isPullback (P := .isomorphisms _) h₂ ‹_›
  have h₃ : IsPullback (Hom.points (tuplesDiagonal X fun j : ULift.{u} (Fin n) => ⟨j.down.succ⟩))
      (Hom.points (entryPoint X (⟨0⟩ : ULift.{u} (Fin (n + 1))))) (pointTuples X n).proj
        (schemeDeRham X).proj := by
    refine (h₁.of_iso (Iso.refl _) (asIso (Hom.points (prod.snd (point k) (schemeDeRham X))))
      (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ (by simp)).flip
    · exact (congrArg Hom.points (prod.lift_snd (toPoint (pointTuples X (n + 1)))
        (𝟙 _ ≫ entryPoint X ⟨0⟩))).trans
          ((congrArg Hom.points (Category.id_comp _)).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans
        ((congrArg Hom.points (Category.id_comp _)).trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans (Hom.points_proj _).symm
  have h₄ := isPullback_slice (isIso_prodLift_of_isPullback h₃) (prependPoint_tail x n)
    (prependPoint_zero x n)
  exact ⟨hx.of_isPullback hx' h₄,
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) h₄ hx'⟩

theorem isRightAdjoint_prependPoint (n : ℕ) : (colourPullback (prependPoint x n)).IsRightAdjoint :=
  have := quasicategory_dgAlgebra k
  isRightAdjoint_colourPullback (isCoCartesianFamily_moduleFamilyProj k)
    (isUniversallyLeftAdjointable_prependPoint hx hx' n).1

end Points

section Crystals

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} [∀ n, (colourPullback (prependPoint x n)).IsRightAdjoint]
  {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] {a b : LabelWord x 𝒱}

/-- The universal crystal of a word on all tuples. -/
abbrev fullCrystal (a : LabelWord x 𝒱) : sheafColours (pointTuples X (a.length + 1)) :=
  (colourPullback (prependPoint x a.length)).leftAdjoint.obj a.crystal

/-- The map to the universal crystal. -/
abbrev fullUnit (a : LabelWord x 𝒱) :
    a.crystal ⟶ (colourPullback (prependPoint x a.length)).obj (fullCrystal a) :=
  (Adjunction.ofIsRightAdjoint (colourPullback (prependPoint x a.length))).unit.app a.crystal

omit [∀ n, (colourPullback (prependPoint x n)).IsRightAdjoint] [CharZero k] in
/-- A map of words on all tuples. -/
abbrev fullTuples (i : a.Hom b) : pointTuples X (a.length + 1) ⟶ pointTuples X (b.length + 1) :=
  tuplesDiagonal X fun j => ⟨i.labelMap j.down⟩

theorem exists_fullMap (i : a.Hom b) :
    ∃ p : fullCrystal a ⟶ (colourPullback (fullTuples i)).obj (fullCrystal b),
      fullUnit a ≫ restrictArrow (colourPullback (prependPoint x a.length))
          (s := colourPullback (fullTuples i))
          (j := colourPullback (i.tuples ≫ prependPoint x b.length))
          (colourPullback_of_comp (tuples_prependPoint i).symm) p =
        i.crystals ≫ restrictArrow (colourPullback i.tuples)
          (s := colourPullback (prependPoint x b.length)) (colourPullback_of_comp rfl)
          (fullUnit b) :=
  (existsUnique_restrictArrow (F := colourPullback (prependPoint x a.length))
    ((Adjunction.ofIsRightAdjoint _).isUniversalArrowTo_unit _)
      (colourPullback_of_comp (tuples_prependPoint i).symm) _).exists

/-- A map of words as a map of universal crystals. -/
def fullMap (i : a.Hom b) : fullCrystal a ⟶ (colourPullback (fullTuples i)).obj (fullCrystal b) :=
  (exists_fullMap i).choose

end Crystals

namespace PointedSpaces.Splitting

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {S : PointedSpaces X} {G : Prestack k} (s : S.Splitting G) {x : point k ⟶ schemeDeRham X}
  [∀ n, (colourPullback (prependPoint x n)).IsRightAdjoint] {𝒱 : Type*}

section Restriction

variable (E : sheafColours G) (a : LabelWord x 𝒱)

/-- The exterior product of a sheaf on `G` with the universal crystal of a word. -/
abbrev fullProduct : sheafColours (S.space (a.length + 1)) :=
  (colourPullback (s.base (a.length + 1))).obj E ⊗
    (colourPullback (S.tuple (a.length + 1))).obj (fullCrystal a)

/-- The restriction of a map to the tuples that begin with `x`. -/
def restrictTo {M : sheafColours (S.space (a.length + 1))} (r : s.fullProduct E a ⟶ M) :
    ExteriorHom (𝟙 G) E a.crystal ((colourPullback (s.atPoint x a.length)).obj M) :=
  coverArrow E (fullUnit a) (s.atPoint_base x a.length) (s.atPoint_tuple x a.length).symm ≫
    (colourPullback (s.atPoint x a.length)).map r ≫
      eqToHom (colourPullback_obj_of_id (prodMap_eq_id rfl) _).symm

variable {a}

/-- Restriction is bijective if the tuples that begin with `x` are a part with homology. -/
theorem bijective_restrictTo (hx : IsUniversallyLeftAdjointable (prependPoint x a.length))
    (hx' : SSet.leftFibrations (Hom.points (prependPoint x a.length)))
    {M : sheafColours (S.space (a.length + 1))} : Bijective (s.restrictTo E a (M := M)) := by
  obtain ⟨d, h₁, h₂, sq⟩ := exists_coverMap (s.isIso_lift (a.length + 1)) (prependPoint x a.length)
  have := s.isIso_lift (a.length + 1)
  obtain rfl : d = s.atPoint x a.length := by
    rw [← cancel_mono (prod.lift (s.base (a.length + 1)) (S.tuple (a.length + 1)))]
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, prod.lift_fst, h₁, s.atPoint_base]
    · rw [Category.assoc, Category.assoc, prod.lift_snd, ← h₂, s.atPoint_tuple]
  have h := isUniversalArrowTo_coverArrow (s.atPoint_base x a.length)
    (s.atPoint_tuple x a.length).symm hx hx' sq ((Adjunction.ofIsRightAdjoint
      (colourPullback (prependPoint x a.length))).isUniversalArrowTo_unit a.crystal) E M
  have e := (colourPullback_obj_of_id (prodMap_eq_id (Y := G) rfl)
    ((colourPullback (s.atPoint x a.length)).obj M)).symm
  exact (congrArg Bijective (funext fun r => Category.assoc _ _ _)).mp
    ((eqToIso e).homToEquiv.bijective.comp h)

theorem restrictTo_comp {M N : sheafColours (S.space (a.length + 1))} (r : s.fullProduct E a ⟶ M)
    (f : M ⟶ N) : s.restrictTo E a (r ≫ f) = s.restrictTo E a r ≫
      (colourPullback (prod.map (𝟙 G) (𝟙 _))).map ((colourPullback (s.atPoint x a.length)).map f) :=
  comp_map_comp_comp_eqToHom (A := colourPullback (s.atPoint x a.length))
    (colourPullback_of_id (prodMap_eq_id rfl)) _ r f _ _

theorem restrictTo_step {M N : sheafColours (S.space (a.length + 1))} (r : s.fullProduct E a ⟶ M)
    (f : M ⟶ N) (e₀ : a.crystal = (colourPullback (𝟙 (pointTuples X a.length))).obj a.crystal)
    (e : (colourPullback (prod.map (𝟙 G) (𝟙 (pointTuples X a.length)))).obj
      ((colourPullback (s.atPoint x a.length)).obj M) =
        (colourPullback (s.atPoint x a.length)).obj M) :
    s.restrictTo E a (r ≫ f) = ExteriorHom.along (𝟙 _) (eqToHom e₀)
      (eqToHom e ≫ (colourPullback (s.atPoint x a.length)).map f) (s.restrictTo E a r) := by
  have hd : prod.map (𝟙 G) (𝟙 (pointTuples X a.length)) ≫ s.atPoint x a.length =
      s.atPoint x a.length := by
    rw [prodMap_eq_id rfl, Category.id_comp]
  have h₀ : coverArrow E (eqToHom e₀) ((prod.map_fst _ _).trans (Category.comp_id _))
          (prod.map_snd (𝟙 G) (𝟙 _)).symm ≫
        restrictArrow (colourPullback (prod.map (𝟙 G) (𝟙 (pointTuples X a.length))))
          (s := colourPullback (s.atPoint x a.length)) (colourPullback_of_comp hd)
          (coverArrow E (fullUnit a) (s.atPoint_base x a.length)
            (s.atPoint_tuple x a.length).symm) =
      coverArrow E (fullUnit a) (s.atPoint_base x a.length)
        (s.atPoint_tuple x a.length).symm := by
    rw [coverArrow_comp _ _ _ _ hd (Category.id_comp _) (s.atPoint_base x a.length)
      (s.atPoint_tuple x a.length).symm, eqToHom_comp_restrictArrow_id (colourPullback_of_id rfl)]
  refine Eq.trans ?_ (ExteriorHom.along_eq (z := 𝟙 G) (E := E) (𝟙 _) (eqToHom e₀) _ _ rfl).symm
  exact comp_map_comp_comp_eqToHom_id (colourPullback_of_id (prodMap_eq_id rfl))
    (colourPullback_of_id (prodMap_eq_id rfl)) (colourPullback_of_comp hd) rfl h₀ r f _ _ e

variable [Category* 𝒱] [MonoidalCategory 𝒱] {b : LabelWord x 𝒱}

theorem restrictTo_map (i : a.Hom b) {M : sheafColours (S.space (b.length + 1))}
    {N : sheafColours (S.space (a.length + 1))} (r : s.fullProduct E b ⟶ M)
    (f : (colourPullback (S.relabel i.labelMap)).obj M ⟶ N)
    (e : (colourPullback (prod.map (𝟙 G) i.tuples)).obj
      ((colourPullback (s.atPoint x b.length)).obj M) =
        (colourPullback (s.atPoint x a.length)).obj
          ((colourPullback (S.relabel i.labelMap)).obj M)) :
    s.restrictTo E a (coverArrow E (fullMap i) (s.relabel_base i.labelMap)
      (S.relabel_tuple i.labelMap).symm ≫ (colourPullback (S.relabel i.labelMap)).map r ≫ f) =
    ExteriorHom.along i.tuples i.crystals
      (eqToHom e ≫ (colourPullback (s.atPoint x a.length)).map f) (s.restrictTo E b r) := by
  have hw : prod.map (𝟙 G) i.tuples ≫ prod.map (𝟙 G) (𝟙 (pointTuples X b.length)) =
      prod.map (𝟙 G) (𝟙 (pointTuples X a.length)) ≫ prod.map (𝟙 G) i.tuples := by
    simp [prod.map_map]
  have hq : (prod.map (𝟙 G) i.tuples ≫ s.atPoint x b.length) ≫ s.base (b.length + 1) =
      prod.fst _ _ := by
    rw [Category.assoc, s.atPoint_base, prod.map_fst, Category.comp_id]
  have hs : prod.snd G (pointTuples X a.length) ≫ i.tuples ≫ prependPoint x b.length =
      (prod.map (𝟙 G) i.tuples ≫ s.atPoint x b.length) ≫ S.tuple (b.length + 1) := by
    rw [Category.assoc, s.atPoint_tuple, ← Category.assoc, ← Category.assoc, prod.map_snd]
  have h₀ : coverArrow E (fullUnit a) (s.atPoint_base x a.length)
        (s.atPoint_tuple x a.length).symm ≫
      restrictArrow (colourPullback (s.atPoint x a.length))
        (s := colourPullback (S.relabel i.labelMap))
        (j := colourPullback (prod.map (𝟙 G) i.tuples ≫ s.atPoint x b.length))
        (colourPullback_of_comp (s.tuples_atPoint i).symm) (coverArrow E (fullMap i)
          (s.relabel_base i.labelMap) (S.relabel_tuple i.labelMap).symm) =
      coverArrow E i.crystals ((prod.map_fst _ _).trans (Category.comp_id _))
          (prod.map_snd (𝟙 G) i.tuples).symm ≫
        restrictArrow (colourPullback (prod.map (𝟙 G) i.tuples))
          (s := colourPullback (s.atPoint x b.length)) (colourPullback_of_comp rfl)
          (coverArrow E (fullUnit b) (s.atPoint_base x b.length)
            (s.atPoint_tuple x b.length).symm) := by
    rw [coverArrow_comp _ _ _ _ (s.tuples_atPoint i).symm (tuples_prependPoint i).symm hq hs,
      coverArrow_comp _ _ _ _ rfl rfl hq hs, fullMap, (exists_fullMap i).choose_spec]
  refine Eq.trans ?_ (ExteriorHom.along_eq (z := 𝟙 G) (E := E) i.tuples i.crystals _ _ hw).symm
  exact comp_map_comp_eqToHom (colourPullback_of_comp (s.tuples_atPoint i).symm)
    (colourPullback_of_comp rfl) (colourPullback_of_id (prodMap_eq_id rfl))
      (colourPullback_of_id (prodMap_eq_id rfl)) ((colourPullback_of_comp hw).trans
        (colourPullback_comp rfl)) h₀ r f _ _ e

end Restriction

variable [Category* 𝒱] [MonoidalCategory 𝒱] {𝒞 : Type*} [Category* 𝒞] {V : 𝒱} {W' : 𝒞 ⥤ 𝒞}
  (K : ∀ a : LabelWord x 𝒱, 𝒞 ⥤ sheafColours (S.space (a.length + 1)))
  (g : ∀ {a b : LabelWord x 𝒱} (i : a.Hom b), K b ⋙ colourPullback (S.relabel i.labelMap) ⟶ K a)
  (t : ∀ a : LabelWord x 𝒱, K ((LabelWord.mul V).obj a) ⟶ W' ⋙ K a) (E : sheafColours G)

/-- **Maps from exterior products to the values at all tuples.** -/
def fullMaps : WordMaps (LabelWord x 𝒱) (LabelWord.mul V).obj W' where
  Hom a T := s.fullProduct E a ⟶ (K a).obj T
  comp r f := r ≫ (K _).map f
  map i T r := coverArrow E (fullMap i) (s.relabel_base i.labelMap)
      (S.relabel_tuple i.labelMap).symm ≫
    (colourPullback (S.relabel i.labelMap)).map r ≫ (g i).app T
  step {a T} r := r ≫ (t a).app T

/-- **They restrict to the tuples that begin with `x`.** -/
def restrictFull : (s.fullMaps K g t E).Map ((s.wordValues K g t).maps (𝟙 G) E) where
  app {a T} r := s.restrictTo E a r
  app_comp r f := s.restrictTo_comp E r _
  app_map {a b} i T r := s.restrictTo_map E i r ((g i).app T) _
  app_step {a T} r := by
    have e₀ := (colourPullback_obj_of_id rfl a.crystal).symm
    have e := obj_obj_eq (s.colourPullback_atPoint_id (x := x) a.length)
      ((K ((LabelWord.mul V).obj a)).obj T)
    exact s.restrictTo_step E (a := a) (M := (K ((LabelWord.mul V).obj a)).obj T)
      (N := (K a).obj (W'.obj T)) r ((t a).app T) e₀ e

/-- **Maps to the values of words are maps to the values at all tuples.** -/
theorem bijective_restrictFull (hx : IsUniversallyLeftAdjointable x)
    (hx' : SSet.leftFibrations (Hom.points x)) {a : LabelWord x 𝒱} {T : 𝒞} :
    Bijective ((s.restrictFull K g t E).app (a := a) (T := T)) :=
  have h := isUniversallyLeftAdjointable_prependPoint hx hx' a.length
  s.bijective_restrictTo E h.1 h.2

end PointedSpaces.Splitting

end SatakeTheory.MainEquivalence
