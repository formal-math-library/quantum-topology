import Canon.Lemmas.MainEquivalence.LinearFunctions.TensoredArrows
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelWord
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.RestrictedIntegrals

/-!
# The parts of a map of words

A map of words consists of a map between the tuples of points, a map of crystals and a map of the
values in labels.  The map of the sheaves of the words is the integral of the product of the last
two.

## Main definitions

* `MainEquivalence.LabelWord.Hom.tuples`: the map between the tuples of points.
* `MainEquivalence.LabelWord.Hom.crystals`: the map of crystals.
* `MainEquivalence.LabelWord.Hom.values`: the map of values in labels.

## Main results

* `MainEquivalence.exists_colourPullback_iso_id`: pullback along the identity.
* `MainEquivalence.crystalMap_eq`: maps of words with a map of crystals are integrals of products.
* `MainEquivalence.LabelWord.Hom.value_eq`: the map of the sheaves of the words.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  InfinityCat InfinityCat.Operators

namespace MainEquivalence

section Identity

variable {k : Type*} [Field k] [CharZero k] {Y Y' : Prestack k}

omit [CharZero k] in
theorem prodMap_eq_id {f : Y' ⟶ Y'} (h : f = 𝟙 Y') : prod.map (𝟙 Y) f = 𝟙 (prod Y Y') := by
  subst h
  exact prod.hom_ext ((prod.map_fst _ _).trans (by simp)) ((prod.map_snd _ _).trans (by simp))

variable {f : Y ⟶ Y} (h : f = 𝟙 Y)

include h

/-- Sheaves are their own pullbacks along the identity. -/
theorem colourPullback_obj_of_id (A : sheafColours Y) : (colourPullback f).obj A = A :=
  Subtype.ext (congrArg (fun f : _ ⟶ _ => (SSet.Truncated.mapHomotopyCategory
    ((SSet.truncation 2).map f)).obj A.1) ((congrArg pullback h).trans (pullback_id Y)))

/-- **Pullback along the identity** is the identity, as a monoidal functor. -/
theorem exists_colourPullback_iso_id :
    ∃ e : 𝟭 (sheafColours Y) ≅ colourPullback f, NatTrans.IsMonoidal e.hom ∧
      ∀ A, e.hom.app A = eqToHom (colourPullback_obj_of_id h A).symm := by
  let hP := isOperatorCategory_homotopyIndex (sheafTensor Y)
  have hR : OperatorMap.id _ = ofSymMon (isSymmetricMonoidalFunctor_pullback f) :=
    OperatorMap.ext' ((congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _)).symm.trans
      (congrArg (fun f : _ ⟶ _ => (SSet.hoFunctor.map f).toFunctor)
        ((congrArg pullback h).trans (pullback_id Y)).symm))
  exact ⟨(colourFunctorId hP).symm ≪≫ colourFunctorCongr hP hP hR, inferInstanceAs
    (NatTrans.IsMonoidal ((colourFunctorId hP).inv ≫ (colourFunctorCongr hP hP hR).hom)), fun A =>
      (congrArg (𝟙 _ ≫ ·) (colourFunctorCongr_app hP hP hR A)).trans (Category.id_comp _)⟩

/-- Pullback along the identity is the identity. -/
theorem colourPullback_of_id : colourPullback f = 𝟭 (sheafColours Y) := by
  obtain ⟨e, -, he⟩ := exists_colourPullback_iso_id h
  refine CategoryTheory.Functor.ext (fun A => colourPullback_obj_of_id h A) fun A A' a => ?_
  have h₁ : a ≫ e.hom.app A' = e.hom.app A ≫ (colourPullback f).map a := e.hom.naturality a
  rw [he, he] at h₁
  simp [h₁]

end Identity

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- Maps of integrals over the identity. -/
theorem integralMap_of_id [IsProper X.hom] {T : Prestack k} {ι : Type u} [Fintype ι]
    {f : tuplesDeRham X ι ⟶ tuplesDeRham X ι} (hf : f = 𝟙 _)
    {A A' : sheafColours (prod T (tuplesDeRham X ι))} (a : A ⟶ A') :
    integralMap f (a ≫ eqToHom (colourPullback_obj_of_id (prodMap_eq_id hf) A').symm) =
      (integrate X T ι).map a := by
  obtain ⟨e, -, he⟩ := exists_colourPullback_iso_id (prodMap_eq_id (Y := T) hf)
  have h := e.hom.naturality ((integrateAdjunction X T ι).unit.app A')
  have h' := (integrateAdjunction X T ι).unit.naturality a
  rw [he, he] at h
  dsimp only [Functor.id_map, Functor.id_obj, Functor.comp_map, Functor.comp_obj] at h h'
  refine ((integrateAdjunction X T ι).homEquiv _ _).injective ?_
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, unit_comp_integralMap, ← h',
    Category.assoc, ← reassoc_of% h, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- A map to a pullback, on the product with a prestack. -/
abbrev pullCrystals (T : Prestack k) {Y Y' : Prestack k} {f : Y ⟶ Y'} {C : sheafColours Y}
    {P : sheafColours Y'} (g : C ⟶ (colourPullback f).obj P) :
    (colourPullback (prod.snd T Y)).obj C ⟶
      (colourPullback (prod.map (𝟙 T) f)).obj ((colourPullback (prod.snd T Y')).obj P) :=
  (colourPullback (prod.snd T Y)).map g ≫
    eqToHom (colourPullback_obj_comm (prod.map_snd _ _).symm P)

section Words

variable [IsProper X.hom] {x : point k ⟶ schemeDeRham X} {B : Prestack k} {𝒱 𝒲 : Type*}
  [Category* 𝒱] [Category* 𝒲] {V : 𝒱 ⥤ sheafColours B} {E : 𝒲 ⥤ 𝒱}

/-- Maps of words over a map of the tuples are integrals of products. -/
theorem map_comp_wordMap {m n : ℕ} {f : pointTuples X m ⟶ pointTuples X n}
    {L L₁ : 𝒱 × (Fin m → 𝒲)} {L' : 𝒱 × (Fin n → 𝒲)} (a : L ⟶ L₁)
    (φ : (wordValues x V E m).obj L₁ ⟶
      (colourPullback (prod.map (𝟙 (localSystems X B)) f)).obj ((wordValues x V E n).obj L'))
    {C : sheafColours (pointTuples X m)} {P : sheafColours (pointTuples X n)}
    (g : C ⟶ (colourPullback f).obj P) :
    (labelWords x V E m).map (Prod.mkHom a g) ≫ wordMap φ P =
      integralMap f (arrowMul (colourPullback (prod.map (𝟙 _) f)) ((wordValues x V E m).map a ≫ φ)
        (pullCrystals _ g)) := by
  refine (integralMap_naturality (b := 𝟙 _) ?_).trans ((congrArg (_ ≫ ·)
    ((integrate X _ _).map_id _)).trans (Category.comp_id _))
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  exact tensorHom_comp_tensorHom_assoc ((wordValues x V E m).map a)
    ((colourPullback (prod.snd _ _)).map g) φ _ _

/-- Maps of words with a map of crystals are integrals of products. -/
theorem crystalMap_eq {m n : ℕ} {f : pointTuples X m ⟶ pointTuples X n}
    {L : 𝒱 × (Fin m → 𝒲)} {L' : 𝒱 × (Fin n → 𝒲)} (φ : (wordValues x V E m).obj L ⟶
      (colourPullback (prod.map (𝟙 (localSystems X B)) f)).obj ((wordValues x V E n).obj L'))
    {C : sheafColours (pointTuples X m)} {P : sheafColours (pointTuples X n)}
    (g : C ⟶ (colourPullback f).obj P) : SatakeTheory.MainEquivalence.crystalMap φ g =
      integralMap f (arrowMul (colourPullback (prod.map (𝟙 _) f)) φ (pullCrystals _ g)) := by
  refine (map_comp_wordMap (𝟙 L) φ g).trans ?_
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

/-- Maps of words without a map of the tuples. -/
theorem map_eq_crystalMap {n : ℕ} {L L' : 𝒱 × (Fin n → 𝒲)} (a : L ⟶ L')
    {C P : sheafColours (pointTuples X n)} (g : C ⟶ P) : (labelWords x V E n).map (Prod.mkHom a g) =
      SatakeTheory.MainEquivalence.crystalMap (f := 𝟙 _)
        ((wordValues x V E n).map a ≫ eqToHom (colourPullback_obj_of_id (prodMap_eq_id rfl) _).symm)
          (g ≫ eqToHom (colourPullback_obj_of_id rfl P).symm) := by
  refine ((integralMap_of_id rfl _).symm.trans (congrArg (integralMap (𝟙 _)) (Eq.symm ?_))).trans
    (crystalMap_eq _ _).symm
  obtain ⟨e, _, he⟩ := exists_colourPullback_iso_id
    (prodMap_eq_id (Y := localSystems X B) (f := 𝟙 (pointTuples X n)) rfl)
  have h := arrowMul_comp_app (F := 𝟭 _) (X := (wordValues x V E n).obj L')
    (Y := (colourPullback (prod.snd _ _)).obj P) e.hom (a := (wordValues x V E n).map a)
      (b := (colourPullback (prod.snd _ _)).map g)
  rw [he, he, he] at h
  refine Eq.trans (congrArg (arrowMul _ _) ?_) (h.trans (congrArg (· ≫ _) (Category.comp_id _)))
  rw [pullCrystals, CategoryTheory.Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans]

end Words

variable {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]

namespace LabelWord

/-- The map between the tuples of points. -/
def Hom.tuples {a b : LabelWord x 𝒱} : a.Hom b → (pointTuples X a.length ⟶ pointTuples X b.length)
  | .map _ => 𝟙 _
  | .exchange (s := s) .. => s
  | .move (f := f) .. => f
  | .join (f := f) .. => f

/-- The map of crystals. -/
def Hom.crystals {a b : LabelWord x 𝒱} :
    (i : a.Hom b) → (a.crystal ⟶ (colourPullback i.tuples).obj b.crystal)
  | .map f => f.2 ≫ eqToHom (colourPullback_obj_of_id rfl _).symm
  | .exchange _ _ _ _ p => p
  | .move _ _ _ _ p => p
  | .join _ _ _ _ _ p => p

variable {B : Prestack k} (V : 𝒱 ⥤ sheafColours B)

/-- The values of a word in its labels. -/
abbrev values (a : LabelWord x 𝒱) :
    sheafColours (prod (localSystems X B) (pointTuples X a.length)) :=
  (wordValues x V (𝟭 𝒱) a.length).obj a.labels

variable [V.Monoidal]

/-- The map of values in labels. -/
def Hom.values {a b : LabelWord x 𝒱} : (i : a.Hom b) → (a.values V ⟶
    (colourPullback (prod.map (𝟙 (localSystems X B)) i.tuples)).obj (b.values V))
  | .map f => (wordValues x V (𝟭 𝒱) _).map f.1 ≫
      eqToHom (colourPullback_obj_of_id (prodMap_eq_id rfl) _).symm
  | .exchange i hs U W _ => exchangeValues x V (𝟭 𝒱) i hs U W
  | .move h₀ hf u W _ =>
      (wordValues x V (𝟭 𝒱) _).map (Prod.mkHom u (𝟙 W)) ≫ moveValues V (𝟭 𝒱) h₀ hf _ _ W
  | .join h₀ hf U W₀ W _ => joinValues x V (𝟭 𝒱) h₀ hf U W₀ W

/-- **The map of the sheaves of words** is made of its parts. -/
theorem Hom.value_eq [IsProper X.hom] {a b : LabelWord x 𝒱} (i : a.Hom b) :
    i.value (V := V) = SatakeTheory.MainEquivalence.crystalMap (i.values V) i.crystals := by
  cases i with
  | map f => exact map_eq_crystalMap f.1 f.2
  | exchange i hs U W p => rfl
  | move h₀ hf u W p =>
    exact (map_comp_wordMap (E := 𝟭 𝒱) (Prod.mkHom u (𝟙 W)) (moveValues V _ h₀ hf _ _ W) p).trans
      (crystalMap_eq _ p).symm
  | join h₀ hf U W₀ W p => rfl

end LabelWord

end MainEquivalence

end
