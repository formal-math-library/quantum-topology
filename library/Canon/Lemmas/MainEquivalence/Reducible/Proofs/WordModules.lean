import Canon.Lemmas.MainEquivalence.Hecke.Proofs.WordSteps
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PointWords

/-!
# Values of words as modules with labels

Let the modules with labels of a category be read as sheaves on spaces with points.  If the values
of the colours of words are such modules, naturally in the words, then their sheaves are values of
words.

## Main definitions and results

* `SatakeTheory.MainEquivalence.BundleRead.WordModules`: values of words as modules.
* `SatakeTheory.MainEquivalence.BundleRead.WordModules.values`: as sheaves.
* `SatakeTheory.MainEquivalence.BundleRead.exists_wordModules`: they exist.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral SatakeTheory.CoarseFunctor InfinityCat MonoidalCategory
open DerivedGeometry hiding moduleObject
open MainEquivalence (LabelWord)
open MainEquivalence.LabelWord (labelSets atWord)
open LanglandsStatement.HeckeActionOperad (moduleObject)

namespace SatakeTheory.MainEquivalence.BundleRead

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {S : PointedSpaces X} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}}
  {ℰ ℳ : ℕ → Type*} [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)]
  {I : ∀ n, ℳ n ⥤ sheafColours (S.space n)} (T : BundleRead S P Z I) {𝒞 : Type*} [Category* 𝒞]

instance faithful_module (n : ℕ) : (T.module n).Faithful where
  map_injective {_ _ _ g} h := (T.existsUnique (T.isHomLift_module g)).unique h rfl

/-- Functors to the objects over a module are functors to the modules. -/
theorem exists_functor {n : ℕ} {M : 𝒞 ⥤ 𝒴}
    (hM : ∀ {A B : 𝒞} (f : A ⟶ B), P.IsHomLift (𝟙 (moduleObject.{u + 1} n)) (M.map f)) :
    ∃ (H : 𝒞 ⥤ ℳ n) (e : H ⋙ T.module n ≅ M), ∀ A,
      P.IsHomLift (𝟙 (moduleObject.{u + 1} n)) (e.hom.app A) := by
  choose H e he using fun A : 𝒞 => T.exists_iso (n := n) (T := M.obj A)
    (@IsHomLift.domain_eq _ _ _ _ P _ _ _ _ _ _ (hM (𝟙 A)))
  have hi (A : 𝒞) : P.IsHomLift (𝟙 (moduleObject.{u + 1} n)) (e A).inv :=
    have := he A
    IsHomLift.lift_id_inv P _ (e A)
  have hf {A B : 𝒞} (f : A ⟶ B) : P.IsHomLift (𝟙 (moduleObject.{u + 1} n))
      ((e A).inv ≫ M.map f ≫ (e B).hom) :=
    (hi A).comp_of_eq ((hM f).comp_of_eq (he B) (Category.id_comp _)) (Category.id_comp _)
  choose m hm using fun {A B : 𝒞} (f : A ⟶ B) => (T.existsUnique (hf f)).exists
  let F : 𝒞 ⥤ ℳ n :=
    { obj := H
      map := m
      map_id := fun A => (T.module n).map_injective (by simp [hm])
      map_comp := fun f g => (T.module n).map_injective (by simp [hm]) }
  exact ⟨F, NatIso.ofComponents (fun A => (e A).symm) fun f => by simp [F, hm], hi⟩

variable {x : Prestack.point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]

/-- **Values of words as modules**: a word with `n` moving labels has modules with `n + 1` labels as
values, and a further factor `V` of its first label acts first. -/
structure WordModules (x : Prestack.point k ⟶ schemeDeRham X) (V : 𝒱) (W' : 𝒞 ⥤ 𝒞) where
  /-- The value of a word. -/
  obj (a : LabelWord x 𝒱) : 𝒞 ⥤ ℳ (a.length + 1)
  /-- The map of a map of words. -/
  map {a b : LabelWord x 𝒱} (i : a.Hom b) :
    obj b ⋙ T.module (b.length + 1) ⟶ obj a ⋙ T.module (a.length + 1)
  isHomLift_map {a b : LabelWord x 𝒱} (i : a.Hom b) (A : 𝒞) :
    P.IsHomLift (CommonSlots.changeLabels i.labelMap).1 ((map i).app A)
  /-- The value of a word with a further factor. -/
  step (a : LabelWord x 𝒱) : obj ((LabelWord.mul V).obj a) ⟶ W' ⋙ obj a

variable {T} {V : 𝒱} {W' : 𝒞 ⥤ 𝒞}

/-- **The values as sheaves**, on a prestack whose products are the spaces with points. -/
def WordModules.values (D : T.WordModules x V W') {G : Prestack k} (s : S.Splitting G) :
    WordValues (LabelWord x 𝒱) (LabelWord.mul V).obj W' G :=
  s.wordValues (fun a => D.obj a ⋙ I (a.length + 1)) (fun i => sheafTrans (D.isHomLift_map i))
    fun a => Functor.whiskerRight (D.step a) (I (a.length + 1))

variable {N : (Paths (LabelWord x 𝒱))ᵒᵖ × 𝒞 ⥤ 𝒴}

/-- A map of words as a map of labels. -/
theorem labelSets_over_toPath {a b : LabelWord x 𝒱} (i : a.Hom b) :
    (labelSets 1 ⋙ NewLabels.over (PlainOperator.moduleObject.{u + 1} 1) ⋙
      LabelledOperator.relabel ⋙ PlainOperator.toHecke).map (Quiver.Hom.op
        (V := Paths (LabelWord x 𝒱)) (Quiver.Hom.toPath (V := LabelWord x 𝒱) i)) =
      (CommonSlots.changeLabels i.labelMap).1 := by
  rw [Functor.comp_map, LabelWord.labelSets_toPath]
  exact LanglandsTheory.hom_moduleObject_ext rfl (fun a => a.elim0) rfl fun a => a.elim0

variable (𝒞) in
/-- A map of words among all words. -/
def atWordMap {a b : LabelWord x 𝒱} (f : a.Hom b) : atWord 𝒞 b ⟶ atWord 𝒞 a where
  app A := Prod.mkHom (Quiver.Hom.op (V := Paths (LabelWord x 𝒱))
    (Quiver.Hom.toPath (V := LabelWord x 𝒱) f)) (𝟙 A)
  naturality _ _ g := Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.comp_id g).trans (Category.id_comp g).symm)

/-- **Values of words that are objects over modules are modules.** -/
theorem exists_wordModules (hN : ∀ {a b : (Paths (LabelWord x 𝒱))ᵒᵖ × 𝒞} (f : a ⟶ b),
      P.IsHomLift ((labelSets 1 ⋙ NewLabels.over (PlainOperator.moduleObject.{u + 1} 1) ⋙
        LabelledOperator.relabel ⋙ PlainOperator.toHecke).map f.1) (N.map f))
    (i : ∀ a : LabelWord x 𝒱, W' ⋙ atWord 𝒞 a ⋙ N ≅ atWord 𝒞 ((LabelWord.mul V).obj a) ⋙ N)
    (hi : ∀ (a : LabelWord x 𝒱) (A : 𝒞),
      P.IsHomLift (𝟙 (moduleObject.{u + 1} (a.length + 1))) ((i a).hom.app A)) :
    ∃ (D : T.WordModules x V W')
      (e : ∀ a, D.obj a ⋙ T.module (a.length + 1) ≅ atWord 𝒞 a ⋙ N),
      (∀ (a : LabelWord x 𝒱) (A : 𝒞),
        P.IsHomLift (𝟙 (moduleObject.{u + 1} (a.length + 1))) ((e a).hom.app A)) ∧
      (∀ {a b : LabelWord x 𝒱} (f : a.Hom b),
        D.map f ≫ (e a).hom = (e b).hom ≫ Functor.whiskerRight (atWordMap 𝒞 f) N) ∧
      ∀ (a : LabelWord x 𝒱) (A : 𝒞), (T.module (a.length + 1)).map ((D.step a).app A) =
        ((e ((LabelWord.mul V).obj a)).hom ≫ (i a).inv ≫
          Functor.whiskerLeft W' (e a).inv).app A := by
  have hM (a : LabelWord x 𝒱) {A B : 𝒞} (f : A ⟶ B) :
      P.IsHomLift (𝟙 (moduleObject.{u + 1} (a.length + 1))) ((atWord 𝒞 a ⋙ N).map f) :=
    (congrArg (P.IsHomLift · _) ((labelSets 1 ⋙ NewLabels.over (PlainOperator.moduleObject 1) ⋙
      LabelledOperator.relabel ⋙ PlainOperator.toHecke).map_id (op a))).mp
        (hN ((atWord 𝒞 a).map f))
  choose H e he using fun a : LabelWord x 𝒱 => T.exists_functor (hM a)
  have he' (a : LabelWord x 𝒱) (A : 𝒞) :
      P.IsHomLift (𝟙 (moduleObject.{u + 1} (a.length + 1))) ((e a).inv.app A) :=
    have : P.IsHomLift (𝟙 (moduleObject.{u + 1} (a.length + 1))) ((e a).app A).hom := he a A
    IsHomLift.lift_id_inv P _ ((e a).app A)
  have hm {a b : LabelWord x 𝒱} (f : a.Hom b) (A : 𝒞) :
      P.IsHomLift (CommonSlots.changeLabels f.labelMap).1
        (((e b).hom ≫ Functor.whiskerRight (atWordMap 𝒞 f) N ≫ (e a).inv).app A) := by
    have h : P.IsHomLift (CommonSlots.changeLabels f.labelMap).1
        ((Functor.whiskerRight (atWordMap 𝒞 f) N).app A) :=
      (congrArg (P.IsHomLift · _) (labelSets_over_toPath f)).mp (hN ((atWordMap 𝒞 f).app A))
    exact (he b A).comp_of_eq (h.comp_of_eq (he' a A) (Category.comp_id _)) (Category.id_comp _)
  have ht (a : LabelWord x 𝒱) (A : 𝒞) : P.IsHomLift (𝟙 (moduleObject.{u + 1} (a.length + 1)))
      (((e ((LabelWord.mul V).obj a)).hom ≫ (i a).inv ≫
        Functor.whiskerLeft W' (e a).inv).app A) := by
    have h : P.IsHomLift (𝟙 (moduleObject.{u + 1} (a.length + 1))) ((i a).app A).hom := hi a A
    have h' := IsHomLift.lift_id_inv P (moduleObject.{u + 1} (a.length + 1)) ((i a).app A)
    exact (he ((LabelWord.mul V).obj a) A).comp_of_eq
      (h'.comp_of_eq (he' a (W'.obj A)) (Category.id_comp _)) (Category.id_comp _)
  choose t ht using fun a A => (T.existsUnique (ht a A)).exists
  refine ⟨⟨H, fun f => (e _).hom ≫ Functor.whiskerRight (atWordMap 𝒞 f) N ≫ (e _).inv, hm,
    fun a => ⟨t a, fun A B f => (T.module (a.length + 1)).map_injective ?_⟩⟩, e, he,
      fun f => by simp, ht⟩
  exact ((T.module (a.length + 1)).map_comp _ _).trans ((congrArg (_ ≫ ·) (ht a B)).trans
    ((((e ((LabelWord.mul V).obj a)).hom ≫ (i a).inv ≫
      Functor.whiskerLeft W' (e a).inv).naturality f).trans ((congrArg (· ≫ _)
        (ht a A).symm).trans ((T.module (a.length + 1)).map_comp _ _).symm)))

end SatakeTheory.MainEquivalence.BundleRead
