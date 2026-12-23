import Canon.Lemmas.MainEquivalence.Families.Proofs.ReadLabels
import Canon.Lemmas.MainEquivalence.Local.Proofs.BaseCrystals
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelColours
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ProductsOfIntegrals
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordParts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordValues

/-!
# Values of words at a point

Let the labels of words have values on spaces with points of a curve, where the first label stands
for a fixed point `x`.  If the spaces are the products of a prestack `G` with the tuples of points,
then the restrictions to the tuples that begin with `x` are values of words on `G`.

## Main definitions and results

* `SatakeTheory.MainEquivalence.prependPoint`: the tuples that begin with a fixed point.
* `SatakeTheory.MainEquivalence.PointedSpaces.Splitting`: spaces that are products.
* `SatakeTheory.MainEquivalence.PointedSpaces.Splitting.wordValues`: the values of words.
* `SatakeTheory.MainEquivalence.BundleRead.sheafTrans`: natural maps of modules as maps of sheaves.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral SatakeTheory.CoarseFunctor InfinityCat MonoidalCategory
open MainEquivalence (LabelWord colourPullback_obj_of_id prodMap_eq_id)
open SatakeTheory.Tori (entryPoint)

namespace SatakeTheory.MainEquivalence

section Functors

variable {P P' S S' : Type*} [Category* P] [Category* P'] [Category* S] [Category* S'] {A : S ⥤ P}
  {R : S' ⥤ S} {A' : S' ⥤ P'} {F : P' ⥤ P} (h : A' ⋙ F = R ⋙ A)

include h

/-- Equal composites have equal values. -/
theorem obj_obj_eq (M : S') : F.obj (A'.obj M) = A.obj (R.obj M) :=
  Functor.congr_obj h M

/-- Natural maps after a change of functors. -/
private theorem eqToHom_comp_map_naturality {𝒞 : Type*} [Category* 𝒞] {K : 𝒞 ⥤ S'} {K' : 𝒞 ⥤ S}
    (g : K ⋙ R ⟶ K') {T T' : 𝒞} (f : T ⟶ T') :
    F.map (A'.map (K.map f)) ≫ eqToHom (obj_obj_eq h (K.obj T')) ≫ A.map (g.app T') =
      (eqToHom (obj_obj_eq h (K.obj T)) ≫ A.map (g.app T)) ≫ A.map (K'.map f) := by
  have h₁ := Functor.congr_hom h (K.map f)
  simp only [Functor.comp_map] at h₁
  have h₂ := g.naturality f
  simp only [Functor.comp_map] at h₂
  rw [Category.assoc, ← Functor.map_comp, ← h₂, h₁]
  simp

end Functors

section Tuples

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Maps to tuples of points are equal if their entries are. -/
theorem hom_ext_entryPoint {Y : Prestack k} {n : ℕ} {f g : Y ⟶ pointTuples X (n + 1)}
    (h : ∀ j, f ≫ entryPoint X ⟨j⟩ = g ≫ entryPoint X ⟨j⟩) : f = g :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (tuplesDeRham_hom_ext fun j => congrArg Hom.points (h j.down)))

/-- A fixed point before a tuple of points. -/
theorem exists_prependPoint (x : point k ⟶ schemeDeRham X) (n : ℕ) :
    ∃ f : pointTuples X n ⟶ pointTuples X (n + 1), f ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x ∧
      (∀ j : Fin n, f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) ∧
        f ≫ tuplesDiagonal X (fun j => ⟨j.down.succ⟩) = 𝟙 _ := by
  have : IsIso (point k).proj := inferInstanceAs (IsIso (𝟙 _))
  have sq : IsPullback (Hom.points (toPoint (pointTuples X (n + 1)))) (Hom.points (𝟙 _))
      (point k).proj (pointTuples X (n + 1)).proj :=
    have : IsIso (Hom.points (𝟙 (pointTuples X (n + 1)))) := inferInstanceAs (IsIso (𝟙 _))
    IsPullback.of_vert_isIso ⟨(Hom.points_proj _).trans (Category.id_comp _).symm⟩
  have h := isIso_prodLift_of_isPullback (isPullback_tuple_succ sq)
  rw [Category.id_comp, Category.id_comp] at h
  let φ (j : ULift.{u} (Fin n)) : ULift.{u} (Fin (n + 1)) := ⟨j.down.succ⟩
  let L := prod.lift (prod.lift (toPoint (pointTuples X (n + 1))) (entryPoint X ⟨0⟩))
    (tuplesDiagonal X φ)
  have h₀ : L ≫ prod.fst _ _ ≫ prod.snd _ _ = entryPoint X ⟨0⟩ := by
    rw [← Category.assoc, prod.lift_fst, prod.lift_snd]
  have h₁ (j : Fin n) : L ≫ prod.snd _ _ ≫ entryPoint X ⟨j⟩ = entryPoint X ⟨j.succ⟩ := by
    rw [← Category.assoc, prod.lift_snd, tuplesDiagonal_comp_entryPoint]
  refine ⟨prod.lift (prod.lift (toPoint _) (toPoint _ ≫ x)) (𝟙 _) ≫ inv L, ?_, fun j => ?_, ?_⟩
  · rw [← h₀, Category.assoc, IsIso.inv_hom_id_assoc, ← Category.assoc, prod.lift_fst,
      prod.lift_snd]
  · rw [← h₁, Category.assoc, IsIso.inv_hom_id_assoc, ← Category.assoc, prod.lift_snd,
      Category.id_comp]
  · rw [Category.assoc, (IsIso.inv_comp_eq _).2 (prod.lift_snd _ _).symm, prod.lift_snd]

/-- **The tuples that begin with a fixed point.** -/
def prependPoint (x : point k ⟶ schemeDeRham X) (n : ℕ) : pointTuples X n ⟶ pointTuples X (n + 1) :=
  (exists_prependPoint x n).choose

theorem prependPoint_zero (x : point k ⟶ schemeDeRham X) (n : ℕ) :
    prependPoint x n ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x :=
  (exists_prependPoint x n).choose_spec.1

theorem prependPoint_succ (x : point k ⟶ schemeDeRham X) {n : ℕ} (j : Fin n) :
    prependPoint x n ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩ :=
  (exists_prependPoint x n).choose_spec.2.1 j

theorem prependPoint_tail (x : point k ⟶ schemeDeRham X) (n : ℕ) :
    prependPoint x n ≫ tuplesDiagonal X (fun j => ⟨j.down.succ⟩) = 𝟙 _ :=
  (exists_prependPoint x n).choose_spec.2.2

variable {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  [CharZero k]

/-- The points of a tuple under a map of words. -/
theorem tuples_entryPoint {a b : LabelWord x 𝒱} (i : a.Hom b) (j : Fin b.length) :
    i.tuples ≫ entryPoint X ⟨j⟩ = prependPoint x a.length ≫ entryPoint X ⟨i.labelMap j.succ⟩ := by
  cases i with
  | map f => exact (Category.id_comp _).trans (prependPoint_succ x j).symm
  | exchange i hs U W p => exact (hs j).trans (prependPoint_succ x _).symm
  | move h₀ hf u W p =>
    exact j.cases (h₀.trans (prependPoint_zero x _).symm) fun j =>
      (hf j).trans (prependPoint_succ x j).symm
  | join h₀ hf U W₀ W p =>
    exact j.cases (h₀.trans (prependPoint_succ x 0).symm) fun j =>
      (hf j).trans (prependPoint_succ x j).symm

/-- Tuples under a map of words, with the fixed point. -/
theorem tuples_prependPoint {a b : LabelWord x 𝒱} (i : a.Hom b) :
    i.tuples ≫ prependPoint x b.length =
      prependPoint x a.length ≫ tuplesDiagonal X fun j => ⟨i.labelMap j.down⟩ := by
  refine hom_ext_entryPoint fun j => ?_
  rw [Category.assoc, Category.assoc, tuplesDiagonal_comp_entryPoint]
  refine j.cases ?_ fun j => ?_
  · rw [show i.labelMap 0 = 0 from rfl, prependPoint_zero, prependPoint_zero, ← Category.assoc]
    exact congrArg (· ≫ x) (toPoint_ext _ _)
  · rw [prependPoint_succ]
    exact tuples_entryPoint i j

end Tuples

namespace PointedSpaces

section

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} (S : PointedSpaces X)
  (G : Prestack k)

/-- The spaces with points are the products of `G` with the tuples of points. -/
structure Splitting where
  /-- The projection to `G`. -/
  base (n : ℕ) : S.space n ⟶ G
  relabel_base {m n : ℕ} (q : Fin m → Fin n) : S.relabel q ≫ base m = base n
  isIso_lift (n : ℕ) : IsIso (prod.lift (base n) (S.tuple n))

variable {S G} (s : S.Splitting G)

attribute [local instance] Splitting.isIso_lift

/-- The product of `G` with the tuples of points as a space with points. -/
def Splitting.ofProd (n : ℕ) : prod G (pointTuples X n) ⟶ S.space n :=
  inv (prod.lift (s.base n) (S.tuple n))

theorem Splitting.map_ofProd {m n : ℕ} (q : Fin m → Fin n) :
    prod.map (𝟙 G) (tuplesDiagonal X fun j => ⟨q j.down⟩) ≫ s.ofProd m =
      s.ofProd n ≫ S.relabel q := by
  rw [ofProd, ofProd, IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
  refine prod.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst,
      prod.lift_fst, s.relabel_base]
  · rw [Category.assoc, Category.assoc, prod.map_snd, prod.lift_snd, ← Category.assoc,
      prod.lift_snd, S.relabel_tuple]

/-- The product of `G` with the tuples of points, at the tuples that begin with `x`. -/
def Splitting.atPoint (x : point k ⟶ schemeDeRham X) (n : ℕ) :
    prod G (pointTuples X n) ⟶ S.space (n + 1) :=
  prod.map (𝟙 G) (prependPoint x n) ≫ s.ofProd (n + 1)

end

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {S : PointedSpaces X} {G : Prestack k} (s : S.Splitting G) {x : point k ⟶ schemeDeRham X}
  {𝒱 𝒞 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] [Category* 𝒞]

namespace Splitting

theorem tuples_atPoint {a b : LabelWord x 𝒱} (i : a.Hom b) :
    prod.map (𝟙 G) i.tuples ≫ s.atPoint x b.length =
      s.atPoint x a.length ≫ S.relabel i.labelMap := by
  rw [atPoint, atPoint, Category.assoc, ← s.map_ofProd, ← Category.assoc, ← Category.assoc,
    prod.map_map, prod.map_map, tuples_prependPoint]

theorem colourPullback_atPoint {a b : LabelWord x 𝒱} (i : a.Hom b) :
    colourPullback (s.atPoint x b.length) ⋙ colourPullback (prod.map (𝟙 G) i.tuples) =
      colourPullback (S.relabel i.labelMap) ⋙ colourPullback (s.atPoint x a.length) :=
  (colourPullback_of_comp (s.tuples_atPoint i)).trans (colourPullback_of_comp rfl).symm

theorem colourPullback_atPoint_id (n : ℕ) : colourPullback (s.atPoint x n) ⋙
    colourPullback (prod.map (𝟙 G) (𝟙 (pointTuples X n))) =
      𝟭 _ ⋙ colourPullback (s.atPoint x n) :=
  (colourPullback_of_comp ((congrArg (· ≫ s.atPoint x n) (prodMap_eq_id rfl)).trans
    (Category.id_comp _))).trans (Functor.id_comp _).symm

/-- **The values of words**, from values at `n + 1` points for words with `n` moving labels. -/
def wordValues {V : 𝒱} {W' : 𝒞 ⥤ 𝒞}
    (K : ∀ a : LabelWord x 𝒱, 𝒞 ⥤ sheafColours (S.space (a.length + 1)))
    (g : ∀ {a b : LabelWord x 𝒱} (i : a.Hom b), K b ⋙ colourPullback (S.relabel i.labelMap) ⟶ K a)
    (t : ∀ a : LabelWord x 𝒱, K ((LabelWord.mul V).obj a) ⟶ W' ⋙ K a) :
    WordValues (LabelWord x 𝒱) (LabelWord.mul V).obj W' G where
  tuples a := pointTuples X a.length
  crystal a := a.crystal
  value a := K a ⋙ colourPullback (s.atPoint x a.length)
  tuplesMap i := LabelWord.Hom.tuples i
  crystalMap i := LabelWord.Hom.crystals i
  valueMap {a b} i :=
    { app T := eqToHom (obj_obj_eq (s.colourPullback_atPoint i) ((K b).obj T)) ≫
        (colourPullback (s.atPoint x a.length)).map ((g i).app T)
      naturality _ _ := eqToHom_comp_map_naturality (s.colourPullback_atPoint i) (g i) }
  stepMap a := 𝟙 (pointTuples X a.length)
  stepCrystal a := eqToHom (colourPullback_obj_of_id rfl a.crystal).symm
  stepValue a :=
    { app T := eqToHom (obj_obj_eq (s.colourPullback_atPoint_id a.length)
          ((K ((LabelWord.mul V).obj a)).obj T)) ≫
        (colourPullback (s.atPoint x a.length)).map ((t a).app T)
      naturality _ _ := eqToHom_comp_map_naturality (s.colourPullback_atPoint_id a.length) (t a) }

end Splitting

end PointedSpaces

namespace BundleRead

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {G : PointedSpaces X} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}}
  {ℰ ℳ : ℕ → Type*} [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)]
  {I : ∀ n, ℳ n ⥤ sheafColours (G.space n)} {T : BundleRead G P Z I} {m n : ℕ} {φ : Fin m → Fin n}

/-- Squares of maps of modules are squares of maps of sheaves. -/
theorem sheafHom_square {M M' : ℳ m} {N N' : ℳ n} {f : (T.module m).obj M ⟶ (T.module n).obj N}
    {f' : (T.module m).obj M' ⟶ (T.module n).obj N'}
    (hf : P.IsHomLift (CommonSlots.changeLabels φ).1 f)
    (hf' : P.IsHomLift (CommonSlots.changeLabels φ).1 f') {r : M ⟶ M'} {s : N ⟶ N'}
    (w : f ≫ (T.module n).map s = (T.module m).map r ≫ f') :
    sheafHom hf ≫ (I n).map s = (G.pullSheaves φ).map ((I m).map r) ≫ sheafHom hf' := by
  have h := T.isHomLift_module r
  have hg : P.IsHomLift (CommonSlots.changeLabels φ).1 ((T.module m).map r ≫ f') :=
    h.comp_of_eq hf' (Category.id_comp _)
  have e {g : (T.module m).obj M ⟶ (T.module n).obj N'}
      (hg : P.IsHomLift (CommonSlots.changeLabels φ).1 g) {M₁ N₁}
      {f₁ : (T.module m).obj M₁ ⟶ (T.module n).obj N₁}
      (h₁ : P.IsHomLift (CommonSlots.changeLabels φ).1 f₁) {r₁ : M ⟶ M₁} {s₁ : N₁ ⟶ N'}
      (e : g = (T.module m).map r₁ ≫ f₁ ≫ (T.module n).map s₁) :
      sheafHom hg = (G.pullSheaves φ).map ((I m).map r₁) ≫ sheafHom h₁ ≫ (I n).map s₁ := by
    subst e
    exact sheafHom_map_comp_map h₁ r₁ s₁ hg
  have h₁ := e hg hf (r₁ := 𝟙 M) (s₁ := s) (by simp [w])
  have h₂ := e hg hf' (r₁ := r) (s₁ := 𝟙 N') (by simp)
  simpa using h₁.symm.trans h₂

variable {𝒞 : Type*} [Category* 𝒞] {H : 𝒞 ⥤ ℳ m} {H' : 𝒞 ⥤ ℳ n}

/-- **Natural maps of modules** over a map of labels are natural maps of sheaves. -/
def sheafTrans {h : H ⋙ T.module m ⟶ H' ⋙ T.module n}
    (hh : ∀ A, P.IsHomLift (CommonSlots.changeLabels φ).1 (h.app A)) :
    (H ⋙ I m) ⋙ G.pullSheaves φ ⟶ H' ⋙ I n where
  app A := sheafHom (hh A)
  naturality A A' f := (sheafHom_square (hh A) (hh A') (h.naturality f).symm).symm

end BundleRead

end SatakeTheory.MainEquivalence
