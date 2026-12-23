import Canon.CategoryTheory.StableSystem
import Mathlib.Data.Nat.Init

/-!
# Functors on stable systems

Functors on properties of the objects of the levels, with natural isomorphisms for the objects of
one level and their images in the next, give a functor on the stable systems whose members have the
properties from some level on.

## Main definitions and results

* `SatakeTheory.OneLabel.LevelFunctors`: the functors and the isomorphisms, with
  `SatakeTheory.OneLabel.LevelFunctors.ofIso`.
* `SatakeTheory.OneLabel.LevelFunctors.onSystems`: the functor on stable systems.
-/

noncomputable section

universe w v u v' u'

open CategoryTheory StableSystem

namespace SatakeTheory.OneLabel

variable (R : Type w) [CommRing R] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] (F : ∀ n, C n ⥤ C (n + 1))
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R] (P : ∀ n, ObjectProperty (C n))
  (𝒟 : Type u') [Category.{v'} 𝒟]

/-- Functors on the levels that agree on objects with one image. -/
structure LevelFunctors where
  /-- The functors. -/
  functor (n : ℕ) : (P n).FullSubcategory ⥤ 𝒟
  /-- The isomorphisms. -/
  iso (n : ℕ) {M : (P n).FullSubcategory} {M' : (P (n + 1)).FullSubcategory}
    (e : (F n).obj M.obj ≅ M'.obj) : (functor n).obj M ≅ (functor (n + 1)).obj M'
  iso_natural (n : ℕ) {M N : (P n).FullSubcategory} {M' N' : (P (n + 1)).FullSubcategory}
    (e : (F n).obj M.obj ≅ M'.obj) (e' : (F n).obj N.obj ≅ N'.obj) (f : M ⟶ N) (f' : M' ⟶ N')
    (h : (F n).map f.hom ≫ e'.hom = e.hom ≫ f'.hom) :
    (functor n).map f ≫ (iso n e').hom = (iso n e).hom ≫ (functor (n + 1)).map f'

section

variable {F P 𝒟} (hP : ∀ n M, P n M → P (n + 1) ((F n).obj M))

/-- The functor from one level to the next on the objects with the properties. -/
abbrev nextLevel (n : ℕ) : (P n).FullSubcategory ⥤ (P (n + 1)).FullSubcategory :=
  (P (n + 1)).lift ((P n).ι ⋙ F n) fun M => hP n M.obj M.property

/-- Functors on the levels with natural isomorphisms. -/
def LevelFunctors.ofIso (E : ∀ n, (P n).FullSubcategory ⥤ 𝒟)
    (κ : ∀ n, E n ≅ nextLevel hP n ⋙ E (n + 1)) : LevelFunctors F P 𝒟 where
  functor := E
  iso n {M M'} e := (κ n).app M ≪≫ (E (n + 1)).mapIso
    ((P (n + 1)).isoMk (X := (nextLevel hP n).obj M) (Y := M') e)
  iso_natural n {M N M' N'} e e' f f' h := by
    refine ((κ n).hom.naturality_assoc f _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg ((κ n).hom.app M ≫ ·) ?_
    refine ((E (n + 1)).map_comp _ _).symm.trans (Eq.trans ?_ ((E (n + 1)).map_comp _ _))
    exact congrArg (E (n + 1)).map ((P (n + 1)).hom_ext h)

end

/-- The systems whose members have the properties from some level on. -/
def eventually : ObjectProperty (StableSystemCat R F) := fun A =>
  ∃ m, ∀ n, m ≤ n → P n (StableSystem.obj A n)

namespace LevelFunctors

variable {R F P 𝒟} (E : LevelFunctors F P 𝒟)

/-- A level from which a system is stable and its members have the properties. -/
def start (A : (eventually R F P).FullSubcategory) : ℕ :=
  max (StableSystem.start A.obj) A.property.choose

theorem mem {A : (eventually R F P).FullSubcategory} {n : ℕ} (h : start A ≤ n) :
    P n (StableSystem.obj A.obj n) :=
  A.property.choose_spec n ((le_max_right _ _).trans h)

theorem start_le {A : (eventually R F P).FullSubcategory} {n : ℕ} (h : start A ≤ n) :
    StableSystem.start A.obj ≤ n :=
  (le_max_left _ _).trans h

/-- The value at a member. -/
abbrev value (A : (eventually R F P).FullSubcategory) (n : ℕ) (h : start A ≤ n) : 𝒟 :=
  (E.functor n).obj ⟨_, mem h⟩

/-- The first value and the others. -/
def compare (A : (eventually R F P).FullSubcategory) (n : ℕ) (h : start A ≤ n) :
    E.value A (start A) le_rfl ≅ E.value A n h :=
  Nat.leRec (motive := fun n h => E.value A (start A) le_rfl ≅ E.value A n h) (Iso.refl _)
    (fun n h φ => φ ≪≫ E.iso n (StableSystem.iso A.obj n (start_le h))) h

theorem compare_succ (A : (eventually R F P).FullSubcategory) (n : ℕ) (h : start A ≤ n) :
    E.compare A (n + 1) (h.trans n.le_succ) =
      E.compare A n h ≪≫ E.iso n (StableSystem.iso A.obj n (start_le h)) :=
  Nat.leRec_succ _ _ h

variable {A B D : (eventually R F P).FullSubcategory}

/-- The map between the first values given by a member of a family. -/
def mapAt (f : compatibleFamilies R A.obj B.obj) (n : ℕ) (hA : start A ≤ n) (hB : start B ≤ n) :
    E.value A (start A) le_rfl ⟶ E.value B (start B) le_rfl :=
  (E.compare A n hA).hom ≫ (E.functor n).map (ObjectProperty.homMk (f.1 n)) ≫
    (E.compare B n hB).inv

theorem exists_mapAt_eq (f : compatibleFamilies R A.obj B.obj) :
    ∃ g, ∃ m, ∀ n (hA : start A ≤ n) (hB : start B ≤ n), m ≤ n → E.mapAt f n hA hB = g := by
  obtain ⟨m, hm⟩ := f.2
  let l := max m (max (start A) (start B))
  have hlA : start A ≤ l := (le_max_left _ _).trans (le_max_right _ _)
  have hlB : start B ≤ l := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨E.mapAt f l hlA hlB, l, fun n hA hB h => ?_⟩
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [← ih (hlA.trans hn) (hlB.trans hn), mapAt, mapAt, E.compare_succ A n (hlA.trans hn),
      E.compare_succ B n (hlB.trans hn)]
    have h := E.iso_natural n (M := ⟨_, mem (hlA.trans hn)⟩) (N := ⟨_, mem (hlB.trans hn)⟩)
      (M' := ⟨_, mem hA⟩) (N' := ⟨_, mem hB⟩) (StableSystem.iso A.obj n (start_le (hlA.trans hn)))
      (StableSystem.iso B.obj n (start_le (hlB.trans hn))) (ObjectProperty.homMk (f.1 n))
      (ObjectProperty.homMk (f.1 (n + 1)))
      (hm n ((le_max_left _ _).trans hn) _ _)
    simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc]
    rw [← reassoc_of% h, Iso.hom_inv_id_assoc]

theorem existsUnique_map (f : A ⟶ B) :
    ∃! g : E.value A (start A) le_rfl ⟶ E.value B (start B) le_rfl,
      ∀ fs : compatibleFamilies R A.obj B.obj, Hom.mk fs = f.hom →
        ∃ m, ∀ n (hA : start A ≤ n) (hB : start B ≤ n), m ≤ n → E.mapAt fs n hA hB = g := by
  obtain ⟨fs, hfs⟩ := Hom.mk_surjective f.hom
  obtain ⟨g, m, hm⟩ := E.exists_mapAt_eq fs
  refine ⟨g, fun gs hgs => ?_, fun g' hg' => ?_⟩
  · obtain ⟨m', hm'⟩ := Hom.mk_eq_mk.1 (hgs.trans hfs.symm)
    refine ⟨max m m', fun n hA hB hn => ?_⟩
    rw [← hm n hA hB ((le_max_left _ _).trans hn), mapAt, mapAt,
      hm' n ((le_max_right _ _).trans hn)]
  · obtain ⟨m', hm'⟩ := hg' fs hfs
    let n := max (max m m') (max (start A) (start B))
    have hA : start A ≤ n := (le_max_left _ _).trans (le_max_right _ _)
    have hB : start B ≤ n := (le_max_right _ _).trans (le_max_right _ _)
    rw [← hm n hA hB ((le_max_left _ _).trans (le_max_left _ _)),
      ← hm' n hA hB ((le_max_right _ _).trans (le_max_left _ _))]

/-- **The functor on stable systems.** -/
def onSystems : (eventually R F P).FullSubcategory ⥤ 𝒟 where
  obj A := E.value A (start A) le_rfl
  map f := (E.existsUnique_map f).choose
  map_id A := by
    refine (E.existsUnique_map (𝟙 A)).unique (E.existsUnique_map (𝟙 A)).choose_spec.1
      fun fs hfs => ?_
    obtain ⟨m, hm⟩ := Hom.mk_eq_mk.1 hfs
    refine ⟨m, fun n hA _ hn => ?_⟩
    rw [mapAt, hm n hn]
    exact (congrArg (_ ≫ · ≫ _) ((E.functor n).map_id _)).trans ((congrArg (_ ≫ ·)
      (Category.id_comp _)).trans (E.compare A n hA).hom_inv_id)
  map_comp {A B D} f g := by
    refine (E.existsUnique_map (f ≫ g)).unique (E.existsUnique_map (f ≫ g)).choose_spec.1
      fun hs hhs => ?_
    obtain ⟨fs, hfs⟩ := Hom.mk_surjective f.hom
    obtain ⟨gs, hgs⟩ := Hom.mk_surjective g.hom
    obtain ⟨mf, hf⟩ := (E.existsUnique_map f).choose_spec.1 fs hfs
    obtain ⟨mg, hg⟩ := (E.existsUnique_map g).choose_spec.1 gs hgs
    have e : Hom.mk hs = Hom.mk (compFamily fs gs) :=
      hhs.trans (congrArg₂ Hom.comp hfs hgs).symm
    obtain ⟨m, hm⟩ := Hom.mk_eq_mk.1 e
    refine ⟨max (max mf mg) (max m (start B)), fun n hA hD hn => ?_⟩
    have hB : start B ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    rw [← hf n hA hB (((le_max_left _ _).trans (le_max_left _ _)).trans hn),
      ← hg n hB hD (((le_max_right _ _).trans (le_max_left _ _)).trans hn), mapAt, mapAt, mapAt,
      hm n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc]
    rfl

/-- The functor on a map and its members. -/
theorem onSystems_map_comp {f : A ⟶ B} {fs : compatibleFamilies R A.obj B.obj}
    (hf : Hom.mk fs = f.hom) : ∃ m, ∀ n (hA : start A ≤ n) (hB : start B ≤ n), m ≤ n →
      E.onSystems.map f ≫ (E.compare B n hB).hom =
        (E.compare A n hA).hom ≫ (E.functor n).map (ObjectProperty.homMk (fs.1 n)) := by
  obtain ⟨m, hm⟩ := (E.existsUnique_map f).choose_spec.1 fs hf
  refine ⟨m, fun n hA hB hn => ?_⟩
  refine (congrArg (· ≫ (E.compare B n hB).hom) (hm n hA hB hn).symm).trans ?_
  rw [mapAt, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end LevelFunctors

end SatakeTheory.OneLabel

end
