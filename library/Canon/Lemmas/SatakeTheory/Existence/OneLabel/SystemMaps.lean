import Canon.Lemmas.CategoryTheory.StableSystem.ExtendHom
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.StableFunctor

/-!
# Maps of stable systems and their values

The functor on stable systems of functors on all levels takes the extension of a map of members to
the value of this map.  So it is bijective on maps, as seen by a functor, when the functors on the
levels are.

## Main results

* `SatakeTheory.OneLabel.LevelFunctors.nonempty_functor_obj_iso`: values at members.
* `SatakeTheory.OneLabel.LevelFunctors.onSystems_map_extend`: extensions of maps of members.
* `SatakeTheory.OneLabel.LevelFunctors.bijective_onSystems_map`: all maps.
-/

noncomputable section

universe w v v' v'' u u' u''

open CategoryTheory StableSystem

namespace SatakeTheory.OneLabel.LevelFunctors

variable {R : Type w} [CommRing R] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R] {P : ∀ n, ObjectProperty (C n)}
  {𝒟 : Type u'} [Category.{v'} 𝒟] (E : LevelFunctors F P 𝒟)
  {A B : (eventually R F P).FullSubcategory} {n : ℕ}

/-- **The value of a system** is that of its member at every level from which the system is stable
and its members have the properties. -/
theorem nonempty_functor_obj_iso (hA : StableSystem.start A.obj ≤ n)
    (h : ∀ m, n ≤ m → P m (StableSystem.obj A.obj m)) :
    Nonempty ((E.functor n).obj ⟨_, h n le_rfl⟩ ≅ E.onSystems.obj A) := by
  have key (m : ℕ) (hm : n ≤ m) :
      Nonempty ((E.functor n).obj ⟨_, h n le_rfl⟩ ≅ (E.functor m).obj ⟨_, h m hm⟩) := by
    induction m, hm using Nat.le_induction with
    | base => exact ⟨Iso.refl _⟩
    | succ m hm ih => exact ⟨ih.some ≪≫ E.iso m (StableSystem.iso A.obj m (hA.trans hm))⟩
  obtain ⟨e⟩ := key (max n (start A)) (le_max_left _ _)
  exact ⟨e ≪≫ (E.compare A _ (le_max_right _ _)).symm⟩

variable (hA : start A ≤ n) (hB : start B ≤ n)

/-- The map of systems that extends a map of members. -/
@[reducible] def extend (g : StableSystem.obj A.obj n ⟶ StableSystem.obj B.obj n) : A ⟶ B :=
  ObjectProperty.homMk (StableSystemCat.extendHom (start_le hA) (start_le hB) g)

/-- **Extensions of maps of members** have the values of these maps. -/
theorem onSystems_map_extend (g : StableSystem.obj A.obj n ⟶ StableSystem.obj B.obj n) :
    E.onSystems.map (extend hA hB g) ≫ (E.compare B n hB).hom =
      (E.compare A n hA).hom ≫
        (E.functor n).map (ObjectProperty.homMk g : (⟨_, mem hA⟩ : (P n).FullSubcategory) ⟶
          ⟨_, mem hB⟩) := by
  obtain ⟨fs, rfl, hfs⟩ :=
    StableSystemCat.exists_germ_extend (R := R) (start_le hA) (start_le hB) g
  have hmap (i : ℕ) (hi : n ≤ i) :
      E.mapAt fs i (hA.trans hi) (hB.trans hi) = E.mapAt fs n hA hB := by
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      rw [← ih, mapAt, mapAt, E.compare_succ A i (hA.trans hi), E.compare_succ B i (hB.trans hi)]
      have h := E.iso_natural i (M := ⟨_, mem (hA.trans hi)⟩) (N := ⟨_, mem (hB.trans hi)⟩)
        (M' := ⟨_, mem (hA.trans (hi.trans i.le_succ))⟩)
        (N' := ⟨_, mem (hB.trans (hi.trans i.le_succ))⟩)
        (StableSystem.iso A.obj i (start_le (hA.trans hi)))
        (StableSystem.iso B.obj i (start_le (hB.trans hi))) (ObjectProperty.homMk (fs.1 i))
        (ObjectProperty.homMk (fs.1 (i + 1))) (hfs i hi _ _)
      simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc]
      rw [← reassoc_of% h, Iso.hom_inv_id_assoc]
  obtain ⟨m, hm⟩ := (E.existsUnique_map (extend hA hB (fs.1 n))).choose_spec.1 fs
    (StableSystemCat.germ_eq_extendHom (start_le hA) (start_le hB) hfs)
  have h := (hm (max m n) (hA.trans (le_max_right _ _)) (hB.trans (le_max_right _ _))
    (le_max_left _ _)).symm.trans (hmap _ (le_max_right _ _))
  refine (congrArg (· ≫ (E.compare B n hB).hom) h).trans ?_
  rw [mapAt, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The functor on stable systems is bijective on maps**, as seen by a functor, when the functors
on high levels are. -/
theorem bijective_onSystems_map {𝒟' : Type u''} [Category.{v''} 𝒟'] (G : 𝒟 ⥤ 𝒟')
    (h : ∀ n, ∀ M M' : (P n).FullSubcategory,
      Function.Bijective fun f : M ⟶ M' => G.map ((E.functor n).map f)) :
    Function.Bijective fun f : A ⟶ B => G.map (E.onSystems.map f) := by
  have key {n : ℕ} (hA : start A ≤ n) (hB : start B ≤ n)
      (g : StableSystem.obj A.obj n ⟶ StableSystem.obj B.obj n) :
      G.map (E.onSystems.map (extend hA hB g)) ≫ G.map (E.compare B n hB).hom =
        G.map (E.compare A n hA).hom ≫ G.map ((E.functor n).map
          (ObjectProperty.homMk g : (⟨_, mem hA⟩ : (P n).FullSubcategory) ⟶ ⟨_, mem hB⟩)) :=
    (G.map_comp _ _).symm.trans ((congrArg G.map (E.onSystems_map_extend hA hB g)).trans
      (G.map_comp _ _))
  refine ⟨fun f f' hf => ?_, fun φ => ?_⟩
  · obtain ⟨m, hm⟩ := StableSystemCat.exists_eq_extendHom f.hom
    obtain ⟨m', hm'⟩ := StableSystemCat.exists_eq_extendHom f'.hom
    let n := max (max m m') (max (start A) (start B))
    have hA : start A ≤ n := (le_max_left _ _).trans (le_max_right _ _)
    have hB : start B ≤ n := (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨g, hg⟩ := hm n ((le_max_left _ _).trans (le_max_left _ _)) (start_le hA) (start_le hB)
    obtain ⟨g', hg'⟩ := hm' n ((le_max_right _ _).trans (le_max_left _ _)) (start_le hA)
      (start_le hB)
    obtain rfl : f = extend hA hB g := ObjectProperty.hom_ext _ hg
    obtain rfl : f' = extend hA hB g' := ObjectProperty.hom_ext _ hg'
    have h₁ := (key hA hB g).symm.trans ((congrArg (· ≫ _) hf).trans (key hA hB g'))
    exact congrArg (fun f => extend hA hB f.hom) ((h n _ _).1 ((cancel_epi _).1 h₁))
  · let n := max (start A) (start B)
    have hA : start A ≤ n := le_max_left _ _
    have hB : start B ≤ n := le_max_right _ _
    obtain ⟨g, hg⟩ := (h n ⟨_, mem hA⟩ ⟨_, mem hB⟩).2
      (G.map (E.compare A n hA).inv ≫ φ ≫ G.map (E.compare B n hB).hom)
    refine ⟨extend hA hB g.hom, (cancel_mono (G.map (E.compare B n hB).hom)).1
      ((key hA hB g.hom).trans ?_)⟩
    exact (congrArg (G.map (E.compare A n hA).hom ≫ ·) hg).trans
      ((G.mapIso (E.compare A n hA)).hom_inv_id_assoc _)

end SatakeTheory.OneLabel.LevelFunctors

end
