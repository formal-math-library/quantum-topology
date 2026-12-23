import Canon.Lemmas.FactorizationHomology.BoxOperad.BoxTuple
import Canon.Lemmas.InfinityCat.KanExtension.ReflectiveCone
import Canon.Lemmas.InfinityCat.KanExtension.Single
import Canon.Lemmas.InfinityCat.NFinIsofibration
import Canon.Lemmas.PointedMorita.Positions

/-!
# Tuples of basic boxes and the aligned ones among them

Let `Q` be a category with a fully faithful functor `e` to tuples of boxes whose values are the
tuples of basic boxes.  The maps to an object `b` from aligned families that forget no box form a
reflective part of all maps from aligned families.  They are the aligned families over the tuple of
`b`.

## Main definitions and results

* `FactorizationHomology.BoxTuple.IsBasic`: tuples of basic boxes.
* `FactorizationHomology.BoxTuple.totalBelow`: the maps from aligned families that forget no box,
  with `FactorizationHomology.BoxTuple.hasReflections_totalBelow`.
* `FactorizationHomology.BoxTuple.toAlignedOver`: the equivalence to aligned families over a tuple.
* `FactorizationHomology.BoxTuple.exists_toBox`: the arrow from a tuple to one of its boxes.
-/

universe u

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology.BoxTuple

variable {n : ℕ} {K : Fin n → SimplexCategory} (s : ∀ d, Fin (K d).len → ℝ)

/-- Tuples of basic boxes. -/
def IsBasic : ObjectProperty (BoxTuple n) := fun T => ∀ a, (T.box a).IsBasic s

variable {s}

/-- A tuple that maps to basic boxes and forgets no box has basic boxes. -/
theorem isBasic_of_total {T U : BoxTuple n} (hT : IsBasic s T) (f : U ⟶ T)
    (hf : ∀ a, (f.1 a).isSome) : IsBasic s U := fun a => by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (hf a)
  exact (hT j).of_le (f.2.1 a j hj)

/-- The boxes that a map does not forget are a retract through which all maps factor that forget the
others. -/
theorem exists_kept {U T : BoxTuple n} (f : U ⟶ T) :
    ∃ (V : BoxTuple n) (p : U ⟶ V) (r : V ⟶ U), r ≫ p = 𝟙 V ∧ (IsAligned U → IsAligned V) ∧
      (IsBasic s U → IsBasic s V) ∧ (∀ a, ((r ≫ f).1 a).isSome) ∧
      ∀ {W : BoxTuple n} (g : U ⟶ W), (∀ a, f.1 a = none → g.1 a = none) → p ≫ r ≫ g = g := by
  let D : Finset (Fin U.card) := Finset.univ.filter fun a => (f.1 a).isSome
  let i : Fin D.card ↪ Fin U.card := (D.orderEmbOfFin rfl).toEmbedding
  have hi {a} : a ∈ Set.range i ↔ (f.1 a).isSome := by simp [i, D]
  have hinv (a b) : Function.partialInv i a = some b ↔ i b = a := i.injective.isPartialInv b a
  let V : BoxTuple n := of fun a => U.box (i a)
  let p : U ⟶ V := ⟨Function.partialInv i, fun a b h => by
      obtain rfl := (hinv a b).1 h
      exact le_rfl,
    fun a a' b h h' hne => absurd (((hinv a b).1 h).symm.trans ((hinv a' b).1 h')) hne⟩
  let r : V ⟶ U := ⟨fun a => some (i a), fun a b h => by
      obtain rfl := Option.some_injective _ h
      exact le_rfl, fun a a' b h h' hne => absurd (i.injective (Option.some_injective _
        (h.trans h'.symm))) hne⟩
  refine ⟨V, p, r, ?_, fun hU => ⟨hU.1.comp i.injective, fun a b => hU.2 (i a) (i b)⟩,
    fun hU a => hU (i a), fun a => hi.1 ⟨a, rfl⟩, fun {W} g hg => ?_⟩
  · exact BoxTuple.hom_ext (funext fun a => (hinv _ _).2 rfl)
  · refine BoxTuple.hom_ext (funext fun a => ?_)
    change (Function.partialInv i a).bind (fun b => (some (i b)).bind g.1) = g.1 a
    by_cases ha : a ∈ Set.range i
    · obtain ⟨b, rfl⟩ := ha
      rw [(hinv _ b).2 rfl]
      rfl
    · rw [Option.eq_none_iff_forall_ne_some.2 fun b hb => ha ⟨b, (hinv a b).1 hb⟩, hg a
        (Option.not_isSome_iff_eq_none.1 fun h => ha (hi.2 h))]
      rfl

variable {Q : Type u} [Category.{0} Q] (e : Q ⥤ BoxTuple n)

/-- The maps to `b` from aligned families that forget no box. -/
def totalBelow (b : Q) : ObjectProperty (KanExtension.Below.{0, u} (IsAligned.inverseImage e) b) :=
  fun x => ∀ a, ((e.map x.hom).1 a).isSome

/-- They are aligned families over the tuple of `b`. -/
def toAlignedOver (b : Q) : (totalBelow e b).FullSubcategory ⥤ AlignedOver (e.obj b) where
  obj x := ⟨CostructuredArrow.mk (S := IsAligned.ι)
    (Y := (⟨_, x.obj.left.property⟩ : (IsAligned (n := n)).FullSubcategory)) (e.map x.obj.hom),
      x.property⟩
  map f := ObjectProperty.homMk (CostructuredArrow.homMk
    (ObjectProperty.homMk (e.map f.hom.left.hom))
      ((e.map_comp _ _).symm.trans (congrArg e.map (CostructuredArrow.w f.hom))))

/-- The map of pointed finite sets of the members. -/
abbrev indexOf : Q ⥤ FinPtd.{u} :=
  e ⋙ toOpenFam n ⋙ OpenFam.index _

instance [e.Faithful] : (indexOf.{u} e).Faithful where
  map_injective h := e.map_injective (BoxTuple.hom_ext h)

variable {b : Q} [e.Full]

theorem essSurj_toAlignedOver (hb : IsBasic s (e.obj b))
    (he : ∀ T, IsBasic s T → ∃ b, e.obj b = T) : (toAlignedOver e b).EssSurj where
  mem_essImage := by
    rintro ⟨⟨⟨U, hU⟩, ⟨⟩, f⟩, hf⟩
    obtain ⟨c, rfl⟩ := he U (isBasic_of_total hb f hf)
    obtain ⟨g, rfl⟩ := e.map_surjective (X := c) (Y := b) f
    exact ⟨⟨CostructuredArrow.mk (S := (IsAligned.inverseImage e).ι)
      (Y := (⟨c, hU⟩ : (IsAligned.inverseImage e).FullSubcategory)) g, hf⟩, ⟨Iso.refl _⟩⟩

variable [e.Faithful]

instance : (toAlignedOver e b).Faithful where
  map_injective h := ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _
    (ObjectProperty.hom_ext _ (e.map_injective (congrArg (fun f => f.hom.left.hom) h))))

instance : (toAlignedOver e b).Full where
  map_surjective {x y} f := by
    obtain ⟨g, hg⟩ := e.map_surjective f.hom.left.hom
    refine ⟨ObjectProperty.homMk (CostructuredArrow.homMk (ObjectProperty.homMk g)
      (e.map_injective ?_)), Subsingleton.elim _ _⟩
    refine (e.map_comp _ _).trans ((congrArg (· ≫ _) hg).trans ?_)
    exact CostructuredArrow.w f.hom

/-- Forgetting boxes is a reflection. -/
theorem hasReflections_totalBelow (hb : ∀ b, IsBasic s (e.obj b))
    (he : ∀ T, IsBasic s T → ∃ b, e.obj b = T) : Reflective.HasReflections (totalBelow e b) := by
  rintro ⟨⟨a, ha⟩, ⟨⟩, f⟩ -
  change a ⟶ b at f
  obtain ⟨V, p, r, hrp, hV, hV', hf, hg⟩ := exists_kept (s := s) (e.map f)
  obtain ⟨c, rfl⟩ := he V (hV' (hb a))
  obtain ⟨p, rfl⟩ := e.map_surjective p
  obtain ⟨r, rfl⟩ := e.map_surjective r
  replace hrp : r ≫ p = 𝟙 c := e.map_injective (by simpa using hrp)
  have hp (z : KanExtension.Below.{0, u} (IsAligned.inverseImage e) b) (hz : totalBelow e b z)
      (g : a ⟶ z.left.obj) (hgf : g ≫ z.hom = f) : p ≫ r ≫ g = g := e.map_injective <| by
    rw [e.map_comp, e.map_comp]
    refine hg (e.map g) fun i hi => ?_
    rw [← hgf, e.map_comp] at hi
    by_contra h
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 h
    exact Option.isSome_iff_ne_none.1 (hz j) ((congrArg (Option.bind · _) hj).symm.trans hi)
  refine ⟨CostructuredArrow.mk (S := (IsAligned.inverseImage e).ι)
    (Y := (⟨c, hV ha⟩ : (IsAligned.inverseImage e).FullSubcategory)) (r ≫ f),
    CostructuredArrow.homMk (ObjectProperty.homMk p) ?_, ?_, fun {z} hz g => ?_⟩
  · exact e.map_injective (by simpa using hg (e.map f) fun _ h => h)
  · intro i
    change ((e.map (r ≫ f)).1 i).isSome
    rw [e.map_comp]
    exact hf i
  · have hw : g.left.hom ≫ z.hom = f := CostructuredArrow.w g
    refine ⟨CostructuredArrow.homMk (ObjectProperty.homMk (r ≫ g.left.hom))
      ((Category.assoc _ _ _).trans (congrArg (r ≫ ·) hw)), ?_, fun k hk => ?_⟩
    · exact CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (hp z hz _ hw))
    · refine CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ ?_)
      change k.left.hom = r ≫ g.left.hom
      rw [← hk]
      exact (Category.id_comp _).symm.trans ((congrArg (· ≫ k.left.hom) hrp).symm.trans
        (Category.assoc _ _ _))

/-- The arrow from a tuple of basic boxes to one of its boxes has a section. -/
theorem exists_toBox (he : ∀ T, IsBasic s T → ∃ b, e.obj b = T) (hb : IsBasic s (e.obj b))
    (j : Fin (e.obj b).card) : ∃ (c : Q) (r : b ⟶ c) (i : c ⟶ b), i ≫ r = 𝟙 c ∧
      e.obj c = (single ((e.obj b).box j)).obj ∧ ∃ h : (indexOf.{u} e).obj c = FinPtd.of 1,
        (indexOf.{u} e).map r ≫ eqToHom h = FinPtd.rho.{u} (e.obj b).card j := by
  obtain ⟨c, hc⟩ := he (single ((e.obj b).box j)).obj fun _ => hb j
  have hρ {a k} (h : FinPtd.rho.{u} (e.obj b).card j a = some k) : a = j :=
    by_contra fun ha => Option.some_ne_none k (h.symm.trans (if_neg ha))
  let r : e.obj b ⟶ (single ((e.obj b).box j)).obj := ⟨FinPtd.rho.{u} (e.obj b).card j,
    fun a k h => (congrArg (e.obj b).box (hρ h)).le,
    fun a a' k h h' hne => absurd ((hρ h).trans (hρ h').symm) hne⟩
  let i : (single ((e.obj b).box j)).obj ⟶ e.obj b := ⟨fun _ => some j, fun a k h =>
    (congrArg (e.obj b).box (Option.some_injective _ h)).le,
    fun a a' k h h' hne => absurd (Fin.subsingleton_one.elim a a') hne⟩
  have hir : i ≫ r = 𝟙 _ := BoxTuple.hom_ext (funext fun a =>
    (if_pos rfl).trans (congrArg some (Fin.subsingleton_one.elim 0 a)))
  refine ⟨c, e.preimage (r ≫ eqToHom hc.symm), e.preimage (eqToHom hc ≫ i), e.map_injective ?_, hc,
    congrArg (fun T : BoxTuple n => FinPtd.of.{u} T.card) hc, ?_⟩
  · simp [reassoc_of% hir]
  · change (toOpenFam.{u} n ⋙ OpenFam.index _).map (e.map (e.preimage _)) ≫ _ = _
    rw [e.map_preimage, CategoryTheory.Functor.map_comp, eqToHom_map, Category.assoc]
    exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _)

end FactorizationHomology.BoxTuple
