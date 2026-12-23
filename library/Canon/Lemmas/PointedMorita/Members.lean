import Canon.Lemmas.PointedMorita.AlignedFamily
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.Data.Finset.Sort

/-!
# The parts of an aligned family in the members of a family of boxes

An aligned family of boxes with a map to a family `T` that forgets no box falls into parts, one for
each member of `T`.  Each part gives a family of cells over the one cell of the member.

## Main definitions

* `FactorizationHomology.CellFamily.proj`: the map that keeps only some of the cells.
* `FactorizationHomology.BoxTuple.AlignedOver T`: aligned families with a map to `T` that forgets no
  box; between two of them there is at most one map.
* `FactorizationHomology.BoxTuple.member`: the functor from these families to the families of cells
  over one member of `T`.
-/

universe u

open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {K : Fin n → SimplexCategory}

namespace CellFamily

variable {p q : CellFamily.{u} K} {m : ℕ}

/-- The map that keeps only the cells with the indices given by an injective map. -/
def proj (p : CellFamily.{u} K) (i : Fin m ↪ Fin p.card) : p ⟶ p.restrict i :=
  ⟨Function.partialInv i, fun a b h d => by
      obtain rfl := (i.injective.isPartialInv b a).1 h
      exact ⟨le_rfl, le_rfl⟩, fun a a' b b' h h' d hd => by
      obtain rfl := (i.injective.isPartialInv b a).1 h
      obtain rfl := (i.injective.isPartialInv b' a').1 h'
      exact hd⟩

theorem proj_apply (p : CellFamily.{u} K) (i : Fin m ↪ Fin p.card) (a : Fin p.card) (b : Fin m) :
    (p.proj i).1 a = some b ↔ i b = a :=
  i.injective.isPartialInv b a

/-- Some of the cells are a retract of all of them. -/
theorem incl_proj (p : CellFamily.{u} K) (i : Fin m ↪ Fin p.card) : p.incl i ≫ p.proj i = 𝟙 _ :=
  hom_ext (funext fun a => (p.proj_apply i _ a).2 rfl)

/-- A map restricted to some of the cells of its source and of its target. -/
def restrictMap (f : p ⟶ q) {k : ℕ} (i : Fin k ↪ Fin p.card) (j : Fin m ↪ Fin q.card) :
    p.restrict i ⟶ q.restrict j :=
  p.incl i ≫ f ≫ q.proj j

theorem restrictMap_apply {f : p ⟶ q} {k : ℕ} {i : Fin k ↪ Fin p.card} {j : Fin m ↪ Fin q.card}
    {a : Fin k} {b : Fin m} (h : f.1 (i a) = some (j b)) : (restrictMap f i j).1 a = some b := by
  change (f.1 (i a)).bind _ = some b
  rw [h]
  exact (q.proj_apply j _ b).2 rfl

theorem restrictMap_id (i : Fin m ↪ Fin p.card) : restrictMap (𝟙 p) i i = 𝟙 _ :=
  p.incl_proj i

theorem restrictMap_comp {r : CellFamily.{u} K} {f : p ⟶ q} (g : q ⟶ r) {k l : ℕ}
    {i : Fin k ↪ Fin p.card} {j : Fin m ↪ Fin q.card} {j' : Fin l ↪ Fin r.card}
    (h : ∀ a, ∃ b, f.1 (i a) = some (j b)) :
    restrictMap (f ≫ g) i j' = restrictMap f i j ≫ restrictMap g j j' := by
  refine hom_ext (funext fun a => ?_)
  obtain ⟨b, h⟩ := h a
  change ((f.1 (i a)).bind g.1).bind _ = ((restrictMap f i j).1 a).bind _
  rw [restrictMap_apply h, h]
  rfl

/-- The projections to parts commute with a map that sends only cells of the one to the other. -/
theorem proj_restrictMap {f : p ⟶ q} {k : ℕ} {i : Fin k ↪ Fin p.card} {j : Fin m ↪ Fin q.card}
    (h : ∀ a b, f.1 a = some (j b) → a ∈ Set.range i) :
    p.proj i ≫ restrictMap f i j = f ≫ q.proj j := by
  refine hom_ext (funext fun a => ?_)
  change ((p.proj i).1 a).bind _ = (f.1 a).bind _
  by_cases ha : a ∈ Set.range i
  · obtain ⟨c, rfl⟩ := ha
    rw [(p.proj_apply i _ c).2 rfl]
    rfl
  · rw [Option.eq_none_iff_forall_ne_some.2 fun c hc => ha ⟨c, (p.proj_apply i a c).1 hc⟩]
    refine (Option.eq_none_iff_forall_ne_some.2 fun c hc => ha ?_).symm
    obtain ⟨b, hb, hc⟩ := Option.bind_eq_some_iff.1 hc
    exact h a c (hb.trans (congrArg some ((q.proj_apply j b c).1 hc).symm))

end CellFamily

namespace BoxTuple

variable {T : BoxTuple n}

/-- Two boxes of an aligned family with a common point are equal. -/
theorem IsAligned.disjoint {U : BoxTuple n} (hU : IsAligned U) {a b : Fin U.card} (h : a ≠ b) :
    Disjoint (U.box a).set (U.box b).set :=
  Set.disjoint_left.2 fun x ha hb => h <| hU.1 <| by
    have key (d) := hU.2 a b d ((RnBox.mem_set.1 ha d).1.trans (RnBox.mem_set.1 hb d).2)
      ((RnBox.mem_set.1 hb d).1.trans (RnBox.mem_set.1 ha d).2)
    exact RnBox.ext_ends (funext fun d => (key d).1) (funext fun d => (key d).2)

/-- A box lies in at most one box of an aligned family. -/
theorem IsAligned.eq_of_le {U : BoxTuple n} (hU : IsAligned U) {c : RnBox n} {a b : Fin U.card}
    (ha : c ≤ U.box a) (hb : c ≤ U.box b) : a = b :=
  by_contra fun h => Set.disjoint_left.1 (hU.disjoint h) (RnBox.set_mono ha c.center_mem)
    (RnBox.set_mono hb c.center_mem)

/-- The indices that a pointed map sends to `j`, in their order. -/
def fibreEmb {k m : ℕ} (f : Fin k → Option (Fin m)) (j : Fin m) :
    Fin (Finset.univ.filter fun a => f a = some j).card ↪ Fin k :=
  (Finset.orderEmbOfFin _ rfl).toEmbedding

theorem mem_range_fibreEmb {k m : ℕ} {f : Fin k → Option (Fin m)} {j : Fin m} {a : Fin k} :
    a ∈ Set.range (fibreEmb f j) ↔ f a = some j := by
  simp [fibreEmb]

/-- The aligned families of boxes with a map to `T` that forgets no box. -/
abbrev AlignedOver (T : BoxTuple n) : Type :=
  ObjectProperty.FullSubcategory fun S : CostructuredArrow (IsAligned (n := n)).ι T =>
    ∀ a, (S.hom.1 a).isSome

/-- A map over `T` sends a box to one with the same index. -/
theorem AlignedOver.exists_eq {S S' : AlignedOver T} (g : S ⟶ S') {a : Fin S.obj.left.obj.card}
    {j : Fin T.card} (h : S.obj.hom.1 a = some j) :
    ∃ b, g.hom.left.hom.1 a = some b ∧ S'.obj.hom.1 b = some j := by
  have hw : (g.hom.left.hom ≫ S'.obj.hom).1 a = S.obj.hom.1 a :=
    congrArg (fun f : S.obj.left.obj ⟶ T => f.1 a) (CostructuredArrow.w g.hom)
  rw [h] at hw
  exact Option.bind_eq_some_iff.1 hw

/-- There is at most one map over `T` between two aligned families over `T`. -/
instance (S S' : AlignedOver T) : Subsingleton (S ⟶ S') :=
  ⟨fun f g => by
    refine ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
      (BoxTuple.hom_ext (funext fun a => ?_))))
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (S.property a)
    obtain ⟨b, hb, -⟩ := AlignedOver.exists_eq f hi
    obtain ⟨c, hc, -⟩ := AlignedOver.exists_eq g hi
    rw [hb, hc, S'.obj.left.property.eq_of_le (f.hom.left.hom.2.1 a b hb)
      (g.hom.left.hom.2.1 a c hc)]⟩

/-- The boxes that go to one member of `T`. -/
def memberEmb (S : AlignedOver T) (j : Fin T.card) :
    Fin (Finset.univ.filter fun a => S.obj.hom.1 a = some j).card ↪ Fin S.obj.left.obj.card :=
  fibreEmb S.obj.hom.1 j

/-- A map over `T` sends the boxes in one member to such boxes. -/
theorem memberEmb_apply {S S' : AlignedOver T} (g : S ⟶ S') (j : Fin T.card) (a) :
    ∃ b, g.hom.left.hom.1 (memberEmb S j a) = some (memberEmb S' j b) := by
  obtain ⟨b, h, h'⟩ := AlignedOver.exists_eq g (mem_range_fibreEmb.1 ⟨a, rfl⟩)
  obtain ⟨b, rfl⟩ := mem_range_fibreEmb.2 h'
  exact ⟨b, h⟩

variable (s : ∀ d, Fin (K d).len → ℝ)

/-- The functor to the families of cells of the boxes in one member of `T`. -/
def memberFamily (j : Fin T.card) :
    AlignedOver T ⥤ WideSubcategory (totalMaps (CellFamily.index.{u} K)) where
  obj S := ⟨((toCellFamily s).obj S.obj.left).restrict (memberEmb S j)⟩
  map {S S'} g := ⟨CellFamily.restrictMap ((toCellFamily s).map g.hom.left) (memberEmb S j)
    (memberEmb S' j), fun a => Option.isSome_iff_exists.2 <|
      (memberEmb_apply g j a).imp fun _ => CellFamily.restrictMap_apply⟩
  map_id _ := WideSubcategory.hom_ext _ (CellFamily.restrictMap_id _)
  map_comp g g' := WideSubcategory.hom_ext _ (CellFamily.restrictMap_comp
    (f := (toCellFamily s).map g.hom.left) ((toCellFamily s).map g'.hom.left) (memberEmb_apply g j))

/-- The natural map from the cells of an aligned family to those in one member of `T`. -/
def toMemberFamily (j : Fin T.card) :
    ObjectProperty.ι _ ⋙ CostructuredArrow.proj _ T ⋙ toCellFamily.{u} s ⟶
      memberFamily s j ⋙ wideSubcategoryInclusion _ where
  app S := ((toCellFamily s).obj S.obj.left).proj (memberEmb S j)
  naturality S S' g := (CellFamily.proj_restrictMap (f := (toCellFamily s).map g.hom.left)
    fun a b h => mem_range_fibreEmb.2 (by
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (S.property a)
      obtain ⟨c, hc, hi'⟩ := AlignedOver.exists_eq g hi
      obtain rfl := Option.some_injective _ (hc.symm.trans h)
      rw [hi, ← hi']
      exact mem_range_fibreEmb.1 ⟨b, rfl⟩)).symm

/-- One box is an aligned family. -/
def single (c : RnBox n) : (IsAligned (n := n)).FullSubcategory :=
  ⟨of fun _ : Fin 1 => c, fun _ _ _ => Fin.subsingleton_one.elim _ _, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩

/-- The one cell of a member of `T`. -/
abbrev memberCell (j : Fin T.card) : WideSubcategory (totalMaps (CellFamily.index.{u} K)) :=
  ⟨(toCellFamily s).obj (single (T.box j))⟩

/-- There is at most one map to one cell that forgets nothing. -/
instance (p : WideSubcategory (totalMaps (CellFamily.index.{u} K))) (j : Fin T.card) :
    Subsingleton (p ⟶ memberCell.{u} s j) :=
  ⟨fun f g => WideSubcategory.hom_ext _ (CellFamily.hom_ext (funext fun a => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (f.2 a)
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (g.2 a)
    exact hb.trans ((congrArg some (Fin.subsingleton_one.elim b c)).trans hc.symm)))⟩

/-- The functor from aligned families over `T` to families of cells over one member of `T`. -/
def member (j : Fin T.card) : AlignedOver T ⥤ Over (memberCell.{u} s j) :=
  (memberFamily s j).toOver _ (fun S => ⟨⟨fun _ => some (0 : Fin 1), fun a b _ d => by
      have h := S.obj.hom.2.1 _ _ (mem_range_fibreEmb.1 ⟨a, rfl⟩)
      exact ⟨startLabel_mono _ (h d).1, stopLabel_mono _ (h d).2⟩, fun _ _ _ _ _ _ _ _ => le_rfl⟩,
        fun _ => rfl⟩) fun _ => Subsingleton.elim _ _

end BoxTuple

end FactorizationHomology
