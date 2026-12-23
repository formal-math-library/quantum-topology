import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.HoPullbackLift
import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Mathlib.CategoryTheory.Elements

/-!
# Spaces of lifts

Let `S ⟶ A ⟶ B` be maps of diagrams of spaces, `p : E ⟶ D` a further one, and `z` a homotopy
coherent transformation from `B` to `E`.  Restriction to `A` makes it a transformation from `A`.
The space of lifts consists of all transformations from `A` to `E` that agree with this one on `S`
and after composition with `p`, up to given homotopies that agree on `S`.

## Main definitions

* `Supplements.liftSpace p i r z`: the space of lifts.
* `Supplements.lifts p i r`: the spaces of lifts, as a functor of `S ⟶ A ⟶ B` and `z`.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace Supplements

variable {K : Type} [SmallCategory K] {E D : K ⥤ SSet.{u}} (p : E ⟶ D)

section Space

variable {S A B S' A' B' : K ⥤ SSet.{u}}

/-- A transformation from `A` to `E`, restricted to `S` and composed with `p`. -/
def liftData (i : S ⟶ A) :
    coherentNat A E ⟶ hoPullback (coherentNat.postcomp S p) (coherentNat.precomp i D) :=
  hoPullback.lift (coherentNat.precomp_postcomp i p).symm

/-- The space of lifts: the transformations from `A` to `E` that agree with `z` on `S` and after
composition with `p`. -/
def liftSpace (i : S ⟶ A) (r : A ⟶ B) (z : (coherentNat B E) _⦋0⦌) : SSet.{u} :=
  hoFiber (liftData p i) ((coherentNat.precomp r E ≫ liftData p i).app _ z)

variable {i : S ⟶ A} {i' : S' ⟶ A'} {r : A ⟶ B} {r' : A' ⟶ B'} (s : S' ⟶ S) (a : A' ⟶ A)
  (b : B' ⟶ B)

/-- The data of a transformation restrict along a commutative square. -/
def liftData.restrict (h : i' ≫ a = s ≫ i) :
    hoPullback (coherentNat.postcomp S p) (coherentNat.precomp i D) ⟶
      hoPullback (coherentNat.postcomp S' p) (coherentNat.precomp i' D) :=
  hoPullback.map (coherentNat.precomp s E) (coherentNat.precomp a D) (coherentNat.precomp s D)
    (coherentNat.precomp_postcomp s p) (by
      rw [← coherentNat.precomp_comp, ← coherentNat.precomp_comp, h])

/-- Taking the data commutes with restriction. -/
theorem liftData_restrict (h : i' ≫ a = s ≫ i) :
    liftData p i ≫ liftData.restrict p s a h = coherentNat.precomp a E ≫ liftData p i' := by
  unfold liftData liftData.restrict
  rw [hoPullback.lift_map, hoPullback.comp_lift]
  refine hoPullback.lift_congr _ ?_ (coherentNat.precomp_postcomp a p)
  rw [← coherentNat.precomp_comp, ← coherentNat.precomp_comp, h]

/-- Restriction along identities changes no data. -/
theorem liftData.restrict_id (h : i ≫ 𝟙 A = 𝟙 S ≫ i) :
    liftData.restrict p (𝟙 S) (𝟙 A) h = 𝟙 _ := by
  unfold liftData.restrict
  simp only [coherentNat.precomp_id]
  exact hoPullback.map_id _ _

/-- Data restrict along composites in two steps. -/
theorem liftData.restrict_comp {S'' A'' : K ⥤ SSet.{u}} {i'' : S'' ⟶ A''} (s' : S'' ⟶ S')
    (a' : A'' ⟶ A') (h : i' ≫ a = s ≫ i) (h' : i'' ≫ a' = s' ≫ i') :
    liftData.restrict p (s' ≫ s) (a' ≫ a) (by rw [← Category.assoc, h', Category.assoc, h,
        Category.assoc]) =
      liftData.restrict p s a h ≫ liftData.restrict p s' a' h' := by
  unfold liftData.restrict
  rw [hoPullback.map_comp]
  simp only [coherentNat.precomp_comp]

/-- Lifts restrict along maps from `S' ⟶ A' ⟶ B'` to `S ⟶ A ⟶ B`. -/
def liftSpace.restrict (h : i' ≫ a = s ≫ i) (h' : r' ≫ b = a ≫ r) {z : (coherentNat B E) _⦋0⦌}
    {z' : (coherentNat B' E) _⦋0⦌} (hz : (coherentNat.precomp b E).app _ z = z') :
    liftSpace p i r z ⟶ liftSpace p i' r' z' :=
  hoPullback.map (coherentNat.precomp a E) (𝟙 _) (liftData.restrict p s a h)
    (liftData_restrict p s a h) (by
      rw [SSet.const_comp, Category.id_comp, ← hz, ← NatTrans.comp_app_apply,
        ← NatTrans.comp_app_apply, Category.assoc, liftData_restrict, ← Category.assoc,
        ← Category.assoc, ← coherentNat.precomp_comp, ← coherentNat.precomp_comp, h'])

variable {z : (coherentNat B E) _⦋0⦌}

/-- Restriction of lifts along identities is the identity. -/
theorem liftSpace.restrict_id (h : i ≫ 𝟙 A = 𝟙 S ≫ i) (h' : r ≫ 𝟙 B = 𝟙 A ≫ r)
    (hz : (coherentNat.precomp (𝟙 B) E).app _ z = z) :
    liftSpace.restrict p (𝟙 S) (𝟙 A) (𝟙 B) h h' hz = 𝟙 _ := by
  unfold liftSpace.restrict
  simp only [coherentNat.precomp_id, liftData.restrict_id]
  exact hoPullback.map_id _ _

/-- Lifts restrict along composites in two steps. -/
theorem liftSpace.restrict_comp {S'' A'' B'' : K ⥤ SSet.{u}} {i'' : S'' ⟶ A''} {r'' : A'' ⟶ B''}
    (s' : S'' ⟶ S') (a' : A'' ⟶ A') (b' : B'' ⟶ B') (h : i' ≫ a = s ≫ i)
    (h' : i'' ≫ a' = s' ≫ i') (k : r' ≫ b = a ≫ r) (k' : r'' ≫ b' = a' ≫ r')
    (l : i'' ≫ a' ≫ a = (s' ≫ s) ≫ i) (l' : r'' ≫ b' ≫ b = (a' ≫ a) ≫ r)
    {z' : (coherentNat B' E) _⦋0⦌} {z'' : (coherentNat B'' E) _⦋0⦌}
    (hz : (coherentNat.precomp b E).app _ z = z') (hz' : (coherentNat.precomp b' E).app _ z' = z'')
    (hz'' : (coherentNat.precomp (b' ≫ b) E).app _ z = z'') :
    liftSpace.restrict p (s' ≫ s) (a' ≫ a) (b' ≫ b) l l' hz'' =
      liftSpace.restrict p s a b h k hz ≫ liftSpace.restrict p s' a' b' h' k' hz' := by
  refine Eq.trans ?_ (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).symm
  unfold liftSpace.restrict
  simp only [coherentNat.precomp_comp, liftData.restrict_comp p s a s' a' h h', Category.comp_id]
  rfl

end Space

variable {J : Type v} [Category.{w} J] {S A B : J ⥤ K ⥤ SSet.{u}}

variable (B E) in
/-- The coherent transformations from the values of a functor of diagrams to `E`. -/
def transformationVertices : Jᵒᵖ ⥤ Type u where
  obj j := (coherentNat (B.obj j.unop) E) _⦋0⦌
  map f := (coherentNat.precomp (B.map f.unop) E).app _
  map_id j := by
    rw [unop_id, B.map_id, coherentNat.precomp_id]
    rfl
  map_comp f g := by
    rw [unop_comp, B.map_comp, coherentNat.precomp_comp]
    rfl

/-- The spaces of lifts, as a functor of the diagrams `S ⟶ A ⟶ B` and of the transformation. -/
def lifts (i : S ⟶ A) (r : A ⟶ B) : (transformationVertices E B).Elements ⥤ SSet.{u} where
  obj x := liftSpace p (i.app x.1.unop) (r.app x.1.unop) x.2
  map f := liftSpace.restrict p (S.map f.1.unop) (A.map f.1.unop) (B.map f.1.unop)
    (i.naturality _).symm (r.naturality _).symm f.2
  map_id x := by
    rw [← liftSpace.restrict_id p (i := i.app x.1.unop) (r := r.app x.1.unop) (z := x.2) (by simp)
      (by simp) (by rw [coherentNat.precomp_id]; rfl)]
    congr 1
    · exact S.map_id _
    · exact A.map_id _
    · exact B.map_id _
  map_comp f g := by
    refine Eq.trans ?_ (liftSpace.restrict_comp p _ _ _ _ _ _ _ _ _ _
      (by rw [← A.map_comp, ← S.map_comp]; exact (i.naturality _).symm)
      (by rw [← A.map_comp, ← B.map_comp]; exact (r.naturality _).symm) f.2 g.2
      (by rw [← B.map_comp]; exact (f ≫ g).2))
    congr 1
    · exact S.map_comp _ _
    · exact A.map_comp _ _
    · exact B.map_comp _ _

end Supplements

end
