import Canon.ClassicalLanglands.BunStack
import Canon.Lemmas.LanglandsStatement.Hecke.GlueCharts

/-!
# Torsors on an open part with a point near its complement

Let the products of a scheme `X` with affine schemes be covered by an open part and a disc, for
example by the complement of a rational point of a curve and the formal disc at it. A torsor on the
open part with a point over its intersection with the disc is a torsor on the whole with a section
on the disc. The maps of the intersection to the group, the loops, move the point.

## Main definitions

* `ClassicalLanglands.DiscFamily`, `ClassicalLanglands.DiscCover`: the coverings.
* `ClassicalLanglands.OffPoint`: the torsors on the open part with a point.
* `ClassicalLanglands.OffPoint.move`: the action of the loops.

## Main results

* `ClassicalLanglands.OffPoint.factor`, `ClassicalLanglands.OffPoint.hom_ext_of_factor`: all
  morphisms are inverse images.
-/

noncomputable section

universe u v w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor BeilinsonDrinfeldGrassmannian
open scoped MonObj

namespace ClassicalLanglands

variable {k : Type u} [Field k] {J : Type v} [Category.{w} J] (Φ : J ⥤ CommAlgCat.{u} k)

/-- Coverings of the products `X × Spec A` by an open part and a disc, natural in the algebra and in
the further data on which they depend, for example a point of `X` in the disc. -/
structure DiscFamily (X : Over (Spec (CommRingCat.of k))) where
  /-- The open part. -/
  off : Jᵒᵖ ⥤ Over (Spec (CommRingCat.of k))
  /-- The disc. -/
  disc : Jᵒᵖ ⥤ Over (Spec (CommRingCat.of k))
  /-- Their intersection. -/
  meet : Jᵒᵖ ⥤ Over (Spec (CommRingCat.of k))
  /-- The map of the open part. -/
  offMap : off ⟶ Φ.op ⋙ algSpec (.of k) ⋙ tensorLeft X
  /-- The map of the disc. -/
  discMap : disc ⟶ Φ.op ⋙ algSpec (.of k) ⋙ tensorLeft X
  /-- The inclusion of the intersection in the open part. -/
  toOff : meet ⟶ off
  /-- The inclusion of the intersection in the disc. -/
  toDisc : meet ⟶ disc
  isPullback (A) : IsPullback (toOff.app A) (toDisc.app A) (offMap.app A) (discMap.app A)
  hasGlueCharts (A) : HasGlueCharts (offMap.app A) (discMap.app A)

/-- Coverings of the products `X × Spec A` by an open part and a disc, natural in the algebra. -/
abbrev DiscCover (X : Over (Spec (CommRingCat.of k))) :=
  DiscFamily (𝟭 (CommAlgCat.{u} k)) X

variable {Φ} {X G : Over (Spec (CommRingCat.of k))} [GrpObj G] (C : DiscFamily Φ X)

variable (G) in
/-- A torsor on the open part with a point over the intersection with the disc. -/
structure OffPoint where
  /-- The algebra over which it is defined. -/
  algebra : J
  /-- The torsor. -/
  torsor : SchemeTorsor G (C.off.obj (op algebra))
  /-- The point. -/
  point : C.meet.obj (op algebra) ⟶ torsor.tot
  point_proj : point ≫ torsor.proj = C.toOff.app (op algebra)

namespace OffPoint

variable {C}

/-- A morphism over a map of algebras: a map of torsors that respects the points. -/
structure Hom (P Q : OffPoint G C) where
  /-- The map of algebras. -/
  map : P.algebra ⟶ Q.algebra
  /-- The map of torsors over it. -/
  torsor : MapOver (C.off.map map.op) Q.torsor P.torsor
  point : Q.point ≫ torsor.hom = C.meet.map map.op ≫ P.point

/-- A morphism is determined by its two maps. -/
theorem Hom.ext {P Q : OffPoint G C} {m n : Hom P Q} (h : m.map = n.map)
    (ht : m.torsor.hom = n.torsor.hom) : m = n := by
  obtain ⟨f, T, _⟩ := m
  obtain ⟨f', T', _⟩ := n
  obtain rfl : f = f' := h
  obtain rfl : T = T' := MapOver.ext ht
  rfl

instance category : Category.{max u w} (OffPoint G C) where
  Hom := Hom
  id P :=
    { map := 𝟙 P.algebra
      torsor := .idMap P.torsor (by simp)
      point := by simp }
  comp m n :=
    { map := m.map ≫ n.map
      torsor := n.torsor.compOver m.torsor (by simp)
      point := by
        show _ ≫ n.torsor.hom ≫ m.torsor.hom = _
        rw [reassoc_of% n.point, m.point, op_comp, Functor.map_comp, Category.assoc] }
  id_comp _ := Hom.ext (Category.id_comp _) (Category.comp_id _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.id_comp _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _).symm

@[simp]
theorem comp_map {P Q R : OffPoint G C} (m : P ⟶ Q) (n : Q ⟶ R) : (m ≫ n).map = m.map ≫ n.map :=
  rfl

@[simp]
theorem id_map (P : OffPoint G C) : (𝟙 P : P ⟶ P).map = 𝟙 P.algebra :=
  rfl

/-- The inverse image along a map of algebras. -/
abbrev push (P : OffPoint G C) {A : J} (f : P.algebra ⟶ A) : OffPoint G C where
  algebra := A
  torsor := P.torsor.pullback (C.off.map f.op)
  point := (P.torsor.isPullback_pullbackFst (C.off.map f.op)).lift (C.meet.map f.op ≫ P.point)
    (C.toOff.app (op A)) (by
      rw [Category.assoc, P.point_proj]
      exact C.toOff.naturality f.op)
  point_proj := IsPullback.lift_snd _ _ _ _

/-- The map to the inverse image. -/
def toPush (P : OffPoint G C) {A : J} (f : P.algebra ⟶ A) : P ⟶ P.push f where
  map := f
  torsor := .ofPullback _ _
  point := IsPullback.lift_fst _ _ _ _

section Factor

variable {P Q R : OffPoint G C} (m : P ⟶ Q) (n : P ⟶ R) (g : Q.algebra ⟶ R.algebra)
  (h : n.map = m.map ≫ g)

include h in
theorem off_map_comp : C.off.map g.op ≫ C.off.map m.map.op = C.off.map n.map.op := by
  rw [h, op_comp, Functor.map_comp]

/-- A morphism factors through one over a factor of the map of algebras. -/
def factor : Q ⟶ R where
  map := g
  torsor := m.torsor.lift n.torsor _ (off_map_comp m n g h)
  point := by
    refine m.torsor.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, MapOver.lift_hom_fst, n.point, Category.assoc, m.point, h, op_comp,
        Functor.map_comp, Category.assoc]
    · rw [Category.assoc, (m.torsor.lift n.torsor _ (off_map_comp m n g h)).isPullback.w,
        reassoc_of% R.point_proj, Category.assoc, Q.point_proj]
      exact (C.toOff.naturality g.op).symm

@[reassoc (attr := simp)]
theorem comp_factor : m ≫ factor m n g h = n :=
  Hom.ext h.symm (MapOver.lift_hom_fst m.torsor n.torsor _ (off_map_comp m n g h))

end Factor

/-- Morphisms out of the target of a morphism are determined by their composites with it. -/
theorem hom_ext_of_factor {P Q R : OffPoint G C} (m : P ⟶ Q) {χ χ' : Q ⟶ R} (h : χ.map = χ'.map)
    (h' : m ≫ χ = m ≫ χ') : χ = χ' := by
  refine Hom.ext h (m.torsor.isPullback.hom_ext (congrArg (fun t => t.torsor.hom) h') ?_)
  rw [χ.torsor.isPullback.w, χ'.torsor.isPullback.w, h]

/-- The point moved by a loop. -/
abbrev move (P : OffPoint G C) (g : C.meet.obj (op P.algebra) ⟶ G) : OffPoint G C where
  algebra := P.algebra
  torsor := P.torsor
  point := lift P.point g ≫ P.torsor.act
  point_proj := by rw [Category.assoc, P.torsor.act_proj, lift_fst_assoc, P.point_proj]

/-- A morphism that respects the loops is one of the moved points. -/
def moveHom {P Q : OffPoint G C} (m : P ⟶ Q) {g : C.meet.obj (op P.algebra) ⟶ G}
    {h : C.meet.obj (op Q.algebra) ⟶ G} (w : C.meet.map m.map.op ≫ g = h) :
    P.move g ⟶ Q.move h where
  map := m.map
  torsor := m.torsor
  point := by
    show (lift Q.point h ≫ Q.torsor.act) ≫ m.torsor.hom = C.meet.map m.map.op ≫
      lift P.point g ≫ P.torsor.act
    rw [Category.assoc, m.torsor.act_hom, comp_lift_assoc, comp_lift_assoc, lift_fst_assoc,
      lift_snd, m.point, w]

/-- A morphism for which the loop becomes trivial is one of the moved point. -/
def moveTo {P Q : OffPoint G C} (m : P ⟶ Q) {g : C.meet.obj (op P.algebra) ⟶ G}
    (w : C.meet.map m.map.op ≫ g = 1) : P.move g ⟶ Q where
  map := m.map
  torsor := m.torsor
  point := by
    show Q.point ≫ m.torsor.hom = C.meet.map m.map.op ≫ lift P.point g ≫ P.torsor.act
    rw [m.point, comp_lift_assoc, w, P.torsor.action.act_one_point]

@[simp]
theorem moveHom_comp {P Q R : OffPoint G C} (m : P ⟶ Q) (n : Q ⟶ R)
    {g : C.meet.obj (op P.algebra) ⟶ G} {h : C.meet.obj (op Q.algebra) ⟶ G}
    {h' : C.meet.obj (op R.algebra) ⟶ G} (w : C.meet.map m.map.op ≫ g = h)
    (w' : C.meet.map n.map.op ≫ h = h') :
    moveHom m w ≫ moveHom n w' = moveHom (m ≫ n) (by
      rw [comp_map, op_comp, Functor.map_comp, Category.assoc, w, w']) :=
  rfl

theorem moveHom_congr {P Q : OffPoint G C} {m n : P ⟶ Q} (e : m = n)
    {g : C.meet.obj (op P.algebra) ⟶ G} {h : C.meet.obj (op Q.algebra) ⟶ G}
    (w : C.meet.map m.map.op ≫ g = h) : moveHom m w = moveHom n (e ▸ w) := by
  subst e
  rfl

theorem moveTo_congr {P Q : OffPoint G C} {m n : P ⟶ Q} (e : m = n)
    {g : C.meet.obj (op P.algebra) ⟶ G} (w : C.meet.map m.map.op ≫ g = 1) :
    moveTo m w = moveTo n (e ▸ w) := by
  subst e
  rfl

/-- The inverse image of a loop along a section. -/
theorem map_comp_loop {P Q : OffPoint G C} (h : C.meet.obj (op P.algebra) ⟶ G) {n : Q ⟶ P}
    {i : P.algebra ⟶ Q.algebra} (hi : i ≫ n.map = 𝟙 _) :
    C.meet.map n.map.op ≫ C.meet.map i.op ≫ h = h := by
  rw [← Category.assoc, ← Functor.map_comp, ← op_comp, hi, op_id, C.meet.map_id, Category.id_comp]

@[simp]
theorem moveHom_comp_moveTo {P Q R : OffPoint G C} (m : P ⟶ Q) (n : Q ⟶ R)
    {g : C.meet.obj (op P.algebra) ⟶ G} {h : C.meet.obj (op Q.algebra) ⟶ G}
    (w : C.meet.map m.map.op ≫ g = h) (w' : C.meet.map n.map.op ≫ h = 1) :
    moveHom m w ≫ moveTo n w' = moveTo (m ≫ n) (by
      rw [comp_map, op_comp, Functor.map_comp, Category.assoc, w, w']) :=
  rfl

@[simp]
theorem moveTo_comp {P Q R : OffPoint G C} (m : P ⟶ Q) (n : Q ⟶ R)
    {g : C.meet.obj (op P.algebra) ⟶ G} (w : C.meet.map m.map.op ≫ g = 1) :
    moveTo m w ≫ n = moveTo (m ≫ n) (by
      rw [comp_map, op_comp, Functor.map_comp, Category.assoc, w, MonObj.comp_one]) :=
  rfl

/-- Moving twice in another order. -/
def moveConj (P : OffPoint G C) (g h : C.meet.obj (op P.algebra) ⟶ G) :
    (P.move g).move h ⟶ (P.move h).move (h⁻¹ * g * h) where
  map := 𝟙 P.algebra
  torsor := .idMap P.torsor (by simp)
  point := by
    have e (a b : C.meet.obj (op P.algebra) ⟶ G) : lift (lift P.point a ≫ P.torsor.act) b ≫
        P.torsor.act = lift P.point (a * b) ≫ P.torsor.act := (P.torsor.action.act_mul _ _ _).symm
    show (lift (lift P.point h ≫ P.torsor.act) (h⁻¹ * g * h) ≫ P.torsor.act) ≫ 𝟙 _ =
      C.meet.map (𝟙 P.algebra).op ≫ lift (lift P.point g ≫ P.torsor.act) h ≫ P.torsor.act
    rw [e, e, op_id, C.meet.map_id, Category.id_comp, Category.comp_id, mul_assoc,
      mul_inv_cancel_left]

theorem moveConj_comp {P Q : OffPoint G C} (m : P ⟶ Q) {g h : C.meet.obj (op P.algebra) ⟶ G}
    {h' : C.meet.obj (op Q.algebra) ⟶ G} (wg : C.meet.map m.map.op ≫ g = 1)
    (wh : C.meet.map m.map.op ≫ h = h') (w : C.meet.map m.map.op ≫ (h⁻¹ * g * h) = 1) :
    P.moveConj g h ≫ moveTo (moveHom m wh) w = moveHom (moveTo m wg) wh :=
  Hom.ext (Category.id_comp _) (Category.comp_id _)

end OffPoint

end ClassicalLanglands

end
