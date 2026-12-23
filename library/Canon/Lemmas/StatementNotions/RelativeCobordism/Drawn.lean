/-
The reading of a framed tangle that a Kirby diagram draws.
-/
import Canon.Lemmas.StatementNotions.RelativeCobordism.Reads
import Canon.Lemmas.Tangle.Ribbon.FTRibbon
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawsClass

/-!
# The reading of a framed tangle that a Kirby diagram draws

A diagram of a Kirby tangle draws framed tangles, with a dotted unknot replaced by an undotted one
of framing zero.  Read back as a class of diagrams, a framed tangle that it draws is the diagram up
to front boundary equivalence, since the dots may be traded.  Every framed tangle is drawn by some
diagram.

## Main results

* `StatementNotions.KirbyReading.exists_isReadAs_of_draws`: the reading of a framed tangle that is
  drawn.
* `StatementNotions.KirbyReading.exists_draws`: every class of framed tangles is drawn.
-/

open CategoryTheory MonoidalCategory
open TangleB (RibbonCat FramedHom FT)
open TangleB.RibbonCat (ofList)
open Kirby Kirby.KirbyTangleCat

noncomputable section

namespace StatementNotions.KirbyReading

/-- Front boundary equivalence of classes of diagrams is symmetric. -/
theorem frontBoundaryRel_symm {A B : KirbyTangleCat} {f g : A ⟶ B} (h : FrontBoundaryRel f g) :
    FrontBoundaryRel g f := by
  obtain ⟨F, rfl⟩ := homMk_surjective f
  obtain ⟨G, rfl⟩ := homMk_surjective g
  exact .symm h

/-- Front boundary equivalence of classes of diagrams is transitive. -/
theorem frontBoundaryRel_trans {A B : KirbyTangleCat} {f g k : A ⟶ B} (h : FrontBoundaryRel f g)
    (h' : FrontBoundaryRel g k) : FrontBoundaryRel f k := by
  obtain ⟨F, rfl⟩ := homMk_surjective f
  obtain ⟨G, rfl⟩ := homMk_surjective g
  obtain ⟨K, rfl⟩ := homMk_surjective k
  exact .trans h h'

/-- Inverses of heterogeneously equal isomorphisms of rows. -/
theorem inv_heq {A A' B B' : KirbyTangleCat} {e : A ≅ B} {e' : A' ≅ B'} (hA : A = A')
    (hB : B = B') (h : HEq e.hom e'.hom) : HEq e.inv e'.inv := by
  subst hA hB
  obtain rfl : e = e' := Iso.ext (eq_of_heq h)
  rfl

/-- The reading of a framed tangle that a Kirby diagram draws is the class of the diagram up to
front boundary equivalence. -/
theorem exists_reading_of_draws {a b : ℕ} {D : KirbyDiagram a b} {v w : FT} {F : v ⟶ w}
    (h : DrawsClass D F) :
    ∃ (f : ofList v ⟶ ofList w) (x : KirbyTangleCat.mk a ⟶ KirbyTangleCat.mk b),
      FT.classFunctor.map f = F ∧ List.length v = a ∧ List.length w = b ∧
        HEq (reading.map f) x ∧ FrontBoundaryRel x (homMk D) := by
  induction h with
  | id v => exact ⟨𝟙 _, 𝟙 _, FT.classFunctor.map_id _, rfl, rfl, heq_of_eq (reading.map_id _),
      .refl _⟩
  | comp _ _ ihF ihG =>
    obtain ⟨f, x, rfl, rfl, rfl, hx, hr⟩ := ihF
    obtain ⟨g, y, rfl, hb, rfl, hy, hr'⟩ := ihG
    obtain rfl := eq_of_heq hx
    obtain rfl := eq_of_heq hy
    exact ⟨f ≫ g, _, FT.classFunctor.map_comp f g, rfl, rfl, heq_of_eq (reading.map_comp f g),
      hr.comp hr'⟩
  | tensor _ _ ihF ihG =>
    obtain ⟨f, x, rfl, rfl, rfl, hx, hr⟩ := ihF
    obtain ⟨g, y, rfl, rfl, rfl, hy, hr'⟩ := ihG
    obtain rfl := eq_of_heq hx
    obtain rfl := eq_of_heq hy
    exact ⟨f ⊗ₘ g, _, FT.classFunctor_map_tensorHom f g, List.length_append, List.length_append,
      reading_tensorHom f g, hr.tensor hr'⟩
  | crossing v w =>
    exact ⟨(β_ (ofList v) (ofList w)).hom,
      (β_ (KirbyTangleCat.mk v.length) (KirbyTangleCat.mk w.length)).hom,
      FT.classFunctor_map_braiding_hom v w, List.length_append, List.length_append,
      reading_braiding (ofList v) (ofList w), .refl _⟩
  | crossingInv v w =>
    refine ⟨(β_ (ofList v) (ofList w)).inv,
      (β_ (KirbyTangleCat.mk v.length) (KirbyTangleCat.mk w.length)).inv, ?_, List.length_append,
      List.length_append, ?_, .refl _⟩
    · exact congrArg Iso.inv (a₁ := FT.classFunctor.mapIso (β_ (ofList v) (ofList w)))
        (a₂ := β_ (FT.of v) (FT.of w)) (Iso.ext (FT.classFunctor_map_braiding_hom v w))
    · exact inv_heq (e := reading.mapIso (β_ (ofList v) (ofList w))) (reading_obj_tensor _ _)
        (reading_obj_tensor _ _) (reading_braiding (ofList v) (ofList w))
  | cup s =>
    exact ⟨RibbonCat.cup s, cupOne, FT.classFunctor_map_cup s, rfl, rfl,
      heq_of_eq (reading_cup s), .refl _⟩
  | cap s =>
    exact ⟨RibbonCat.cap s, capOne, FT.classFunctor_map_cap s, rfl, rfl,
      heq_of_eq (reading_cap s), .refl _⟩
  | ring _ ih =>
    obtain ⟨f, x, hf, hv, hw, hx, hr⟩ := ih
    exact ⟨f, x, hf, hv, hw, hx, frontBoundaryRel_trans hr (.symm (.trade _))⟩

/-- A framed tangle in a class that a Kirby diagram draws is read as the class of the diagram up to
front boundary equivalence. -/
theorem exists_isReadAs_of_draws {a b c k : ℕ} {D : KirbyDiagram a b} {v w : FT} {F : v ⟶ w}
    (h : DrawsClass D F) {S : FramedTangleB c k} (hS : FT.IsMember F S) :
    ∃ x : KirbyTangleCat.mk a ⟶ KirbyTangleCat.mk b, IsReadAs S x ∧
      FrontBoundaryRel x (homMk D) := by
  obtain ⟨f, x, rfl, hv, hw, hx, hr⟩ := exists_reading_of_draws h
  exact ⟨x, ⟨_, _, f, hv, hw, hS, hx⟩, hr⟩

/-- Every class of framed tangles is drawn by a Kirby diagram. -/
theorem exists_draws {v w : RibbonCat} (f : v ⟶ w) :
    ∃ (a b : ℕ) (D : KirbyDiagram a b), a = List.length v.as.as ∧ b = List.length w.as.as ∧
      DrawsClass D (FT.classFunctor.map f) := by
  induction f using RibbonCat.hom_induction_gen with
  | id w => exact ⟨_, _, _, rfl, rfl, (FT.classFunctor.map_id w).symm ▸ DrawsClass.id w.as.as⟩
  | cross s t =>
    have e : (β_ (FT.of [s]) (FT.of [t])).hom = FT.classFunctor.map (RibbonCat.X s t).hom :=
      (FT.classFunctor_map_braiding_hom [s] [t]).symm.trans
        (congrArg (fun i : RibbonCat.pt s ⊗ RibbonCat.pt t ≅ RibbonCat.pt t ⊗ RibbonCat.pt s =>
          FT.classFunctor.map i.hom) (RibbonCat.braiding_pt_pt s t))
    exact ⟨2, 2, KirbyDiagram.crossing 1 1, rfl, rfl, e ▸ DrawsClass.crossing [s] [t]⟩
  | crossInv s t =>
    have e : (β_ (FT.of [s]) (FT.of [t])).inv = FT.classFunctor.map (RibbonCat.X s t).inv := by
      have h : β_ (FT.of [s]) (FT.of [t]) = FT.classFunctor.mapIso (RibbonCat.X s t) :=
        Iso.ext ((FT.classFunctor_map_braiding_hom [s] [t]).symm.trans
          (congrArg (fun i : RibbonCat.pt s ⊗ RibbonCat.pt t ≅ RibbonCat.pt t ⊗ RibbonCat.pt s =>
            FT.classFunctor.map i.hom) (RibbonCat.braiding_pt_pt s t)))
      exact congrArg Iso.inv h
    exact ⟨2, 2, KirbyDiagram.crossingInv 1 1, rfl, rfl, e ▸ DrawsClass.crossingInv [s] [t]⟩
  | cup s => exact ⟨_, _, _, rfl, rfl, (FT.classFunctor_map_cup s).symm ▸ DrawsClass.cup s⟩
  | cap s => exact ⟨_, _, _, rfl, rfl, (FT.classFunctor_map_cap s).symm ▸ DrawsClass.cap s⟩
  | whiskerLeft u f h =>
    obtain ⟨a, b, D, rfl, rfl, hD⟩ := h
    have h := DrawsClass.tensor (DrawsClass.id u.as.as) hD
    rw [id_tensorHom] at h
    exact ⟨_, _, _, List.length_append.symm, List.length_append.symm,
      (FT.classFunctor_map_whiskerLeft u f).symm ▸ h⟩
  | whiskerRight f u h =>
    obtain ⟨a, b, D, rfl, rfl, hD⟩ := h
    have h := DrawsClass.tensor hD (DrawsClass.id u.as.as)
    rw [tensorHom_id] at h
    exact ⟨_, _, _, List.length_append.symm, List.length_append.symm,
      (FT.classFunctor_map_whiskerRight f u).symm ▸ h⟩
  | comp f g hf hg =>
    obtain ⟨a, b, D, rfl, rfl, hD⟩ := hf
    obtain ⟨b', c, E, rfl, rfl, hE⟩ := hg
    exact ⟨_, _, _, rfl, rfl, (FT.classFunctor.map_comp f g).symm ▸ DrawsClass.comp hD hE⟩

end StatementNotions.KirbyReading

end
