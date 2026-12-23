/-
Framed tangles are made of crossings, a full turn, one cup and one cap.
-/
import Canon.Lemmas.Tangle.Ribbon.FTRibbon

/-!
# Induction on framed tangles

A property of framed tangles that is kept by composites and tensor products holds for all of them if
it holds for identities, for the braidings of two strands and their inverses, and for the twist, the
cup and the cap of one strand (`TangleB.FT.hom_induction`).
-/

open CategoryTheory MonoidalCategory

namespace TangleB.FT

open RibbonCat

/-- The class functor carries the crossing of two strands to their braiding. -/
theorem classFunctor_mapIso_X (s t : Bool) :
    classFunctor.mapIso (X s t) = β_ (of [s]) (of [t]) :=
  (congrArg classFunctor.mapIso (braiding_pt_pt s t)).symm.trans
    (Iso.ext (classFunctor_map_braiding_hom [s] [t]))

/-- **Framed tangles are made of crossings, a full turn, one cup and one cap.** -/
theorem hom_induction {P : ∀ {a b : FT}, (a ⟶ b) → Prop} (id : ∀ a : FT, P (𝟙 a))
    (braiding : ∀ s t : Bool, P (β_ (of [s]) (of [t])).hom ∧ P (β_ (of [s]) (of [t])).inv)
    (twist : P (FT.twist.hom.app (of [false])))
    (cup : P (FramedHom.cup false : of [] ⟶ of [false] ⊗ of [true]))
    (cap : P (FramedHom.cap false : of [true] ⊗ of [false] ⟶ of []))
    (comp : ∀ {a b c : FT} {f : a ⟶ b} {g : b ⟶ c}, P f → P g → P (f ≫ g))
    (tensor : ∀ {a b a' b' : FT} {f : a ⟶ b} {g : a' ⟶ b'}, P f → P g → P (f ⊗ₘ g))
    {a b : FT} (f : a ⟶ b) : P f := by
  have hX (s t : Bool) : P (classFunctor.map (X s t).hom) ∧ P (classFunctor.map (X s t).inv) := by
    have h := braiding s t
    rwa [← classFunctor_mapIso_X] at h
  have hb (s t : Bool) : P (classFunctor.map (β_ (pt s) (pt t)).hom) := by
    rw [braiding_pt_pt]
    exact (hX s t).1
  have ht : P (classFunctor.map (twistPt false).hom) := by
    rw [← twistApp_pt]
    exact (congrArg P (preservesTwist_classFunctor (pt false))).mpr twist
  have hcup : P (classFunctor.map (RibbonCat.cup false)) :=
    (congrArg P (classFunctor_map_cup false)).mpr cup
  have hcap : P (classFunctor.map (RibbonCat.cap false)) :=
    (congrArg P (classFunctor_map_cap false)).mpr cap
  have hl (u : RibbonCat) {v w : RibbonCat} (g : v ⟶ w) (h : P (classFunctor.map g)) :
      P (classFunctor.map (u ◁ g)) := by
    rw [classFunctor_map_whiskerLeft, ← id_tensorHom]
    exact tensor (id _) h
  have hr {v w : RibbonCat} (g : v ⟶ w) (u : RibbonCat) (h : P (classFunctor.map g)) :
      P (classFunctor.map (g ▷ u)) := by
    rw [classFunctor_map_whiskerRight, ← tensorHom_id]
    exact tensor h (id _)
  have hc {u v w : RibbonCat} (g : u ⟶ v) (h : v ⟶ w) (hg : P (classFunctor.map g))
      (hh : P (classFunctor.map h)) : P (classFunctor.map (g ≫ h)) := by
    rw [classFunctor.map_comp]
    exact comp hg hh
  suffices h : ∀ {v w : RibbonCat} (g : v ⟶ w), P (classFunctor.map g) by
    obtain ⟨g, rfl⟩ := exists_classFunctor_map_eq (v := RibbonCat.ofList a)
      (w := RibbonCat.ofList b) f
    exact h g
  intro v w g
  induction g using hom_induction_gen with
  | id w =>
    rw [CategoryTheory.Functor.map_id]
    exact id _
  | cross s t => exact (hX s t).1
  | crossInv s t => exact (hX s t).2
  | cup s =>
    cases s
    · exact hcup
    · exact (congrArg (fun k => P (classFunctor.map k)) (cup_eq true)).mpr
        (hc _ _ hcup (hc _ _ (hr _ _ ht) (hb _ _)))
  | cap s =>
    cases s
    · exact hcap
    · exact (congrArg (fun k => P (classFunctor.map k)) (cap_eq true)).mpr
        (hc _ _ (hr _ _ ht) (hc _ _ (hb _ _) hcap))
  | whiskerLeft u g hg => exact hl u g hg
  | whiskerRight g u hg => exact hr g u hg
  | comp g h hg hh => exact hc g h hg hh

end TangleB.FT
