import Canon.Lemmas.Tangle.Ribbon.FTBraid
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# The duals and the twisted ribbons of the category of framed tangles

The classes of the cups and the caps pair each one-letter word with the word of the opposite
sign (`TangleB.FT.pairing`, `TangleB.FT.pairing'`): the zigzag identities are carried over from
the presented ribbon category by the inverse of the class functor.  The class functor carries the
twist of the presented ribbon category to the twisted ribbons `TangleB.FT.twistHom`
(`TangleB.FT.classFunctor_map_twistApp`); hence these are natural isomorphisms, balanced with the
braids in which the strands from the bottom left pass in front (`TangleB.FT.twistHom_append`).
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TangleB

namespace FT

open RibbonCat

/-- The inverse functor carries `f` to `g` when the class functor carries `g` to `f`. -/
theorem wordFunctor_map_eq_iff {u v : FT} (f : u ⟶ v) (g : wordFunctor.obj u ⟶ wordFunctor.obj v) :
    wordFunctor.map f = g ↔ classFunctor.map g = f :=
  ⟨fun e => (congrArg classFunctor.map e).symm.trans (classFunctor_map_wordFunctor_map f),
    fun e => classFunctor_map_injective ((classFunctor_map_wordFunctor_map f).trans e.symm)⟩

/-- The class functor carries the cup of the presented ribbon category to the class of the cup. -/
theorem classFunctor_map_cup (s : Bool) :
    classFunctor.map (RibbonCat.cup s) = FramedHom.cup s := FramedHom.stacking.real_cup s

/-- The class functor carries the cap of the presented ribbon category to the class of the cap. -/
theorem classFunctor_map_cap (s : Bool) :
    classFunctor.map (RibbonCat.cap s) = FramedHom.cap s := FramedHom.stacking.real_cap s

/-- The class functor carries the cup of the opposite sign of the presented ribbon category to the
class of the cup of the opposite sign. -/
theorem classFunctor_map_cup' (s : Bool) :
    classFunctor.map (RibbonCat.cup' s) = FramedHom.cup' s := FramedHom.stacking.eval_cup' s

/-- The class functor carries the cap of the opposite sign of the presented ribbon category to the
class of the cap of the opposite sign. -/
theorem classFunctor_map_cap' (s : Bool) :
    classFunctor.map (RibbonCat.cap' s) = FramedHom.cap' s := FramedHom.stacking.eval_cap' s

/-- A morphism is its composite with identities on both sides. -/
private theorem id_comp_comp_id {C : Type*} [Category C] {X Y : C} (f : X ⟶ Y) :
    f = 𝟙 X ≫ f ≫ 𝟙 Y := by rw [Category.id_comp, Category.comp_id]

/-- The pairing of the one-letter words `[s]` and `[!s]` by the classes of the cup and the cap
of sign `s`. -/
@[instance_reducible]
noncomputable def pairing (s : Bool) : ExactPairing (of [s]) (of [!s]) :=
  @ExactPairing.ofFaithful FT RibbonCat _ _ _ _ wordFunctor _ _ (of [s]) (of [!s])
    (FramedHom.cap s) (FramedHom.cup s) (RibbonCat.pairing s)
    (((wordFunctor_map_eq_iff _ _).2 (classFunctor_map_cap s)).trans
      (id_comp_comp_id (RibbonCat.cap s)))
    (((wordFunctor_map_eq_iff _ _).2 (classFunctor_map_cup s)).trans
      (id_comp_comp_id (RibbonCat.cup s)))

/-- The pairing of the one-letter words `[!s]` and `[s]` by the classes of the cup and the cap
of sign `!s`. -/
@[instance_reducible]
noncomputable def pairing' (s : Bool) : ExactPairing (of [!s]) (of [s]) :=
  @ExactPairing.ofFaithful FT RibbonCat _ _ _ _ wordFunctor _ _ (of [!s]) (of [s])
    (FramedHom.cap' s) (FramedHom.cup' s) (RibbonCat.pairing' s)
    (((wordFunctor_map_eq_iff _ _).2 (classFunctor_map_cap' s)).trans
      (id_comp_comp_id (RibbonCat.cap' s)))
    (((wordFunctor_map_eq_iff _ _).2 (classFunctor_map_cup' s)).trans
      (id_comp_comp_id (RibbonCat.cup' s)))

/-- The class functor carries the braiding of the presented ribbon category to the braid in
which the strands of the first word cross in front of the strands of the second. -/
theorem classFunctor_map_braiding_hom (v w : List Bool) :
    classFunctor.map (β_ (ofList v) (ofList w)).hom = braid true v w :=
  (μ_comp_eq_comp_μ_iff _ _).1 (mapsToBraiding_braid_true v w)

/-- The class functor carries the twist of the strand directed downwards to the class of the
straight ribbon with one full turn. -/
theorem classFunctor_map_twistPt_true :
    classFunctor.map (twistPt true).hom = strandTwist true := FramedHom.stacking.real_twistPt

/-- The class functor carries the twist of a strand to the twisted ribbon on the strand. -/
theorem classFunctor_map_twistPt : ∀ s : Bool, classFunctor.map (twistPt s).hom = strandTwist s
  | true => classFunctor_map_twistPt_true
  | false => by
    refine (congrArg classFunctor.map (rightMate_twistPt true).symm).trans ?_
    unfold Pivotal.rightMate
    simp only [Functor.map_comp]
    erw [classFunctor_map_rightUnitor_inv, classFunctor_map_whiskerLeft,
      classFunctor_map_whiskerLeft, classFunctor_map_whiskerRight,
      classFunctor_map_associator_inv, classFunctor_map_whiskerRight,
      classFunctor_map_cup, classFunctor_map_cap,
      classFunctor_map_twistPt_true]
    rfl

/-- The class functor carries the twist of the presented ribbon category to the twisted ribbons
of the category of framed tangles. -/
theorem classFunctor_map_twistApp (v : List Bool) :
    classFunctor.map (twistApp (ofList v)) = twistHom v := by
  induction v with
  | nil => exact classFunctor.map_id _
  | cons s v ih =>
    have h : twistApp (ofList (s :: v)) = (β_ (pt s) (ofList v)).hom ≫
        (β_ (ofList v) (pt s)).hom ≫ ((twistPt s).hom ⊗ₘ twistApp (ofList v)) := by
      have h' := twistApp_tensor (pt s) (ofList v)
      rw [twistApp_pt] at h'
      exact h'.trans (Category.assoc _ _ _)
    refine (congrArg classFunctor.map h).trans ?_
    erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      classFunctor_map_braiding_hom [s] v, classFunctor_map_braiding_hom v [s],
      classFunctor_map_tensorHom, classFunctor_map_twistPt, ih]
    rfl

/-- The twisted ribbon on a one-letter word is the twisted ribbon on the strand. -/
theorem twistHom_singleton (s : Bool) : twistHom [s] = strandTwist s :=
  (classFunctor_map_twistApp [s]).symm.trans
    ((congrArg classFunctor.map (twistApp_pt s)).trans (classFunctor_map_twistPt s))

/-- The twisted ribbons are natural: they commute with every class of framed tangles. -/
theorem twistHom_naturality {v w : List Bool} (f : of v ⟶ of w) :
    f ≫ twistHom w = twistHom v ≫ f := by
  obtain ⟨g, rfl⟩ := exists_classFunctor_map_eq (v := ofList v) (w := ofList w) f
  rw [← classFunctor_map_twistApp, ← classFunctor_map_twistApp]
  exact (classFunctor.map_comp _ _).symm.trans
    ((congrArg classFunctor.map (twistApp_naturality g)).trans (classFunctor.map_comp _ _))

/-- The twisted ribbons are isomorphisms. -/
theorem isIso_twistHom (v : List Bool) : IsIso (twistHom v) := by
  rw [← classFunctor_map_twistApp]
  exact (inferInstance : IsIso (classFunctor.map (twistApp (ofList v))))

/-- The twisted ribbons are balanced with the braids: the twisted ribbon on the strands of two
words side by side is the double crossing of the two words, each time with the strands from the
bottom left in front, followed by the twisted ribbons on the two words. -/
theorem twistHom_append (u v : List Bool) :
    twistHom (u ++ v) = braid true u v ≫ braid true v u ≫ (twistHom u ⊗ₘ twistHom v) := by
  have h := congrArg classFunctor.map (RibbonCat.isTwist_twist (ofList u) (ofList v))
  refine ((classFunctor_map_twistApp (u ++ v)).symm.trans h).trans ?_
  erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    classFunctor_map_braiding_hom u v, classFunctor_map_braiding_hom v u,
    classFunctor_map_tensorHom, classFunctor_map_twistApp u, classFunctor_map_twistApp v]
  rfl

end FT

end TangleB
