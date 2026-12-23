import Canon.Lemmas.Tangle.Ribbon.Eval
import Canon.Lemmas.Tangle.Ribbon.Functor
import Canon.Lemmas.Tangle.Ribbon.Unique
import Canon.Tangle.Category

/-!
# Realisations of the presented ribbon category by framed tangles

The ribbon category `TangleB.RibbonCat` presented by crossings, cups and caps has the universal
property of the category of framed tangles: a ribbon category with a chosen object receives a
braided monoidal functor from it which preserves the twist and sends the generating strand to
the object, and two such functors are isomorphic by exactly one monoidal natural isomorphism
that is the identity at the generating strand.

A realisation (`TangleB.RibbonCat.Realisation`) is a bijection from the morphisms of the
presented category to the classes of framed tangles which carries the structure of the presented
category to stacking, juxtaposition and the elementary framed tangles. With a realisation the
presented category is the category of framed tangles (`Realisation.isFramedTangleCategory`), and
the universal property of the category of framed tangles follows (`Realisation.universal`).
-/

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat

namespace TangleB

namespace RibbonCat

/-! ### The duals of the strands -/

theorem coevaluation_pt (s : Bool) : η_ (pt s) ((pt s)ᘁ) = cup s := by
  exact congrArg proj.map (homMk_congr (by
    simp [Word.comp, Word.ofEq, Word.whiskerLeft, Word.whiskerRight, Word.gen]))

theorem evaluation_pt (s : Bool) : ε_ (pt s) ((pt s)ᘁ) = cap s := by
  exact congrArg proj.map (homMk_congr (by
    simp [Word.comp, Word.ofEq, Word.whiskerLeft, Word.whiskerRight, Word.gen, Slab.addLeft,
      Slab.addRight]
    rfl))

/-! ### Associators and unitors -/

theorem associator_hom_eq (u v w : RibbonCat) :
    (α_ u v w).hom =
      eqToHom (show ((u ⊗ v) ⊗ w : RibbonCat) = u ⊗ (v ⊗ w) from List.append_assoc u v w) := by
  have h : ∀ {X Y : Diag} (e : X.as = Y.as),
      proj.map (homMk (Word.ofEq e)) = eqToHom (show proj.obj X = proj.obj Y from e) := by
    intro X Y e
    obtain rfl : X = Y := e
    rfl
  exact h _

theorem leftUnitor_hom_eq (v : RibbonCat) : (λ_ v).hom = 𝟙 v := rfl

theorem rightUnitor_hom_eq (v : RibbonCat) :
    (ρ_ v).hom = eqToHom (show (v ⊗ 𝟙_ RibbonCat : RibbonCat) = v from List.append_nil v) := by
  have h : ∀ {X Y : Diag} (e : X.as = Y.as),
      proj.map (homMk (Word.ofEq e)) = eqToHom (show proj.obj X = proj.obj Y from e) := by
    intro X Y e
    obtain rfl : X = Y := e
    rfl
  exact h _

/-! ### Realisations by framed tangles -/

/-- A realisation of the presented ribbon category by framed tangles: a bijection from the
morphisms of the presented category to the classes of framed tangles, which carries identities to
vertical strands, composition to stacking, the tensor product to juxtaposition, the generators to
the crossings, the cups and the caps, and the positive curl of the strand directed downwards to
the strand with one full turn of the framing. -/
structure Realisation where
  /-- the class of framed tangles of a morphism -/
  cls : ∀ {v w : RibbonCat}, (v ⟶ w) → FramedHom v w
  /-- every class is the class of exactly one morphism -/
  bijective : ∀ v w : RibbonCat, Function.Bijective (cls : (v ⟶ w) → FramedHom v w)
  /-- identities are vertical strands -/
  cls_id : ∀ v : RibbonCat, (cls (𝟙 v)).IsClassOf (FramedTangleB.strands v)
  /-- composition is stacking -/
  isComp_iff : ∀ {u v w : RibbonCat} (f : u ⟶ v) (g : v ⟶ w) (h : FramedHom u w),
    (cls f).IsComp (cls g) h ↔ h = cls (f ≫ g)
  /-- the tensor product is juxtaposition -/
  isTensor_iff : ∀ {u v w z : RibbonCat} (f : u ⟶ v) (g : w ⟶ z)
    (h : FramedHom (u ⊗ w : RibbonCat) (v ⊗ z : RibbonCat)),
    (cls f).IsTensor (cls g) h ↔ h = cls (f ⊗ₘ g)
  /-- the positive crossings -/
  cls_X : ∀ s t : Bool, (cls (X s t).hom).IsClassOf (FramedTangleB.crossing true (!s) (!t))
  /-- the cups -/
  cls_cup : ∀ s : Bool, (cls (cup s)).IsClassOf (FramedTangleB.cup s)
  /-- the caps -/
  cls_cap : ∀ s : Bool, (cls (cap s)).IsClassOf (FramedTangleB.cap s)
  /-- the positive curl of the strand directed downwards is one full turn of the framing -/
  cls_twistPt : (cls (twistPt true).hom).IsClassOf (FramedTangleB.twist 1)

namespace Realisation

theorem cls_eqToHom (R : Realisation) {v w : RibbonCat} (h : v = w) :
    (R.cls (eqToHom h)).IsClassOf (FramedTangleB.strands v) := by
  subst h
  exact R.cls_id v

theorem cls_eqToHom' (R : Realisation) {v w : RibbonCat} (h : v = w) :
    (R.cls (eqToHom h)).IsClassOf (FramedTangleB.strands w) := by
  subst h
  exact R.cls_id v

/-- With a realisation by framed tangles, the presented ribbon category is the category of
framed tangles, and its twist is the twist of framed tangles. -/
theorem isFramedTangleCategory (R : Realisation) :
    @IsFramedTangleCategory (inferInstance : Category RibbonCat)
      (inferInstance : MonoidalCategory RibbonCat) (inferInstance : BraidedCategory RibbonCat)
      (inferInstance : RightRigidCategory RibbonCat) twist := by
  refine ⟨fun {v w} f => R.cls f, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ => rfl, rfl, R.bijective, R.cls_id, R.isComp_iff, R.isTensor_iff, ?_, ?_, ?_⟩
    · intro (u : RibbonCat) (v : RibbonCat) (w : RibbonCat)
      have h := R.cls_eqToHom (show ((u ⊗ v) ⊗ w : RibbonCat) = u ⊗ (v ⊗ w) from
        List.append_assoc u v w)
      rw [← associator_hom_eq] at h
      exact h
    · intro v
      exact R.cls_id v
    · intro (v : RibbonCat)
      have h := R.cls_eqToHom' (show (v ⊗ 𝟙_ RibbonCat : RibbonCat) = v from List.append_nil v)
      rw [← rightUnitor_hom_eq] at h
      exact h
  · intro s t
    have h := R.cls_X s t
    rw [← braiding_pt_pt] at h
    exact h
  · refine ⟨isTwist_twist, ?_⟩
    have h := R.cls_twistPt
    rw [← twistApp_pt, ← twist_hom_app] at h
    exact h
  · intro s
    refine ⟨rfl, ?_, ?_⟩
    · have h := R.cls_cup s
      rw [← coevaluation_pt] at h
      exact h
    · have h := R.cls_cap s
      rw [← evaluation_pt] at h
      exact h

end Realisation

end RibbonCat

end TangleB
