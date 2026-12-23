/-
The Deligne–Kelly tensor product by equivalences that are natural in the target.
-/
import Canon.TensorCat.DeligneKelly

/-!
# The Deligne–Kelly tensor product by natural equivalences

The Deligne–Kelly tensor product of `C` and `D` is characterised by equivalences between the right
exact functors `P ⥤ E` and the bilinear functors `C × D → E` that are natural in the finitely
cocomplete category `E`.  By the Yoneda argument such equivalences are composition with one bilinear
functor `C × D → P`, the one that belongs to the identity of `P`.

## Main definitions

* `TensorCat.NaturalRexEquivalence k C D P`: equivalences natural in the target.

## Main results

* `TensorCat.exists_isDeligneKellyProduct_iff`: they exist exactly for the Deligne–Kelly tensor
  products of `C` and `D`.
-/

open CategoryTheory CategoryTheory.Limits

namespace TensorCat

universe w v u

variable (k : Type w) [CommRing k]
  (C D P : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [Category.{v} D] [Preadditive D]
  [Linear k D] [Category.{v} P] [Preadditive P] [Linear k P]

section

variable (E E' : Type u) [Category.{v} E] [Preadditive E] [Linear k E] [Category.{v} E']
  [Preadditive E'] [Linear k E']

/-- Composition of right exact functors out of `P` with right exact functors. -/
def postRex : (rexFunctors k E E').FullSubcategory ⥤
    (rexFunctors k P E).FullSubcategory ⥤ (rexFunctors k P E').FullSubcategory where
  obj G := (rexFunctors k P E').lift
    ((rexFunctors k P E).ι ⋙ (Functor.whiskeringRight P E E').obj G.obj)
    fun F => rexFunctors_comp k E' F.property G.property
  map θ := { app := fun F => ObjectProperty.homMk (Functor.whiskerLeft F.obj θ.hom) }

/-- Composition of bilinear functors with right exact functors. -/
def postBilinear : (rexFunctors k E E').FullSubcategory ⥤
    (rexBifunctors k C D E).FullSubcategory ⥤ (rexBifunctors k C D E').FullSubcategory where
  obj G := (rexBifunctors k C D E').lift ((rexBifunctors k C D E).ι ⋙
    (Functor.whiskeringRight C _ _).obj ((Functor.whiskeringRight D E E').obj G.obj))
    fun F => ⟨fun c => rexFunctors_comp k E' (F.property.1 c) G.property,
      fun d => rexFunctors_comp k E' (F.property.2 d) G.property⟩
  map θ :=
    { app F := ObjectProperty.homMk
        (Functor.whiskerLeft F.obj ((Functor.whiskeringRight D E E').map θ.hom))
      naturality F F' f := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun c =>
        NatTrans.ext <| funext fun d => θ.hom.naturality ((f.hom.app c).app d) }

end

/-- Equivalences between the groupoid of right exact functors `P ⥤ E` and the groupoid of bilinear
functors `C × D → E`, for every finitely cocomplete `k`-linear category `E`, that are natural in
`E`: they commute with composition with right exact functors `E ⥤ E'` up to isomorphisms, which are
natural in these functors. -/
structure NaturalRexEquivalence where
  /-- The equivalence for a target. -/
  equiv (E : Type u) [Category.{v} E] [Preadditive E] [Linear k E] [HasFiniteColimits E] :
    Core (rexFunctors k P E).FullSubcategory ≌ Core (rexBifunctors k C D E).FullSubcategory
  /-- The equivalences commute with composition with a right exact functor. -/
  comparison {E E' : Type u} [Category.{v} E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [Category.{v} E'] [Preadditive E'] [Linear k E'] [HasFiniteColimits E']
    (G : (rexFunctors k E E').FullSubcategory) :
    ((postRex k P E E').obj G).core ⋙ (equiv E').functor ≅
      (equiv E).functor ⋙ ((postBilinear k C D E E').obj G).core
  /-- This is natural in the right exact functor. -/
  naturality {E E' : Type u} [Category.{v} E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
    [Category.{v} E'] [Preadditive E'] [Linear k E'] [HasFiniteColimits E']
    {G G' : (rexFunctors k E E').FullSubcategory} (θ : G ≅ G') :
    Functor.isoWhiskerRight ((postRex k P E E').mapIso θ).core (equiv E').functor ≪≫
        comparison G' =
      comparison G ≪≫
        Functor.isoWhiskerLeft (equiv E).functor ((postBilinear k C D E E').mapIso θ).core

namespace NaturalRexEquivalence

variable {k C D P} [HasFiniteColimits P] (Φ : NaturalRexEquivalence k C D P)

/-- The bilinear functor that belongs to the identity. -/
def universal : (rexBifunctors k C D P).FullSubcategory :=
  ((Φ.equiv P).functor.obj ⟨⟨𝟭 P, inferInstance, inferInstance, inferInstance⟩⟩).of

/-- The equivalences are composition with the bilinear functor that belongs to the identity. -/
def isoRestrictRex (E : Type u) [Category.{v} E] [Preadditive E] [Linear k E]
    [HasFiniteColimits E] :
    (Φ.equiv E).functor ≅ (restrictRex k E Φ.universal.obj Φ.universal.property).core :=
  NatIso.ofComponents
    (fun G => (Φ.comparison G.of).app ⟨⟨𝟭 P, inferInstance, inferInstance, inferInstance⟩⟩)
    fun θ => congrArg (fun α => α.hom.app ⟨⟨𝟭 P, inferInstance, inferInstance, inferInstance⟩⟩)
      (Φ.naturality θ.iso)

/-- The bilinear functor that belongs to the identity exhibits `P` as a Deligne–Kelly tensor product
of `C` and `D`. -/
theorem isDeligneKellyProduct : IsDeligneKellyProduct k Φ.universal.obj where
  hasFiniteColimits := inferInstance
  rexBifunctor := Φ.universal.property
  isEquivalence E _ _ _ _ := Functor.isEquivalence_of_iso (Φ.isoRestrictRex E)

end NaturalRexEquivalence

variable {k C D P}

/-- Composition with the bilinear functor of a Deligne–Kelly tensor product is a family of
equivalences that is natural in the target. -/
noncomputable def IsDeligneKellyProduct.naturalRexEquivalence {T : C ⥤ D ⥤ P}
    (h : IsDeligneKellyProduct k T) : NaturalRexEquivalence k C D P where
  equiv E _ _ _ _ :=
    have := h.isEquivalence E
    (restrictRex k E T h.rexBifunctor).core.asEquivalence
  comparison _ := Iso.refl _
  naturality _ := Iso.ext <| NatTrans.ext <| funext fun _ =>
    (Category.comp_id _).trans (Eq.trans (Core.hom_ext rfl) (Category.id_comp _).symm)

/-- **The Deligne–Kelly tensor product by natural equivalences**: a finitely cocomplete category `P`
is a Deligne–Kelly tensor product of `C` and `D` exactly if the right exact functors `P ⥤ E` and the
bilinear functors `C × D → E` are equivalent, naturally in the finitely cocomplete category `E`. -/
theorem exists_isDeligneKellyProduct_iff :
    (∃ T : C ⥤ D ⥤ P, IsDeligneKellyProduct k T) ↔
      HasFiniteColimits P ∧ Nonempty (NaturalRexEquivalence k C D P) :=
  ⟨fun ⟨_, h⟩ => ⟨h.hasFiniteColimits, ⟨h.naturalRexEquivalence⟩⟩,
    fun ⟨_, ⟨Φ⟩⟩ => ⟨_, Φ.isDeligneKellyProduct⟩⟩

end TensorCat
