import Canon.Lemmas.CircleCore.Comparisons
import Canon.Lemmas.CircleCore.Uniqueness.PlanarStates
import Canon.Lemmas.HigherFusion.GappedBoundary.PointUnderlying
import Canon.Lemmas.RefinedNotions.OnceExtended.TruncationModel

/-!
# Theories in the point

The strict functor from framed bordisms to the 3-category with identities alone has the trivial
category as its value at the bounding circle, and it is the image of every theory, also on closed
bordisms.

* `RefinedNotions.OnceExtended.nonempty_comparisons_point`
* `RefinedNotions.OnceExtended.exists_truncationTarget_hom_point`
-/

open CategoryTheory Limits MonoidalCategory Simplicial Opposite HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion HigherFusion.PointModels AdditionalLemmas
  AdditionalLemmas.Discs
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace RefinedNotions.OnceExtended

/-- The map to the point. -/
def toPoint (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) : A ⟶ point where
  app _ :=
    { app := fun _ => SSet.stdSimplex.isTerminalObj₀.from _
      naturality := fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
  naturality _ _ _ := NatTrans.ext (funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

theorem toPoint_unique {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (f g : A ⟶ point) : f = g :=
  NatTrans.ext (funext fun _ => NatTrans.ext
    (funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

theorem nonempty_unique_stdSimplex_zero (L) : Nonempty (Unique ((Δ[0] : SSet.{0}).obj L)) :=
  ⟨Types.isTerminalEquivUnique _
    (SSet.stdSimplex.isTerminalObj₀.isTerminalObj ((evaluation _ _).obj L) _)⟩

theorem isInjectivelyFibrant_point : IsInjectivelyFibrant (Functor.uncurry.obj point) :=
  fun _ B _ _ _ _ =>
    ⟨{ app := fun j => SSet.stdSimplex.isTerminalObj₀.from (B.obj j)
       naturality := fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ },
      NatTrans.ext (funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

/-- The trivial category is the value of the theory in the point. -/
theorem nonempty_comparisons_point (f : PBordFrGamma 3 3 ⟶ point) :
    Nonempty (Comparisons f Trivial) := by
  have h₀ (K L) : Nonempty (Unique (((point.obj (0 : ℕ)).obj K).obj L)) :=
    nonempty_unique_stdSimplex_zero L
  have hR' : IsSymmetricMonoidal point := isSymmetricMonoidal_const_stdSimplex 3
  obtain ⟨T⟩ := CircleCore.DiscFamily.nonempty_states (f := f) h₀ isInjectivelyFibrant_point hR'
  have hT (K) : Nonempty (IsTerminal ((Fill f circle).obj K)) := by
    have hu (L) : Nonempty (Unique (((Fill f circle).obj K).obj L)) :=
      ⟨⟨⟨((Fill f circle).map (toZero K.unop).op).app L
          (((Fill f circle).obj _).map (SimplexCategory.const L.unop ⦋0⦌ 0).op T)⟩, fun x =>
            Subtype.ext ((nonempty_unique_stdSimplex_zero L).some.instSubsingleton.elim _ _)⟩⟩
    exact ⟨IsTerminal.ofUniqueHom
      (fun Z => ⟨fun L => ↾fun _ => (hu L).some.default, fun _ _ _ => by
        ext; exact (hu _).some.instSubsingleton.elim _ _⟩)
      fun _ _ => by ext; exact (hu _).some.instSubsingleton.elim _ _⟩
  have := isEquivalence_toTrivial (Fill f circle) hT
  exact ⟨.ofValue h₀ isInjectivelyFibrant_point hR' T ((Functor.const _).obj ⟨1⟩)
    { product := fun _ => eqToIso (Subsingleton.elim _ _)
      natural := fun _ => Subsingleton.elim _ _
      isotopy := fun _ _ _ _ _ => rfl
      raise := fun _ _ _ _ _ => rfl
      assoc := fun _ _ _ _ _ _ _ _ => Subsingleton.elim _ _
      braiding := fun _ _ _ _ => Subsingleton.elim _ _
      disc := fun _ _ => ⟨eqToIso (Subsingleton.elim _ _)⟩ }⟩

/-- The restriction of the theory in the point to closed bordisms is the image of every truncation.
-/
theorem exists_truncationTarget_hom_point {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (T : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj) (f : PBordFrGamma 3 3 ⟶ point) :
    ∃ k : truncationTarget emptyBord T ⟶ loopGamma 1 point (objMap (f.app (0 : ℕ)) emptyBord),
      SSet.π₀.mk ((symmMonoidalFun.postcomp _ k).app (op ⦋0⦌) (truncation emptyBord T)) =
        SSet.π₀.mk (symmMonoidalFun.ofNatTrans (loopGammaMap 1 f rfl)) := by
  have he : objMap ((toPoint (symmMonoidalFun.resolution A)).app (0 : ℕ))
      (objMap ((symmMonoidalFun.strictify T).app (0 : ℕ)) emptyBord) =
        objMap (f.app (0 : ℕ)) emptyBord :=
    (nonempty_unique_stdSimplex_zero _).some.instSubsingleton.elim _ _
  obtain rfl := toPoint_unique f (symmMonoidalFun.strictify T ≫ toPoint _)
  refine ⟨loopGammaMap 1 (toPoint _) he, congrArg SSet.π₀.mk
    ((FurtherTheory.postcompObj_ofNatTrans _ _).trans (congrArg _ ?_))⟩
  exact (loopGammaMap_comp_eq rfl he rfl).symm

end RefinedNotions.OnceExtended

end
