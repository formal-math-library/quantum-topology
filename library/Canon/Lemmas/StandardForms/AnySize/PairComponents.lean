import Canon.StandardForms.AnySize.DiscPairs

/-!
# Theories with families of fillings of their circles

A theory on 1-manifolds and a family of 2-morphisms over the round discs fit together when the
family goes from the values of the theory on the boundary circles to its values on the empty
1-manifold.  These pairs are the pullback of the theories and the families over the values at the
two ends of the discs, and every theory on the noncompact part of the surfaces gives one.

## Main definitions

* `StandardForms.AnySize.fillingPairs E C`: the pairs that fit together.
* `StandardForms.AnySize.fillingPairs.theory`, `StandardForms.AnySize.fillingPairs.family`: the
  components of a pair.
* `StandardForms.AnySize.evalFillings E C`: the pair of a theory on the noncompact part.

## Main results

* `StandardForms.AnySize.fillingPairs.isPullback`
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits HigherCat Bundle
open CobordismLurie (liftGamma liftSSet)
open CobordismProgram (Ends UnitalArrowShape unitalArrowIndex unitalCellIndex lowIndex heightFace
  ncPart oneDimensional roundDiscs roundDiscFaces)
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace StandardForms.AnySize

section Agreement

variable {A B S T : SSet.{w}} {f : Fin 2 → (A ⟶ S)} {g : Fin 2 → (B ⟶ S)}

/-- The pairs of a simplex of `A` and a simplex of `B` whose two images in `S` agree. -/
def agreement (f : Fin 2 → (A ⟶ S)) (g : Fin 2 → (B ⟶ S)) : (A ⊗ B).Subcomplex where
  obj Δ := {p | ∀ j, (f j).app Δ p.1 = (g j).app Δ p.2}
  map θ p hp j := (NatTrans.naturality_apply (f j) θ p.1).trans
    ((congrArg (S.map θ) (hp j)).trans (NatTrans.naturality_apply (g j) θ p.2).symm)

/-- The map to the pairs of simplices that agree with the components `a` and `b`. -/
def agreement.lift (a : T ⟶ A) (b : T ⟶ B) (h : ∀ j, a ≫ f j = b ≫ g j) : T ⟶ agreement f g :=
  SSet.Subcomplex.lift (CartesianMonoidalCategory.lift a b) (by
    rintro Δ _ ⟨t, rfl⟩ j
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (h j) Δ) t)

end Agreement

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1))

/-- The values on the faces of the discs are those of the restricted theory. -/
theorem theoryRestrict_boundaryValues (j : Fin 2) :
    theoryRestrict E C ≫ boundaryValues E C j = discValues E C ≫ cellEnds C _ j := by
  have h : ∀ u u' (f : u ⟶ u'),
      (Prod.sectR (C := Ends) (some j) UnitalArrowShape ⋙ unitalCellIndex).map f =
        (unitalArrowIndex ⋙ lowIndex).map f := fun u u' f =>
    (Category.comp_id _).symm.trans (((heightFace j).naturality f).trans (Category.id_comp _))
  have h' := CategoryTheory.Functor.ext (h_obj := fun _ => rfl)
    (F := Prod.sectR (C := Ends) (some j) UnitalArrowShape ⋙ unitalCellIndex)
    (G := unitalArrowIndex ⋙ lowIndex) fun u u' f => (h u u' f).trans
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
  refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext ?_)
  funext m σ
  refine NatTrans.ext (funext fun q => ConcreteCategory.hom_ext _ _ fun a => ?_)
  let ψ := ((coherentNat.precomp (symmMonoidalFun.pointCell (liftGamma.{w} (ncPart E))) _).app Δ φ)
  have key : ∀ {Φ Φ' : UnitalArrowShape ⥤ SegalGamma × (Fin (1 + 1) → SimplexCategory)ᵒᵖ},
      Φ = Φ' → ∀ (x : ((Functor.uncurry.obj (liftGamma.{w} (ncPart E))).obj (Φ.obj σ.left)).obj q)
        (x' : ((Functor.uncurry.obj (liftGamma.{w} (ncPart E))).obj (Φ'.obj σ.left)).obj q),
        HEq x x' →
      HEq (((ψ.1 m (σ ⋙ Φ)).app q) ⟨x, a.2⟩) (((ψ.1 m (σ ⋙ Φ')).app q) ⟨x', a.2⟩) := by
    rintro Φ _ rfl x x' hx
    obtain rfl := eq_of_heq hx
    rfl
  refine Eq.symm ?_
  show ((Functor.uncurry.obj C).map (𝟙 _)).app q _ = _
  rw [CategoryTheory.Functor.map_id]
  refine eq_of_heq (key h' _ _ (heq_of_eq ?_))
  exact (congrArg
    (fun t : (Functor.uncurry.obj (ncPart E)).obj (unitalCellIndex.obj (some j, σ.left)) ⟶
        (Functor.uncurry.obj (ncPart E)).obj (unitalCellIndex.obj (some j, σ.left)) =>
      ULift.up ((ConcreteCategory.hom (t.app q))
        ((ConcreteCategory.hom (((roundDiscFaces E).app (some j, σ.left)).app q))
          (ULift.down a.1))))
    ((Functor.uncurry.obj (ncPart E)).map_id _)).symm

/-- The pairs of a theory on 1-manifolds and a family over the round discs that goes from the values
of the theory on the boundary circles to its values on the empty 1-manifold. -/
def fillingPairs : SSet.{w} :=
  agreement (boundaryValues E C) (cellEnds C _)

/-- The pair of a theory on the noncompact part of the surfaces. -/
def evalFillings : (symmMonoidalFun (liftGamma.{w} (ncPart E)) C).core ⟶ fillingPairs E C :=
  agreement.lift (theoryRestrict E C) (discValues E C) (theoryRestrict_boundaryValues E C)

namespace fillingPairs

variable {E C}

/-- The theory of a pair. -/
def theory : fillingPairs E C ⟶
    (symmMonoidalFun (liftGamma.{w} (oneDimensional E)) (C ⋙ truncation 1 1)).core :=
  (agreement (boundaryValues E C) (cellEnds C _)).ι ≫ fst _ _

/-- The family of 2-morphisms of a pair. -/
def family : fillingPairs E C ⟶ cellFamilies C (liftSSet.{w} (roundDiscs E : SSet.{0})) :=
  (agreement (boundaryValues E C) (cellEnds C _)).ι ≫ snd _ _

/-- At both ends of the discs the family has the values of the theory. -/
theorem theory_boundaryValues (j : Fin 2) :
    (theory : fillingPairs E C ⟶ _) ≫ boundaryValues E C j = family ≫ cellEnds C _ j :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2 j)

/-- Pairs are theories and families with the same values at both ends of every disc, and nothing
more. -/
theorem isPullback : IsPullback (family : fillingPairs E C ⟶ _) theory
    (lift (cellEnds C _ 0) (cellEnds C _ 1))
    (lift (boundaryValues E C 0) (boundaryValues E C 1)) := by
  refine ⟨⟨by rw [comp_lift, comp_lift, theory_boundaryValues, theory_boundaryValues]⟩,
    ⟨PullbackCone.IsLimit.mk _ (fun s => agreement.lift s.snd s.fst fun j => ?_)
      (fun s => rfl) (fun s => rfl) fun s m h₁ h₂ => ?_⟩⟩
  · have h := s.condition
    rw [comp_lift, comp_lift] at h
    fin_cases j
    exacts [congrArg (· ≫ fst _ _) h.symm, congrArg (· ≫ snd _ _) h.symm]
  · refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_)
    exact Prod.ext (congrArg (fun t => (ConcreteCategory.hom (t.app Δ)) x) h₂)
      (congrArg (fun t => (ConcreteCategory.hom (t.app Δ)) x) h₁)

end fillingPairs

end StandardForms.AnySize
