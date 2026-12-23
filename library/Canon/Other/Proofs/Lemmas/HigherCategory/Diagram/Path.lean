import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Space
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.PreTrivial
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.MappingSpace

/-!
# Diagrams of paths

The paths in the values of an injectively fibrant diagram of simplicial sets form an injectively
fibrant diagram, and evaluation at either end is a levelwise weak equivalence to the diagram.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

variable {J : Type} [SmallCategory J]

/-- Evaluation at the point of a point is an isomorphism. -/
theorem isIso_evalVertex_point (x : (Δ[0] : SSet.{u}) _⦋0⦌) (Z : SSet.{u}) :
    IsIso (evalVertex x Z) := by
  refine ⟨curry (snd _ _), uncurry_injective ?_, ?_⟩
  · rw [uncurry_natural_left, uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd,
      uncurry_id_eq_ev, evalVertex, ← Category.assoc]
    refine (congrArg (· ≫ (ihom.ev _).app Z) ?_).trans (Category.id_comp _)
    exact CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by simp)
  · have e : curry (snd (Δ[0] : SSet.{u}) Z) ≫ lift (SSet.const x) (𝟙 _) =
        lift (SSet.const x) (𝟙 _) ≫ Δ[0] ◁ curry (snd (Δ[0] : SSet.{u}) Z) := by
      ext; simp
    rw [evalVertex, ← Category.assoc, e, Category.assoc, whiskerLeft_curry_ihom_ev_app,
      CartesianMonoidalCategory.lift_snd]

/-- The paths in the values of a diagram. -/
noncomputable abbrev pathDiagram (X : J ⥤ SSet.{u}) : J ⥤ SSet.{u} := X ⋙ ihom Δ[1]

namespace pathDiagram

/-- The ends of the paths. -/
noncomputable def eval (X : J ⥤ SSet.{u}) (e : Fin 2) : pathDiagram X ⟶ X where
  app j := evalVertex (SSet.stdSimplex.obj₀Equiv.symm e) (X.obj j)
  naturality _ _ a := ihom_map_evalVertex (X.map a) _

/-- Evaluation at an end is at every index a trivial fibration on a diagram of Kan complexes. -/
theorem rlp_monomorphisms_eval {X : J ⥤ SSet.{u}} (hX : ∀ j, SSet.KanComplex (X.obj j))
    (e : Fin 2) (j : J) : (MorphismProperty.monomorphisms SSet.{u}).rlp ((eval X e).app j) := by
  let x : (Δ[1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm e
  let t : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let p : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const x
  have hp : p ≫ SSet.stdSimplex.isTerminalObj₀.from _ = 𝟙 _ :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hw : IsWeakEquivalence p :=
    (IsWeakEquivalence.comp_iff_left IsWeakEquivalence.stdSimplex_one).1
      (hp ▸ IsWeakEquivalence.id _)
  have : Mono p := mono_of_mono_fac hp
  have h := pre_evalVertex p t (X.obj j)
  rw [show p.app _ t = x by simp [p]] at h
  have := isIso_evalVertex_point t (X.obj j)
  change (MorphismProperty.monomorphisms SSet.{u}).rlp (evalVertex x (X.obj j))
  rw [← h]
  intro K L i hi
  have := rlp_monomorphisms_pre_app_of_isWeakEquivalence p hw (hX j) i hi
  infer_instance

/-- Evaluation at an end is a levelwise weak equivalence on a diagram of Kan complexes. -/
theorem isLevelwiseWeakEquivalence_eval {X : J ⥤ SSet.{u}}
    (hX : ∀ j, SSet.KanComplex (X.obj j)) (e : Fin 2) :
    IsLevelwiseWeakEquivalence (eval X e) := fun j ↦ .of_rlp (rlp_monomorphisms_eval hX e j)

/-- The paths of an injectively fibrant diagram form one. -/
theorem isInjectivelyFibrant {X : J ⥤ SSet.{u}} (hX : IsInjectivelyFibrant X) :
    IsInjectivelyFibrant (pathDiagram X) := by
  intro A B i hi hw u
  have hm : ∀ {Q R : SSet.{u}} (k : Q ⟶ R) [Mono k], Mono ((Δ[1] : SSet.{u}) ◁ k) :=
    fun {Q R} k _ ↦ ⟨fun g h w ↦ CartesianMonoidalCategory.hom_ext _ _
      (by simpa using w =≫ fst _ _)
      ((cancel_mono k).1 (by simpa using w =≫ snd _ _))⟩
  have : ∀ j, Mono ((Functor.whiskerRight i (tensorLeft (Δ[1] : SSet.{u}))).app j) := fun j ↦
    hm (i.app j)
  let u' : A ⋙ tensorLeft (Δ[1] : SSet.{u}) ⟶ X :=
    { app := fun j ↦ uncurry (u.app j)
      naturality := fun j j' a ↦ (uncurry_natural_left _ _).symm.trans
        ((congrArg uncurry (u.naturality a)).trans (uncurry_natural_right _ _)) }
  obtain ⟨v, hv⟩ := hX (Functor.whiskerRight i (tensorLeft (Δ[1] : SSet.{u})))
    (NatTrans.mono_of_mono_app _) (fun j ↦ (hw j).whiskerLeft _) u'
  refine ⟨
    { app := fun j ↦ curry (v.app j)
      naturality := fun j j' a ↦ (curry_natural_left _ _).symm.trans
        ((congrArg curry (v.naturality a)).trans (curry_natural_right _ _)) },
    NatTrans.ext (funext fun j ↦ ?_)⟩
  refine (curry_natural_left _ _).symm.trans ((congrArg curry (NatTrans.congr_app hv j)).trans ?_)
  exact curry_uncurry _

end pathDiagram

end Canon
