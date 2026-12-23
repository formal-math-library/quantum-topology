import Canon.Lemmas.CobordismGeneral.Localisation.SmallUniverse
import Canon.Lemmas.RefinedNotions.WittSpectrum.FixedPoint
import Canon.Lemmas.RefinedNotions.WittSpectrum.WittClass
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.CondensedContext
import Canon.Lemmas.FurtherProofs.MultifusionClassification.WittClass

/-!
# Homotopy fixed points of the Witt 4-groupoid

The map `[-]` sends a homotopy fixed point of the 2-groupoid of non-degenerate braided fusion
categories over `sVec` to one of the 4-groupoid `Witt(sVec)`.  So over `ℂ` every component of this
4-groupoid has a homotopy fixed point.

## Main definitions

* `RefinedNotions.liftSpace`: a superspace in the universe of the 4-groupoid `Witt(sVec)`.

## Main results

* `RefinedNotions.exists_fixedPoint_component`: the homotopy fixed point in the component of a category
  with a parity.
* `RefinedNotions.exists_fixedPoint_eq`: every component has one.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite
open HigherCat HigherFusion SVectNondegenerate TensorCat ShortProofs.HigherFusion.WittVertices

namespace RefinedNotions

section General

variable {N W : Superspace.{u}} [SSet.KanComplex W.X]

/-- A homotopy fixed point of `N` gives one of `W` along a map of superspaces. -/
theorem exists_fixedPoint_map (F : (Superspace.mapSpace N W) _⦋0⦌)
    (φ : homotopyFixedPoints.universalSpace BZTwo.{u}.X ⟶ N.X)
    (hφ : ∀ {n : SimplexCategoryᵒᵖ} (z : BZTwo.{u}.X.obj n)
      (g : (homotopyFixedPoints.universalSpace BZTwo.{u}.X).obj n),
      φ.app n (smulApp BZTwo.X _ z g) = smulApp BZTwo.X N.X z (φ.app n g)) :
    ∃ f : (equivariantHom BZTwo.{u}.X (homotopyFixedPoints.universalSpace BZTwo.{u}.X)
        W.X).toSSet _⦋0⦌, ∀ e, f.1.app (op ⦋0⦌) (𝟙 _) e = F.1.app (op ⦋0⦌) (𝟙 _) (e, φ.app _ e) :=
  ⟨⟨{ app := fun c b => ↾fun e => F.1.app c b (e, φ.app c e)
      naturality := fun {c d} θ b => by
        ext e
        refine Eq.trans ?_ (ihom_app_map F.1 b θ (e, φ.app c e))
        exact congrArg (fun x => F.1.app d (b ≫ θ) (_, x)) (NatTrans.naturality_apply φ θ e) },
    fun c b z e => (congrArg (fun x => F.1.app c b (_, x)) (hφ z e)).trans
      (F.2 c b z (e, φ.app c e))⟩, fun _ => rfl⟩

/-- Homotopic maps of superspaces agree on the components of vertices. -/
theorem mk_app_eq {S : Superspace.{u}} {a b : (Superspace.mapSpace S W) _⦋0⦌}
    (h : SSet.π₀.mk a = SSet.π₀.mk b)
    (p : (homotopyFixedPoints.universalSpace BZTwo.{u}.X ⊗ S.X) _⦋0⦌) :
    SSet.π₀.mk (a.1.app (op ⦋0⦌) (𝟙 _) p) = SSet.π₀.mk (b.1.app (op ⦋0⦌) (𝟙 _) p) := by
  let _ := tensorModObj BZTwo.{u}.X (homotopyFixedPoints.universalSpace BZTwo.{u}.X) S.X
  let E := homotopyFixedPoints.universalSpace BZTwo.{u}.X ⊗ S.X
  have h1 := congrArg (SSet.mapπ₀ ((equivariantHom BZTwo.{u}.X E W.X).ι ≫ ihomEvalAt _ _ p)) h
  have e : ⦋0⦌.const ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  have h2 : E.map (⦋0⦌.const ⦋0⦌ 0).op p = p := by
    rw [e, op_id, Functor.map_id_apply]
  have h3 : SSet.π₀.mk (a.1.app (op ⦋0⦌) (𝟙 _) (E.map (⦋0⦌.const ⦋0⦌ 0).op p)) =
      SSet.π₀.mk (b.1.app (op ⦋0⦌) (𝟙 _) (E.map (⦋0⦌.const ⦋0⦌ 0).op p)) := h1
  rwa [h2] at h3

end General

section Witt

variable {k : Type u} [Field k] {P : SVectNondegenerate k} {θ : MonoidalInvolution P.carrier}
  (hθ : ∀ e, θ.toIdInvolution.app (P.embedding.obj e) =
    P.embedding.map ((parity k).toIdInvolution.app e))

omit hθ in
/-- The map `[-]` sends a category to its delooping. -/
theorem contextClass_vertex :
    (contextClass (positiveDelooping k) positiveDelooping_map_parity).hom.app (op ⦋0⦌)
      (ComposableArrows.mk₀ P) = ComposableArrows.mk₀ ((positiveDelooping k).obj P) :=
  ComposableArrows.ext₀ (congrArg
    (fun f => (WittContext.reindex f).obj ((positiveDelooping k).obj P))
    (Subsingleton.elim _ (id : Fin 1 → Fin 1)))

include hθ in
/-- The component of a category with a parity has a homotopy fixed point. -/
theorem exists_fixedPoint_component {W : Superspace.{u + 1}} [SSet.KanComplex W.X]
    (w : witt k ⟶ W) :
    ∃ f : (equivariantHom BZTwo.{u + 1}.X (homotopyFixedPoints.universalSpace BZTwo.{u + 1}.X)
        W.X).toSSet _⦋0⦌,
      SSet.π₀.mk (f.1.app (op ⦋0⦌) (𝟙 _) fun _ => oneApp BZTwo.X _) =
        SSet.mapπ₀ w.hom (WittContext.component ((positiveDelooping k).obj P)) := by
  obtain ⟨F, hF⟩ := (FurtherProofs.isWeakEquivalence_mapSpacePre (ofStrings k)
    (FurtherProofs.MultifusionClassification.isWeakEquivalence_ofStrings_nondegenerateSpace k)
      W).bijective_mapπ₀.2 (SSet.π₀.mk (Superspace.toMapSpace
        (contextClass (positiveDelooping k) positiveDelooping_map_parity ≫ w)))
  obtain ⟨F, rfl⟩ := SSet.π₀.mk_surjective F
  obtain ⟨f, hf⟩ := exists_fixedPoint_map F (fixedMap hθ) (fixedMap_smul hθ)
  refine ⟨f, ?_⟩
  refine (congrArg SSet.π₀.mk ((hf _).trans
    (congrArg (fun x => F.1.app (op ⦋0⦌) (𝟙 _) (_, x)) (fixedMap_one hθ)))).trans ?_
  refine (mk_app_eq (a := (Superspace.mapSpacePre (ofStrings k) W).app _ F) hF
    (fun _ => oneApp BZTwo.X _, ComposableArrows.mk₀ P)).trans ?_
  exact congrArg (fun x => SSet.π₀.mk (w.hom.app (op ⦋0⦌) x)) contextClass_vertex

/-- The class of the component of a category in the super Witt group is its own class. -/
theorem superClassOfComponent_positiveDelooping [IsAlgClosed k] [CharZero k]
    (P : SVectNondegenerate k) :
    superClassOfComponent (WittContext.component ((positiveDelooping k).obj P)) = P.superClass :=
  (superClass_eq_of_hom ((positiveUnit k).app P)).symm

end Witt

/-- **Every component of the Witt 4-groupoid over `ℂ` has a homotopy fixed point.** -/
theorem exists_fixedPoint_eq {W : Superspace.{1}} [SSet.KanComplex W.X] (w : witt ℂ ⟶ W)
    (c : SSet.π₀ (witt ℂ).X) :
    ∃ f : (equivariantHom BZTwo.{1}.X (homotopyFixedPoints.universalSpace BZTwo.{1}.X)
        W.X).toSSet _⦋0⦌,
      SSet.π₀.mk (f.1.app (op ⦋0⦌) (𝟙 _) fun _ => oneApp BZTwo.X _) = SSet.mapπ₀ w.hom c := by
  obtain ⟨P, θ, hθ, h⟩ := exists_parity_superClass_eq (superClassOfComponent c)
  obtain ⟨f, hf⟩ := exists_fixedPoint_component hθ w
  exact ⟨f, hf.trans (congrArg _ (superClassOfComponent_bijective.1
    ((superClassOfComponent_positiveDelooping P).trans h)))⟩

section Universe

/-- Strings of elements of `ℤ/2` in the lowest universe. -/
def lowerString {n : SimplexCategoryᵒᵖ} (z : BZTwo.{1}.X.obj n) : BZTwo.{0}.X.obj n :=
  (show Fin (n.unop.len + 1) ⥤ ParityCat.{1} from z) ⋙ SingleObj.mapHom Parity.{1} Parity.{0}
    (MulEquiv.ulift.symm.toMonoidHom.comp MulEquiv.ulift.toMonoidHom)

/-- Strings of elements of `ℤ/2` in the next universe. -/
def raiseString {n : SimplexCategoryᵒᵖ} (z : BZTwo.{0}.X.obj n) : BZTwo.{1}.X.obj n :=
  (show Fin (n.unop.len + 1) ⥤ ParityCat.{0} from z) ⋙ SingleObj.mapHom Parity.{0} Parity.{1}
    (MulEquiv.ulift.symm.toMonoidHom.comp MulEquiv.ulift.toMonoidHom)

/-- A superspace in the universe of the 4-groupoid `Witt(sVec)` over `ℂ`. -/
noncomputable def liftSpace (X : Superspace.{0}) : Superspace.{1} where
  X := SSet.uliftFunctor.{1, 0}.obj X.X
  mod :=
    { smul :=
        { app := fun n => ↾fun p => ULift.up (smulApp BZTwo.X X.X (lowerString p.1) p.2.down)
          naturality := fun m n θ => by
            ext p
            exact congrArg ULift.up
              (map_smulApp BZTwo.X X.X θ (lowerString p.1) p.2.down).symm }
      one_smul := by
        ext n p
        exact ULift.ext _ _ (oneApp_smulApp BZTwo.X X.X p.2.down)
      mul_smul := by
        ext n p
        exact ULift.ext _ _
          (mulApp_smulApp BZTwo.X X.X (lowerString p.1.1) (lowerString p.1.2) p.2.down) }

instance (X : Superspace.{0}) [SSet.KanComplex X.X] : SSet.KanComplex (liftSpace X).X :=
  CobordismGeneral.Localisation.kanComplex_ulift X.X

/-- A homotopy fixed point in the next universe is one. -/
theorem exists_lower_fixedPoint {W : Superspace.{0}} [SSet.KanComplex W.X]
    (f : (equivariantHom BZTwo.{1}.X (homotopyFixedPoints.universalSpace BZTwo.{1}.X)
      (liftSpace W).X).toSSet _⦋0⦌) (S : Superspace.{0}) :
    ∃ g : (Superspace.mapSpace S W) _⦋0⦌,
      ∀ s, f.1.app (op ⦋0⦌) (𝟙 _) (fun _ => oneApp BZTwo.X _) =
        ULift.up (g.1.app (op ⦋0⦌) (𝟙 _) (fun _ => oneApp BZTwo.X _, s)) :=
  ⟨⟨{ app := fun c b => ↾fun e => (f.1.app c b fun i => raiseString (e.1 i)).down
      naturality := fun {c d} θ b => by
        ext e
        exact congrArg ULift.down (ihom_app_map f.1 b θ fun i => raiseString (e.1 i)) },
    fun c b z e => congrArg ULift.down (f.2 c b (raiseString z) fun i => raiseString (e.1 i))⟩,
    fun _ => rfl⟩

/-- Points joined by a path in the next universe are joined by one. -/
theorem mk_eq_of_mk_up_eq {W : Superspace.{0}} {x y : W.X _⦋0⦌}
    (h : SSet.π₀.mk (X := (liftSpace W).X) (ULift.up x) = SSet.π₀.mk (ULift.up y)) :
    SSet.π₀.mk x = SSet.π₀.mk y :=
  congrArg (SSet.π₀.lift (X := (liftSpace W).X) (fun z => SSet.π₀.mk (X := W.X) z.down)
    fun _ _ e => SSet.π₀.sound (SSet.Edge.mk (X := W.X) e.edge.down (congrArg ULift.down e.src_eq)
      (congrArg ULift.down e.tgt_eq))) h

end Universe

end RefinedNotions
