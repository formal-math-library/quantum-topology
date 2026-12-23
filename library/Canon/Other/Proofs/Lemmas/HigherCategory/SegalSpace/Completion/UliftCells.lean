import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.Diagram.Ulift

/-!
# The cells of completions in a larger universe

The shapes along which completions attach cells, and hence the cells, are the same in every
universe.

## Main results

* `Canon.MultiSimplicialSpace.nonempty_arrowIso_ulift_completionCell`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon

open SimplicialSpace

/-- A discrete simplicial space in a larger universe. -/
def discreteSpaceUliftIso {K : SSet.{0}} {K' : SSet.{u}}
    (e : SSet.uliftFunctor.{u, 0}.obj K ≅ K') :
    discreteSpace K ⋙ SSet.uliftFunctor.{u, 0} ≅ discreteSpace K' :=
  NatIso.ofComponents (fun a ↦ (Functor.const SimplexCategoryᵒᵖ).mapIso (e.app a)) fun {a b} g ↦ by
    refine SSet.hom_ext fun m ↦ ?_
    exact e.hom.naturality g

/-- A map of discrete simplicial spaces in a larger universe. -/
def discreteSpaceUliftArrowIso {K L : SSet.{0}} {c : K ⟶ L} {K' L' : SSet.{u}} {c' : K' ⟶ L'}
    (e : Arrow.mk (SSet.uliftFunctor.{u, 0}.map c) ≅ Arrow.mk c') :
    Arrow.mk (Functor.whiskerRight (discreteSpaceMap c) SSet.uliftFunctor.{u, 0}) ≅
      Arrow.mk (discreteSpaceMap c') :=
  Arrow.isoMk (discreteSpaceUliftIso (Arrow.leftFunc.mapIso e))
    (discreteSpaceUliftIso (Arrow.rightFunc.mapIso e))
    (NatTrans.ext (funext fun a ↦ SSet.hom_ext fun _ ↦ NatTrans.congr_app (Arrow.w e.hom) a))

/-- The pushouts of standard simplices in a larger universe. -/
theorem exists_pushoutUliftIso {P Q R : SSet.{0}} {P' Q' R' : SSet.{u}} {f : P ⟶ Q} {g : P ⟶ R}
    {f' : P' ⟶ Q'} {g' : P' ⟶ R'} (eP : SSet.uliftFunctor.{u, 0}.obj P ≅ P')
    (eQ : SSet.uliftFunctor.{u, 0}.obj Q ≅ Q') (eR : SSet.uliftFunctor.{u, 0}.obj R ≅ R')
    (hf : SSet.uliftFunctor.{u, 0}.map f ≫ eQ.hom = eP.hom ≫ f')
    (hg : SSet.uliftFunctor.{u, 0}.map g ≫ eR.hom = eP.hom ≫ g') :
    ∃ e : SSet.uliftFunctor.{u, 0}.obj (pushout f g) ≅ pushout f' g',
      SSet.uliftFunctor.{u, 0}.map (pushout.inl f g) ≫ e.hom = eQ.hom ≫ pushout.inl f' g' ∧
      SSet.uliftFunctor.{u, 0}.map (pushout.inr f g) ≫ e.hom = eR.hom ≫ pushout.inr f' g' := by
  let U := SSet.uliftFunctor.{u, 0}
  have h := ((IsPushout.of_hasPushout f g).map U).of_iso eP eQ eR (Iso.refl _) hf hg
    (inl' := eQ.inv ≫ U.map (pushout.inl _ _)) (inr' := eR.inv ≫ U.map (pushout.inr _ _))
    (by simp) (by simp)
  refine ⟨h.isoPushout, ?_, ?_⟩
  · have := h.inl_isoPushout_hom
    rwa [Category.assoc, Iso.inv_comp_eq] at this
  · have := h.inr_isoPushout_hom
    rwa [Category.assoc, Iso.inv_comp_eq] at this

/-- The maps of standard simplices in a larger universe. -/
theorem stdSimplexUliftIso_naturality {a b : ℕ}
    (f : (⦋a⦌ : SimplexCategory) ⟶ ⦋b⦌) :
    SSet.uliftFunctor.{u, 0}.map (SSet.stdSimplex.{0}.map f) ≫
        (SSet.stdSimplexUliftIso.{u} b).hom =
      (SSet.stdSimplexUliftIso.{u} a).hom ≫ SSet.stdSimplex.{u}.map f :=
  rfl

/-- The first vertex of the walking chain of invertible edges in a larger universe. -/
theorem nonempty_arrowIso_ulift_invertibleChainVertex :
    Nonempty (Arrow.mk (SSet.uliftFunctor.{u, 0}.map invertibleChainVertex.{0}) ≅
      Arrow.mk invertibleChainVertex.{u}) := by
  let U := SSet.uliftFunctor.{u, 0}
  obtain ⟨e, hl, hr⟩ := exists_pushoutUliftIso.{u} (SSet.stdSimplexUliftIso 1)
    (SSet.stdSimplexUliftIso 2) (SSet.stdSimplexUliftIso 0)
    (stdSimplexUliftIso_naturality (SimplexCategory.δ (1 : Fin 3)))
    (stdSimplexUliftIso_naturality (SimplexCategory.σ (0 : Fin 1)))
  have hedge : ∀ i, U.map (retractionShapeEdge.{0} i) ≫ e.hom =
      (SSet.stdSimplexUliftIso 1).hom ≫ retractionShapeEdge.{u} i := fun i ↦ by
    rw [retractionShapeEdge, U.map_comp, Category.assoc, hl, ← Category.assoc,
      stdSimplexUliftIso_naturality (SimplexCategory.δ i), Category.assoc]
  obtain ⟨e', hl', -⟩ := exists_pushoutUliftIso.{u} (SSet.stdSimplexUliftIso 1) e e
    (hedge 0) (hedge 2)
  refine ⟨Arrow.isoMk (SSet.stdSimplexUliftIso 0) e' ?_⟩
  change (SSet.stdSimplexUliftIso 0).hom ≫ invertibleChainVertex.{u} =
    U.map invertibleChainVertex.{0} ≫ e'.hom
  rw [invertibleChainVertex, invertibleChainVertex, U.map_comp, Category.assoc, hl',
    ← Category.assoc, ← Category.assoc, hr]

namespace MultiSimplicialSpace

variable {n : ℕ}

/-- A spread simplicial space in a larger universe. -/
def alongDirectionUliftIso (i : Fin n) (k : MultiSimplex n) {S : SimplicialSpace.{0}}
    {S' : SimplicialSpace.{u}} (e : S ⋙ SSet.uliftFunctor.{u, 0} ≅ S') :
    (alongDirection i k).obj S ⋙ SSet.uliftFunctor.{u, 0} ≅ (alongDirection i k).obj S' :=
  NatIso.ofComponents (fun b ↦ NatIso.ofComponents (fun m ↦ Equiv.toIso
    { toFun z := (⟨z.down.1.down⟩, (e.app (op (b.unop i))).hom.app m ⟨z.down.2⟩)
      invFun z := ⟨(⟨z.1.down⟩, ((e.app (op (b.unop i))).inv.app m z.2).down)⟩
      left_inv z := ULift.ext _ _ (Prod.ext rfl (congrArg ULift.down
        (ConcreteCategory.congr_hom (NatTrans.congr_app (e.app (op (b.unop i))).hom_inv_id m)
          ⟨z.down.2⟩)))
      right_inv z := Prod.ext rfl
        (ConcreteCategory.congr_hom (NatTrans.congr_app (e.app (op (b.unop i))).inv_hom_id m)
          z.2) }) fun {m m'} h ↦ by
      ext z
      have key : ∀ x : (S.obj (op (b.unop i))).obj m,
          (e.app (op (b.unop i))).hom.app m' ⟨(S.obj (op (b.unop i))).map h x⟩ =
            (S'.obj (op (b.unop i))).map h ((e.app (op (b.unop i))).hom.app m ⟨x⟩) := fun x ↦
        NatTrans.naturality_apply (e.app (op (b.unop i))).hom h ⟨x⟩
      exact Prod.ext rfl (key z.down.2))
    fun {b b'} g ↦ by
    refine SSet.hom_ext fun m ↦ ?_
    ext z
    have key : ∀ x : (S.obj (op (b.unop i))).obj m,
        (e.hom.app (op (b'.unop i))).app m ⟨(S.map (g.unop i).op).app m x⟩ =
          (S'.map (g.unop i).op).app m ((e.hom.app (op (b.unop i))).app m ⟨x⟩) := fun x ↦
      ConcreteCategory.congr_hom (NatTrans.congr_app (e.hom.naturality (g.unop i).op) m) ⟨x⟩
    exact Prod.ext rfl (key z.down.2)

/-- A map of spread simplicial spaces in a larger universe. -/
def alongDirectionUliftArrowIso (i : Fin n) (k : MultiSimplex n) {S T : SimplicialSpace.{0}}
    {c : S ⟶ T} {S' T' : SimplicialSpace.{u}} {c' : S' ⟶ T'}
    (e : Arrow.mk (Functor.whiskerRight c SSet.uliftFunctor.{u, 0}) ≅ Arrow.mk c') :
    Arrow.mk (Functor.whiskerRight ((alongDirection i k).map c) SSet.uliftFunctor.{u, 0}) ≅
      Arrow.mk ((alongDirection i k).map c') :=
  Arrow.isoMk (alongDirectionUliftIso i k (Arrow.leftFunc.mapIso e))
    (alongDirectionUliftIso i k (Arrow.rightFunc.mapIso e)) (by
    refine NatTrans.ext (funext fun b ↦ SSet.hom_ext fun m ↦ ?_)
    ext z
    have key : ∀ x : (S.obj (op (b.unop i))).obj m,
        (c'.app (op (b.unop i))).app m ((e.hom.left.app (op (b.unop i))).app m ⟨x⟩) =
          (e.hom.right.app (op (b.unop i))).app m ⟨(c.app (op (b.unop i))).app m x⟩ := fun x ↦
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (NatTrans.congr_app (Arrow.w e.hom) (op (b.unop i))) m) ⟨x⟩
    exact Prod.ext rfl (key z.down.2))

/-- A corepresented multi-simplicial space in a larger universe. -/
def uliftCorepUliftIso (k : (MultiSimplex n)ᵒᵖ) :
    mapSpace.uliftCorep.{0} k ⋙ SSet.uliftFunctor.{u, 0} ≅ mapSpace.uliftCorep.{u} k :=
  NatIso.ofComponents fun _ ↦ NatIso.ofComponents fun _ ↦ Equiv.toIso
    { toFun z := ⟨z.down.down⟩
      invFun z := ⟨⟨z.down⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- The shapes of fibration cells in a larger universe. -/
theorem nonempty_arrowIso_ulift_fibrationShape (s : FibrationShape n) :
    Nonempty (Arrow.mk (Functor.whiskerRight s.arrow.{0}.hom SSet.uliftFunctor.{u, 0}) ≅
      Arrow.mk s.arrow.{u}.hom) := by
  cases s with
  | level k =>
    let U := (Functor.whiskeringRight (MultiSimplex n)ᵒᵖ _ _).obj SSet.uliftFunctor.{u, 0}
    exact ⟨Arrow.isoMk ((initialIsInitial.isInitialObj U).uniqueUpToIso initialIsInitial)
      (uliftCorepUliftIso (op k)) ((initialIsInitial.isInitialObj U).hom_ext _ _)⟩
  | boundary i k a =>
    exact ⟨alongDirectionUliftArrowIso i k
      (discreteSpaceUliftArrowIso (SSet.boundaryUliftArrowIso a))⟩

/-- The union of two faces in a larger universe. -/
noncomputable def pairShapeUliftArrowIso {p q N : SimplexCategory} (v : p ⟶ N) (w : q ⟶ N) :
    Arrow.mk (SSet.uliftFunctor.{u, 0}.map (pairShape.{0} v w).ι) ≅
      Arrow.mk (pairShape.{u} v w).ι :=
  SSet.uliftSubcomplexArrowIso (SSet.stdSimplexUliftIso N.len) _ _ fun m x ↦ by
    refine or_congr ?_ ?_ <;> constructor <;> rintro ⟨y, hy⟩ <;>
      exact ⟨SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv y),
        SSet.stdSimplex.objEquiv.injective (congrArg SSet.stdSimplex.objEquiv hy :)⟩

/-- The shapes of equivalence cells in a larger universe. -/
theorem nonempty_arrowIso_ulift_equivalenceShape (s : EquivalenceShape n) :
    Nonempty (Arrow.mk (Functor.whiskerRight s.arrow.{0}.hom SSet.uliftFunctor.{u, 0}) ≅
      Arrow.mk s.arrow.{u}.hom) := by
  cases s with
  | spine i k m l =>
    exact ⟨alongDirectionUliftArrowIso i k
      (discreteSpaceUliftArrowIso (pairShapeUliftArrowIso _ _))⟩
  | constant i k h =>
    exact ⟨Arrow.isoMk (uliftCorepUliftIso _) (uliftCorepUliftIso _) rfl⟩
  | complete i k h =>
    obtain ⟨e⟩ := nonempty_arrowIso_ulift_invertibleChainVertex
    exact ⟨alongDirectionUliftArrowIso i k (discreteSpaceUliftArrowIso e)⟩

/-- The cells of completions in a larger universe. -/
theorem nonempty_arrowIso_ulift_completionCell
    (x : (FibrationShape n × Σ m : ℕ, Fin (m + 2)) ⊕ EquivalenceShape n × ℕ) :
    Nonempty (Arrow.mk (Functor.whiskerRight (completionCell.{0} x).hom SSet.uliftFunctor.{u, 0}) ≅
      Arrow.mk (completionCell.{u} x).hom) := by
  obtain ⟨s, m, j⟩ | ⟨s, m⟩ := x
  · obtain ⟨e⟩ := nonempty_arrowIso_ulift_fibrationShape s
    exact mapSpace.nonempty_arrowIso_ulift_box e (SSet.hornUliftArrowIso j)
  · obtain ⟨e⟩ := nonempty_arrowIso_ulift_equivalenceShape s
    exact mapSpace.nonempty_arrowIso_ulift_box e (SSet.boundaryUliftArrowIso m)

end MultiSimplicialSpace

end Canon
