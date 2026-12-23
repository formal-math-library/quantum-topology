import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Lifting
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalentMapsInvertible
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.HomotopyLifts
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PathStart
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationColimits

/-!
# Lifts of sections up to invertible paths

A section lifts along a map of diagrams with lifts up to invertible homotopy at every object, to a
section of the diagram of invertible paths. The starts and the ends of these paths give equivalent
maps into any object receiving both diagrams compatibly, and equivalence edges at the same time.

## Main results

* `Canon.NerveSection.exists_pathLift`
* `Canon.NerveSection.areEquivalentMaps_toHom`
* `Canon.NerveSection.isEquivalenceEdge_start_iff`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace SSet

variable {X Y X' Y' : SSet.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'}

/-- The map of paths given by a square maps the ends by the right side. -/
theorem pathMap_pathEnd (a : X ⟶ X') (b : Y ⟶ Y') (w : f ≫ b = a ≫ f') :
    pathMap a b w ≫ pathEnd f' = pathEnd f ≫ b := by
  ext m s
  show yonedaEquiv (n := m.unop) (ι₁ ≫ s.path ≫ b) =
    b.app m (yonedaEquiv (n := m.unop) (ι₁ ≫ s.path))
  rw [← Category.assoc, yonedaEquiv_comp]

end SSet

namespace Canon.NerveSection

variable {I : Type} [SmallCategory I] {X : SSet.{0}} {p : X ⟶ nerve I} {F G : I ⥤ SSet.{u}}
  (φ : F ⟶ G)

/-- A section lifts to one of the diagram of invertible paths ending in it. -/
theorem exists_pathLift (hφ : ∀ i, SSet.HasHomotopyLifts (φ.app i)) (t : NerveSection p G) :
    ∃ c : NerveSection p (SSet.pathDiagram φ), c.push (SSet.pathDiagramEnd φ) = t := by
  let s₀ : NerveSection ((⊥ : X.Subcomplex).ι ≫ p) (SSet.pathDiagram φ) :=
    { app := fun x ↦ (x.2 : False).elim
      compat := fun _ x ↦ (x.2 : False).elim }
  obtain ⟨c, -, hc⟩ := exists_lift_of_rlp (SSet.pathDiagramEnd φ)
    (fun i ↦ SSet.rlp_pathEnd (hφ i)) s₀ t fun x ↦ (x.2 : False).elim
  exact ⟨c, NerveSection.ext (funext fun m ↦ funext fun x ↦ hc x)⟩

variable {D : Type} [SmallCategory D] {G₀ : D ⥤ I} {W : SSet.{u}}

/-- A section over the nerve of a functor and a compatible family of maps to one object give a map
out of the nerve. -/
def toHom (s : NerveSection (nerveMap G₀) F) (a : G₀ ⋙ F ⟶ (Functor.const D).obj W) :
    SSet.uliftFunctor.{u, 0}.obj (nerve D) ⟶ W where
  app m := ↾fun x ↦ (a.app x.down.right).app m (s.app x.down)
  naturality m m' g := by
    ext ⟨x⟩
    refine Eq.trans ?_ ((congrArg ((a.app x.right).app m') (s.compat g x)).trans
      (NatTrans.naturality_apply (a.app x.right) g _))
    have h := a.naturality (x.map (homOfLE (Fin.le_last (g.unop.toOrderHom (Fin.last
        m'.unop.len)))))
    erw [Category.comp_id] at h
    refine Eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app h m') _).symm ?_
    exact congrArg (fun l ↦ (a.app x.right).app m' ((F.map l).app m' _)) (Category.id_comp _).symm

variable {φ}

/-- The starts and the ends of a section of invertible paths give equivalent maps. -/
theorem areEquivalentMaps_toHom (c : NerveSection (nerveMap G₀) (SSet.pathDiagram φ))
    (a : G₀ ⋙ F ⟶ (Functor.const D).obj W) (b : G₀ ⋙ G ⟶ (Functor.const D).obj W)
    (w : ∀ d, φ.app (G₀.obj d) ≫ b.app d = a.app d) :
    SSet.AreEquivalentMaps (toHom (c.push (SSet.pathDiagramStart φ)) a)
      (toHom (c.push (SSet.pathDiagramEnd φ)) b) := by
  let α : G₀ ⋙ SSet.pathDiagram φ ⟶ (Functor.const D).obj (SSet.pathSpace_o (𝟙 W)) :=
    { app := fun d ↦ SSet.pathMap (a.app d) (b.app d) ((w d).trans (Category.comp_id _).symm)
      naturality := fun d d' h ↦ by
        ext m s
        refine SSet.PathSimplex.ext ?_ ?_
        · exact ConcreteCategory.congr_hom (NatTrans.congr_app (a.naturality h) m) s.start
        · show (s.path ≫ G.map (G₀.map h)) ≫ b.app d' = s.path ≫ b.app d
          rw [Category.assoc]
          exact congrArg (s.path ≫ ·) (b.naturality h) }
  obtain ⟨H, hH, -⟩ := SSet.exists_homotopy_pathSpace (toHom c α)
  refine ((SSet.AreEquivalentMaps.of_eq ?_).trans (.of_homotopy H hH)).trans (.of_eq ?_)
  · ext m x; rfl
  · ext m x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.pathMap_pathEnd (a.app x.down.right)
      (b.app x.down.right) ((w _).trans (Category.comp_id _).symm)) m) (c.app x.down)

variable [SSet.Quasicategory W]

/-- An edge of starts goes to an equivalence exactly when the edge of ends does. -/
theorem isEquivalenceEdge_start_iff (c : NerveSection p (SSet.pathDiagram φ)) (e : X _⦋1⦌)
    (a : F.obj (chain p e).right ⟶ W) (b : G.obj (chain p e).right ⟶ W)
    (w : φ.app _ ≫ b = a) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (a.app _ ((c.push (SSet.pathDiagramStart φ)).app e))) ↔
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (b.app _ ((c.push (SSet.pathDiagramEnd φ)).app e))) :=
          by
  let v := (SSet.pathMap (f' := 𝟙 W) a b (w.trans (Category.comp_id _).symm)).app (op ⦋1⦌) (c.app e)
  have hb : (SSet.pathEnd (𝟙 W)).app _ v =
      b.app _ ((c.push (SSet.pathDiagramEnd φ)).app e) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.pathMap_pathEnd (f' := 𝟙 W) a b
      (w.trans (Category.comp_id _).symm)) _) (c.app e)
  have hl := SSet.rlp_pathEnd (SSet.isCategoricalEquivalence_of_isIso (𝟙 W)).hasHomotopyLifts
  constructor
  · intro h
    have hv := SSet.isEquivalenceEdge_of_rlp (SSet.rlp_pathStart (𝟙 W)) (e := SSet.Edge.mk' v)
      (SSet.isEquivalenceEdge_of_edge_eq rfl h)
    exact SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' ((SSet.pathEnd (𝟙 W)).app _ v)) hb
      (SSet.isEquivalenceEdge_mk'_app hv _)
  · intro h
    have hv := SSet.isEquivalenceEdge_of_rlp hl (e := SSet.Edge.mk' v)
      (SSet.isEquivalenceEdge_of_edge_eq (e' := (SSet.Edge.mk' v).map (SSet.pathEnd (𝟙 W)))
        (e := SSet.Edge.mk' (b.app _ ((c.push (SSet.pathDiagramEnd φ)).app e)))
        hb.symm h)
    exact SSet.isEquivalenceEdge_mk'_app hv (SSet.pathStart (𝟙 W))

end Canon.NerveSection
