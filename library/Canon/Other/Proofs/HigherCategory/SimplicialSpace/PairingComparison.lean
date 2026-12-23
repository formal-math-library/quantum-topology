import Canon.Other.Proofs.HigherCategory.SimplicialSpace.EquivariantMaps

/-!
# The comparison map of an invariant pairing

An invariant pairing `M × P j → Q j` turns a map out of `Q` into an equivariant family, indexed by
`M`, of maps out of `P`.
-/

open CategoryTheory Opposite MonoidalCategory

namespace Canon.DiagramAction

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {J : Type} [SmallCategory J] {P : J ⥤ SSet.{0}} {M : SSet.{0}}

variable {B : SingularAction G M} {A : DiagramAction G P} {Q : J ⥤ SSet.{0}}

/-- The simplex of the mapping space obtained by evaluating a pairing at a point of `M`. -/
noncomputable def Pairing.restrict (μ : Pairing B A Q) {C : J ⥤ SSet.{0}} {l a : SimplexCategoryᵒᵖ}
    (φ : (mapSpace Q C).obj l) (m : M.obj a) (τ : a.unop ⟶ l.unop) :
    (mapSpace P C).obj a :=
  { app := fun j ↦
      { app := fun b ↦ ↾fun p ↦ (φ.app j).app b
          (μ.app j (M.map (SSet.stdSimplex.objEquiv p.2).op m) p.1,
            SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv p.2 ≫ τ))
        naturality := fun b c f ↦ by
          ext ⟨x, σ⟩
          refine Eq.trans ?_ ((φ.app j).naturality_apply f _)
          refine congrArg ((φ.app j).app c) (Prod.ext ?_ ?_)
          · refine Eq.trans ?_ (μ.map_app j f _ _).symm
            refine congrArg (fun m' ↦ μ.app j m' _) ?_
            exact (Functor.map_comp_apply M (SSet.stdSimplex.objEquiv σ).op f m)
          · rfl }
    naturality := fun i j u ↦ by
      ext b ⟨x, σ⟩
      refine Eq.trans ?_ (congr_arg (fun (ψ : Q.obj i ⊗ SSet.stdSimplex.obj l.unop ⟶ C.obj j) ↦
        ψ.app b (μ.app i (M.map (SSet.stdSimplex.objEquiv σ).op m) x,
          SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv σ ≫ τ))) (φ.naturality u))
      exact congrArg ((φ.app j).app b) (Prod.ext (μ.naturality u _ x).symm rfl) }

/-- The comparison map of a pairing: a map out of `Q` gives an equivariant family of maps out
of `P`, indexed by `M`. -/
noncomputable def Pairing.comparison (μ : Pairing B A Q) (C : J ⥤ SSet.{0}) :
    mapSpace Q C ⟶ SingularAction.equivariantMaps B (A.onMapSpace C) where
  app l := ↾fun φ ↦
    ⟨{ app := fun a ↦ ↾fun p ↦ μ.restrict φ p.1 (SSet.stdSimplex.objEquiv p.2)
       naturality := fun a b f ↦ by
         ext ⟨m, σ⟩
         refine NatTrans.ext (funext fun j ↦ ?_)
         ext c ⟨x, ρ⟩
         refine congrArg ((φ.app j).app c) (Prod.ext ?_ ?_)
         · refine congrArg (fun m' ↦ μ.app j m' x) ?_
           exact (Functor.map_comp_apply M f _ m).symm
         · refine congrArg SSet.stdSimplex.objEquiv.symm ?_
           exact (Category.assoc _ _ _).symm },
      fun a g m σ ↦ by
        refine NatTrans.ext (funext fun j ↦ ?_)
        ext c ⟨x, ρ⟩
        refine congrArg ((φ.app j).app c) (Prod.ext ?_ rfl)
        show μ.app j (M.map _ (B.smul g m)) x = μ.app j (M.map _ m) ((A.action j).smul _ x)
        refine Eq.trans ?_ (μ.smul_smul j (g.comp (TopologicalSimplex.map
          (SSet.stdSimplex.objEquiv ρ))) _ _)
        rw [← (A.action j).mul_smul]
        refine congrArg₂ (fun u v ↦ μ.app j u v) (B.map_smul _ g m) ?_
        refine ((A.action j).one_smul x).symm.trans ?_
        congr 1
        ext s
        simp⟩
  naturality l l' f := by
    ext φ
    refine Subtype.ext ?_
    ext a ⟨m, σ⟩
    refine NatTrans.ext (funext fun j ↦ ?_)
    ext c ⟨x, ρ⟩
    refine congrArg ((φ.app j).app c) (Prod.ext rfl ?_)
    exact congrArg SSet.stdSimplex.objEquiv.symm
      (Category.assoc (SSet.stdSimplex.objEquiv ρ) (SSet.stdSimplex.objEquiv σ) f.unop)

end Canon.DiagramAction
