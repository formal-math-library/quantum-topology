import Canon.CobordismLurie.AnyUniverse
import Canon.CobordismProgram.CalabiYau
import Canon.Lemmas.HigherCat.CoherentReindexEval

/-!
# The values of a family of 2-morphisms

A family of 2-morphisms with sides identified with the unit is a coherent transformation out of the
shape of such a 2-morphism.  Its values are read off at the places of this shape, and so are the values
of a theory on 1-manifolds on the boundary circles of the round discs.

## Main definitions

* `StandardForms.AnySize.familyAt C u k`: the value over the vertex `k` at the place `u` of the shape
  of a 2-morphism, `discTop` for the 2-morphism itself and `discEnd j` for its ends.
* `StandardForms.AnySize.discArrow E j k`: the boundary circle of a round disc and its empty target.

## Main results

* `StandardForms.AnySize.exists_map_familyAt`: the values form a map of spaces.
* `StandardForms.AnySize.restriction_evalAt`: the values of a restricted theory.
* `StandardForms.AnySize.discFamily_top`: the values of a theory on the round discs.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord Bundle CobordismProgram
open CobordismLurie (liftGamma liftSSet)
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace StandardForms.AnySize

/-- The place of an endomorphism of the unit in its shape. -/
abbrev arrowTop : UnitalArrowShape := ⟨(1, none), Or.inl rfl⟩

/-- The place of a 2-morphism in its shape. -/
abbrev discTop : Ends × UnitalArrowShape := (none, arrowTop)

/-- The place of the source (`j = 0`) or the target (`j = 1`) of a 2-morphism in its shape. -/
abbrev discEnd (j : Fin 2) : Ends × UnitalArrowShape := (some j, arrowTop)

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1)) {K : SSet.{w}}

/-- The map to the place of an end of a 2-morphism is a face. -/
theorem uncurry_map_topHom_discEnd (j : Fin 2) :
    (Functor.uncurry.obj C).map (topHom (discEnd j)) =
      (C.obj (1 : ℕ)).map (topHom (discEnd j)).2 := by
  refine (congrArg (fun t => t ≫ (C.obj (1 : ℕ)).map (topHom (discEnd j)).2)
    (NatTrans.congr_app (C.map_id (1 : ℕ)) cellTop.2)).trans ?_
  exact Category.id_comp _

section Values

variable (u : Ends × UnitalArrowShape)

/-- The value of a family of 2-morphisms over the vertex `k` of `K`, at the place `u` of the shape. -/
abbrev familyAt (k : K _⦋0⦌) : coherentNat ((Functor.const (Ends × UnitalArrowShape)).obj K)
    (unitalCellIndex ⋙ Functor.uncurry.obj C) ⟶ (unitalCellIndex ⋙ Functor.uncurry.obj C).obj u :=
  coherentNat.evalAt (F := (Functor.const (Ends × UnitalArrowShape)).obj K) u k

/-- The value of a family over a vertex is that of its map of the chain of length zero at `u`. -/
theorem familyAt_app (φ : (coherentNat ((Functor.const (Ends × UnitalArrowShape)).obj K)
      (unitalCellIndex ⋙ Functor.uncurry.obj C)) _⦋0⦌) (k : K _⦋0⦌) :
    (familyAt C u k).app (op ⦋0⦌) φ = (φ.1 0 (ComposableArrows.mk₀ u)).app (op ⦋0⦌)
      (k, (SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 0)) := by
  refine congrArg (fun a => (φ.1 0 (ComposableArrows.mk₀ u)).app (op ⦋0⦌) a)
    (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change (SSet.const (X := Δ[0]) k).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 _)) = k
    simp
  · exact SSet.stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
  · exact SSet.stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))

/-- The values of a family over all vertices of `K` are those of a map of spaces. -/
theorem exists_map_familyAt (φ : (coherentNat ((Functor.const (Ends × UnitalArrowShape)).obj K)
      (unitalCellIndex ⋙ Functor.uncurry.obj C)) _⦋0⦌) :
    ∃ h : K ⟶ (unitalCellIndex ⋙ Functor.uncurry.obj C).obj u, ∀ k : K _⦋0⦌,
      h.app (op ⦋0⦌) k = (familyAt C u k).app (op ⦋0⦌) φ := by
  refine ⟨coherentNat.component φ u, fun k => Eq.trans ?_ (familyAt_app C u φ k).symm⟩
  exact congrArg (fun a => (φ.1 0 (ComposableArrows.mk₀ u)).app (op ⦋0⦌) a) (Prod.ext rfl
    (Prod.ext (SSet.stdSimplex.obj₀Equiv.injective (Fin.ext (by omega)))
      (SSet.stdSimplex.obj₀Equiv.injective (Fin.ext (by omega)))))

end Values

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- The boundary circle (`j = 0`) or the empty target (`j = 1`) of a round disc. -/
abbrev discArrow (j : Fin 2) (k : (roundDiscs E : SSet.{0}) _⦋0⦌) :
    (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋1⦌)) _⦋0⦌ :=
  ((discFace E j).app arrowTop).app (op ⦋0⦌) k

/-- The restriction of a theory on surfaces to 0- and 1-manifolds has the values of the theory. -/
theorem restriction_evalAt (k : (Fin 1 → SimplexCategory)ᵒᵖ)
    (T : (((oneDimensional E).obj (1 : ℕ)).obj k) _⦋0⦌) :
    (coherentNat.precomp (symmMonoidalFun.pointCell (liftGamma.{w} (ncPart E))) _ ≫
      coherentNat.reindex lowIndex _ _ ≫
        coherentNat.precomp (fst _ _ : objectsDiagram (liftGamma.{w} (oneDimensional E)) ⟶
          Functor.uncurry.obj (liftGamma.{w} (oneDimensional E))) _) ≫
      symmMonoidalFun.evalAt (A := liftGamma.{w} (oneDimensional E)) (C ⋙ truncation 1 1) k
        (ULift.up T) =
      symmMonoidalFun.evalAt (A := liftGamma.{w} (ncPart E)) C ((appendZeroFunctor 1 1).op.obj k)
        (ULift.up T) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_)
  refine (congrArg (fun t => _ ≫ _ ≫ t) (coherentNat.precomp_evalAt _ _ _)).trans ?_
  refine (congrArg (_ ≫ ·) (coherentNat.reindex_evalAt _ _ _ _ _)).trans ?_
  exact coherentNat.precomp_evalAt _ _ _

/-- The family of the values of a theory on the round discs has over a disc its value on this disc. -/
theorem discFamily_top (k : (roundDiscs E : SSet.{0}) _⦋0⦌) :
    (coherentNat.precomp (symmMonoidalFun.pointCell (liftGamma.{w} (ncPart E))) _ ≫
      coherentNat.reindex unitalCellIndex _ _ ≫
        coherentNat.precomp (Functor.whiskerRight (roundDiscFaces E) SSet.uliftFunctor.{w, 0} :
          (Functor.const (Ends × UnitalArrowShape)).obj (liftSSet.{w} (roundDiscs E : SSet.{0})) ⟶
            unitalCellIndex ⋙ Functor.uncurry.obj (liftGamma.{w} (ncPart E))) _) ≫
      familyAt C (K := liftSSet.{w} (roundDiscs E : SSet.{0})) discTop (ULift.up k) =
        symmMonoidalFun.evalAt (A := liftGamma.{w} (ncPart E)) C cellTop.2 (ULift.up k.1) := by
  have h : ((roundDiscFaces E).app discTop).app (op ⦋0⦌) k = k.1 := by
    show ((Functor.uncurry.obj (ncPart E)).map (topHom _)).app (op ⦋0⦌) k.1 = k.1
    rw [show topHom discTop = 𝟙 cellTop from Prod.ext rfl (squareIndex.map_id _),
      CategoryTheory.Functor.map_id]
    rfl
  have e : (coherentNat.precomp (symmMonoidalFun.pointCell (liftGamma.{w} (ncPart E))) _ ≫
      coherentNat.reindex unitalCellIndex _ _ ≫
        coherentNat.precomp (Functor.whiskerRight (roundDiscFaces E) SSet.uliftFunctor.{w, 0} :
          (Functor.const (Ends × UnitalArrowShape)).obj (liftSSet.{w} (roundDiscs E : SSet.{0})) ⟶
            unitalCellIndex ⋙ Functor.uncurry.obj (liftGamma.{w} (ncPart E))) _) ≫
      familyAt C (K := liftSSet.{w} (roundDiscs E : SSet.{0})) discTop (ULift.up k) =
      coherentNat.evalAt (F := objectsDiagram (liftGamma.{w} (ncPart E)))
        (G := Functor.uncurry.obj C) cellTop (withCell (A := liftGamma.{w} (ncPart E)) (d := cellTop)
          (ULift.up (((roundDiscFaces E).app discTop).app _ k))) := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_)
    refine (congrArg (fun t => _ ≫ _ ≫ t) (coherentNat.precomp_evalAt _ _ _)).trans ?_
    refine (congrArg (_ ≫ ·) (coherentNat.reindex_evalAt _ _ _ _ _)).trans ?_
    exact coherentNat.precomp_evalAt _ _ _
  rw [h] at e
  exact e

end StandardForms.AnySize
