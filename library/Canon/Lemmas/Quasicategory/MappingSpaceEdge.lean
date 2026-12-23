import Canon.AlgebraicTopology.Quasicategory.MappingSpaceFunctor
import Canon.AlgebraicTopology.Quasicategory.Stable.Ind
import Canon.InfinityCat.CoherentNerve

/-!
# The mapping space functor on edges

The maps of Kan complexes read off the edges of the ∞-category of spaces: of a degenerate edge,
of the edge of a map, and of the image of a pair of edges under the mapping space functor.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
open SimplicialCategory Opposite

noncomputable section

namespace SSet

/-- The mapping space functor on a pair of edges precomposes with the map of the first and
postcomposes with the map of the second. -/
theorem kanComplexNerve.edgeMap_mapFunctor_app (a b : kanComplexNerve.{u} _⦋1⦌)
    (f : (a.obj ⟨⟨1⟩⟩).obj ⟶ (b.obj ⟨⟨0⟩⟩).obj) :
    (kanComplexNerve.edgeMap (kanComplexNerve.mapFunctor.app _ (opObjEquiv.symm a, b))).app _
        (homEquiv' _ _ f) =
      homEquiv' _ _ (kanComplexNerve.edgeMap a ≫ f ≫ kanComplexNerve.edgeMap b) := by
  have hp : (nerveMap (kanComplexNerve.revPath (kanComplexNerve.revVertex.{u} 1)
      (kanComplexNerve.antitone_revVertex 1) ⟨⟨0⟩⟩ ⟨⟨1⟩⟩)).app (Opposite.op ⦋0⦌)
        (homEquiv' (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) ⟨⟨1⟩⟩
          { I := Set.univ
            left := trivial
            right := trivial
            left_le := fun k _ => show (0 : Fin 2) ≤ k.down from Fin.zero_le _
            le_right := fun k _ => show k.down ≤ 1 from Fin.le_last _ }) =
      homEquiv' (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) ⟨⟨1⟩⟩
          { I := Set.univ
            left := trivial
            right := trivial
            left_le := fun k _ => show (0 : Fin 2) ≤ k.down from Fin.zero_le _
            le_right := fun k _ => show k.down ≤ 1 from Fin.le_last _ } := by
    refine CategoryTheory.Functor.ext (fun _ => SimplicialThickening.Path.ext ?_)
      (fun _ _ _ => kanComplexNerve.pathHom_ext _ _)
    exact Set.eq_univ_of_forall fun k => ⟨⟨k.down.rev⟩, trivial, congrArg ULift.up (Fin.rev_rev _)⟩
  unfold kanComplexNerve.edgeMap
  have key : ∀ (A B : kanComplexNerve.KanCat.{u}) (w : (sHom A B) _⦋0⦌) k θ,
      ((homEquiv' A B).symm w).hom.app k = w.app k θ := by
    intro A B w k θ
    conv_rhs => rw [← (homEquiv' A B).apply_symm_apply w]
    rfl
  apply Functor.functorHom_ext
  intro k θ
  erw [key _ _ _ _ (𝟙 _)]
  ext y
  let pth := homEquiv' (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) ⟨⟨1⟩⟩
          { I := Set.univ
            left := trivial
            right := trivial
            left_le := fun k _ => show (0 : Fin 2) ≤ k.down from Fin.zero_le _
            le_right := fun k _ => show k.down ≤ 1 from Fin.le_last _ }
  change (((b.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app _ pth).app k (𝟙 _ ≫ θ)) (f.app k
      ((((a.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app _ ((nerveMap (kanComplexNerve.revPath (kanComplexNerve.revVertex.{u} 1)
      (kanComplexNerve.antitone_revVertex 1) ⟨⟨0⟩⟩ ⟨⟨1⟩⟩)).app (Opposite.op ⦋0⦌) pth)).app k
        (𝟙 _ ≫ θ)) y)) =
    ((homEquiv' _ _).symm ((b.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app _ pth)).hom.app k (f.app k
      (((homEquiv' _ _).symm ((a.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app _ pth)).hom.app k y))
  rw [key _ _ ((a.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app _ pth) k (𝟙 _ ≫ θ),
    key _ _ ((b.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app _ pth) k (𝟙 _ ≫ θ)]
  exact congrArg (fun q => ((((b.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app _ pth).app k (𝟙 _ ≫ θ)) (f.app k
    ((((a.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app _ q).app k (𝟙 _ ≫ θ)) y)))) hp

/-- The map of a degenerate edge is the identity. -/
theorem kanComplexNerve.edgeMap_degenerate (x : kanComplexNerve.{u} _⦋0⦌) :
    kanComplexNerve.edgeMap (kanComplexNerve.{u}.σ 0 x) = 𝟙 (x.obj ⟨⟨0⟩⟩).obj := by
  let U : (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) ⟶ ⟨⟨1⟩⟩ :=
    { I := Set.univ
      left := trivial
      right := trivial
      left_le := fun k _ => show (0 : Fin 2) ≤ k.down from Fin.zero_le _
      le_right := fun k _ => show k.down ≤ 1 from Fin.le_last _ }
  have hp : (SimplicialThickening.functorMap (SimplexCategory.σ (0 : Fin 1)).toOrderHom.uliftMap
      ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).obj U = 𝟙 _ := by
    ext t
    constructor
    · rintro ⟨a, -, rfl⟩
      exact Subsingleton.elim (α := ULift (Fin 1)) _ _
    · intro _
      exact ⟨⟨0⟩, trivial, Subsingleton.elim (α := ULift (Fin 1)) _ _⟩
  have h1 : homEquiv' (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 1))) ⟨⟨0⟩⟩ (𝟙 _) =
      (eId SSet.{u} _).app (op ⦋0⦌) PUnit.unit := ComposableArrows.ext₀ rfl
  have hid := congrArg (fun g => g.app (op ⦋0⦌) PUnit.unit) (x.map_id ⟨⟨0⟩⟩)
  have h2 : (eId SSet.{u} (x.obj ⟨⟨0⟩⟩)).app (op ⦋0⦌) PUnit.unit =
      homEquiv' _ _ (𝟙 (x.obj ⟨⟨0⟩⟩)) := by
    rw [homEquiv', Equiv.trans_apply, eHomEquiv_id]
    rfl
  show ((homEquiv' _ _).symm ((x.map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩).app _ (homEquiv' _ _
      ((SimplicialThickening.functorMap (SimplexCategory.σ (0 : Fin 1)).toOrderHom.uliftMap
        ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).obj U)))).hom = 𝟙 (x.obj ⟨⟨0⟩⟩).obj
  rw [hp]
  refine (congrArg (fun v => ((homEquiv' (x.obj ⟨⟨0⟩⟩) (x.obj ⟨⟨0⟩⟩)).symm
    ((x.map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩).app _ v)).hom) h1).trans ?_
  refine (congrArg (fun v => ((homEquiv' (x.obj ⟨⟨0⟩⟩) (x.obj ⟨⟨0⟩⟩)).symm v).hom) hid).trans ?_
  rw [h2, Equiv.symm_apply_apply]
  rfl

/-- The map of the edge of a map of Kan complexes is that map. -/
theorem kanComplexNerve.edgeMap_ofNerve {A B : kanComplexNerve.KanCat.{u}} (f : A ⟶ B) :
    kanComplexNerve.edgeMap ((CoherentNerve.ofNerve kanComplexNerve.KanCat.{u}).app _
      (ComposableArrows.mk₁ f)) = f.hom := by
  unfold kanComplexNerve.edgeMap
  refine congrArg (fun g : A ⟶ B => g.hom) ((homEquiv' A B).symm_apply_eq.2 ?_)
  refine Eq.trans (CoherentNerve.constMap_app _ _ _ (show (⟨0⟩ : ULift.{u} (Fin 2)) ≤ ⟨1⟩ from by decide) _ _) ?_
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  rw [h, op_id, Functor.map_id_apply]
  rfl

end SSet
