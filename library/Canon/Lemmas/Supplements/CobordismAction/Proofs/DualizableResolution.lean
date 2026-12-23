import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Reduction
import Canon.CobordismLurie.Tangential.Proofs.FramedTheories
import Canon.Lemmas.CobordismLurie.Tangential.EquivariantResolution
import Canon.Lemmas.HigherCat.BorelDerived
import Canon.Lemmas.Supplements.CobordismAction.FramedTheories

/-!
# From fully dualisable objects to framed theories

The cobordism hypothesis gives an action of `O(3)` on the fully dualisable objects of a symmetric
monoidal (∞,3)-category, up to equivalence: it is that on the framed theories, carried over by their
values at the point.  So every space `A` that carries this action has, after a free resolution, an
equivariant map for the rotations to the framed theories that takes an object to a theory with this
value at the point.

## Main definitions

* `Supplements.rotationsToLifted`: the rotations in the orthogonal group.

## Main results

* `Supplements.exists_map_framedTheories`
-/

open CategoryTheory Simplicial HigherBord HigherCat HigherFusion CobordismLurie

noncomputable section

namespace Supplements

/-- The rotations in the orthogonal group, which is lifted to the same universe. -/
def rotationsToLifted : smallRotations ⟶ liftSSet.{0}
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 3) ℝ)) :=
  extSing.map (Matrix.rotationGroup.inclusion 3 :
    C(Matrix.rotationGroup 3, Matrix.orthogonalGroup (Fin 3) ℝ)) ≫ (liftSSetIso _).hom

instance : IsMonHom rotationsToLifted := by
  unfold rotationsToLifted
  infer_instance

/-- **Theories for the fully dualisable objects.**  Let `A`, with `e` to the fully dualisable
objects of `E`, be a Kan complex that carries the action of `O(3)` on these objects.  A space `P` on
which the rotations act has an equivariant weak equivalence `q` to `A` and an equivariant map `f` to
the framed theories with values in `E`, and the value of `f x` at the point is `e (q x)`, up to a
homotopy. -/
theorem exists_map_framedTheories {E : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    {hE : IsSymmetricMonoidalComplete E}
    {A : Mod SSet.{0} (liftSSet.{0}
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 3) ℝ)))}
    [SSet.KanComplex A.X] {e : A.X ⟶ (fullyDualizableCore E hE : SSet.{0})}
    (h : IsFullyDualizableAction E hE A e) :
    ∃ (P : Mod SSet.{0} smallRotations) (q : P ⟶ (Mod.comap rotationsToLifted).obj A)
      (f : P ⟶ ⟨framedTheories E⟩), IsEquivariantWeakEquivalence q ∧
        Nonempty (SSet.Homotopy (q.hom ≫ e ≫ (fullyDualizableCore E hE).ι)
          (f.hom ≫ symmMonoidalFun.evalObj E (PBordFrGamma.point 3))) := by
  let P : Σ A : Mod SSet.{0} smallRotations, A.X ⟶ (E.obj (1 : ℕ)).core :=
    ⟨⟨framedTheories E⟩, symmMonoidalFun.evalObj E (PBordFrGamma.point 3)⟩
  let Q : Σ A : Mod SSet.{0} smallRotations, A.X ⟶ (E.obj (1 : ℕ)).core :=
    ⟨(Mod.comap rotationsToLifted).obj A, e ≫ (fullyDualizableCore E hE).ι⟩
  have : SSet.KanComplex (E.obj (1 : ℕ)).core := (hE.2 (1 : ℕ)).2.1 _
  have : SSet.KanComplex P.1.X :=
    AnyUniverse.kanComplex_symmMonoidalFun_obj_of_hasKanLevels _ (fun m k => (hE.2 m).2.1 k.unop) _
  have : SSet.KanComplex Q.1.X := inferInstanceAs (SSet.KanComplex A.X)
  have hA : AreEquivalentOver (framedTheoriesOver 3 E) _ :=
    .trans _ _ _ (areEquivalentOver_framedTheoriesMod hE) (h.2.2.comap (liftSSetIso _).hom)
  have hPQ : AreEquivalentOver P Q := hA.comap (extSing.map (Matrix.rotationGroup.inclusion 3 :
    C(Matrix.rotationGroup 3, Matrix.orthogonalGroup (Fin 3) ℝ)))
  obtain ⟨f, hf⟩ := exists_freeResolution_hom hPQ
  exact ⟨_, ModExamples.freeResolutionProj Q.1, f,
    borelHomotopyColimit.isWeakEquivalence_fst_universalSpace _ _, hf⟩

end Supplements

end
