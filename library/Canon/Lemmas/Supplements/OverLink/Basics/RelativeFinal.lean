import Canon.Lemmas.HigherCat.GoodCoverNerve
import Canon.Lemmas.InfinityCat.CoherentNerveFinal
import Canon.Lemmas.InfinityCat.OverObjectsFibre
import Canon.Lemmas.InfinityCat.OverSliceRightFibration
import Canon.Lemmas.InfinityCat.PullbackFinal
import Canon.Lemmas.InfinityCat.RightFibrationSpheres
import Canon.Lemmas.InfinityCat.TopologicalFunctor

/-!
# Pullbacks of right fibrations at a relatively final vertex

Let `p : E ⟶ B` be a right fibration, `i : A ⟶ B` a map and `x` an object of `E`.  If the mapping
space from each object of the pullback `X` of `p` along `i` to `x` is contractible, then `X` is the
category of the objects of `A` whose images lie over `p x`.  The object `x` need not be final in
`E` (compare Lurie, *Higher topos theory*, Proposition 4.4.4.5).

## Main results

* `InfinityCat.overObjects.trivialFibrations_base`: if the mapping spaces to `x` are contractible,
  the objects over `x` are all objects, up to a trivial fibration.
* `InfinityCat.exists_isEquivalence_overObjects_of_contractible`: the pullback.
* `CoherentNerve.exists_isEquivalence_overObjects_of_contractibleSpace`: the pullback, for the
  coherent nerve of a topological category.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {X A B E : SSet.{u}} [Quasicategory X] [Quasicategory E]

/-- The projection from the objects over `x` is a trivial fibration if the mapping spaces to `x` are
contractible. -/
theorem overObjects.trivialFibrations_base (j : X ⟶ E) {x : E _⦋0⦌}
    (h : ∀ v : X _⦋0⦌, trivialFibrations (toUnit (E.mapSpace (j.app _ v) x))) :
    trivialFibrations (overObjects.base j x) := by
  have fill (v : X _⦋0⦌) {n : ℕ} (f : (∂Δ[n] : SSet.{u}) ⟶ overObjects j x)
      (hf : f ≫ overObjects.base j x = SSet.const v) : ∃ g : Δ[n] ⟶ overObjects j x,
        ∂Δ[n].ι ≫ g = f ∧ g ≫ overObjects.base j x = SSet.const v := by
    have := overObjects.isIso_fibreToMapSpace j x v
    obtain ⟨g, hg⟩ := (trivialFibrations_toUnit_iff_boundary _).1 (h v) n
      (pullback.lift f (stdSimplex.isTerminalObj₀.from _) (by rw [hf, SSet.comp_const]) ≫
        overObjects.fibreToMapSpace j x v)
    refine ⟨g ≫ inv (overObjects.fibreToMapSpace j x v) ≫ pullback.fst _ _, ?_, ?_⟩
    · rw [reassoc_of% hg, IsIso.hom_inv_id_assoc, pullback.lift_fst]
    · rw [Category.assoc, Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const,
        SSet.comp_const]
  unfold SSet.trivialFibrations
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {σ w} sq => ?_⟩
  obtain _ | m := m
  · have hw : w = SSet.const (w.app _ (stdSimplex.obj₀Equiv.symm 0)) := by
      rw [← const_comp]
      exact (Category.id_comp w).symm.trans
        (congrArg (· ≫ w) (stdSimplex.isTerminalObj₀.hom_ext _ _))
    obtain ⟨g, hg, hgb⟩ := fill _ σ (by rw [sq.w, hw, SSet.comp_const])
    exact ⟨⟨⟨g, hg, hgb.trans hw.symm⟩⟩⟩
  · obtain ⟨g, hg, hgb⟩ := (liftsHomotopiesFromOne_base j
      x).isRightFibration.exists_lift_boundary_of_first w (fun f hf => fill _ f hf) σ sq.w
    exact ⟨⟨⟨g, hg, hgb⟩⟩⟩

/-- **The pullback of a right fibration is the category of objects over the image of `x`** if the
mapping spaces from the objects of the pullback to `x` are contractible. -/
theorem exists_isEquivalence_overObjects_of_contractible {p' : X ⟶ A} {j : X ⟶ E} {i : A ⟶ B}
    {p : E ⟶ B} (h : IsPullback p' j i p) (hp : IsRightFibration p) {x : E _⦋0⦌}
    (hx : ∀ v : X _⦋0⦌, trivialFibrations (toUnit (E.mapSpace (j.app _ v) x))) :
    ∃ T : X ⟶ overObjects i (p.app _ x),
      IsEquivalence T ∧ T ≫ overObjects.base i (p.app _ x) = p' :=
  ⟨spanMap (overObjects.trivialFibrations_base j hx) (overObjectsMap h.w x),
    isEquivalence_spanMap _ (trivialFibrations_overObjectsMap h hp x), by
      rw [spanMap, Category.assoc, overObjectsMap_base, trivialFibrationSection_comp_assoc]⟩

end InfinityCat

namespace CoherentNerve

open SimplicialCategory InfinityCat InfinityCat.OperadicNerve FurtherTheory.AnimatedEquivalence

section SimplicialCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [∀ X Y : C, KanComplex (sHom X Y)]

/-- The mapping spaces of a coherent nerve are contractible where the mapping objects are. -/
theorem trivialFibrations_toUnit_mapSpace {y x : C}
    (h : HigherCat.IsWeakEquivalence (toUnit (sHom y x))) : trivialFibrations
      (toUnit (SSet.mapSpace (SimplicialNerve C) (vertexOf y) (vertexOf x))) := by
  have : KanComplex (SSet.mapSpace (SimplicialNerve C) (vertexOf y) (vertexOf x)) :=
    SSet.kanComplex_homSpace_of_quasicategory _ _
  refine SSet.trivialFibrations_toUnit_of_isWeakEquivalence
    ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
      ((isWeakEquivalence_mappingUnit y x).of_comp_left ?_))
  have h₁ := (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
    ((SSet.Ulift.isWeakEquivalence_map_iff.{u} _).2
      ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2 h))
  have : IsIso (toUnit (SSet.uliftFunctor.{u, v}.obj (𝟙_ SSet.{v}))) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun d => (isIso_iff_bijective _).2
      ⟨fun _ _ _ => Subsingleton.elim (α := ULift PUnit) _ _, fun _ => ⟨⟨PUnit.unit⟩, rfl⟩⟩
  exact (congrArg HigherCat.IsWeakEquivalence (toUnit_unique _ _)).mp
    (h₁.comp (HigherCat.isWeakEquivalence_of_isIso (toUnit _)))

end SimplicialCategory

variable {C : Type (u + 1)} [Category.{u} C] [∀ Y Z : C, TopologicalSpace (Y ⟶ Z)]
  {hC : ∀ Y Z W : C, Continuous fun f : (Y ⟶ Z) × (Z ⟶ W) => f.1 ≫ f.2} {X A B : SSet.{u + 1}}
  [Quasicategory X] {p' : X ⟶ A} {j : X ⟶ SimplicialNerve (Objects hC)} {i : A ⟶ B}
  {p : SimplicialNerve (Objects hC) ⟶ B}

/-- **The pullback of a right fibration is the category of objects over the image of `x`**, for the
coherent nerve of a topological category in which the morphisms from each object of the pullback to
`x` form a contractible space. -/
theorem exists_isEquivalence_overObjects_of_contractibleSpace (h : IsPullback p' j i p)
    (hp : IsRightFibration p) (x : Objects hC) (hx : ∀ (v : X _⦋0⦌) (y : Objects hC),
      j.app _ v = vertexOf y → ContractibleSpace (y ⟶ x)) :
    ∃ T : X ⟶ overObjects i (p.app _ (vertexOf x)),
      IsEquivalence T ∧ T ≫ overObjects.base i (p.app _ (vertexOf x)) = p' :=
  exists_isEquivalence_overObjects_of_contractible h hp fun v => by
    obtain ⟨y, hy⟩ := exists_eq_vertexOf (j.app _ v)
    have := hx v y hy
    rw [hy]
    exact trivialFibrations_toUnit_mapSpace
      (CoverNerve.contractsToPoint_toSSet_of_contractibleSpace
        (TopCat.of (y ⟶ x))).isWeakEquivalence_toUnit

end CoherentNerve
