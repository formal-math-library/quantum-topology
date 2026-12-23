import Canon.Lemmas.InfinityCat.LeftStraighten.ChainValues
import Canon.Lemmas.InfinityCat.LeftStraighten.SystemSpan
import Canon.Lemmas.InfinityCat.Straightening.MappingSpace
import Canon.Lemmas.InfinityCat.Straightening.Preserves
import Canon.Lemmas.InfinityCat.Straightening.Universe

/-!
# CoCartesian systems and the span of straightening

A simplex with a system is coCartesian if its family and its objects are coCartesian and its
transports preserve coCartesian edges.  Reading the transports in the fibres makes it a simplex
of the coherent nerve of coCartesian fibrations over the base, and forgetting all but the family
a simplex of the functors into the universe of coCartesian families.  Both maps are natural in
the base.

## Main definitions and results

* `InfinityCat.Straightening.coCartesianSystems`
* `InfinityCat.Straightening.coCartesianSystemsToFunctors`,
  `InfinityCat.Straightening.coCartesianSystemsToNerve`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed InfinityFoundations
open CoherentNerve (Chains chainValue sComp sId)

namespace SatakeTheory.RankOne.InfinityCat.Straightening

open _root_.InfinityCat _root_.InfinityCat.Straightening
open LeftStraighten

variable {S : SSet.{u}}

/-- A simplex with a system is coCartesian if its family and objects are coCartesian and its
transports preserve coCartesian edges. -/
structure IsCoCartesianSimplex (n : SimplexCategory) (q : SystemSimplex S n) : Prop where
  /-- The family is coCartesian. -/
  family : IsCoCartesianFamily q.family
  /-- The objects are coCartesian fibrations. -/
  obj : ∀ i, IsCoCartesianFibration (q.obj i).hom
  /-- The transports preserve coCartesian edges. -/
  preserves : SystemPreserves q.system

/-- Being coCartesian is stable under restriction. -/
theorem IsCoCartesianSimplex.restrict {m n : SimplexCategory} (θ : m ⟶ n) (q : SystemSimplex S n)
    (hq : IsCoCartesianSimplex n q) : IsCoCartesianSimplex m (q.restrict θ) :=
  ⟨hq.family.pull _, fun _ ↦ hq.obj _, hq.preserves.restrict hq.family θ⟩

variable (S) in
/-- The simplicial set of coCartesian simplices with systems. -/
def coCartesianSystems : SSet.{u + 1} :=
  systemCategory (IsCoCartesianSimplex (S := S)) IsCoCartesianSimplex.restrict

variable (S) in
/-- Forgetting objects and transports of coCartesian systems. -/
def coCartesianSystemsToFamilies :
    coCartesianSystems S ⟶ Family.familyCategory (fun _ e ↦ IsCoCartesianFamily e) S :=
  systemCategoryForget _ _ fun _ q hq ↦ (onSimplices_isCoCartesianFamily_iff q.family).2 hq.family

/-! ### The simplex of the coherent nerve -/

section Nerve

variable {n : SimplexCategory} {q : SystemSimplex S n} (hq : IsCoCartesianSimplex n q)

include hq in
/-- The value of a coCartesian system on a chain of paths is in the mapping complex. -/
theorem value_mem_coCartesianMappingSpace {a b : ULift.{u} (Fin (n.len + 1))}
    {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d) :
    q.system.value a b d s ∈
      (coCartesianMappingSpace (q.obj a.down) (q.obj b.down)).obj d := by
  refine (mem_coCartesianMappingSpace_iff (hq.obj _) _).2 ?_
  rintro ⟨x, t⟩ hx
  have hx' : IsCoCartesianEdge (q.obj a.down).hom x := by
    obtain hx | ⟨y, rfl⟩ := hx
    · exact hx
    · exact isCoCartesianEdge_degenerateEdge (hq.obj _) y
  change IsCoCartesianEdge (q.obj b.down).hom
    (q.system.along ((Chains a b).map (stdSimplex.objEquiv t).op s) x)
  rw [System.along, isCoCartesianEdge_point hq.family]
  exact hq.preserves a.down _ hx'

/-- The object of a vertex of a coCartesian simplex. -/
def vertexObj (a : Fin (n.len + 1)) : (coCartesianSubcategory S).Obj :=
  (⟨q.obj a, hq.obj a⟩ : {X : Over S // IsCoCartesianFibration X.hom})

/-- The simplicial functor of the values of a coCartesian system. -/
noncomputable def toNerve : (coCartesianFibrationCategory S).obj (op ⦋n.len⦌) :=
  CoherentNerve.Diagram.toFunctor
    (obj := fun a : ULift.{u} (Fin (n.len + 1)) ↦ vertexObj hq a.down)
    { app := fun a b d s ↦ ⟨q.system.value a b d s, value_mem_coCartesianMappingSpace hq s⟩
      app_map := fun _ _ _ _ θ s ↦ Subtype.ext (q.system.value_map θ s)
      app_id := fun a d ↦ Subtype.ext ((q.system.value_id a d).trans rfl)
      app_comp := fun _ _ _ _ s t ↦ Subtype.ext (q.system.value_comp s t) }

/-- The simplex of a restricted system is the restricted simplex. -/
theorem toNerve_restrict {m : SimplexCategory} (θ : m ⟶ n) :
    toNerve (hq.restrict θ q) = (coCartesianFibrationCategory S).map θ.op (toNerve hq) := by
  refine CoherentNerve.enrichedFunctor_ext_of_sigma fun i j d s ↦ ?_
  refine Eq.trans ?_ (CoherentNerve.chainValue_map (C := (coCartesianSubcategory S).Obj)
    (toNerve hq) θ d (i := i.as) (j := j.as) s).symm
  refine congrArg (fun v ↦ (⟨vertexObj hq (θ.toOrderHom i.as.down),
    vertexObj hq (θ.toOrderHom j.as.down), v⟩ : Σ A B : (coCartesianSubcategory S).Obj,
      (coCartesianMappingSpace A.1 B.1 : SSet.{u}).obj d)) (Subtype.ext ?_)
  change (q.system.restrict θ).value i.as j.as d s =
    q.system.value (θ.toOrderHom.uliftMap i.as) (θ.toOrderHom.uliftMap j.as) d
      (Chains.push θ.toOrderHom.uliftMap s)
  refine System.value_ext fun k f x ↦ ?_
  exact (q.system.along_restrict θ _ x).trans rfl

end Nerve

variable (S) in
/-- The simplex of the coherent nerve of a coCartesian system. -/
noncomputable def coCartesianSystemsToNerve :
    coCartesianSystems S ⟶ coCartesianFibrationCategory S where
  app _ := ↾fun q ↦ toNerve q.2
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun q ↦ toNerve_restrict q.2 θ.unop

end SatakeTheory.RankOne.InfinityCat.Straightening
