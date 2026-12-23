/-
Exhaustive morphisms of families have coCartesian lifts with structures.
-/
import Canon.Lemmas.InfinityCat.CoherentRelative
import Canon.Lemmas.StratifiedFactorization.TensorLift
import Canon.Lemmas.Topology.Conical.ExhaustiveCoCartesian
import Canon.Lemmas.Topology.Conical.OneStratumExamples

/-!
# Edges with exhaustive morphisms

When the members of the source of a morphism of families cover the members of its target, their
images are disjoint open sets covering the target, and a basic being connected, each family of
embeddings of a basic lies in exactly one of them.  So the cones of the edge are decompositions
and the edge, with any structures, is coCartesian.

## Main results

* `BManifold.isExhaustiveEdge_of_isExhaustive`
* `BManifold.isCoCartesianEdge_of_isExhaustive`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial SimplicialCategory SSet Topology
  InfinityCat CoherentNerve Set
open Topology.SnglrFam (HomSimplex IsExhaustive)

noncomputable section

namespace BManifold

open SetBelowChain

/-- A continuous map from the parameters times a basic into a discrete space is constant. -/
theorem apply_eq_of_isBasic {A : ConicallySmoothStratifiedSpace} (hA : A.IsBasic) {n : ℕ}
    {D : Type} [TopologicalSpace D] [DiscreteTopology D] {c : (Fin n → ℝ) × A.carrier → D}
    (hc : Continuous c) (z z' : (Fin n → ℝ) × A.carrier) : c z = c z' :=
  (PreconnectedSpace.constant (Y := D) inferInstance (f := fun t => c (t, z.2))
      (hc.comp (continuous_id.prodMk continuous_const)) (x := z.1) (y := z'.1)).trans
    (Conical.range_subsingleton_of_isBasic hA (f := fun x => c (z'.1, x))
      (hc.comp (continuous_const.prodMk continuous_id)) ⟨z.2, rfl⟩ ⟨z'.2, rfl⟩)

/-- A basic has a point. -/
theorem nonempty_of_isBasic {A : ConicallySmoothStratifiedSpace} (hA : A.IsBasic) :
    Nonempty A.carrier := by
  obtain ⟨φ, -, -⟩ := hA
  exact ⟨φ.map (0, OpenCone.apex)⟩

variable {e : snglrTensorNerve _⦋1⦌} {j : Fin (e.obj ⟨⟨1⟩⟩).card}

/-- The embedding of a member of the cone in the tip. -/
theorem sComp_toTip_edgeCone (i : ConeSource e j) {A : SnglrInfty} {d : SimplexCategoryᵒᵖ}
    (w : (sHom A ((edgeCone e j).obj (src i))).obj d) (z : (Fin d.unop.len → ℝ) × A.space.carrier) :
    (sComp w (constSimplex (toTip (edgeCone e j) (src i)) d)).1 z =
      (HomSimplex.map (edgeHom e) i.down.1 j i.down.2).1 (0, w.1 z) := by
  let f : coneObj e j (src i) ⟶ coneObj e j (level 0) := ⟨edgeHom e, i.down.2⟩
  have h : constSimplex (toTip (edgeCone e j) (src i)) d =
      (SnglrFamPt.member.map _ _).app d (constSimplex f d) :=
    (map_app_constSimplex SnglrFamPt.member f d).symm
  have hf : constSimplex f d =
      (SnglrFamPt.homSpace _ _).map (d.unop.const ⦋0⦌ 0).op f :=
    congrArg ((SnglrFamPt.homSpace _ _).map (d.unop.const ⦋0⦌ 0).op)
      ((SSet.unitHomEquiv _).apply_symm_apply f)
  refine (congrArg (fun u => (sComp w u).1 z) (h.trans (congrArg _ hf))).trans ?_
  exact congrArg (fun t => (HomSimplex.map (edgeHom e) i.down.1 j i.down.2).1 (t, w.1 z))
    (Subsingleton.elim _ _)

/-- The cones of an exhaustive edge are decompositions. -/
theorem isExhaustiveEdge_of_isExhaustive (he : IsExhaustive (edgeHom e)) :
    IsExhaustiveEdge e := by
  intro j
  let G : ∀ i : ConeSource e j, (Fin 0 → ℝ) × ((e.obj ⟨⟨0⟩⟩).mem i.down.1).space.carrier →
      ((e.obj ⟨⟨1⟩⟩).mem j).space.carrier :=
    fun i => (HomSimplex.map (edgeHom e) i.down.1 j i.down.2).1
  have huniq : ∀ (i i' : ConeSource e j) x x', G i (0, x) = G i' (0, x') → i = i' :=
    fun i i' x x' h => by
      by_contra hne
      exact disjoint_left.1 (HomSimplex.disjoint (edgeHom e) i.down.1 i'.down.1 j i.down.2
        i'.down.2 (fun h' => hne (ULift.ext _ _ (Subtype.ext h'))) 0) ⟨x, rfl⟩ ⟨x', h.symm⟩
  refine ⟨fun A hA d f => ?_, fun A hA d i i' w w' h => ?_⟩
  · have hcov : ∀ y, ∃ i x, G i (0, x) = y := fun y => by
      obtain ⟨⟨i, x⟩, hi, hx⟩ := he ⟨j, y⟩
      exact ⟨⟨⟨i, hi⟩⟩, x, hx⟩
    choose idx pre hpre using hcov
    have hopen : ∀ i : ConeSource e j, IsOpen {y | idx y = i} := fun i => by
      have heq : {y | idx y = i} = range fun x => G i (0, x) := Set.ext fun y => by
        refine ⟨fun h => ?_, fun ⟨x, hx⟩ => huniq _ _ (pre y) x ((hpre y).trans hx.symm)⟩
        subst h
        exact ⟨pre y, hpre y⟩
      rw [heq]
      exact ((HomSimplex.map (edgeHom e) i.down.1 j i.down.2).2.isOpenEmbedding 0).isOpen_range
    have hcont : Continuous fun z => (idx (f.1 z)).down.1 :=
      IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun z =>
        ⟨f.1 ⁻¹' {y | idx y = idx (f.1 z)},
          (hopen _).preimage (continuous_snd.comp f.2.1.continuous), rfl,
          fun z' hz' => congrArg (fun i : ConeSource e j => i.down.1) hz'⟩)
    obtain ⟨a⟩ := nonempty_of_isBasic hA
    let i := idx (f.1 (0, a))
    have hmem : ∀ z, ∃ x, G i (0, x) = f.1 z := fun z => by
      have h : idx (f.1 z) = i :=
        ULift.ext _ _ (Subtype.ext (apply_eq_of_isBasic hA hcont z (0, a)))
      exact h ▸ ⟨pre (f.1 z), hpre (f.1 z)⟩
    choose w hw using hmem
    have hGd : IsOpenEmbeddingFamily (Fin d.unop.len → ℝ) fun z => G i (0, z.2) :=
      (HomSimplex.map (edgeHom e) i.down.1 j i.down.2).2.pullback contDiff_const
    exact ⟨i, ⟨w, hGd.of_comp f.2 hw⟩, Subtype.ext (funext fun z =>
      (sComp_toTip_edgeCone i _ z).trans (hw z))⟩
  · obtain ⟨a⟩ := nonempty_of_isBasic hA
    have h0 := congrFun (congrArg Subtype.val h) (0, a)
    rw [sComp_toTip_edgeCone, sComp_toTip_edgeCone] at h0
    exact huniq i i' _ _ h0

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}

/-- An edge of families of manifolds with structures whose morphism is exhaustive is
coCartesian. -/
theorem isCoCartesianEdge_of_isExhaustive [IsManifoldProperty P] [Quasicategory snglrNerve]
    [∀ X Y : SnglrFam, KanComplex (sHom X Y)] (e : (mfldTensor B P) _⦋1⦌)
    (he : IsExhaustive (edgeHom e.base)) :
    IsCoCartesianEdge (mfldTensor.proj B P) e :=
  isCoCartesianEdge_mfldTensor_of_base e (isExhaustiveEdge_of_isExhaustive he)
    (SnglrFam.IsExhaustive.isCoCartesianEdge he)

end BManifold
