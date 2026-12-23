import Canon.Lemmas.Checks.PointedMorita.Proofs.PointedComposites
import Canon.Lemmas.Checks.Proofs.PointedMorita.PointedBimodules
import Canon.Lemmas.PointedMorita.CompositePoints

/-!
# Pointings of composites of bimodules in spaces

A pointing of a relative tensor product of bimodules in spaces comes, up to a path, from pointings
of the bimodules.  So a pointed bimodule over a composite is equivalent to a composite of pointed
bimodules.

## Main results

* `InfinityCat.IsPointedObjects.exists_lift_restriction`: lifts of a diagram with a prescribed
  restriction.
* `InfinityCat.DeltaAlg.IsComposite.exists_pointed_lift`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {n : ℕ} {I J : Fin n → SimplexCategory}

/-- Restriction along a map of shapes takes the identity to the map. -/
theorem overFunctor_map_app_overIdVertex (f : J ⟶ I) :
    ((NDelta.overFunctor.{u} n).map f).app _ (overIdVertex J) = (NDelta.over.{u} I).δ 0
      (NDelta.overEdge ((DeltaN.lift.{u} n).map f) (Category.comp_id _)) :=
  ComposableArrows.ext₀ (congrArg (fun g => op (Over.mk g)) (Category.id_comp _))

variable {V V' : SSet.{u}} {q : V ⟶ NFin.{u}} {q' : V' ⟶ NFin.{u}} {U : V' ⟶ V}

/-- A lift to pointed objects of the restriction of a diagram comes from one of the diagram, up to
equivalence, if the map from the value at the identity lifts to every lift of its target. -/
theorem IsPointedObjects.exists_lift_restriction (h : IsPointedObjects q q' U)
    (hq : IsSymmetricMonoidal q) (f : J ⟶ I) (A : NDelta.over.{u} I ⟶ V)
    {B : NDelta.over.{u} J ⟶ V'} (hB : B ≫ U = (NDelta.overFunctor.{u} n).map f ≫ A)
    (hA : LiftsToTarget U (A.app _
      (NDelta.overEdge ((DeltaN.lift.{u} n).map f) (Category.comp_id _)))) :
    ∃ A' : NDelta.over.{u} I ⟶ V', A' ≫ U = A ∧
      (∀ e, IsCoCartesianEdge q (A.app _ e) → IsCoCartesianEdge q' (A'.app _ e)) ∧
      AreNaturallyEquivalentOver U ((NDelta.overFunctor.{u} n).map f ≫ A') B := by
  have := Operators.quasicategory_total ⟨V, q, hq⟩
  have hU := FurtherTheory.InfinityCat.leftFibrations_of_isCoCartesianEdge h.2.2.1 h.2.2.2.1
  let e := NDelta.overEdge ((DeltaN.lift.{u} n).map f) (Category.comp_id _)
  have hv : IsStronglyInitial (overIdVertex.{u} J) :=
    fun m σ hσ => nerve_boundary_extension_of_isInitial (overIdInitial J) m σ hσ
  have hf := overFunctor_map_app_overIdVertex.{u} f
  obtain ⟨ε, hε, hε'⟩ := hA (B.app _ (overIdVertex J)) (by
    rw [← δ_naturality_apply, ← hf]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hB _) _)
  obtain ⟨A', hA', hA₀, hAc⟩ := h.exists_lift_of_vertex (overIdInitial I) A (o := V'.δ 1 ε) (by
    rw [δ_naturality_apply, hε, ← δ_naturality_apply]
    exact congrArg (A.app _) (ComposableArrows.ext₀ rfl))
  refine ⟨A', hA', hAc, hU.areNaturallyEquivalentOver_of_vertex (overIdVertex J)
    (SSet.yonedaEquiv_symm_zero _ ▸ hv.leftAnodyne) ((Category.assoc _ _ _).trans
      ((congrArg ((NDelta.overFunctor.{u} n).map f ≫ ·) hA').trans hB.symm)) ?_⟩
  refine hU.areNaturallyEquivalentOver_of_edges (x := V'.δ 1 ε) (Edge.mk (A'.app _ e) ?_ ?_)
    (Edge.mk ε rfl hε') ?_
  · rw [← δ_naturality_apply, ← hA₀]
    exact congrArg (A'.app _) (ComposableArrows.ext₀ rfl)
  · rw [← δ_naturality_apply, ← hf]
    rfl
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hA' _) e).trans hε.symm

/-- **A pointing of a composite of bimodules in spaces comes from one of the bimodules**: let `M` be
a composite algebra in spaces over a shape with sides of positive length, and restrict it along an
active map from the shape with sides of length one.  A composite algebra in pointed spaces over the
restriction is equivalent to the restriction of one over `M`. -/
theorem DeltaAlg.IsComposite.exists_pointed_lift {V' C C' : SSet.{u + 1}} {q' : V' ⟶ NFin.{u + 1}}
    {U : V' ⟶ SpacesTimes.{u}} {p : C ⟶ NDelta.{u + 1} n} {t : C ⟶ SpacesTimes.{u}}
    {p' : C' ⟶ NDelta.{u + 1} n} {t' : C' ⟶ V'} (h : IsPointedObjects SpacesTimes.proj q' U)
    (ht : IsCutPullback SpacesTimes.proj p t) (ht' : IsCutPullback q' p' t')
    (hI : ∀ k, 0 < (I k).len) {f : (fun _ => ⦋1⦌) ⟶ I} (hf : ∀ k, IsActiveMap (f k))
    {M : NDelta.over.{u + 1} I ⟶ C} (hM : DeltaAlg.IsComposite p I M)
    {N : NDelta.over.{u + 1} (fun _ => ⦋1⦌) ⟶ C'} (hN : DeltaAlg.IsComposite p' _ N)
    (hNM : N ≫ t' ≫ U = (NDelta.overFunctor.{u + 1} n).map f ≫ M ≫ t) :
    ∃ M' : NDelta.over.{u + 1} I ⟶ C', DeltaAlg.IsComposite p' I M' ∧ M' ≫ t' ≫ U = M ≫ t ∧
      AreNaturallyEquivalentOver U ((NDelta.overFunctor.{u + 1} n).map f ≫ M' ≫ t') (N ≫ t') := by
  have hq := SpacesTimes.isSymmetricMonoidal_proj.{u}
  obtain ⟨A, hA, hAc, hAN⟩ := h.exists_lift_restriction hq f (M ≫ t) (B := N ≫ t')
    ((Category.assoc _ _ _).trans hNM) (hM.liftsToTarget_of_isActive ht h hI hf)
  have w : A ≫ q' = NDelta.overProj I ≫ NDelta.cut n := by
    rw [← h.2.1.1, ← Category.assoc, hA, Category.assoc, ht.w, ← Category.assoc, hM.2.2.1.1]
  obtain ⟨M', rfl, hM'⟩ : ∃ M' : NDelta.over.{u + 1} I ⟶ C',
      M' ≫ t' = A ∧ M' ≫ p' = NDelta.overProj I :=
    ⟨ht'.lift A (NDelta.overProj I) w, ht'.lift_fst _ _ w, ht'.lift_snd _ _ w⟩
  rw [Category.assoc] at hA
  refine ⟨M', h.isComposite_of_forget hq ht ht' hN.1 hN.2.1 hM ⟨hM', fun a ha hi => ?_⟩ ?_, hA,
    hAN⟩
  · exact IsCoCartesianEdge.of_isPullback ht' (hAc a
      ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hq.isCoCartesianFibration ht _).2
        (hM.2.2.1.2 a ha hi)))
  · rw [hA]
    exact CatTransfer.areNaturallyEquivalentOver_rfl _

end InfinityCat
