import Canon.Lemmas.LanglandsTheory.Kashiwara.BoundedValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.DecidedFunctions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.BoundedCohomology

/-!
# Maps out of compact sheaves, tested where finitely many loci are decided

Let finitely many pairs of complementary loci be cut out in `W`, for example the loci of `X ^ n`
where two points agree and where they differ.  If the homology of a sheaf on a prestack over `W_dR`
starts in degree `b` at the points that lie, for each pair, in one of the two loci, then at any
point with `r` equations it starts in degree `b - r`.  So out of a compact sheaf there is only the
zero map to the sheaves of large degree at the decided points.

## Main results

* `SatakeTheory.exists_bound_of_decided`: the bound at a point.
* `SatakeTheory.exists_forall_subsingleton_hom_of_decided`: maps out of a compact sheaf.
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry InfinityCat
open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack DerivedGeometry.ClosedSupport
open LanglandsTheory.Kashiwara

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k} {U : Prestack k}
  (t : U ⟶ deRham W) {κ : Type*} {S O : κ → Set W.obj} (s : Finset κ)
  (h : ∀ i ∈ s, CutOut W (S i) (O i))

include h

/-- **A bound at every point from bounds where finitely many loci are decided**, up to the number
of equations at the point. -/
theorem exists_bound_of_decided (y : (dgPoints U : SSet.{u + 1}) _⦋0⦌) :
    ∃ r : ℕ, ∀ (F : (QCoh U : SSet.{u + 1}) _⦋0⦌) (b : ℤ),
      (∀ z : (dgPoints U : SSet.{u + 1}) _⦋0⦌,
        (∀ i ∈ s, z ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (S i)) ∨
          z ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (O i))) →
        ∀ n < b, ∀ a, ((valueTuple U F z).obj a).toDGModule.HomologyVanishes n) →
      ∀ n < b - r, ∀ a, ((valueTuple U F y).obj a).toDGModule.HomologyVanishes n := by
  choose m c hc using fun i : s => (h i i.2).exists_equations t y
  let e := (Finite.equivFin (Σ i, Fin (m i))).symm
  refine ⟨Nat.card (Σ i, Fin (m i)), fun F b hF n hn => ?_⟩
  have hR : (dgPoints.algebra U).app _ y =
    algebraVertex (algebraOf ((dgPoints.algebra U).app _ y)) := CoherentNerve.eq_vertexOf_obj _
  obtain ⟨M, hM⟩ := exists_valueTuple_eq F hR
  rw [hM]
  refine fun _ => homologyVanishes_of_decidedFunctions (algebraOf ((dgPoints.algebra U).app _ y)).2
    (fun a => c (e a).1 (e a).2) M (fun T φ hT hφ n hn => ?_) n hn
  obtain ⟨z, g, hg, hz⟩ := exists_edge_homologyVanishes_baseChange F hR hM ⟨T, hT⟩ φ
  refine hz n (hF z (fun i hi => ?_) n hn)
  have key : ∀ a, IsUnit (CommDGAlgCat.toZeroHomology _ (CommDGAlgCat.zeroCyclesMap
      (edgeAlgebraMap (g.map (dgPoints.algebra U))) (c ⟨i, hi⟩ a))) ∨
        IsNilpotent (CommDGAlgCat.toZeroHomology _ (CommDGAlgCat.zeroCyclesMap
          (edgeAlgebraMap (g.map (dgPoints.algebra U))) (c ⟨i, hi⟩ a))) := fun a => by
    obtain ⟨a', ha'⟩ := e.surjective ⟨⟨i, hi⟩, a⟩
    have h₁ := hφ a'
    rw [ha'] at h₁
    exact (toZeroHomology_edgeAlgebraMap_iff (fun _ z => IsUnit z ∨ IsNilpotent z) _ _
      ((SSet.Edge.map_edge _ _).trans hg) _).2 h₁
  by_cases hu : ∃ a, IsUnit (CommDGAlgCat.toZeroHomology _ (CommDGAlgCat.zeroCyclesMap
      (edgeAlgebraMap (g.map (dgPoints.algebra U))) (c ⟨i, hi⟩ a)))
  · obtain ⟨a, ha⟩ := hu
    exact .inr ((hc ⟨i, hi⟩ z g).2.2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨a, rfl⟩) ha))
  · exact .inl ((hc ⟨i, hi⟩ z g).1.2 fun a => (key a).resolve_left fun ha => hu ⟨a, ha⟩)

/-- **Out of a compact sheaf there is only the zero map** to the sheaves of large degree at the
points where finitely many loci are decided. -/
theorem exists_forall_subsingleton_hom_of_decided {x : (QCoh U : SSet.{u + 1}) _⦋0⦌}
    (hx : SSet.IsCardinalCompact Cardinal.aleph0.{u} x) :
    ∃ n : ℕ, ∀ F : (QCoh U : SSet.{u + 1}) _⦋0⦌,
      (∀ z : (dgPoints U : SSet.{u + 1}) _⦋0⦌,
        (∀ i ∈ s, z ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (S i)) ∨
          z ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W (O i))) →
        ∀ m : ℤ, m < n → ∀ a, ((valueTuple U F z).obj a).toDGModule.HomologyVanishes m) →
      Subsingleton ((SSet.hoObj x : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) ⟶
        SSet.hoObj F) :=
  exists_forall_subsingleton_hom_of_sparse hx (P := fun n => {F | _}) fun y m => by
    obtain ⟨r, hr⟩ := exists_bound_of_decided t s h y
    exact ⟨(m + r + 1).toNat, fun n hn F hF => hr F n hF m (by omega)⟩

end SatakeTheory
