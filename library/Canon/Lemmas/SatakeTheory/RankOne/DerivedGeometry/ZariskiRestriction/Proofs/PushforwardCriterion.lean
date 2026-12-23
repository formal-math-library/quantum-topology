import Canon.Bridge.Proofs.DerivedGeometry.ModuleZero
import Canon.Lemmas.InfinityCat.CompactTriangulated
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.CoherentStable
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ZariskiRestriction.IntersectionHomology

/-!
# Pushing forward from one affine open and restricting to another

Let `c` be strongly initial in an affine open, let a fully faithful functor `r` be right adjoint
to evaluation at `c`, and let the homology of `r b` at a point `c'` of a second affine open vanish
exactly when it does at a point `w` of their intersection.  Then finitely many elements of `H₀` of
the algebra at `c` test the homology of `r b` at `c'`: it vanishes exactly when that of `b` is
torsion for them.  So pushing forward the restriction of a sheaf that is zero at `c'` gives a sheaf
that is zero there.

See more: Ben-Zvi–Francis–Nadler, Proposition 3.19.

## Main results

* `DerivedGeometry.pow_smul_eq_zero_of_retract`: torsion in homology passes to retracts.
* `DerivedGeometry.Prestack.exists_pushforward_criterion`: the criterion.
* `DerivedGeometry.Prestack.exists_isZero_criterion`: when a pushforward restricts to zero.
* `DerivedGeometry.Prestack.isZero_evaluation_pushforward`: restrictions to affine opens commute.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory
  CartesianMonoidalCategory InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Torsion in homology passes to retracts in the homotopy category of modules. -/
theorem pow_smul_eq_zero_of_retract {x y : (moduleCategory R) _⦋0⦌}
    (r : Retract (hoObj x) (hoObj y)) {c : CommDGAlgCat.zeroHomology R.1} {n : ℤ}
    (h : ∀ m : (moduleOf R y).toDGModule.homology n, ∃ N : ℕ, c ^ N • m = 0)
    (m : (moduleOf R x).toDGModule.homology n) : ∃ N : ℕ, c ^ N • m = 0 := by
  obtain ⟨g, g', hgg'⟩ := exists_maps_of_retract r
  obtain ⟨N, hN⟩ := h (DGModule.homologyMapDegree g n m)
  refine ⟨N, ?_⟩
  have hid : ∀ m, DGModule.homologyMapDegree g' n (DGModule.homologyMapDegree g n m) = m := by
    intro m
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective m
    exact (QuotientAddGroup.eq_iff_sub_mem).2 (hgg' n z.1 z.2)
  rw [← hid m, ← map_smul, hN, map_zero]

/-- Torsion in homology is the same for isomorphic modules over a vertex. -/
theorem pow_smul_eq_zero_of_iso_at {v : (DGAlgebra k) _⦋0⦌} (hv : v = algebraVertex R)
    {x y : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌} (i : hoObj x ≅ hoObj y)
    {M M' : SemifreeModule R.1.obj} (hM : tupleOf x.1.1 = oneTuple R M)
    (hM' : tupleOf y.1.1 = oneTuple R M') {d : R.1.zeroHomology} {n : ℤ}
    (h : ∀ m : M'.toDGModule.homology n, ∃ N : ℕ, d ^ N • m = 0) :
    ∀ m : M.toDGModule.homology n, ∃ N : ℕ, d ^ N • m = 0 := by
  subst hv
  obtain rfl : moduleOf R x = M := congrFun (eq_of_heq (SemifreeTuple.mk.injEq .. |>.mp
    ((tupleOf_moduleCategoryIncl R x).symm.trans hM)).2.2) 0
  obtain rfl : moduleOf R y = M' := congrFun (eq_of_heq (SemifreeTuple.mk.injEq .. |>.mp
    ((tupleOf_moduleCategoryIncl R y).symm.trans hM')).2.2) 0
  exact pow_smul_eq_zero_of_retract ⟨i.hom, i.inv, i.hom_inv_id⟩ h

namespace Prestack

open _root_.DerivedGeometry.Prestack

/-- A sheaf restricts to zero at a dg point exactly when its value there is acyclic. -/
theorem isZero_evaluation_iff {Y : Prestack k} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    [Preadditive (hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra Y).app _ y)) : SSet.{u + 1}))]
    (X : hoFunctor.obj (QCoh Y : SSet.{u + 1})) :
    IsZero ((hoFunctor.map (underlyingEvaluation Y y)).toFunctor.obj X) ↔
      ∀ n a, ((valueTuple Y X.as.as y).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨(F : (QCoh Y : SSet.{u + 1}) _⦋0⦌), rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
  have hM := isStableCategory_underlying_modProj (v := (dgPoints.algebra Y).app _ y)
  have := hM.quasicategory
  refine ⟨fun h n a => ?_, fun h => ?_⟩
  · obtain ⟨z, hz⟩ := hM.exists_zero
    obtain ⟨i⟩ : Nonempty (hoObj ((underlyingEvaluation Y y).app _ F) ≅ hoObj z) :=
      ⟨h.iso (isZero_hoObj_of_isZeroVertex hz)⟩
    exact forall_tupleOf_of_retract ⟨i.hom, i.inv, i.hom_inv_id⟩ (fun M => M.HomologyVanishes n)
      (fun g h hgh hN => hN.of_maps g h hgh)
      (fun b => (homologyVanishes_and_isCoherent_of_isZeroVertex hz).1 b n) a
  · obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra Y).app _ y = algebraVertex R :=
      ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
    have key : ∀ {v : (DGAlgebra k) _⦋0⦌} (x : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌),
        v = algebraVertex R → (∀ n a, ((tupleOf x.1.1).obj a).toDGModule.HomologyVanishes n) →
          IsZeroVertex (underlying (modProj v) : SSet.{u + 1}) x := by
      rintro v x rfl h
      exact (isZeroVertex_moduleCategory_iff x).2 fun n => (forall_tupleOf_iff x n).1 (h n)
    exact isZero_hoObj_of_isZeroVertex (key ((underlyingEvaluation Y y).app _ F) hR h)

variable {Y : Prestack k}
  {P Q : Set (Y.points _⦋0⦌)} (hP : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj P)
  (hQ : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj Q)
  {c c' w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  {hcP : c ∈ (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1})
    {w | w.1.1 ∈ P}).obj (op ⦋0⦌)}
  (hc : InfinityCat.IsStronglyInitial (X := (InfinityCat.fullSubcomplex
    (dgPoints Y : SSet.{u + 1}) {w | w.1.1 ∈ P} : SSet.{u + 1})) ⟨c, hcP⟩)
  {hwQ : w ∈ (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1})
    {w | w.1.1 ∈ Q}).obj (op ⦋0⦌)}
  (hw : InfinityCat.IsStronglyInitial (X := (InfinityCat.fullSubcomplex
    (dgPoints Y : SSet.{u + 1}) {w | w.1.1 ∈ Q} : SSet.{u + 1})) ⟨w, hwQ⟩)
  (e : SSet.Edge c w)
  {r : hoFunctor.obj (underlying (modProj ((dgPoints.algebra Y).app _ c)) : SSet.{u + 1}) ⥤
    hoFunctor.obj (QCoh Y : SSet.{u + 1})} [r.Full] [r.Faithful]
  (adj : (hoFunctor.map (underlyingEvaluation Y c)).toFunctor ⊣ r)
  (hr : ∀ b n, (∀ a, ((valueTuple Y (r.obj b).as.as c').obj a).toDGModule.HomologyVanishes n) ↔
    ∀ a, ((valueTuple Y (r.obj b).as.as w).obj a).toDGModule.HomologyVanishes n)

include hP hQ hc hw e adj hr

/-- **Homology of a pushforward at another affine open**: it vanishes exactly when that of the
module is torsion for finitely many elements cutting out the intersection. -/
theorem exists_pushforward_criterion {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra Y).app _ c = algebraVertex R) :
    ∃ s : Finset R.1.zeroHomology,
      ∀ (x : (underlying (modProj ((dgPoints.algebra Y).app _ c)) : SSet.{u + 1}) _⦋0⦌)
        (M : SemifreeModule R.1.obj), tupleOf x.1.1 = oneTuple R M → ∀ n,
        (∀ a, ((valueTuple Y (r.obj (hoObj x)).as.as c').obj a).toDGModule.HomologyVanishes n) ↔
          ∀ d ∈ s, ∀ m : M.toDGModule.homology n, ∃ N : ℕ, d ^ N • m = 0 := by
  obtain ⟨s, hs⟩ := exists_homology_criterion hP hQ hc hw hR e
  refine ⟨s, fun x M hM n => (hr _ n).trans ?_⟩
  obtain ⟨M', hM'⟩ := exists_valueTuple_eq (r.obj (hoObj x)).as.as hR
  refine (hs _ M' hM' n).trans ?_
  -- the counit is invertible
  let F := (r.obj (hoObj x)).as.as
  have i : hoObj ((underlyingEvaluation Y c).app _ F) ≅ hoObj x :=
    (asIso adj.counit).app (hoObj x)
  exact ⟨fun h d hd => pow_smul_eq_zero_of_iso_at hR i.symm hM hM' (h d hd),
    fun h d hd => pow_smul_eq_zero_of_iso_at hR i hM' hM (h d hd)⟩

/-- **A pushforward restricts to zero at another affine open** exactly when the homology of the
module is torsion for finitely many elements cutting out the intersection. -/
theorem exists_isZero_criterion {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : (dgPoints.algebra Y).app _ c = algebraVertex R)
    [Preadditive (hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra Y).app _ c')) : SSet.{u + 1}))] :
    ∃ s : Finset R.1.zeroHomology,
      ∀ (x : (underlying (modProj ((dgPoints.algebra Y).app _ c)) : SSet.{u + 1}) _⦋0⦌)
        (M : SemifreeModule R.1.obj), tupleOf x.1.1 = oneTuple R M →
        (IsZero ((hoFunctor.map (underlyingEvaluation Y c')).toFunctor.obj (r.obj (hoObj x))) ↔
          ∀ n, ∀ d ∈ s, ∀ m : M.toDGModule.homology n, ∃ N : ℕ, d ^ N • m = 0) := by
  obtain ⟨s, hs⟩ := exists_pushforward_criterion hP hQ hc hw e adj hr hR
  exact ⟨s, fun x M hM => (isZero_evaluation_iff _).trans (forall_congr' fun n => hs x M hM n)⟩

/-- **Pushing forward a restriction keeps zero restrictions**: a sheaf zero at `c'`, pushed
forward from its restriction to `c`, is zero at `c'`. -/
theorem isZero_evaluation_pushforward {P' : Set (Y.points _⦋0⦌)}
    (hP' : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj P')
    {hc'P' : c' ∈ (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1})
      {w | w.1.1 ∈ P'}).obj (op ⦋0⦌)}
    (hc' : InfinityCat.IsStronglyInitial (X := (InfinityCat.fullSubcomplex
      (dgPoints Y : SSet.{u + 1}) {w | w.1.1 ∈ P'} : SSet.{u + 1})) ⟨c', hc'P'⟩)
    (e' : SSet.Edge c' w)
    [Preadditive (hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra Y).app _ c')) : SSet.{u + 1}))]
    (X : hoFunctor.obj (QCoh Y : SSet.{u + 1}))
    (hX : IsZero ((hoFunctor.map (underlyingEvaluation Y c')).toFunctor.obj X)) :
    IsZero ((hoFunctor.map (underlyingEvaluation Y c')).toFunctor.obj
      (r.obj ((hoFunctor.map (underlyingEvaluation Y c)).toFunctor.obj X))) := by
  obtain ⟨(F : (QCoh Y : SSet.{u + 1}) _⦋0⦌), rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
  obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra Y).app _ c = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  obtain ⟨R', hR'⟩ : ∃ R', (dgPoints.algebra Y).app _ c' = algebraVertex R' :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  obtain ⟨S, hS⟩ : ∃ S, (dgPoints.algebra Y).app _ w = algebraVertex S :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  -- the sheaf is acyclic at `w`, so its module at `c` is torsion
  let d := e'.map (dgPoints.algebra Y)
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq (R := R') (S := S)
    (SSet.Edge.mk d.edge (d.src_eq.trans hR') (d.tgt_eq.trans hS))
  have hFw : ∀ n a, ((valueTuple Y F w).obj a).toDGModule.HomologyVanishes n := fun n =>
    homologyVanishes_of_flatEdge F e' (isFlatMap_of_edge hP' hQ hc' hw e' hφ.symm) hφ.symm
      ((isZero_evaluation_iff _).1 hX n)
  obtain ⟨s, hs⟩ := exists_homology_criterion hP hQ hc hw hR e
  obtain ⟨M, hMF⟩ := exists_valueTuple_eq F hR
  -- so the pushforward of its restriction is acyclic at `c'`
  refine (isZero_evaluation_iff _).2 fun n => (hr _ n).2 ?_
  obtain ⟨M', hM'⟩ := exists_valueTuple_eq
    (r.obj (hoObj ((underlyingEvaluation Y c).app _ F))).as.as hR
  exact (hs _ M' hM' n).2 fun d hd => pow_smul_eq_zero_of_iso_at hR
    ((asIso adj.counit).app (hoObj ((underlyingEvaluation Y c).app _ F))) hM' hMF
    ((hs F M hMF n).1 (hFw n) d hd)

end Prestack

end SatakeTheory.RankOne.DerivedGeometry

end
