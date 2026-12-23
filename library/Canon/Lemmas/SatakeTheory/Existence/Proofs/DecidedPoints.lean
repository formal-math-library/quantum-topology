import Canon.Lemmas.DerivedGeometry.ProperPushforward.PullbackFinite
import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.Devissage
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Cofibre

/-!
# Crystals at points where finitely many loci are decided

Let finitely many pairs of complementary loci be cut out in a prestack in groupoids.  A map of
crystals is invertible as soon as its pullbacks are along maps whose de Rham prestacks reach all the
points that lie, for each pair, in one of the two loci.

## Main results

* `SatakeTheory.homologyVanishes_of_decided`: zero values.
* `SatakeTheory.isInvertibleEdge_of_decided`: invertible maps.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet DerivedGeometry InfinityCat
  LanglandsTheory.Kashiwara
open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]

/-- A sheaf without values at the start of a map of points has none at its end. -/
theorem homologyVanishes_valueTuple_of_edge {Y : Prestack k} (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    {y y' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge y y')
    (h : ∀ n a, ((valueTuple Y F y).obj a).toDGModule.HomologyVanishes n) (n : ℤ) (a) :
    ((valueTuple Y F y').obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨φ, M, N, g, hM, hN, hg⟩ := exists_quasiIso_baseChange_valueTuple F e
    (CoherentNerve.eq_vertexOf_obj _) (CoherentNerve.eq_vertexOf_obj _)
  revert a
  rw [hN]
  refine fun _ => homologyVanishes_of_quasiIsomorphism hg fun _ hx =>
    M.mem_boundaries_baseChange φ.hom (fun m _ hy => ?_) hx
  have hm := h m
  rw [hM] at hm
  exact hm (0 : Fin 1) hy

variable {W : ClassicalPrestack k} {ι : Type*} {S O : ι → Set W.obj}

/-- For each of finitely many pairs of loci the classical point lies in one of the two. -/
def IsDecided (s : Finset ι) (S O : ι → Set W.obj)
    (y : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∀ i ∈ s, classicalPointAt y ∈ S i ∨ classicalPointAt y ∈ O i

/-- **A crystal without values at the points where finitely many loci are decided is zero.** -/
theorem homologyVanishes_of_decided (s : Finset ι) (h : ∀ i ∈ s, CutOut W (S i) (O i))
    (F : (QCoh W.deRham : SSet.{u + 1}) _⦋0⦌)
    (hF : ∀ y, IsDecided s S O y → ∀ n a,
      ((valueTuple W.deRham F y).obj a).toDGModule.HomologyVanishes n) :
    ∀ y n a, ((valueTuple W.deRham F y).obj a).toDGModule.HomologyVanishes n := by
  classical
  induction s using Finset.induction with
  | empty => exact fun y => hF y fun i hi => absurd hi (Finset.notMem_empty i)
  | insert i s hi ih =>
    have hs := fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ih hs fun y hy n => ?_
    refine (h i (Finset.mem_insert_self i s)).homologyVanishes_of_subset (𝟙 W.deRham) F
      (Q := {z | ∀ j ∈ s, z ∈ deRhamSet W (S j) ∨ z ∈ deRhamSet W (O j)})
      (fun a b g ha j hj => (ha j hj).imp ((hs j hj).deRhamSet_closed a b g)
        ((hs j hj).deRhamSet_open_closed a b g)) (fun z hz hzS => hF z fun j hj => ?_)
      (fun z hz hzO => hF z fun j hj => ?_) hy n
    · rcases Finset.mem_insert.1 hj with rfl | hj
      exacts [.inl hzS, hz j hj]
    · rcases Finset.mem_insert.1 hj with rfl | hj
      exacts [.inr hzO, hz j hj]

/-- **A map of crystals is invertible** when its pullbacks are along maps that reach, up to maps of
points, all points where finitely many loci are decided. -/
theorem isInvertibleEdge_of_decided (s : Finset ι) (h : ∀ i ∈ s, CutOut W (S i) (O i))
    {M N : (QCoh W.deRham : SSet.{u + 1}) _⦋0⦌} (e : Edge M N)
    (H : ∀ y, IsDecided s S O y → ∃ (Z : ClassicalPrestack k)
      (Φ : Z.toBasedCategory ⥤ᵇ W.toBasedCategory) (q : (dgPoints Z.deRham : SSet.{u + 1}) _⦋0⦌),
      Nonempty (Edge ((dgPointsMap (deRhamMap Φ)).app _ q) y) ∧
        InfinityCat.IsInvertibleEdge (e.map (dmodPullback Φ))) :
    InfinityCat.IsInvertibleEdge e := by
  have := quasicategory_dgAlgebra k
  have hdet := fun Y : Prestack k =>
    (qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
      exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
      exists_adjunction_baseChange Y).2.2
  obtain ⟨z, hz, hzF⟩ := exists_cofibre.{u} (isStableCategory_qcoh W.deRham)
    (isCocomplete_qcoh W.deRham) e
  refine hz ((isZero_hoObj_iff_forall_homologyVanishes (isStableCategory_qcoh _) (hdet _) z).2
    (homologyVanishes_of_decided s h z fun y hy => ?_))
  obtain ⟨Z, Φ, q, ⟨l⟩, hΦ⟩ := H y hy
  refine homologyVanishes_valueTuple_of_edge z l fun n => ?_
  have hq := (isZero_hoObj_iff_forall_homologyVanishes (isStableCategory_qcoh _) (hdet _) _).1
    (hzF (isStableCategory_qcoh Z.deRham)
      (preservesSmallColimits_underlyingPullback_field (deRhamMap Φ)) hΦ) q n
  rwa [valueTuple_pullback] at hq

end SatakeTheory
