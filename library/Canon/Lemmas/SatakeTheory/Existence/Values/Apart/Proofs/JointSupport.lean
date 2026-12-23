import Canon.Lemmas.LanglandsTheory.Kashiwara.OfEquations
import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.ZeroValues
import Canon.Lemmas.SatakeTheory.Existence.Gluing.Proofs.LabelEquivalence
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.LocusBounds

/-!
# Crystals supported in finitely many loci

Finitely many cut-out loci of a prestack in groupoids have a cut-out intersection, and a crystal
supported in each of them is supported in the intersection.

## Main results

* `SatakeTheory.cutOut_forall`: the intersection is cut out.
* `SatakeTheory.mem_zeroCrystals_avoiding`: supports in the intersection.
* `SatakeTheory.hasChartBound_of_coversLocus_univ`: bounds are seen on covers.
-/

universe u

open CategoryTheory Simplicial SSet DerivedGeometry DerivedGeometry.Prestack
open DerivedGeometry.ClassicalPrestack (classicalPointAt deRhamPoints)
open LanglandsTheory.Kashiwara (CutOut avoiding zeroCrystals)

noncomputable section

namespace SatakeTheory

/-- **Finitely many cut-out loci have a cut-out intersection.** -/
theorem cutOut_forall {k : Type u} [CommRing k] {Q : ClassicalPrestack k} {ι : Type*} [Finite ι]
    {S O : ι → Set Q.obj} (hS : ∀ i {a b : Q.obj}, (a ⟶ b) → a ∈ S i → b ∈ S i)
    (h : ∀ i, CutOut Q (S i) (O i)) :
    CutOut Q {a | ∀ i, a ∈ S i} (avoiding Q {a | ∀ i, a ∈ S i}) := by
  classical
  have := Fintype.ofFinite ι
  refine LanglandsTheory.Kashiwara.cutOut_avoiding_of_isReduced (fun f ha i => hS i f (ha i))
    fun a ha => ?_
  choose t ht using fun i => h i a ha
  refine ⟨Finset.univ.biUnion t, fun b φ hb => ?_⟩
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, forall_exists_index]
  exact ⟨fun hbS x i hx => (ht i b φ hb).1.1 (hbS i) x hx,
    fun hx i => (ht i b φ hb).1.2 fun x hxi => hx x i hxi⟩

variable {k : Type u} [Field k] [CharZero k] {Q : ClassicalPrestack k} {ι : Type*}
  {S O : ι → Set Q.obj} (h : ∀ i, CutOut Q (S i) (O i)) (F : (QCoh Q.deRham : SSet.{u + 1}) _⦋0⦌)

include h

/-- A crystal that has no values in a locus where it is supported has none where it meets others. -/
theorem homologyVanishes_of_forall_mem (s : Finset ι) {D : Set Q.obj}
    (hD : ∀ {a b : Q.obj}, (a ⟶ b) → a ∈ D → b ∈ D)
    (hF : ∀ y, classicalPointAt y ∈ D → (∀ i ∈ s, classicalPointAt y ∈ S i) → ∀ n a,
      ((valueTuple Q.deRham F y).obj a).toDGModule.HomologyVanishes n)
    (hO : ∀ i ∈ s, ∀ y, classicalPointAt y ∈ O i → ∀ n a,
      ((valueTuple Q.deRham F y).obj a).toDGModule.HomologyVanishes n) :
    ∀ y, classicalPointAt y ∈ D → ∀ n a,
      ((valueTuple Q.deRham F y).obj a).toDGModule.HomologyVanishes n := by
  classical
  induction s using Finset.induction with
  | empty => exact fun y hy => hF y hy fun i hi => absurd hi (Finset.notMem_empty i)
  | insert i s hi ih =>
    refine ih (fun y hy hys n => ?_) fun j hj => hO j (Finset.mem_insert_of_mem hj)
    refine (h i).homologyVanishes_of_subset (𝟙 Q.deRham) F
      (Q := LanglandsTheory.Kashiwara.deRhamSet Q {a | a ∈ D} ∩
        {z | ∀ j ∈ s, z ∈ LanglandsTheory.Kashiwara.deRhamSet Q (S j)})
      (fun a b g ha => ⟨hD (nerve.homEquiv (g.map (deRhamPoints Q))) ha.1, fun j hj =>
        (h j).deRhamSet_closed a b g (ha.2 j hj)⟩) (fun z hz hzS => hF z hz.1 fun j hj => ?_)
      (fun z _ hzO => hO i (Finset.mem_insert_self i s) z hzO) (y := y) ⟨hy, hys⟩ n
    rcases Finset.mem_insert.1 hj with rfl | hj
    exacts [hzS, hz.2 j hj]

/-- **Crystals supported in finitely many loci are supported in the intersection.** -/
theorem mem_zeroCrystals_avoiding [Finite ι]
    (hS : ∀ i {a b : Q.obj}, (a ⟶ b) → a ∈ S i → b ∈ S i) (hF : ∀ i, F ∈ zeroCrystals Q (O i)) :
    F ∈ zeroCrystals Q (avoiding Q {a | ∀ i, a ∈ S i}) := by
  have := Fintype.ofFinite ι
  refine LanglandsTheory.Kashiwara.mem_zeroCrystals_of_forall_homologyVanishes F
    (homologyVanishes_of_forall_mem h F Finset.univ (fun f ha c g => ha c (f ≫ g))
      (fun y hy hyS n => homologyVanishes_of_mem_of_mem (t := 𝟙 Q.deRham) (cutOut_forall hS h)
        (hoObj F) (fun i => hyS i (Finset.mem_univ i)) hy n)
      fun i _ y hy => homologyVanishes_of_mem_zeroCrystals (hF i) hy)

omit h in
/-- **Bounds at charts are seen on covers of all points.** -/
theorem hasChartBound_of_coversLocus_univ [IsAlgClosed k] {E : ClassicalPrestack k}
    {Φ : E.toBasedCategory ⥤ᵇ Q.toBasedCategory} (hΦ : CoversLocus Φ Set.univ) {s : ℤ}
    (hF : HasChartBound E s ((ClassicalPrestack.dmodPullback Φ).app _ F)) :
    HasChartBound Q s F := by
  let S : Empty → Set Q.obj := isEmptyElim
  have hS : ∀ i, CutOut Q (S i) (S i) := isEmptyElim
  have e : {a | ∀ i, a ∈ S i} = Set.univ := Set.eq_univ_of_forall fun _ => isEmptyElim
  exact hasChartBound_of_pullback Φ (cutOut_forall isEmptyElim hS) (e ▸ hΦ)
    (mem_zeroCrystals_avoiding hS F isEmptyElim isEmptyElim) hF

end SatakeTheory

end
