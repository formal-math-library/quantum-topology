import Canon.Lemmas.SatakeTheory.Existence.Gluing.Proofs.CutOutEquivalence
import Canon.Lemmas.SatakeTheory.Existence.Gluing.Proofs.FibrewiseEquivalence
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.PairLabels

/-!
# Equivalences of sheaves over labelled points

Let `q` be a map of prestacks over `V_dR` for a prestack `V` in groupoids with finitely many
labelled points of a curve, and a weak equivalence on the fibres over a set of points, among them
all at which any two labels agree or are disjoint.  Pullback of sheaves along `q` is an equivalence
as soon as it is bijective on morphisms into sheaves supported where the labels agree along a
partition, on the parts where they are disjoint off it.

## Main results

* `SatakeTheory.PointLabels.isAffineMorphism_isDisjoint`: two labels are disjoint on an affine
  part.
* `SatakeTheory.PointLabels.isEquivalence_sheafPullback`: the criterion.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry
  InfinityCat SSet ClassicalLanglands LanglandsStatement

noncomputable section

namespace SatakeTheory

open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara
open Tori (AcyclicOver)

variable {k : Type u} [Field k] [CharZero k] {V : ClassicalPrestack k} {ι : Type}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

namespace PointLabels

variable (x : PointLabels X V ι) {P Q : Prestack k}

/-- **The part where two labels are disjoint** is affine. -/
theorem isAffineMorphism_isDisjoint (i j : ι) (t : Q ⟶ deRham V) :
    IsAffineMorphism (dgPointsMap (subprestackMap Q
      (subprestack.preimage_closed (x.cutOut i j).deRhamSet_open_closed t))) := by
  have key {S S' : Set (Q.points _⦋0⦌)} (h : S = S')
      (hS : ∀ a b, SSet.Edge a b → a ∈ S → b ∈ S) (hS' : ∀ a b, SSet.Edge a b → a ∈ S' → b ∈ S')
      (haff : IsAffineMorphism (dgPointsMap (subprestackMap Q hS'))) :
      IsAffineMorphism (dgPointsMap (subprestackMap Q hS)) := by
    subst h
    exact haff
  refine key (Set.ext fun z => ?_) _ _
    (Tori.isAffineMorphism_dgPointsMap_distinct_preimage (t ≫ (x.pair i j).toTuples))
  refine Iff.trans ?_ ((x.pair i j).toTuples_mem_distinctPoints _).symm
  refine ⟨fun h => ⟨fun _ _ e => e ▸ rfl, fun b b' hb => ?_⟩, fun h => h.2 false true (by simp)⟩
  match b, b', hb with
  | true, true, hb => exact absurd rfl hb
  | false, false, hb => exact absurd rfl hb
  | false, true, _ => exact h
  | true, false, _ => exact IsDisjoint.symm (x := x) (isReduced_obj_deRhamPoints _) h

end PointLabels

section

variable {Q : Prestack k} {t : Q ⟶ deRham V}

/-- Sheaves have no homology where a locus meets its complementary one. -/
theorem homologyVanishes_of_mem_of_mem {S O : Set V.obj} (h : CutOut V S O)
    (N : qcohHo.obj (op Q)) {y : (dgPoints Q : SSet.{u + 1}) _⦋0⦌}
    (hS : y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet V S))
    (hO : y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet V O)) (n : ℤ) (a) :
    ((valueTuple Q N.as.as y).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨N', -, hN', -, h'⟩ := Tori.exists_part t h N
  exact (h' y hS n).1 (hN' y hO n) a

end

namespace PointLabels

variable [Finite ι] (x : PointLabels X V ι) {D : Set ((deRham V).points _⦋0⦌)}
  (hdec : ∀ s, (∀ i j, s ∈ deRhamSet V {a | x.point i a = x.point j a} ∨
    s ∈ deRhamSet V {a | x.IsDisjoint i j a}) → s ∈ D)
  (htate : ∀ (C : Setoid ι) {P Q : Prestack k} {q : P ⟶ Q} {t : Q ⟶ deRham V},
    IsEquivalenceOnFibres D q t → LiesOver t (x.locus ⊥ C) → ∀ N : qcohHo.obj (op Q),
      (∀ i j, C i j → i ≠ j → AcyclicOver t {a | x.IsDisjoint i j a} N) →
        ∀ F, Function.Bijective fun f : F ⟶ N => (sheafPullback q).map f)

include hdec htate in
/-- **Pullback of sheaves over labelled points is an equivalence** when it is so where the labels
agree or are disjoint, and bijective on morphisms into sheaves supported where they agree. -/
theorem isEquivalence_sheafPullback {P Q : Prestack k} {q : P ⟶ Q} {t : Q ⟶ deRham V}
    (h : IsEquivalenceOnFibres D q t) : (sheafPullback q).IsEquivalence := by
  have : Fintype ι := Fintype.ofFinite ι
  refine isEquivalence_of_forall_cutOut (κ := {p : ι × ι // p.1 ≠ p.2})
    (fun p => x.cutOut p.1.1 p.1.2) (fun p _ t => x.isAffineMorphism_isDisjoint p.1.1 p.1.2 t)
    (T := IsEquivalenceOnFibres D) (fun hq _ hL => hq.part hL) (fun {P Q q t} hq N hN F => ?_)
    (fun {P Q q t} hq hp => ?_) h
  · by_cases hz : IsZero N
    · exact ⟨fun _ _ _ => hz.eq_of_tgt _ _, fun g =>
        ⟨hz.from_ F, ((Tori.isZero_iff_forall_homologyVanishes _).2 fun _ n =>
          (valueTuple_pullback q N.as.as _).symm ▸
            (Tori.isZero_iff_forall_homologyVanishes N).1 hz _ n).eq_of_tgt _ _⟩⟩
    obtain ⟨y, hy, n, a, hn⟩ : ∃ y : (dgPoints Q : SSet.{u + 1}) _⦋0⦌, (∀ p : ι × ι,
        y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet V {a | x.point p.1 a = x.point p.2 a}) ∨
        y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet V {a | x.IsDisjoint p.1 p.2 a})) ∧
          ∃ n a, ¬ ((valueTuple Q N.as.as y).obj a).toDGModule.HomologyVanishes n := by
      by_contra! hv
      exact hz ((Tori.isZero_iff_forall_homologyVanishes N).2
        (homologyVanishes_of_forall_decided t (Finset.univ : Finset (ι × ι))
          (fun p _ => x.cutOut p.1 p.2) N.as.as fun y hy =>
            hv y fun p => hy p (Finset.mem_univ p)))
    let a₀ : V.obj := nerveEquiv ((deRhamPoints V).app _ ((Hom.points t).app _ y.1.1))
    refine htate (Setoid.ker fun i => x.point i a₀) hq
      (fun z => ⟨fun i j e => e ▸ rfl, fun i j hij => ?_⟩) N (fun i j hij hne => ?_) F
    · have hne : i ≠ j := fun e => hij (congrArg (x.point · a₀) e)
      refine (hN ⟨(i, j), hne⟩).resolve_right (fun h' => ?_) z
      exact hn (h' y ((hy (i, j)).resolve_left hij) n a)
    · exact (hN ⟨(i, j), hne⟩).resolve_left fun h' =>
        hn (homologyVanishes_of_mem_of_mem (x.cutOut i j) N hij (h' _) n a)
  · have h' := hq.isPointwiseEquivalence fun y => hdec _ fun i j => by
      by_cases e : i = j
      · exact .inl (e ▸ rfl)
      · exact (hp ⟨(i, j), e⟩).imp (· y) (· y)
    have := innerFibration_moduleFamilyProj k
    have := quasicategory_moduleFamily k
    have : (sheafPullback q).IsEquivalence :=
      isEquivalence_hoFunctor_map (isEquivalence_underlying_pullback_of_fibrewise q h')
    infer_instance

end PointLabels

end SatakeTheory

end
