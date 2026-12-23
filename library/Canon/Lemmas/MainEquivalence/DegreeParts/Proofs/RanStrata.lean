import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanEvaluationFibres
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.StrataSums
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.LabelLoci
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Diagonals
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.LineFunctor

/-!
# Sheaves over the Ran space are seen at tuples of distinct points

A finite subset of a proper curve is the set of entries of a tuple, and the tuples are stratified by
which entries agree.  So a sheaf on the Ran space, times a prestack, is zero when it is so at all
tuples of distinct points.

See more: Gaitsgory, *Contractibility of the space of rational maps*, Section 1.1.

## Main results

* `SatakeTheory.MainEquivalence.isZero_of_forall_distinctRange`: sheaves.
* `SatakeTheory.MainEquivalence.isIso_of_forall_distinctRange`: maps of sheaves.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry
  InfinityCat LanglandsStatement LanglandsSpectral SatakeTheory.Tori
open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] (S : Prestack k)

/-- Points of a product lift along a map of the second factor. -/
theorem exists_dgPoint_prodMap {A B : Prestack k} (f : A ⟶ B)
    {y : (dgPoints (Prestack.prod S B) : SSet.{u + 1}) _⦋0⦌} {v : A.points _⦋0⦌}
    (h : (Prestack.Hom.points f).app _ v = (Prestack.Hom.points (prod.snd S B)).app _ y.1.1) :
    ∃ z, (dgPointsMap (prod.map (𝟙 S) f)).app _ z = y := by
  obtain ⟨w, hw, -⟩ := Types.exists_of_isPullback ((Tori.isPullback_prodMap_id S f).map
    ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))) y.1.1 v h.symm
  obtain ⟨z, -, hz⟩ := Types.exists_of_isPullback ((isPullback_dgPointsMap
    (prod.map (𝟙 S) f)).map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))) w y hw
  exact ⟨z, hz⟩

variable {S} {X : Over (Spec (CommRingCat.of k))} {K : Type u} [Finite K]

/-- **A point over a tuple that decides every diagonal** comes from a tuple of distinct points. -/
theorem exists_distinct_of_decided
    {y : (dgPoints (Prestack.prod S (tuplesDeRham X K)) : SSet.{u + 1}) _⦋0⦌}
    (hy : ∀ r : Setoid K,
      y ∈ dgPointsIn ((Prestack.Hom.points (prod.snd S _ ≫ tuplesToPower X K)).app _ ⁻¹'
        deRhamSet _ (constantOn X r)) ∨
      y ∈ dgPointsIn ((Prestack.Hom.points (prod.snd S _ ≫ tuplesToPower X K)).app _ ⁻¹'
        deRhamSet _ (avoidingOn X K r))) :
    ∃ (r : Setoid K) (z : _), (dgPointsMap (prod.map (𝟙 S)
      (distinctInclusion X (Quotient r) ≫ tuplesDiagonal X (Quotient.mk r)))).app _ z = y := by
  let a : (ofFunctor (powerPoints X K)).obj := nerveEquiv ((ClassicalPrestack.deRhamPoints _).app _
    ((Prestack.Hom.points (prod.snd S _ ≫ tuplesToPower X K)).app _ y.1.1))
  let r := Setoid.ker (AlgebraicGeometry.BeilinsonDrinfeld.coord (I := K) a.2)
  obtain ⟨v, hv, hvy⟩ := exists_distinct_of_mem_exactPart r
    (v := (Prestack.Hom.points (prod.snd S _)).app _ y.1.1)
    ⟨le_refl r, Set.mem_iInter₂.2 fun s hs => (hy s).resolve_left hs⟩
  exact ⟨r, exists_dgPoint_prodMap S _
    (v := ⟨v, (vertex_mem_fullSubcomplex_iff _).2 hv⟩) hvy⟩

variable [CharZero k] [IsProper X.hom]

/-- **A sheaf over the Ran space is zero when it is so at all tuples of distinct points.** -/
theorem isZero_of_forall_distinctRange {A : qcohHo.obj (op (Prestack.prod S (Prestack.ranSpace X)))}
    (h : ∀ (K : Type u) [Finite K] [Nonempty K],
      IsZero ((sheafPullback (prod.map (𝟙 S) (distinctRange X K))).obj A)) : IsZero A := by
  refine (isZero_iff_forall_homologyVanishes A).2 fun y n => ?_
  obtain ⟨I, t, ht⟩ := exists_tupleRange_app X
    ((Prestack.Hom.points (prod.snd S (Prestack.ranSpace X))).app _ y.1.1)
  let K := (ULift.down I).carrier
  obtain ⟨z, rfl⟩ := exists_dgPoint_prodMap S (tupleRange X K) ht
  refine (homologyVanishes_sheafPullback_iff (prod.map (𝟙 S) (tupleRange X K)) A z n).1 ?_
  have : Finite (Setoid K) := Finite.of_injective (fun r : Setoid K => r.r)
    fun _ _ h => Setoid.ext fun i j => iff_of_eq (congrFun₂ h i j)
  have := Fintype.ofFinite (Setoid K)
  refine homologyVanishes_of_forall_decided (prod.snd S _ ≫ tuplesToPower X K) Finset.univ
    (fun r _ => cutOut_constantOn (X := X) r) _ (fun y hy n => ?_) z n
  obtain ⟨r, z, rfl⟩ := exists_distinct_of_decided fun r => hy r (Finset.mem_univ r)
  have : Nonempty (Quotient r) := Nonempty.map (Quotient.mk r) inferInstance
  have e : prod.map (𝟙 S) (distinctInclusion X (Quotient r) ≫ tuplesDiagonal X (Quotient.mk r)) ≫
      prod.map (𝟙 S) (tupleRange X K) = prod.map (𝟙 S) (distinctRange X (Quotient r)) := by
    refine prodMap_of_comp S ((Category.assoc _ _ _).trans (congrArg _ ?_))
    exact tuplesDiagonal_tupleRange X Quotient.mk_surjective
  refine (homologyVanishes_sheafPullback_iff _ ((sheafPullback _).obj A) z n).1 ?_
  refine (isZero_iff_forall_homologyVanishes _).1 ?_ z n
  exact (CategoryTheory.Functor.congr_obj (sheafPullback_of_comp e) A) ▸ h (Quotient r)

/-- **Maps of sheaves over the Ran space are invertible when they are so at all tuples of distinct
points.** -/
theorem isIso_of_forall_distinctRange
    {A B : qcohHo.obj (op (Prestack.prod S (Prestack.ranSpace X)))} (f : A ⟶ B)
    (h : ∀ (K : Type u) [Finite K] [Nonempty K],
      IsIso ((sheafPullback (prod.map (𝟙 S) (distinctRange X K))).map f)) : IsIso f := by
  obtain ⟨_, _, _, _, _, _, _, _, -⟩ := exists_triangulated_qcohHo (k := k)
  obtain ⟨C, g, d, hT⟩ := Pretriangulated.distinguished_cocone_triangle f
  refine (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hT).1
    (isZero_of_forall_distinctRange fun K _ _ => ?_)
  exact (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _
    ((sheafPullback (prod.map (𝟙 S) (distinctRange X K))).map_distinguished _ hT)).2 (h K)

end SatakeTheory.MainEquivalence
