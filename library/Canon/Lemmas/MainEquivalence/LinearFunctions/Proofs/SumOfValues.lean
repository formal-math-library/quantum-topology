import Canon.Lemmas.MainEquivalence.Kernels.Proofs.DirectImageArrows
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.MarkedColours
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.MarkValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PushedClasses

/-!
# Values of linear functions at the points of finite subsets

Let `Z ⟶ B` be a family over a prestack `B`, and let `α` be a function on `Z`, linear in a sheaf on
`B`.  On the sections of the family near a finite subset of the points of a proper curve, over a
`B`-local system, there is the function of the value at a point of the subset.  It is linear in the
sum of the values of the sheaf over the points of the subset.

## Main results

* `MainEquivalence.exists_isSumOfValues`, `MainEquivalence.exists_isSumOfValues_mark`: linear
  functions near finite subsets have values at the points.
-/

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsStatement Limits MonoidalCategory SatakeTheory SatakeTheory.MainEquivalence SatakeTheory.Tori

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {B Z : Prestack k}

section

variable {K : Type u} [Finite K] [Nonempty K] {T : Prestack k}
  (s : T ⟶ prod (localSystems X B) (distinctTuples X K))

/-- Distinct points with one of them as a mark. -/
theorem comp_distinctMarked_subset (i : K) :
    (s ≫ prod.map (𝟙 _) (distinctMarked X K fun _ : PUnit => i)) ≫
      prod.map (𝟙 _) (markedRan.subset X PUnit) = s ≫ prod.map (𝟙 _) (distinctRange X K) :=
  (Category.assoc _ _ _).trans (congrArg (s ≫ ·) (prodMap_of_comp _ (distinctMarked_subset _)))

end

variable [CharZero k] {N : sheafColours B}
  {M : sheafColours (prod (localSystems X B) (ranSpace X))}
  {m : (colourPullback (valueAtMark X (universalMap X B))).obj N ⟶
    (colourPullback (prod.map (𝟙 _) (markedRan.subset X PUnit))).obj M} {K : Type u} [Finite K]
  [Nonempty K] {T : Prestack k} (s : T ⟶ prod (localSystems X B) (distinctTuples X K))

/-- **Over distinct points** the sum over the points is the sum of the values. -/
theorem exists_isColimit_entryValues [IsProper X.hom]
    (hm : (colourPullback (prod.map (𝟙 _) (markedRan.subset X PUnit))).IsUniversalArrowTo m) :
    ∃ e : ∀ i, (colourPullback ((s ≫ prod.map (𝟙 _) (distinctInclusion X K) ≫
        restrictToTuple X B K) ≫ entryValue X B i)).obj N ⟶
        (colourPullback (s ≫ prod.map (𝟙 _) (distinctRange X K))).obj M,
      (∀ i, ∃ h₁ h₂, e i = eqToHom h₁ ≫ (colourPullback
        (s ≫ prod.map (𝟙 _) (distinctMarked X K fun _ : PUnit => i))).map m ≫ eqToHom h₂) ∧
      Nonempty (IsColimit (Cofan.mk _ e)) := by
  have h (i : K) : (s ≫ prod.map (𝟙 _) (distinctMarked X K fun _ : PUnit => i)) ≫
      valueAtMark X (universalMap X B) = (s ≫ prod.map (𝟙 _) (distinctInclusion X K) ≫
        restrictToTuple X B K) ≫ entryValue X B i :=
    (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) (distinctMarked_valueAtMark X i B)).trans
      ((Category.assoc _ _ _).trans (congrArg (s ≫ ·) (Category.assoc _ _ _))).symm)
  exact ⟨_, fun i => ⟨_, _, rfl⟩, nonempty_isColimit_distinctMarked _ hm s
    (fun i => colourPullback_obj_of_comp (h i) N)
      fun i => (colourPullback_obj_of_comp (comp_distinctMarked_subset X s i) M).symm⟩

variable {f : Z ⟶ B} (hf : SSet.leftFibrations (Hom.points f)) {α : (colourPullback f).obj N ⟶ 𝟙_ _}
  {α' : (colourPullback (nearSections.toBase X hf)).obj M ⟶ 𝟙_ _} {S : Prestack k}
  {a : S ⟶ nearSections X hf}
  {p : S ⟶ prod (localSystems X B) (markedRan X PUnit)}
  (sq : IsPullback (Hom.points a) (Hom.points p) (Hom.points (nearSections.toBase X hf))
    (Hom.points (prod.map (𝟙 _) (markedRan.subset X PUnit))))
  (w : a ≫ nearSections.toBase X hf = p ≫ prod.map (𝟙 _) (markedRan.subset X PUnit))
  (H : (colourPullback p).map m ≫ restrictFunctions w α' =
    restrictFunctions (sectionValue_comp X hf w) α)

include sq H in
/-- **The function of the values** is the value of the function, over distinct points. -/
theorem map_comp_restrictFunctions_entryValue {i : K}
    {e : (colourPullback ((s ≫ prod.map (𝟙 _) (distinctInclusion X K) ≫ restrictToTuple X B K) ≫
      entryValue X B i)).obj N ⟶ (colourPullback (s ≫ prod.map (𝟙 _) (distinctRange X K))).obj M}
    (he : ∃ h₁ h₂, e = eqToHom h₁ ≫ (colourPullback
      (s ≫ prod.map (𝟙 _) (distinctMarked X K fun _ : PUnit => i))).map m ≫ eqToHom h₂)
    {R : Prestack k} {g : R ⟶ T} {x : R ⟶ spreadPrestack X Z K} {n : R ⟶ nearSections X hf}
    (w₁ : n ≫ nearSections.toBase X hf = g ≫ s ≫ prod.map (𝟙 _) (distinctRange X K))
    (h₁ : n ≫ strictPullback.snd _ _ _ = x ≫ spreadRange X Z K)
    (h₂ : x ≫ spreadMap X f K =
      g ≫ s ≫ prod.map (𝟙 _) (distinctInclusion X K) ≫ restrictToTuple X B K)
    (w' : (x ≫ entryValue X Z i) ≫ f = g ≫ (s ≫ prod.map (𝟙 _) (distinctInclusion X K) ≫
      restrictToTuple X B K) ≫ entryValue X B i) :
    (colourPullback g).map e ≫ restrictFunctions w₁ α' = restrictFunctions w' α := by
  obtain ⟨y, hy₁, hy₂⟩ := exists_hom_of_isPullback sq n
    (g ≫ s ≫ prod.map (𝟙 _) (distinctMarked X K fun _ : PUnit => i))
      (w₁.trans ((congrArg (g ≫ ·) (comp_distinctMarked_subset X s i).symm).trans
        (Category.assoc _ _ _).symm))
  refine map_comp_restrictFunctions_of_comp w (sectionValue_comp X hf w) H hy₂ he hy₁
    (comp_sectionValue X hf w ?_ ?_) w₁ w'
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ strictPullback.snd _ _ _) hy₁).trans h₁)
  · have h₃ : x ≫ spreadProj X Z K = g ≫ s ≫ prod.snd _ _ ≫ distinctInclusion X K := by
      refine (congrArg (x ≫ ·) (spreadMap_proj X f K)).symm.trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ spreadProj X B K) h₂).trans ?_))
      refine (Category.assoc _ _ _).trans (congrArg (g ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (s ≫ ·) ((Category.assoc _ _ _).trans ?_))))
      exact (congrArg (prod.map (𝟙 _) (distinctInclusion X K) ≫ ·)
        (restrictToTuple_comp_spreadProj X B K)).trans (Prestack.prod.map_snd _ _)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ prod.snd _ _) hy₂).trans (Eq.trans ?_
      ((congrArg (· ≫ tupleMarked X fun _ : PUnit => i) h₃).symm.trans (Category.assoc _ _ _))))
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (g ≫ ·) ((Category.assoc _ _ _).trans
      (Eq.trans (congrArg (s ≫ ·) ?_) (Category.assoc _ _ _).symm))) (Category.assoc _ _ _).symm)
    exact (Prestack.prod.map_snd _ _).trans (Category.assoc _ _ _).symm

/-- Pullback along the identity. -/
theorem colourPullback_id (A : Prestack k) : colourPullback (𝟙 A) = 𝟭 _ := by
  obtain ⟨e, -, he⟩ := exists_colourPullback_id (Category.comp_id (𝟙 A))
  exact (colourPullback_of_comp (Category.comp_id (𝟙 A))).symm.trans (Functor.ext_of_iso e _ he)

/-- **Linear functions near finite subsets** have values at the points: at the marks, the arrow `m`
and the functions on local systems with values in the family. -/
theorem exists_isSumOfValues_mark (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]
    [SmoothOfRelativeDimension 1 X.hom] {B Z : Prestack k} {f : Z ⟶ B}
    (hf : SSet.leftFibrations (Hom.points f)) {N : sheafColours B}
    (α : (colourPullback f).obj N ⟶ 𝟙_ _) :
    ∃ (M : sheafColours (prod (localSystems X B) (ranSpace X)))
      (m : (colourPullback (valueAtMark X (universalMap X B))).obj N ⟶
        (colourPullback (prod.map (𝟙 _) (markedRan.subset X PUnit))).obj M)
      (α' : (colourPullback (nearSections.toBase X hf)).obj M ⟶ 𝟙_ _),
      (colourPullback (prod.map (𝟙 _) (markedRan.subset X PUnit))).IsUniversalArrowTo m ∧
      IsSumOfValues X hf α α' ∧
      ∀ {c : prod (localSystems X Z) (markedRan X PUnit) ⟶ nearSections X hf}
        (w : c ≫ nearSections.toBase X hf =
          prod.map (localSystemsMap X f) (𝟙 _) ≫ prod.map (𝟙 _) (markedRan.subset X PUnit))
        (w' : valueAtMark X (universalMap X Z) ≫ f =
          prod.map (localSystemsMap X f) (𝟙 _) ≫ valueAtMark X (universalMap X B)),
        c ≫ strictPullback.snd _ _ _ =
          prod.map (𝟙 _) (markedRan.subset X PUnit) ≫ ranEvaluation X Z →
          (colourPullback (prod.map (localSystemsMap X f) (𝟙 _))).map m ≫ restrictFunctions w α' =
            restrictFunctions w' α := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  let q := prod.map (𝟙 (localSystems X B)) (markedRan.subset X PUnit)
  have hq : SSet.leftFibrations (Hom.points q) := MorphismProperty.of_isPullback
    (P := SSet.leftHornInclusions.rlp) (Tori.isPullback_prodMap_id _ _).flip
      (leftFibrations_markedRan_subset X PUnit)
  have hq' : IsUniversallyLeftAdjointable q := isUniversallyLeftAdjointable_prodMap_subset X PUnit _
  have : (colourPullback q).IsRightAdjoint :=
    isRightAdjoint_colourPullback (isCoCartesianFamily_moduleFamilyProj k) hq'
  obtain ⟨M, m, hm⟩ : ∃ (M : sheafColours (prod (localSystems X B) (ranSpace X)))
      (m : (colourPullback (valueAtMark X (universalMap X B))).obj N ⟶ (colourPullback q).obj M),
      (colourPullback q).IsUniversalArrowTo m :=
    ⟨_, _, (Adjunction.ofIsRightAdjoint (colourPullback q)).isUniversalArrowTo_unit _⟩
  have sq := strictPullback.isPullback_points (nearSections.toBase X hf) q hq
  have w := strictPullback.condition (nearSections.toBase X hf) q hq
  obtain ⟨α', H⟩ := exists_map_comp_restrictFunctions w hq' hq sq.flip hm
    (restrictFunctions (sectionValue_comp X hf w) α)
  refine ⟨M, m, α', hm, fun {K} _ _ {T} s => ?_, fun {c} w₁ w₂ hc => ?_⟩
  · obtain ⟨e, he, hc⟩ := exists_isColimit_entryValues X s hm
    exact ⟨e, hc, fun {_ _ _ _} w₁ h₁ h₂ {i} w' =>
      map_comp_restrictFunctions_entryValue X s hf sq w H (he i) w₁ h₁ h₂ w'⟩
  · obtain ⟨y, hy₁, hy₂⟩ := exists_hom_of_isPullback sq c _ w₁
    refine map_comp_restrictFunctions_of_comp w (sectionValue_comp X hf w) H (n := y) (c := 𝟙 _)
      (hy₂.trans (Category.comp_id _).symm) ?_ hy₁ (comp_sectionValue_localSystems X hf w ?_ ?_)
      w₁ w₂
    · have h := colourPullback_id (prod (localSystems X B) (markedRan X PUnit))
      exact ⟨(Functor.congr_obj h _).symm, Functor.congr_obj h _,
        eq_of_heq ((eqToHom_comp_heq _ _).trans ((CategoryTheory.comp_eqToHom_heq _ _).trans
          (Functor.hcongr_hom h m))).symm⟩
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ strictPullback.snd _ _ _) hy₁).trans hc)
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ prod.snd _ _) hy₂).trans
          ((Prestack.prod.map_snd _ _).trans (Category.comp_id _)))


/-- **Linear functions near finite subsets** have values at the points. -/
theorem exists_isSumOfValues (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]
    [SmoothOfRelativeDimension 1 X.hom] {B Z : Prestack k} {f : Z ⟶ B}
    (hf : SSet.leftFibrations (Hom.points f)) {N : sheafColours B}
    (α : (colourPullback f).obj N ⟶ 𝟙_ _) :
    ∃ (M : sheafColours (prod (localSystems X B) (ranSpace X)))
      (α' : (colourPullback (nearSections.toBase X hf)).obj M ⟶ 𝟙_ _), IsSumOfValues X hf α α' ∧
        IsPushedClass (prod.map (𝟙 _) (markedRan.subset X PUnit))
          (pullbackClass (valueAtMark X (universalMap X B)) (toSkeleton N)) (toSkeleton M) := by
  obtain ⟨M, m, α', hm, h, -⟩ := exists_isSumOfValues_mark X hf α
  exact ⟨M, α', h, _, M, m, hm, toSkeleton_colourPullback _ _, rfl⟩

end MainEquivalence
