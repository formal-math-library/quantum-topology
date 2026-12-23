import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.EntryRestriction
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.NilpotentClasses
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TupleTransform

/-!
# Differences of a class of degree two at points of a curve

A class of degree two on the de Rham prestack of a proper scheme `X` is summed over the entries of
the tuples of points, with signs.  The points of some entries may be moved to a rational point,
where the class vanishes.  So if for one `n` the `n`-th powers of the sums vanish for tuples with
more and more positive entries, the class is zero.

See more: Laumon, *Transformation de Fourier généralisée*, Section 6.

## Main definitions

* `SatakeTheory.Tori.placeTuple`: tuples with a fixed point at the new labels.

## Main results

* `SatakeTheory.Tori.eq_zero_of_classPower_differences`: the vanishing.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat InfinityCat.Operators InfinityFoundations DerivedGeometry
  DerivedGeometry.Prestack
open AlgebraicGeometry ClassicalLanglands LanglandsSpectral LanglandsSpectral.RankOne
  LanglandsStatement

noncomputable section

namespace SatakeTheory.Tori

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditiveColours RK1.preadditive_hoSheaves

/-- Composites of maps of functors of points. -/
theorem ofFunctorMap_comp {k : Type u} [CommRing k] {F F' F'' : CommAlgCat.{u} k ⥤ Type u}
    {α : F ⟶ F'} {β : F' ⟶ F''} {γ : F ⟶ F''} (h : ∀ R y, β.app R (α.app R y) = γ.app R y) :
    (ClassicalPrestack.ofFunctorMap α).comp (ClassicalPrestack.ofFunctorMap β) =
      ClassicalPrestack.ofFunctorMap γ := by
  obtain rfl : α ≫ β = γ := by
    ext
    exact h _ _
  rfl

section Places

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) {J K : Type u} (φ : K → Option J)

/-- Tuples with their points at some labels and a fixed point at the others. -/
def placeTuple : (pointsStack X J).toBasedCategory ⥤ᵇ (pointsStack X K).toBasedCategory :=
  ClassicalPrestack.ofFunctorMap (F := specOver ⋙ markedPoints X J)
    (F' := specOver ⋙ markedPoints X K)
    { app _ := ↾fun y t => (φ t).elim (toUnit _ ≫ x) y
      naturality _ _ f := by
        ext y
        funext t
        change (φ t).elim _ _ = _ ≫ (φ t).elim _ _
        cases φ t
        · exact (comp_toUnit_assoc _ _).symm
        · rfl }

variable {φ}

/-- Placed tuples have their points at the labels. -/
theorem placeTuple_comp {t : K} {j : J} (h : φ t = some j) :
    (placeTuple x φ).comp (tupleEntry X t) = tupleEntry X j :=
  ofFunctorMap_comp fun R y => by
    change (φ t).elim _ _ = _
    rw [h]
    rfl

/-- The fixed point is at the other labels. -/
theorem placeTuple_comp_of_none {t : K} (h : φ t = none) :
    ∃ b : (pointsStack X J).toBasedCategory ⥤ᵇ (schemePrestack (𝟙_ (Over (Spec
        (CommRingCat.of k))))).toBasedCategory,
      (placeTuple x φ).comp (tupleEntry X t) = b.comp (RankOne.schemePrestackMap x) := by
  let a : specOver ⋙ markedPoints X J ⟶ (Scheme.schemePoints (CommRingCat.of k)).obj (𝟙_ _) :=
    { app _ := ↾fun _ => toUnit _, naturality _ _ _ := by ext; exact toUnit_unique _ _ }
  refine ⟨ClassicalPrestack.ofFunctorMap a, (ofFunctorMap_comp fun R y => ?_).trans
    (ofFunctorMap_comp (γ := a ≫ (Scheme.schemePoints _).map x) fun _ _ => rfl).symm⟩
  change (φ t).elim _ _ = _
  rw [h]
  rfl

variable [CharZero k] {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
  (c : unitSheaf (ClassicalPrestack.deRham (k := k) (schemePrestack X)) ⟶
    (hoPullback (toPoint (ClassicalPrestack.deRham (k := k) (schemePrestack X)))).obj L)
  (i : letI := RK1.hasShift_hoSheaves (Prestack.point k);
    L ≅ (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧)

include i in
/-- A class of degree two vanishes at a rational point. -/
theorem pointClassPullback_rationalPoint :
    RK1.pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (RankOne.schemePrestackMap x)) c =
      0 := by
  let O := 𝟙_ (Over (Spec (CommRingCat.of k)))
  have : IsProper O.hom := inferInstanceAs (IsProper (𝟙 _))
  have : SmoothOfRelativeDimension 0 O.hom := inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 _))
  let F := hoPullback (toPoint (ClassicalPrestack.deRham (k := k) (schemePrestack O)))
  exact (cancel_mono (F.map i.hom)).1
    ((eq_zero_of_pointClass_gt O 0 (n := 2) two_pos _).trans zero_comp.symm)

include i in
/-- The sum of the multiples of a class over the entries of placed tuples. -/
theorem pointClassPullback_placeTuple [Fintype J] [Fintype K] (l : K → ℤ) (a : J → K)
    (ha : ∀ t j, φ t = some j ↔ a j = t) (hl : ∀ j, l (a j) = 1) :
    RK1.pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (placeTuple x φ))
        (∑ t, l t • RK1.pointClassPullback (ClassicalPrestack.deRhamMap (k := k)
          (tupleEntry X t)) c) =
      ∑ j, RK1.pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (tupleEntry X j)) c := by
  let F := pullbackHom (L := L) (ClassicalPrestack.deRhamMap (k := k) (placeTuple x φ))
  have hF (t : K) : F (l t • RK1.pointClassPullback (ClassicalPrestack.deRhamMap (k := k)
      (tupleEntry X t)) c) = l t • RK1.pointClassPullback (ClassicalPrestack.deRhamMap (k := k)
        ((placeTuple x φ).comp (tupleEntry X t))) c :=
    (map_zsmul F _ _).trans
      (congrArg (l t • ·) (RK1.pointClassPullback_deRhamMap_comp (k := k) (placeTuple x φ) _ c))
  refine (map_sum F _ _).trans (Fintype.sum_of_injective a (fun j j' h => ?_) _ _
    (fun t ht => ?_) fun j => ?_).symm
  · exact Option.some_injective _ (((ha _ j).2 rfl).symm.trans ((ha _ j').2 h.symm))
  · obtain ⟨b, hb⟩ := placeTuple_comp_of_none x (φ := φ) (t := t)
      (Option.eq_none_iff_forall_ne_some.2 fun j hj => ht ⟨j, (ha t j).1 hj⟩)
    rw [hF, hb, ← RK1.pointClassPullback_deRhamMap_comp, pointClassPullback_rationalPoint x c i,
      RK1.pointClassPullback_zero, smul_zero]
  · rw [hF, placeTuple_comp x ((ha _ j).2 rfl), hl, one_smul]

end Places

section Powers

variable {k : Type u} [Field k] [CharZero k] {L : hoFunctor.obj (QCoh (Prestack.point k) :
  SSet.{u + 1})} [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- Sums of pullbacks of a class along factorisations through an isomorphism are nilpotent if the
sum of the pullbacks along the composites is. -/
theorem classPower_sum_eq_zero {A B D S : Prestack k} {J : Type*} [Fintype J] (t : A ⟶ B)
    [IsIso t] (d : J → (B ⟶ D)) (e : D ⟶ S) {f : J → (A ⟶ S)} (h : ∀ j, t ≫ d j ≫ e = f j)
    (c : unitSheaf S ⟶ (hoPullback (toPoint S)).obj L) {n : ℕ}
    (hn : classPower (colourClass hm (∑ j, RK1.pointClassPullback (f j) c)) n = 0) :
    classPower (colourClass hm
      (∑ j, RK1.pointClassPullback (d j) (RK1.pointClassPullback e c))) n = 0 := by
  have h₁ : RK1.pointClassPullback (inv t) (∑ j, RK1.pointClassPullback (f j) c) =
      ∑ j, RK1.pointClassPullback (d j) (RK1.pointClassPullback e c) := by
    refine (map_sum (pullbackHom (inv t)) _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
    refine (RK1.pointClassPullback_comp (inv t) (f j) c).trans ?_
    rw [← h, IsIso.inv_hom_id_assoc]
    exact (RK1.pointClassPullback_comp (d j) e c).symm
  rw [← h₁]
  exact classPower_colourClass_pullback_eq_zero hm (inv t) hn

omit [Quasicategory (DGAlgebra k)] in
/-- A class vanishes if a pullback does that a map into it undoes. -/
theorem eq_zero_of_pointClassPullback {A D S : Prestack k} (o : S ⟶ A) {t : A ⟶ D} {e : D ⟶ S}
    {f : A ⟶ S} (h : t ≫ e = f) (ho : o ≫ f = 𝟙 S)
    {c : unitSheaf S ⟶ (hoPullback (toPoint S)).obj L} (hc : RK1.pointClassPullback e c = 0) :
    c = 0 := by
  rw [← RK1.pointClassPullback_id c, ← ho, ← h, ← RK1.pointClassPullback_comp,
    ← RK1.pointClassPullback_comp, hc, RK1.pointClassPullback_zero, RK1.pointClassPullback_zero]

variable {X : Over (Spec (CommRingCat.of k))}

omit [CharZero k] [Quasicategory (DGAlgebra k)] in
/-- The entry of a tuple is that of the tuple with this single label. -/
theorem tuplesDiagonal_entryPoint {J : Type u} (j : J) :
    stackTuples X J ≫ tuplesDiagonal X (fun _ : PUnit.{u + 1} => j) ≫ entryPoint X PUnit.unit =
      ClassicalPrestack.deRhamMap (tupleEntry X j) := by
  rw [← Category.assoc, ← pointsStackMap_stackTuples, Category.assoc, stackTuples_entryPoint]
  exact (ClassicalPrestack.deRhamMap_comp _ _).symm

/-- **The differences of a non-zero class are not nilpotent of a fixed order.** -/
theorem eq_zero_of_classPower_differences [IsProper X.hom]
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)
    (c : unitSheaf (ClassicalPrestack.deRham (k := k) (schemePrestack X)) ⟶
      (hoPullback (toPoint (ClassicalPrestack.deRham (k := k) (schemePrestack X)))).obj L)
    (i : letI := RK1.hasShift_hoSheaves (Prestack.point k);
      L ≅ (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧) (n : ℕ)
    {K : ℕ → Type u} [∀ s, Fintype (K s)] (l : ∀ s, K s → ℤ) (a : ∀ s, Fin s ↪ K s)
    (hl : ∀ s j, l s (a s j) = 1)
    (h : ∀ s, classPower (colourClass hm (∑ t, l s t •
      RK1.pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (tupleEntry X t)) c)) n = 0) :
    c = 0 := by
  let o : (schemePrestack X : ClassicalPrestack k).toBasedCategory ⥤ᵇ
      (pointsStack X PUnit.{u + 1}).toBasedCategory :=
    ClassicalPrestack.ofFunctorMap (F := (Scheme.schemePoints (CommRingCat.of k)).obj X)
      (F' := specOver ⋙ markedPoints X PUnit.{u + 1}) { app _ := ↾fun y _ => y }
  have ho : ClassicalPrestack.deRhamMap (o.comp (tupleEntry X PUnit.unit)) = 𝟙 _ :=
    congrArg ClassicalPrestack.deRhamMap (ofFunctorMap_comp (γ := 𝟙 _) fun _ _ => rfl)
  refine eq_zero_of_pointClassPullback (k := k) (ClassicalPrestack.deRhamMap (k := k) o)
    (stackTuples_entryPoint X PUnit.unit.{u + 1})
    ((ClassicalPrestack.deRhamMap_comp _ _).symm.trans ho)
    (eq_zero_of_classPower_powerClass X _ hm i n fun J _ => ?_)
  let e := (Fintype.equivFin J).toEmbedding.trans (a (Fintype.card J))
  have := isIso_stackTuples X J
  refine classPower_sum_eq_zero (k := k) hm (stackTuples X J) _ (entryPoint X PUnit.unit)
    (fun j => tuplesDiagonal_entryPoint j) c ?_
  have h₁ := classPower_colourClass_pullback_eq_zero hm
    (ClassicalPrestack.deRhamMap (k := k) (placeTuple x (Function.partialInv e)))
    (h (Fintype.card J))
  rw [pointClassPullback_placeTuple x c i _ e
    (fun t j => e.injective.isPartialInv j t) fun j => hl _ _] at h₁
  exact h₁

end Powers

end SatakeTheory.Tori

end
