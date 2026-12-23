import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick

/-!
# Families of exact functors with uniformly bounded maps

Let a family of exact functors `Φ v : D ⥤ C` between triangulated categories with compact generators
be given.  If for all generators `A` of `C` and `F` of `D` the maps from the suspensions of `A` of
high order to the `Φ v F` are zero, with one bound for all `v`, then so they are for all compact
objects.

## Main results

* `SatakeTheory.CoarseFunctor.hasBoundedMaps_of_generators`
-/

universe w

noncomputable section

open CategoryTheory Limits Pretriangulated Triangulated CompactThick ZeroObject

namespace SatakeTheory.CoarseFunctor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [HasShift C ℤ] {J : Type*}

/-- The maps from suspensions of `A` of high order to the values of the functors at `F` are zero,
with one bound for all functors. -/
def HasBoundedMaps (Φ : J → D ⥤ C) (A : C) (F : D) : Prop :=
  ∃ b : ℤ, ∀ n, b < n → ∀ v (f : A⟦n⟧ ⟶ (Φ v).obj F), f = 0

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

section Source

variable (Φ : J → D ⥤ C) (F : D)

instance : ObjectProperty.IsStableUnderRetracts fun A => HasBoundedMaps Φ A F where
  of_retract := by
    rintro K L r ⟨b, hb⟩
    refine ⟨b, fun n hn v f => ?_⟩
    have h := hb n hn v (r.r⟦n⟧' ≫ f)
    rw [← Category.id_comp f, ← (shiftFunctor C n).map_id, ← r.retract, Functor.map_comp,
      Category.assoc, h, comp_zero]

instance : ObjectProperty.IsTriangulated fun A => HasBoundedMaps Φ A F where
  exists_zero := ⟨0, isZero_zero C, 0, fun n _ _ _ =>
    ((shiftFunctor C n).map_isZero (isZero_zero C)).eq_of_src _ _⟩
  isStableUnderShiftBy m := ⟨by
    rintro K ⟨b, hb⟩
    refine ⟨b - m, fun n hn v f => ?_⟩
    exact (cancel_epi ((shiftFunctorAdd C m n).hom.app K)).1
      ((hb (m + n) (by lia) v _).trans comp_zero.symm)⟩
  ext₂' T hT := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    refine ObjectProperty.le_isoClosure _ _ ⟨max a b, fun n hn v f => ?_⟩
    obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₂ _ (Triangle.shift_distinguished _ hT n) f
      (ha n (by lia) v _)
    exact (congrArg (_ ≫ ·) (hb n (by lia) v g)).trans comp_zero

end Source

variable [Preadditive D] [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]

section Target

variable (Φ : J → D ⥤ C) (A : C)

instance : ObjectProperty.IsStableUnderRetracts fun F => HasBoundedMaps Φ A F where
  of_retract := by
    rintro K L r ⟨b, hb⟩
    refine ⟨b, fun n hn v f => ?_⟩
    have h := hb n hn v (f ≫ (Φ v).map r.i)
    rw [← Category.comp_id f, ← (Φ v).map_id, ← r.retract, Functor.map_comp, reassoc_of% h,
      zero_comp]

instance [∀ v, (Φ v).CommShift ℤ] [∀ v, (Φ v).IsTriangulated] :
    ObjectProperty.IsTriangulated fun F => HasBoundedMaps Φ A F where
  exists_zero := ⟨0, isZero_zero D, 0, fun n _ v _ =>
    ((Φ v).map_isZero (isZero_zero D)).eq_of_tgt _ _⟩
  isStableUnderShiftBy m := ⟨by
    rintro K ⟨b, hb⟩
    refine ⟨b + m, fun n hn v f => ?_⟩
    obtain ⟨g, hg⟩ := (shiftFunctor C m).map_surjective
      ((shiftFunctorAdd' C (n - m) m n (by lia)).inv.app A ≫ f ≫ ((Φ v).commShiftIso m).hom.app K)
    rw [hb (n - m) (by lia) v g, Functor.map_zero] at hg
    rw [← cancel_mono (((Φ v).commShiftIso m).hom.app K), zero_comp,
      ← cancel_epi ((shiftFunctorAdd' C (n - m) m n (by lia)).inv.app A), ← hg, comp_zero]⟩
  ext₂' T hT := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    refine ObjectProperty.le_isoClosure _ _ ⟨max a b, fun n hn v f => ?_⟩
    obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂ _ ((Φ v).map_distinguished _ hT) f
      (hb n (by lia) v _)
    exact (congrArg (· ≫ _) (ha n (by lia) v g)).trans zero_comp

end Target

variable [IsTriangulated C] [IsTriangulated D] [HasCoproducts.{w} C] [HasCoproducts.{w} D]
  [LocallySmall.{w} C] [LocallySmall.{w} D] {Φ : J → D ⥤ C} [∀ v, (Φ v).CommShift ℤ]
  [∀ v, (Φ v).IsTriangulated]

/-- **Maps to the values of a family of exact functors are uniformly bounded** on compact objects if
they are on compact generators. -/
theorem hasBoundedMaps_of_generators {ι κ : Type w} {A : ι → C} {F : κ → D}
    (hA : ∀ i, factorsFiniteSums.{w} C (A i)) (hF : ∀ j, factorsFiniteSums.{w} D (F j))
    (hA' : ∀ X : C, (∀ (i : ι) (n : ℤ) (f : (A i)⟦n⟧ ⟶ X), f = 0) → IsZero X)
    (hF' : ∀ X : D, (∀ (j : κ) (n : ℤ) (f : (F j)⟦n⟧ ⟶ X), f = 0) → IsZero X)
    (h : ∀ i j, HasBoundedMaps Φ (A i) (F j)) {K : C} {L : D} (hK : factorsFiniteSums.{w} C K)
    (hL : factorsFiniteSums.{w} D L) : HasBoundedMaps Φ K L :=
  prop_of_factorsFiniteSums F (fun L => HasBoundedMaps Φ K L) hF
    (fun j => prop_of_factorsFiniteSums A (fun K => HasBoundedMaps Φ K (F j)) hA
      (fun i => h i j) hA' hK) hF' hL

end SatakeTheory.CoarseFunctor

end
