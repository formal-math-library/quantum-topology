import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.ColourParts
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.FamilyClasses
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.FaithfulSpreads
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.PartsTimes
import Canon.Lemmas.MainEquivalence.LinearFunctions.UniversalClasses

/-!
# Universal parts of the functions

Let `f : Y' ⟶ Y` and `p : Y ⟶ D` be maps of prestacks and `ℓ` a class of sheaves on `Y`.  Functions
on `Y'` that are linear in a sheaf on `Y` are the universal part of degree `ℓ` when, over products
with any prestack, all functions that are linear in the product of `ℓ` with a sheaf from `D` come
from them.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.

## Main definitions

* `MainEquivalence.IsUniversalPart f p ℓ a`: the class `a` of functions is the universal part.

## Main results

* `MainEquivalence.IsDegreePart.isUniversalPart`: parts over a product with a stack with weights.
* `MainEquivalence.isDegreePart_of_isUniversalFor`: universal functions are parts.
-/

universe u

open CategoryTheory Opposite MonoidalCategory DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor
  InfinityCat

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Y' Y D Y₀' Y₀ : Prestack k} {f : Y' ⟶ Y}

/-- The class of a pullback. -/
theorem toSkeleton_toSheafColours_sheafPullback (t : Y₀ ⟶ Y) (c : qcohHo.obj (op Y)) :
    toSkeleton ((toSheafColours Y₀).obj ((sheafPullback t).obj c)) =
      pullbackClass t (toSkeleton ((toSheafColours Y).obj c)) := by
  rw [← colourPullback_toSheafColours_obj, toSkeleton_colourPullback]

/-- The class of a tensor product. -/
theorem toSkeleton_toSheafColours_tensorClass (ℓ : SheafClasses Y) (c : qcohHo.obj (op Y)) :
    toSkeleton ((toSheafColours Y).obj ((tensorClass ℓ).obj c)) =
      toSkeleton ((toSheafColours Y).obj c) * ℓ := by
  obtain ⟨o, rfl⟩ := Quotient.exists_rep ℓ
  obtain ⟨i⟩ := nonempty_toSheafColours_comp_tensorRight_iso o
  exact (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨(i.app c).symm⟩).trans
    (Skeleton.toSkeleton_tensorObj _ _)

/-- Universal families of functions. -/
theorem isUniversalFor_familyClass_iff {c c' : qcohHo.obj (op Y)}
    {w : (sheafPullback f).obj c ⟶ Tori.unitSheaf Y'} :
    (familyClass w).IsUniversalFor (toSkeleton ((toSheafColours Y).obj c')) ↔
      Function.Bijective fun x : c' ⟶ c => (sheafPullback f).map x ≫ w := by
  let e := eqToIso (colourPullback_toSheafColours_obj f c')
  let E : ((sheafPullback f).obj c' ⟶ Tori.unitSheaf Y') ≃
      ((colourPullback f).obj ((toSheafColours Y).obj c') ⟶ 𝟙_ _) :=
    (Functor.FullyFaithful.ofFullyFaithful (toSheafColours Y')).homEquiv.trans
      (e.symm.homCongr (sheafUnitIso Y'))
  refine FunctionClass.isUniversalFor_iff.trans
    (((Functor.FullyFaithful.ofFullyFaithful (toSheafColours Y)).homEquiv.bijective.of_comp_iff
      _).symm.trans (Iff.trans (Eq.to_iff (congrArg Function.Bijective (funext fun x => ?_)))
        (E.comp_bijective fun x : c' ⟶ c => (sheafPullback f).map x ≫ w)))
  change (colourPullback f).map ((toSheafColours Y).map x) ≫ _ = e.hom ≫ (toSheafColours Y').map
    ((sheafPullback f).map x ≫ w) ≫ (sheafUnitIso Y').hom
  rw [colourPullback_toSheafColours_map, Functor.map_comp]
  simp [e]

/-- Universal families on equivalent families of prestacks. -/
theorem isUniversalFor_pullFamilyClass_iff {t' : Y₀' ⟶ Y'} {f₀ : Y₀' ⟶ Y₀} {t : Y₀ ⟶ Y}
    (sq : t' ≫ f = f₀ ≫ t) (ht : IsPointwiseEquivalence t) (ht' : IsPointwiseEquivalence t')
    {a : FunctionClass (colourPullback f)} {x : SheafClasses Y} :
    (pullFamilyClass sq a).IsUniversalFor (pullbackClass t x) ↔ a.IsUniversalFor x := by
  have := isEquivalence_colourPullback ht
  have := isEquivalence_colourPullback ht'
  obtain ⟨⟨A, a⟩, rfl⟩ := Quotient.exists_rep a
  obtain ⟨x, rfl⟩ := Quotient.exists_rep x
  rw [← toSkeleton_colourPullback]
  exact isUniversalFor_squareFunction_iff _

/-- The functions `a`, over products with any prestack `Z`, are universal for the families that are
linear in the tensor product of a sheaf of class `ℓ` with a sheaf from `Z × D`. -/
def IsUniversalPart (f : Y' ⟶ Y) (p : Y ⟶ D) (ℓ : SheafClasses Y)
    (a : FunctionClass (colourPullback f)) : Prop :=
  ∀ (Z : Prestack k) (n : SheafClasses (prod Z D)),
    (pullFamilyClass (prod.map_snd (𝟙 Z) f).symm a).IsUniversalFor
      (pullbackClass (prod.map (𝟙 Z) p) n * pullbackClass (prod.snd Z Y) ℓ)

/-- Universal parts over all prestacks that are products. -/
theorem IsUniversalPart.isUniversalFor {p : Y ⟶ D} {ℓ : SheafClasses Y}
    {a : FunctionClass (colourPullback f)} (h : IsUniversalPart f p ℓ a) {Z : Prestack k}
    {z : Y₀ ⟶ Z} {t : Y₀ ⟶ Y} (ht : IsPointwiseEquivalence (prod.lift z t)) {t' : Y₀' ⟶ Y'}
    {f₀ : Y₀' ⟶ Y₀} (ht' : IsPointwiseEquivalence (prod.lift (f₀ ≫ z) t')) (sq : t' ≫ f = f₀ ≫ t)
    (n : SheafClasses (prod Z D)) :
    (pullFamilyClass sq a).IsUniversalFor
      (pullbackClass (prod.lift z (t ≫ p)) n * pullbackClass t ℓ) := by
  have sq' : prod.lift (f₀ ≫ z) t' ≫ prod.map (𝟙 Z) f = f₀ ≫ prod.lift z t := by
    refine prod.hom_ext ?_ ?_ <;> simp only [Category.assoc, prod.lift_fst, prod.lift_snd,
      prod.map_fst, prod.map_snd, reassoc_of% @prod.lift_snd.{u}, Category.comp_id, sq]
  have e := (isUniversalFor_pullFamilyClass_iff sq' ht ht').2 (h Z n)
  rw [pullFamilyClass_pullFamilyClass _ _ (prod.lift_snd z t) (prod.lift_snd _ t') sq, map_mul,
    pullbackClass_pullbackClass, pullbackClass_pullbackClass, prod.lift_snd] at e
  rwa [show prod.lift z t ≫ prod.map (𝟙 Z) p = prod.lift z (t ≫ p) from ?_] at e
  refine prod.hom_ext ?_ ?_ <;> simp only [Category.assoc, prod.lift_fst, prod.lift_snd,
      prod.map_fst, prod.map_snd, reassoc_of% @prod.lift_snd.{u}, Category.comp_id]

/-- Pullback along the projection from a stack with weights is fully faithful, over products. -/
theorem full_faithful_prodMap_fst {T : Prestack k} {L : Type*} {c : L → SheafClasses T}
    (hc : HasWeights T c) {l₀ : L} (h₀ : c l₀ = 1) (Z V : Prestack k) :
    (sheafPullback (prod.map (𝟙 Z) (prod.fst V T))).Full ∧
      (sheafPullback (prod.map (𝟙 Z) (prod.fst V T))).Faithful := by
  let q : prod Z (prod V T) ⟶ T := prod.snd _ _ ≫ prod.snd _ _
  let e : prod Z (prod V T) ⟶ prod T (prod Z V) := prod.lift q (prod.map (𝟙 Z) (prod.fst V T))
  have : IsIso e := ⟨prod.lift (prod.snd _ _ ≫ prod.fst _ _)
      (prod.lift (prod.snd _ _ ≫ prod.snd _ _) (prod.fst _ _)), by
    refine prod.hom_ext ?_ (prod.hom_ext ?_ ?_) <;> simp only [e, q, Category.assoc,
      prod.lift_fst, prod.lift_snd, prod.map_fst, prod.map_snd,
      reassoc_of% @prod.lift_snd.{u}, Category.comp_id, Category.id_comp], by
    refine prod.hom_ext ?_ (prod.hom_ext ?_ ?_) <;> simp only [e, q, Category.assoc,
      prod.lift_fst, prod.lift_snd, prod.map_fst, prod.map_snd,
      reassoc_of% @prod.lift_snd.{u}, Category.comp_id, Category.id_comp]⟩
  exact (isLeftAdjoint_full_faithful_of_hasWeightsAlong
    (hc q (prod.map (𝟙 Z) (prod.fst V T)) (isPointwiseEquivalence_of_isIso e)) (l₀ := l₀)
      (by rw [h₀, map_one])).2

/-- **Parts of the functions** over a product with a stack with weights are universal. -/
theorem IsDegreePart.isUniversalPart {W' V T : Prestack k} {f : W' ⟶ prod V T}
    (hf : IsAffineMorphism (Hom.points f)) (hT : IsPerfectArtinStack T) {L : Type*}
    {c : L → SheafClasses T} (hc : HasWeights T c) {l₀ : L} (h₀ : c l₀ = 1)
    (ℓ : (SheafClasses (prod V T))ˣ) {A : qcohHo.obj (op (prod V T))}
    {w : (sheafPullback f).obj A ⟶ Tori.unitSheaf W'} (hw : IsDegreePart f (prod.fst V T) ℓ w) :
    IsUniversalPart f (prod.fst V T) ℓ (familyClass w) := fun Z n => by
  obtain ⟨_, _⟩ := full_faithful_prodMap_fst hc h₀ Z V
  let ℓ' := Units.map (pullbackClass (prod.snd Z (prod V T))) ℓ
  obtain ⟨N, rfl⟩ : ∃ N, toSkeleton ((toSheafColours _).obj N) = n := by
    obtain ⟨o, rfl⟩ := Quotient.exists_rep n
    exact ⟨_, CategoryTheory.toSkeleton_eq_toSkeleton_iff.2
      ⟨(toSheafColours _).objObjPreimageIso o⟩⟩
  rw [pullFamilyClass_familyClass, ← toSkeleton_toSheafColours_sheafPullback,
    ← toSkeleton_toSheafColours_tensorClass, isUniversalFor_familyClass_iff]
  exact IsDegreePart.bijective (ℓ := ℓ') (hw.times hf hT ℓ Z) ⟨N, ⟨Iso.refl _⟩⟩

/-- The class of the sheaf of a part. -/
theorem IsDegreePart.exists_toSkeleton_eq {p : Y ⟶ D} {ℓ : SheafClasses Y} {c : qcohHo.obj (op Y)}
    {w : (sheafPullback f).obj c ⟶ Tori.unitSheaf Y'} (hw : IsDegreePart f p ℓ w) :
    ∃ m : SheafClasses D, toSkeleton ((toSheafColours Y).obj c) = pullbackClass p m * ℓ := by
  obtain ⟨M, i, -⟩ := hw
  refine ⟨toSkeleton ((toSheafColours D).obj M), ?_⟩
  rw [← toSkeleton_toSheafColours_sheafPullback, ← toSkeleton_toSheafColours_tensorClass]
  exact CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨(toSheafColours Y).mapIso i.symm⟩

/-- **Universal functions are parts**, when the class of their sheaf is of the degree. -/
theorem isDegreePart_of_isUniversalFor {p : Y ⟶ D} [(sheafPullback p).Full]
    [(sheafPullback p).Faithful] {ℓ : (SheafClasses Y)ˣ} {c : qcohHo.obj (op Y)}
    {w : (sheafPullback f).obj c ⟶ Tori.unitSheaf Y'} {m : SheafClasses D}
    (hc : toSkeleton ((toSheafColours Y).obj c) = pullbackClass p m * ℓ)
    (hw : ∀ n : SheafClasses D, (familyClass w).IsUniversalFor (pullbackClass p n * ℓ)) :
    IsDegreePart f p ℓ w := by
  have := isEquivalence_tensorClass ℓ
  have hm (M : qcohHo.obj (op D)) : toSkeleton ((toSheafColours Y).obj ((sheafPullback p ⋙
      tensorClass (ℓ : SheafClasses Y)).obj M)) =
        pullbackClass p (toSkeleton ((toSheafColours D).obj M)) * ℓ := by
    rw [← toSkeleton_toSheafColours_sheafPullback, ← toSkeleton_toSheafColours_tensorClass]
    rfl
  obtain ⟨M, rfl⟩ : ∃ M, toSkeleton ((toSheafColours _).obj M) = m := by
    obtain ⟨o, rfl⟩ := Quotient.exists_rep m
    exact ⟨_, CategoryTheory.toSkeleton_eq_toSkeleton_iff.2
      ⟨(toSheafColours _).objObjPreimageIso o⟩⟩
  obtain ⟨i⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ((hm M).trans hc.symm)
  let i := (toSheafColours Y).preimageIso i
  refine ⟨M, i, fun N => ?_⟩
  have h := hw (toSkeleton ((toSheafColours D).obj N))
  rw [← hm, isUniversalFor_familyClass_iff] at h
  exact h.comp (i.homToEquiv.bijective.comp
    (Functor.FullyFaithful.ofFullyFaithful (sheafPullback p ⋙ tensorClass _)).homEquiv.bijective)

end MainEquivalence

end
