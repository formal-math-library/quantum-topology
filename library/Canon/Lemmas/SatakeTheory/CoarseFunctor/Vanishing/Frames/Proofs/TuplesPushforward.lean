import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.SpreadPushforward
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.ForgetPoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.AdjointableFamilies

/-!
# Pushforward that forgets a framed point of a tuple

Let `B` be the classifying stack of a connected reductive group and `x` a point of a complete curve.
A `B`-bundle near a nonempty tuple of points and the point `x`, framed at `x`, restricts to the
neighbourhood of the tuple.  Pushforward of sheaves along this map preserves coproducts: the tuples
with first entry `x` are a closed part of all tuples, the frames at `x` are affine over the bundles,
and pushforward from the bundles to the tuples preserves coproducts.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.consPoint`: the tuples with first entry `x`, with the pullback square
  `SatakeTheory.CoarseFunctor.isPullback_consPoint`.
* `SatakeTheory.CoarseFunctor.hasCocontinuousPush_toBase_withPoint`: pushforward from the bundles to
  the tuples.
* `SatakeTheory.CoarseFunctor.hasCocontinuousPush_forgetPoint_tuples`: the theorem.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits InfinityCat DerivedGeometry LanglandsSpectral SSet
  LanglandsStatement FurtherNotions LanglandsSpectral.RankOne LanglandsTheory
open DerivedGeometry.Prestack (IsPerfectArtinStack algebraPoints)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x : (algebraPoints X).sections) (ι : Type u)

/-- The entry without a label, as a finite subset. -/
def firstEntry : marks (algebraPoints X) (Option ι) ⟶ finiteSubsets (algebraPoints X) where
  app R := ↾fun y => ⟨{y none}, Set.finite_singleton _, Set.singleton_nonempty _⟩
  naturality R R' f := by
    ext y
    exact Subtype.ext (Set.image_singleton (f := (algebraPoints X).map f) (a := y none)).symm

/-- The tuples with the point `x` as first entry. -/
def consPoint [Finite ι] [Nonempty ι] :
    (FramedFamily.withPoint x (.tuples X ι)).obj ⟶ .tuples X (Option ι) where
  index :=
    { app R := ↾fun p i => i.elim (x.1 R) p.2
      naturality R R' f := by
        ext p
        exact funext fun i => by cases i with
          | none => exact (x.2 f).symm
          | some i => rfl }
  subset_le R p := by
    rintro _ ⟨_ | i, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i, rfl⟩

variable [Finite ι] [Nonempty ι]

theorem consPoint_subset :
    (consPoint x ι).index ≫ (SubsetFamily.tuples X (Option ι)).subset =
      (FramedFamily.withPoint x (.tuples X ι)).obj.subset := by
  ext R p
  refine Subtype.ext (Set.ext fun z => ?_)
  constructor
  · rintro ⟨_ | i, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨i, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some i, rfl⟩

/-- The tuples with first entry `x` are those whose first entry is `x`. -/
theorem isPullback_consPoint :
    IsPullback (FunctorToTypes.prod.fst : (FramedFamily.withPoint x (.tuples X ι)).obj.index ⟶ _)
      (consPoint x ι).index (FramedFamily.point x).obj.subset (firstEntry ι) := by
  refine IsPullback.of_forall_isPullback_app fun R => (Types.isPullback_iff _ _ _ _).2
    ⟨rfl, fun p q h => Prod.ext h.1 (funext fun i => congrFun h.2 (some i)), fun p y h => ?_⟩
  refine ⟨(p, fun i => y (some i)), rfl, funext fun i => ?_⟩
  cases i with
  | none => exact Set.singleton_injective (congrArg Subtype.val h)
  | some i => rfl

variable [CharZero k] [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  [IsAlgClosed k] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {W : Prestack k}
  {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {η : classifyingPoints k H ⟶ W.obj} (hη : IsClassifyingStack k H η)
  (hH : HopfAlgebra.IsReductive k H) (hL : IsPerfectArtinStack (localSystems X W))

include hη hH hL

omit x in
/-- Pushforward from the bundles near the entries of a tuple to the tuples preserves coproducts. -/
theorem hasCocontinuousPush_toBase_tuples : HasCocontinuousPush hm
    (spreadOver.toBase X W (familyMap X (SubsetFamily.tuples X ι).subset)) := by
  have := Fintype.ofFinite ι
  have h : (tuplesSpreadIso X W ι).hom ≫ spreadProj X W ι ≫ (tuplesMarks X ι).hom =
      spreadOver.toBase X W (familyMap X (SubsetFamily.tuples X ι).subset) :=
    (congrArg (_ ≫ ·) (tuplesSpreadIso_inv_toBase X W ι).symm).trans (Iso.hom_inv_id_assoc _ _)
  have h' : HasCocontinuousPush hm (spreadProj X W ι) := exists_pushforward_spread hη hH hL
  exact h ▸ (HasCocontinuousPush.of_iso (tuplesSpreadIso X W ι)).comp
    (h'.comp (.of_iso (tuplesMarks X ι)))

/-- Pushforward from the bundles near `x` and the entries of a tuple to the tuples preserves
coproducts. -/
theorem hasCocontinuousPush_toBase_withPoint : HasCocontinuousPush hm
    (spreadOver.toBase X W (familyMap X (FramedFamily.withPoint x (.tuples X ι)).obj.subset)) := by
  have : ∀ R, Mono ((consPoint x ι).index.app R) := fun R => (mono_iff_injective _).2
    fun p q h => Prod.ext rfl (funext fun i => congrFun h (some i))
  have : Mono (consPoint x ι).index := NatTrans.mono_of_mono_app _
  have h := Prestack.isPullback_functorDeRham (IsKernelPair.id_of_mono (consPoint x ι).index)
  have : IsIso (Prestack.Hom.points ((functorDeRham k).map
      (𝟙 (FramedFamily.withPoint x (.tuples X ι)).obj.index))) := by
    rw [(functorDeRham k).map_id]
    exact inferInstanceAs (IsIso (𝟙 _))
  have := IsKernelPair.mono_of_isIso_fst h
  exact .of_mono (isUniversallyLeftAdjointable_functorDeRham_of_isPullback
    (FramedFamily.isAdjointable_point x) (isPullback_consPoint x ι))
    ((Prestack.isDiscreteLeftFibration_functorDeRham _).leftFibrations_of_comp
      (Prestack.Hom.points_proj _) ((functorDeRham k).obj _).property)
    (spreadOver.isPullback_shrink_toBase W (consPoint x ι).index (consPoint_subset x ι)
      (consPoint x ι).subset_le).flip (hasCocontinuousPush_toBase_tuples _ hη hH hL)

variable {E : Prestack k} (e : E ⟶ W) (he : leftFibrations (Prestack.Hom.points e))
  (hea : IsAffineMorphism (Prestack.Hom.points e))

include hea

/-- **Forgetting a framed point of a tuple**: pushforward preserves coproducts. -/
theorem hasCocontinuousPush_forgetPoint_tuples :
    HasCocontinuousPush hm (FramedFamily.forgetPoint x e he (.tuples X ι)) := by
  let A := FramedFamily.withPoint x (.tuples X ι)
  let u := FramedFamily.forgetPoint x e he (.tuples X ι)
  let q := (forgetFrame _ (pointValue x W) e he).app A
  let b := spreadOver.toBase X W (familyMap X (SubsetFamily.tuples X ι).subset)
  have hq : HasCocontinuousPush hm q := .of_isAffineMorphism he hea
    (Prestack.strictPullback.isPullback_points ((pointValue x W).app A) e he).flip
  let d : A.obj.index ⟶ (SubsetFamily.tuples X ι).index := FunctorToTypes.prod.snd
  have : ∀ R, IsIso (d.app R) := fun R => (isIso_iff_bijective _).2
    ⟨fun p q h => Prod.ext rfl h, fun y => ⟨(PUnit.unit, y), rfl⟩⟩
  have : IsIso d := NatIso.isIso_of_isIso_app d
  have h : u ≫ b = q ≫ spreadOver.toBase X W (familyMap X A.obj.subset) ≫
      ((functorDeRham k).mapIso (asIso d)).hom :=
    (Category.assoc _ _ _).trans (congrArg (q ≫ ·) (spreadOver.shrink_toBase W d _))
  have h' : HasCocontinuousPush hm (u ≫ b) :=
    h ▸ hq.comp ((hasCocontinuousPush_toBase_withPoint x ι hη hH hL).comp (.of_iso _))
  have := Fintype.ofFinite ι
  let i := tuplesSpreadIso X W ι
  let m := tuplesMarks X ι
  have e : (u ≫ i.hom) ≫ spreadProj X W ι = (u ≫ b) ≫ m.symm.hom := by
    have e₀ : i.hom ≫ spreadProj X W ι = b ≫ m.inv := (Iso.eq_comp_inv m).2
      ((Category.assoc _ _ _).trans ((congrArg (i.hom ≫ ·)
        (tuplesSpreadIso_inv_toBase X W ι).symm).trans (Iso.hom_inv_id_assoc _ _)))
    exact (Category.assoc _ _ _).trans ((congrArg (u ≫ ·) e₀).trans (Category.assoc _ _ _).symm)
  have h₁ : HasCocontinuousPush hm ((u ≫ i.hom) ≫ i.symm.hom) :=
    (HasCocontinuousPush.of_comp_spreadProj hη hH hL (e ▸ h'.comp (.of_iso _))).comp (.of_iso _)
  have e₁ : (u ≫ i.hom) ≫ i.symm.hom = u := (Category.assoc _ _ _).trans
    ((congrArg (u ≫ ·) i.hom_inv_id).trans (Category.comp_id u))
  exact (e₁ ▸ h₁ : HasCocontinuousPush hm u)

end SatakeTheory.CoarseFunctor
