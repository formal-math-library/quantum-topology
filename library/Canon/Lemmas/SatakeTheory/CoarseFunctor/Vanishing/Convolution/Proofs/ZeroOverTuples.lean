import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Sections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.TupleFamilies

/-!
# Maps of sheaves over the Ran space that vanish over tuples

Let `x` be a point of a curve.  The framed prestack of a family of tuples of points together with
`x` maps to the prestack `W_Ran` through the prestack of longer tuples.  So a map of sheaves on
`W_Ran` whose pullbacks to tuples of points vanish is zero on all maps from pushforwards of sheaves
on this framed prestack.

## Main results

* `SatakeTheory.CoarseFunctor.spreads_map_toRan`: maps of families that keep the subsets.
* `SatakeTheory.CoarseFunctor.FramedFamily.hoPull_map_toAll_map_eq_zero`: framed tuples.
* `SatakeTheory.CoarseFunctor.FramedFamily.comp_map_eq_zero`: maps from pushforwards.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits InfinityCat DerivedGeometry LanglandsSpectral
  LanglandsSpectral.RankOne LanglandsStatement FurtherNotions
open DerivedGeometry.Prestack (algebraPoints isStableCategory_qcoh pullbackColourMap)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} (W : Prestack k)

/-- A map of families that keeps the subsets keeps the points of `W_Ran`. -/
theorem spreads_map_toRan {A B : SubsetFamily X} (f : A ⟶ B) (hf : f.index ≫ B.subset = A.subset) :
    (spreads X W).map f ≫ spreadOver.toRan X W (familyMap X B.subset) =
      spreadOver.toRan X W (familyMap X A.subset) := by
  have e : (functorDeRham k).map f.index ≫ familyMap X B.subset = familyMap X A.subset :=
    ((functorDeRham k).map_comp _ _).symm.trans (congrArg (functorDeRham k).map hf)
  have h := spreadOver.isRestriction_shrink W f.index f.subset_le (𝟙 _)
  rw [Category.id_comp, Category.id_comp] at h
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (h.unique (IsRestriction.refl _) ?_))
  have h₁ : (spreadOver.shrink W f.index f.subset_le ≫ spreadOver.toRan X W _) ≫
      ranSpreadProj X W = spreadOver.toRan X W _ ≫ ranSpreadProj X W :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (spreadOver.toRan_proj X W _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (spreadOver.shrink_toBase W f.index f.subset_le)).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) e).trans (spreadOver.toRan_proj X W _).symm)))))
  exact congrArg Prestack.Hom.points h₁

/-- Tuples with the same set of entries have the same points of `W_Ran`. -/
theorem exists_toRan_eq_comp_spreadRange {A : SubsetFamily X} {ι : Type u} [Finite ι] [Nonempty ι]
    (f : A ⟶ .tuples X ι) (hf : f.index ≫ (SubsetFamily.tuples X ι).subset = A.subset) :
    ∃ (m : ℕ) (g : (spreads X W).obj A ⟶ spreadPrestack X W (Labels.{u} m)),
      g ≫ spreadRange X W _ = spreadOver.toRan X W (familyMap X A.subset) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_add_one.2
    (Fin.pos_iff_nonempty.2 ⟨e (Classical.arbitrary ι)⟩)
  let e' : Labels.{u} m ≃ ι := Equiv.ulift.trans e.symm
  let r : SubsetFamily.tuples X ι ⟶ .tuples X (Labels.{u} m) :=
    { index := { app R := ↾fun y => y ∘ e' }
      subset_le R y := (e'.surjective.range_comp y).subset }
  have hr : r.index ≫ (SubsetFamily.tuples X (Labels.{u} m)).subset =
      (SubsetFamily.tuples X ι).subset := by
    ext R y
    exact Subtype.ext (e'.surjective.range_comp y)
  refine ⟨m, (spreads X W).map (f ≫ r) ≫ (tuplesSpreadIso X W _).hom, ?_⟩
  have h := spreads_map_toRan W (f ≫ r)
    ((Category.assoc f.index r.index _).trans ((congrArg (f.index ≫ ·) hr).trans hf))
  rw [← h, ← tuplesSpreadIso_inv_toRan]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((tuplesSpreadIso X W _).hom_inv_id_assoc _))

section Frames

variable {W} {x : (algebraPoints X).sections} {E : Prestack k} (e : E ⟶ W)
  (he : SSet.leftFibrations (Prestack.Hom.points e))

/-- Forgetting the frame for a family of subsets that contain the point. -/
theorem FramedFamily.map_toAll_toRan (A : FramedFamily x) :
    (framedSpreads x e he).map (toAll A) ≫ forgetAll x e he ≫ (allSpreadIso X W).hom =
      (forgetFrame _ (pointValue x W) e he).app A ≫
        spreadOver.toRan X W (familyMap X A.obj.subset) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (map_toAll_forgetAll x e he A)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (spreads_map_toRan W (toSubsets A.obj)
      (SubsetFamily.toKind_subset _)))))

end Frames

section Sheaves

variable [CharZero k] {W} {x : (algebraPoints X).sections} {E : Prestack k} (e : E ⟶ W)
  (he : SSet.leftFibrations (Prestack.Hom.points e))

section Pullbacks

attribute [local instance] preadditiveColours

variable {S T V : Prestack k} {f : S ⟶ T} {g : T ⟶ V} {h : S ⟶ V} (w : f ≫ g = h)
  {M N : StableHomotopy (isStableCategory_qcoh V)} {ψ : M ⟶ N}

include w

/-- The pullback of a map along a composite vanishes if its pullback along one map after the other
does, and conversely. -/
theorem hoPull_map_map_eq_zero_iff :
    (hoPull f).map ((hoPull g).map ψ) = 0 ↔ (hoPull h).map ψ = 0 := by
  have e : hoPull h = hoPull g ⋙ hoPull f := by
    rw [← w]
    exact (congrArg (StableHomotopy.map _ _) (underlyingPullback_comp f g)).trans
      (StableHomotopy.map_comp _ _)
  rw [Functor.congr_hom e ψ]
  simp

theorem hoPull_map_eq_zero (hψ : (hoPull g).map ψ = 0) : (hoPull h).map ψ = 0 :=
  (hoPull_map_map_eq_zero_iff w).1 (by rw [hψ, Functor.map_zero])

omit w in
/-- Pullbacks of sheaves and of colours make the same maps zero. -/
theorem pullbackColourMap_map_eq_zero [SSet.Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k)) (hψ : (hoPull g).map ψ = 0) :
    (pullbackColourMap hm g).map ((toColours hm V).map ψ) = 0 := by
  have h := (NatIso.naturality_1 (toColoursPull hm g) ψ).symm
  rw [Functor.comp_map, Functor.comp_map, hψ, Functor.map_zero, zero_comp, comp_zero] at h
  exact h

end Pullbacks

variable {M N : StableHomotopy (isStableCategory_qcoh (ranSpread X W))} {ψ : M ⟶ N}
  (hψ : ∀ m, (hoPull (spreadRange X W (Labels.{u} m))).map ψ = 0)

include hψ

/-- **Maps that vanish over tuples of points vanish over framed tuples.** -/
theorem FramedFamily.hoPull_map_toAll_map_eq_zero {A : FramedFamily x} (hA : A.obj.IsTuples) :
    (hoPull ((framedSpreads x e he).map (toAll A))).map
      ((hoPull (forgetAll x e he ≫ (allSpreadIso X W).hom)).map ψ) = 0 := by
  obtain ⟨O, _, _, f, hf, -⟩ := hA.exists_map
  obtain ⟨m, g, hg⟩ := exists_toRan_eq_comp_spreadRange W f hf.subset
  exact (hoPull_map_map_eq_zero_iff (map_toAll_toRan e he A)).2
    (hoPull_map_eq_zero rfl (hoPull_map_eq_zero hg (hψ m)))

variable [SSet.Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

attribute [local instance] preadditiveColours

/-- **Maps that vanish over tuples of points vanish on the maps from pushforwards** from framed
tuples. -/
theorem FramedFamily.comp_map_eq_zero {A : FramedFamily x} (hA : A.obj.IsTuples)
    {c : ColoursQCoh hm ((framedSpreads x e he).obj A)}
    (h : HasPush (framedPullbacks hm e he) (toAll A) c (toColours hm _))
    (g : h.push ⟶ (hoPull (forgetAll x e he ≫ (allSpreadIso X W).hom)).obj M) :
    g ≫ (hoPull (forgetAll x e he ≫ (allSpreadIso X W).hom)).map ψ = 0 := by
  let q := forgetAll x e he ≫ (allSpreadIso X W).hom
  have h₁ := pullbackColourMap_map_eq_zero hm (hoPull_map_toAll_map_eq_zero e he hψ hA)
  have h₀ := pullbackColourMap_map_eq_zero hm
    ((hoPull ((framedSpreads x e he).map (toAll A))).map_zero ((hoPull q).obj M) ((hoPull q).obj N))
  exact (h.pushEquiv _).injective ((h.pushEquiv_comp g _).trans ((_ ≫= (h₁.trans h₀.symm)).trans
    ((h.pushEquiv_comp g _).symm.trans (congrArg _ comp_zero))))

end Sheaves

end SatakeTheory.CoarseFunctor

end
