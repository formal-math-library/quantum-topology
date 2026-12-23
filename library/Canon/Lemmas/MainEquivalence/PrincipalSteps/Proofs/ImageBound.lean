import Canon.Lemmas.MainEquivalence.Covectors.SmoothLocal
import Canon.Lemmas.MainEquivalence.PrincipalSteps.PrincipalUpperBound
import Canon.Lemmas.MainEquivalence.PrincipalSteps.Proofs.DisjointSupports
import Canon.Lemmas.MainEquivalence.PrincipalSteps.Proofs.StratumBound
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.Charts
import Canon.Lemmas.MainEquivalence.Truncation.Proofs.TorsionCharts

/-!
# Upper bounds for direct images from charts

Let a crystal on a smooth chart of a prestack in groupoids vanish on an open part `U`, and let the
chart lie in a larger one `V`, which comes from `U` by a step with `N` principal pieces.  If the
direct image of the crystal is bounded above on the charts in `V`, it is so on all charts up to `N`.

## Main results

* `SatakeTheory.MainEquivalence.eq_zero_of_chartImage`: maps from modules whose support misses that of
  the crystal.
* `SatakeTheory.MainEquivalence.isZero_chartModule_of_chartImage`: the bounds.
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedCategory DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh underlyingPullback_comp)
open DerivedGeometry.SmoothCrystals (IsInverseImage inverseImage)
open LanglandsStatement (schemeDeRham)
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

/-- Inverse images of crystals along compositions of maps of points. -/
theorem pointPullback_comp {a b c : X.obj} (f : a ⟶ b) (g : b ⟶ c) :
    pointPullback (f ≫ g) = pointPullback f ⋙ pointPullback g := by
  refine Eq.trans ?_ (StableHomotopy.map_comp (hD := isStableCategory_qcoh _) _ _)
  rw [← underlyingPullback_comp, ← pointMap_comp]

variable [IsAlgClosed k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {U V : ObjectProperty X.obj}

/-- **Maps to a direct image** along a smooth map of a crystal that vanishes on an open part are
zero if functions without common zeros outside this part act locally nilpotently on the source. -/
theorem eq_zero_of_chartImage (hU : X.IsOpenPart U) {y c : X.obj} [Algebra.Smooth k (X.p.obj y)]
    {m : y ⟶ c} (hm : smoothPointMaps X m) {ι : Type*} {f : ι → X.p.obj y}
    (hf : ∀ (z : X.obj) (t : c ⟶ z), Function.Bijective (algebraMap k (X.p.obj z)) → ¬U z →
      ∃ i, IsUnit ((X.p.map (m ≫ t)).hom (f i)))
    {B : StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec c)))}
    (hB : vanishingOn U c B)
    {Z : StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec y)))}
    (r : ((pointPullback m).op ⋙ yoneda.obj B).RepresentableBy Z)
    {K : DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj y)))}
    (hK : ∀ i, powerTorsion (mulOperator (f i) : differentialOperators k (X.p.obj y)) K)
    (φ : K ⟶ (toComplex y).obj Z) : φ = 0 := by
  have hc : Algebra.Smooth k (X.p.obj c) := smooth_of_smooth_map hm
  obtain ⟨I, hI⟩ := hU.exists_ideal c
  have h₁ : I ⊔ (Ideal.span (Set.range f)).map (X.p.map m).hom = ⊤ := by
    have h := map_eq_top_of_forall_point (J := ⊤)
      (I := I ⊔ (Ideal.span (Set.range f)).map (X.p.map m).hom) (fun z t hz _ => ?_) (𝟙 c)
      (Ideal.map_top _)
    · rw [X.p.map_id] at h
      exact (Ideal.map_id _).symm.trans h
    · rw [Ideal.map_sup, ← map_comp_eq]
      by_cases hUz : U z
      · rw [(hI z t).1 hUz, top_sup_eq]
      · obtain ⟨i, hi⟩ := hf z t hz hUz
        have h : (Ideal.span (Set.range f)).map (X.p.map (m ≫ t)).hom = ⊤ :=
          Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)) hi
        rw [h, sup_top_eq]
  obtain ⟨g, hg, s, hs, hgs⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 h₁)
  let E : DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj y))) ⥤
      StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec y))) :=
    moduleCrystal k (X.p.obj y)
  have : E.IsEquivalence := isEquivalence_moduleCrystal k (X.p.obj y)
  -- the supports are disjoint
  have h₂ : powerTorsion (mulOperator s : differentialOperators k (X.p.obj c))
      ((toComplex c).obj ((pointPullback m).obj (E.obj K))) := by
    obtain ⟨d, l, hl⟩ := X.exists_isLocalization_away c s
    let := (X.p.map l).hom.toRingHom.toAlgebra
    have : IsLocalization.Away s (X.p.obj d) := hl
    have hl' : smoothPointMaps X l := Algebra.Smooth.of_isLocalization_Away (A := X.p.obj d) s
    have hd : Algebra.Smooth k (X.p.obj d) := smooth_of_smooth_map hl'
    have hml : smoothPointMaps X (m ≫ l) :=
      have := (isMultiplicative_smoothPointMaps X).1
      (smoothPointMaps X).comp_mem _ _ hm hl'
    refine powerTorsion_iff.2 fun n => (isInverseImage_homology_pullback hl'
      ((pointPullback m).obj (E.obj K)) n).exists_pow_smul_eq_zero hl ?_
    have h := (isInverseImage_homology_pullback hml (E.obj K) n).isZero_of_forall_exists_pow
      (x := f) ?_ fun i => powerTorsion_iff.1 ((powerTorsion _).prop_of_iso
        (E.asEquivalence.unitIso.app K) (hK i)) n
    · rwa [pointPullback_comp] at h
    · rw [map_comp_eq]
      exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hs)
        (IsLocalization.Away.algebraMap_isUnit (S := X.p.obj d) s)
  have h₃ := (vanishingOn_iff_powerTorsion (x := ((↑) : I → X.p.obj c)) (by simpa using hI)).1 hB
    ⟨g, hg⟩
  have h₄ (ψ : (pointPullback m).obj (E.obj K) ⟶ B) : (toComplex c).map ψ = 0 :=
    eq_zero_of_powerTorsion ⟨1, 1, by rw [one_mul, one_mul, hgs]⟩ h₂ h₃ _
  exact (E.asEquivalence.toAdjunction.homEquiv K Z).symm.injective
    (r.homEquiv.injective ((toComplex c).map_injective ((h₄ _).trans (h₄ _).symm)))

/-- **Upper bounds for direct images**: the direct image of a crystal on one stratum that is bounded
above on the charts in the larger open part is so on all charts. -/
theorem isZero_chartModule_of_chartImage {N : ℕ} (h : X.IsPrincipalStep N U V)
    (hU : X.IsOpenPart U) (hV : X.IsOpenPart V) {b : X.obj} (hbV : V b)
    (hb : ∀ y : Chart X, HaveSmoothCoproduct y.1 b)
    {J : StableHomotopy (isStableCategory_qcoh (schemeDeRham (pointSpec b)))}
    (hJ : vanishingOn U b J) {G : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (hG : ∀ {x c : X.obj} (m : x ⟶ c) (n : b ⟶ c),
      (∀ {y : X.obj} (f : x ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g) →
      Nonempty (((pointPullback m).op ⋙ yoneda.obj ((pointPullback n).obj J)).RepresentableBy
        ((chartRestriction x).obj G))) {a : ℤ}
    (ha : ∀ (w : X.obj) [Algebra.Smooth k (X.p.obj w)], X.HasInfinitesimalLifting w → V w →
      ∀ j > a, IsZero ((chartModule w).obj (G⟦j⟧)))
    (w : X.obj) [Algebra.Smooth k (X.p.obj w)] (hw : X.HasInfinitesimalLifting w) {j : ℤ}
    (hj : a + N < j) : IsZero ((chartModule w).obj (G⟦j⟧)) := by
  refine isZero_chartModule_of_smooth fun p => ?_
  obtain ⟨y, g, hg, hp, f, hf⟩ := h w p
  have hy : Algebra.Smooth k (X.p.obj y) := smooth_of_smooth_map hg
  have hl := CoarseFunctor.hasInfinitesimalLifting_of_smooth hw g hg
  have hy' : HaveSmoothCoproduct y b := hb ⟨y, hy, hl⟩
  obtain ⟨c, m, n, hc, hm, hn⟩ := hy'
  obtain ⟨r⟩ := hG m n hc
  choose d l hd using fun i => X.exists_isLocalization_away y (f i)
  let _ (i : Fin N) := (X.p.map (l i)).hom.toRingHom.toAlgebra
  have (i : Fin N) : IsScalarTower k (X.p.obj y) (X.p.obj (d i)) :=
    .of_algebraMap_eq fun r => ((X.p.map (l i)).hom.commutes r).symm
  have (i : Fin N) : IsLocalization.Away (f i) (X.p.obj (d i)) := hd i
  have hs (i : Fin N) : Algebra.Smooth (X.p.obj y) (X.p.obj (d i)) := .of_isLocalization_Away (f i)
  have (i : Fin N) : Algebra.Smooth k (X.p.obj (d i)) := .comp k (X.p.obj y) _
  have h := isLE_of_away f (S := fun i => X.p.obj (d i)) (Q := (chartComplex y).obj G) (a := a)
    (fun i q hq => ?_) fun K hK φ => eq_zero_of_chartImage hU hm (fun z t hz hUz =>
      (hf z (m ≫ t)).2 hz (hV.of_hom (n ≫ t) hbV) hUz) (vanishingOn_pointPullback hn hJ) r
        (fun i => powerTorsion_iff.2 fun q => IsInverseImage.exists_pow_smul_eq_zero
          (φ := (X.p.map (l i)).hom) ⟨Iso.refl _⟩ (hd i) (hK i q)) φ
  · obtain ⟨i⟩ := nonempty_chartModule_shift_iso y G j
    exact ⟨y, hy, g, hg, hp, ((isLE_iff _ _).1 h j (by simpa using hj)).of_iso i⟩
  · obtain ⟨i₁⟩ := nonempty_chartModule_shift_iso y G q
    obtain ⟨i₂⟩ := nonempty_chartModule_iso (l i) (hs i)
    exact (ha (d i) (CoarseFunctor.hasInfinitesimalLifting_of_smooth hl (l i) (hs i))
      ((hf _ (l i)).1 ⟨i, IsLocalization.Away.algebraMap_isUnit (S := X.p.obj (d i)) (f i)⟩)
        q hq).of_iso ((inverseImage k (X.p.obj y) (X.p.obj (d i))).mapIso i₁.symm ≪≫
          i₂.app (G⟦q⟧))

end SatakeTheory.MainEquivalence

end
