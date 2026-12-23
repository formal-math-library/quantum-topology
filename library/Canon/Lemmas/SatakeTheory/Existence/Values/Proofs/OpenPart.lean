import Canon.Lemmas.AlgebraicGeometry.ReducedPointLocus
import Canon.Lemmas.LanglandsTheory.Kashiwara.OfEquations
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceDGPoints
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.Proofs.CrystalPullback
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Devissage

/-!
# Crystals that vanish on an open part

A crystal on a smooth scheme without homology at the smooth charts of an open part has none at any
point of this part, over any algebra.

## Main results

* `SatakeTheory.VanishesOn.homologyVanishes`: the values at all points of the part.
* `SatakeTheory.IsCrystalComparison.vanishesOn_single`: crystals of modules in one degree.
* `SatakeTheory.range_subset_of_mem_avoiding`: points that avoid a closed part land off it.
-/

noncomputable section

universe w u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry SSet Simplicial LanglandsTheory
open DerivedGeometry.Prestack (dgPoints valueTuple)
open DerivedGeometry.ClassicalPrestack (classicalPointAt)
open LanglandsTheory.CrystalPoint (schemePrestack ofReductionPoint dgPoint)

namespace SatakeTheory

variable {k : Type u} [Field k]

/-- Points that avoid those of a closed immersion land in the complement of its image. -/
theorem range_subset_of_mem_avoiding {X Y : Over (Spec (CommRingCat.of k))} (g : X ⟶ Y)
    [IsClosedImmersion g.left] {b : (schemePrestack Y).obj}
    (hb : b ∈ Kashiwara.avoiding (schemePrestack Y) (Set.range (ClassicalPrestack.ofFunctorMap
      ((Scheme.schemePoints (CommRingCat.of k)).map g)).obj)) :
    Set.range b.2.left ⊆ (Set.range g.left)ᶜ := by
  rintro _ ⟨q, rfl⟩ hq
  let A : CommAlgCat.{u} k := b.1
  let p : PrimeSpectrum A := q
  let κ : CommAlgCat.{u} k := CommAlgCat.of k p.asIdeal.ResidueField
  let f : A ⟶ κ := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A p.asIdeal.ResidueField)
  let b' : (schemePrestack Y).obj :=
    ⟨κ, ((Scheme.schemePoints (CommRingCat.of k)).obj Y).map f b.2⟩
  have hr : Set.range (b'.2 : _ ⟶ Y).left ⊆ Set.range g.left := by
    rintro _ ⟨z, rfl⟩
    let z' : PrimeSpectrum p.asIdeal.ResidueField := z
    have hz : PrimeSpectrum.comap (algebraMap A p.asIdeal.ResidueField) z' = p :=
      (PrimeSpectrum.residueField_comap p).le ⟨z', rfl⟩
    exact Set.mem_of_eq_of_mem (congrArg b.2.left hz) hq
  have : IsReduced ((algSpec (CommRingCat.of k)).obj (op κ)).left :=
    inferInstanceAs (IsReduced (Spec (.of p.asIdeal.ResidueField)))
  obtain ⟨t, ht⟩ := exists_lift_over_of_range_subset (T := (algSpec (CommRingCat.of k)).obj (op κ))
    g b'.2 hr
  exact hb b' ⟨f, rfl⟩ (inferInstanceAs (Nontrivial p.asIdeal.ResidueField))
    ⟨⟨κ, t⟩, Sigma.ext rfl (heq_of_eq ht)⟩

variable [CharZero k] (X : (smoothSeparatedFiniteType k).FullSubcategory)
  {F : (Prestack.QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) _⦋0⦌}

/-- A crystal on a smooth scheme without homology at the smooth charts is zero. -/
theorem isZero_of_chartsVanish (h : ∀ n, ChartsVanish F n) : IsZero (hoObj F) := by
  let _ (Y : (smoothSeparatedFiniteType k).FullSubcategory) :=
    HasDerivedCategory.standard (DModule Y.obj)
  obtain ⟨E, hE, -, -⟩ := exists_isCrystalComparison_pullback k
  have := (hE X).isEquivalence
  refine IsZero.of_full_of_faithful_of_isZero (E X).inv _ ?_
  have hK (n : ℤ) :
      IsZero ((DerivedCategory.homologyFunctor _ n).obj ((E X).inv.obj (hoObj F))) := by
    have := ((hE X).chartsVanish_iff ((E X).asEquivalence.counitIso.app (hoObj F)) (-n)).1 (h _)
    rwa [neg_neg] at this
  have := (DerivedCategory.isLE_iff _ 0).2 fun n _ => hK n
  have := (DerivedCategory.isGE_iff _ 1).2 fun n _ => hK n
  exact DerivedCategory.TStructure.t.isZero _ 0 1

/-- The map of points of an open immersion reaches the points that land in its image. -/
theorem exists_pointMap {V Y : Over (Spec (CommRingCat.of k))} (j : V ⟶ Y)
    [IsOpenImmersion j.left] :
    ∃ Φ : (schemePrestack V).toBasedCategory ⥤ᵇ (schemePrestack Y).toBasedCategory,
      ReductionPoint.map j ⋙ ofReductionPoint Y = ofReductionPoint V ⋙ CrystalPoint.mapPoints Φ ∧
      ∀ b, Set.range b.2.left ⊆ Set.range j.left → ∃ x, Φ.obj x = b := by
  refine ⟨ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map j),
    CrystalPoint.map_ofReductionPoint j, fun ⟨A, b⟩ hb =>
      ⟨⟨A, Over.homMk (IsOpenImmersion.lift j.left b.left hb) ?_⟩, Sigma.ext rfl (heq_of_eq ?_)⟩⟩
  · rw [← Over.w j, IsOpenImmersion.lift_fac_assoc, Over.w b]
  · exact Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)

variable {X}

/-- **A crystal without homology at the smooth charts of an open part** has none at all points of
this part. -/
theorem VanishesOn.homologyVanishes {U : X.obj.left.Opens} (hF : VanishesOn U F)
    {y : (dgPoints (schemePrestack X.obj).deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : Set.range (classicalPointAt y).2.left ⊆ U) (n : ℤ) :
    ∀ a, ((valueTuple (schemePrestack X.obj).deRham F y).obj a).toDGModule.HomologyVanishes n := by
  have hX := X.property
  have : IsNoetherian X.obj.left := SmoothCrystals.isNoetherian_of_smoothSeparatedFiniteType hX
  have := hX.1
  have := hX.2.1
  let V : (smoothSeparatedFiniteType k).FullSubcategory := ⟨Over.mk (U.ι ≫ X.obj.hom),
    inferInstanceAs (Smooth (U.ι ≫ X.obj.hom)), inferInstanceAs (IsSeparated (U.ι ≫ X.obj.hom)),
    inferInstanceAs (QuasiCompact (U.ι ≫ X.obj.hom))⟩
  let j : V.obj ⟶ X.obj := Over.homMk U.ι
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U.ι)
  obtain ⟨Φ, hΦ, h⟩ := exists_pointMap j
  obtain ⟨x, hx⟩ := h _ (hy.trans_eq U.range_ι.symm)
  obtain ⟨q, hq, -⟩ := exists_dgPoint_lift Φ y hx
  rw [← hq, ← Prestack.valueTuple_pullback]
  refine (Tori.isZero_iff_forall_homologyVanishes _).1 (isZero_of_chartsVanish V
    fun n c hs ho => CrystalPoint.homologyVanishes_pullback_deRhamMap Φ ?_) q n
  rw [← Functor.comp_obj, ← hΦ]
  refine hF _ hs (inferInstanceAs (IsOpenImmersion (c.2.left ≫ U.ι))) ?_ n
  rintro _ ⟨q, rfl⟩
  exact (c.2.left q).2

/-- **The crystal of a module in one degree** vanishes where the module does. -/
theorem IsCrystalComparison.vanishesOn_single [HasDerivedCategory.{w} (DModule X.obj)]
    {E : DerivedCategory (DModule X.obj) ⥤
      hoFunctor.obj (Prestack.QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
    (hE : IsCrystalComparison X E) {M : DModule X.obj} {d : ℤ}
    (e : E.obj ((DerivedCategory.singleFunctor _ d).obj M) ≅ hoObj F) {U : X.obj.left.Opens}
    (hM : ClassicalLanglands.IsZeroOn M.obj U) : VanishesOn U F := by
  refine (hE.vanishesOn_iff e U).2 fun n W hW hWU => ?_
  have : ((DerivedCategory.singleFunctor (DModule X.obj) d).obj M).IsGE d := inferInstance
  have : ((DerivedCategory.singleFunctor (DModule X.obj) d).obj M).IsLE d := inferInstance
  rcases lt_trichotomy n d with h | rfl | h
  · exact (SmoothCrystals.openSections hW).map_isZero (DerivedCategory.isZero_of_isGE _ d n h)
  · have : Subsingleton ((SmoothCrystals.openSections hW).obj M) := hM W hWU
    have h := ModuleCat.isZero_of_subsingleton ((SmoothCrystals.openSections hW).obj M)
    let i := (DerivedCategory.singleFunctorCompHomologyFunctorIso (DModule X.obj) n).app M
    exact h.of_iso ((SmoothCrystals.openSections hW).mapIso i)
  · exact (SmoothCrystals.openSections hW).map_isZero (DerivedCategory.isZero_of_isLE _ d n h)

end SatakeTheory
