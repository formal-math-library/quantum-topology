import Canon.Lemmas.LanglandsTheory.CartanPosition.Section
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.TensorSupport
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalEquivalence
import Canon.Lemmas.SatakeTheory.Values.Proofs.OpenCharts
import Canon.Lemmas.SatakeTheory.Values.Proofs.StandardPoints

/-!
# The support of a D-module and of its crystal

On a smooth separated scheme of finite type over an algebraically closed field the crystal of a
complex of D-modules has no values at the points of an open part exactly when the cohomology of the
complex vanishes there.

## Main results

* `SatakeTheory.homologyVanishes_chart_iff_isZeroOn`: values at open charts are the cohomology there;
* `SatakeTheory.isSupportedIn_iff_isZeroOn`: supports.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsTheory LanglandsTheory.CrystalPoint
open ClassicalLanglands (IsZeroOn)
open LanglandsStatement (IsSupportedIn)
open DerivedGeometry.SmoothCrystals (fromKFlat openSections)
open SatakeTheory.SmoothCrystalsLight (toLandsIn landsInPairs openSectionsComplex)
open SatakeTheory.SmoothCrystalsLight.ReductionPoint (crystalFamily)

noncomputable section

namespace SatakeTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] DerivedGeometry.sectionsAlgebra SmoothCrystals.functionsModule
  smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k]

/-- The image of a point of a scheme along a map of algebras. -/
theorem left_eq_of_hom {X : Over (Spec (CommRingCat.of k))} {a b : (schemePrestack X).obj}
    (ψ : a ⟶ b) : b.2.left = ((algSpec (CommRingCat.of k)).map ψ.1.op).left ≫ a.2.left :=
  congrArg (fun x => x.left) ψ.2.symm

/-- A point of a scheme that lands in an open part avoids the points outside it. -/
theorem avoidsPoints_of_range_subset {X : Over (Spec (CommRingCat.of k))}
    {a : (schemePrestack X).obj} {U : X.left.Opens} (h : Set.range a.2.left ⊆ U) :
    LanglandsStatement.AvoidsPoints (schemePrestack X) a {b | ¬ Set.range b.2.left ⊆ U} :=
  fun b hb _ => ⟨fun ψ => hb (by
    rw [left_eq_of_hom ψ]
    rintro _ ⟨q, rfl⟩
    exact h ⟨_, rfl⟩)⟩

/-- **A point of finite type that avoids the rational points outside an open part lands in it.** -/
theorem range_subset_of_avoidsPoints [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
    {a : (schemePrestack X).obj} [Algebra.FiniteType k ((schemePrestack X).p.obj a)]
    {U : X.left.Opens} (h : LanglandsStatement.AvoidsPoints (schemePrestack X) a
      {b | ¬ Set.range b.2.left ⊆ U}) : Set.range a.2.left ⊆ U := by
  rintro _ ⟨q, rfl⟩
  by_contra hq
  let A : CommAlgCat.{u} k := a.1
  let q' : PrimeSpectrum A := q
  have : Algebra.FiniteType k A := ‹_›
  have : Algebra.FiniteType k (A ⧸ q'.asIdeal) :=
    this.of_surjective (Ideal.Quotient.mkₐ k q'.asIdeal) Ideal.Quotient.mk_surjective
  obtain ⟨χ⟩ := exists_algHom_of_finiteType (k := k) (B := A ⧸ q'.asIdeal)
  let f : A ⟶ CommAlgCat.of k k := CommAlgCat.ofHom (χ.comp (Ideal.Quotient.mkₐ k q'.asIdeal))
  let b : (schemePrestack X).obj :=
    ⟨CommAlgCat.of k k, ((Scheme.schemePoints (CommRingCat.of k)).obj X).map f a.2⟩
  let ψ : a ⟶ b := ⟨f, rfl⟩
  refine (h b (fun hb => hq ?_) ⟨Iso.refl _⟩).false ψ
  let m : PrimeSpectrum A := PrimeSpectrum.comap f.hom.toRingHom ⊥
  have hm : a.2.left m ∈ U := hb ⟨(⊥ : PrimeSpectrum k), by
    rw [left_eq_of_hom ψ]
    rfl⟩
  have hle : q' ≤ m := fun x hx => by
    change χ (Ideal.Quotient.mk _ x) ∈ (⊥ : Ideal k)
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]
    exact Ideal.zero_mem _
  exact ((PrimeSpectrum.le_iff_specializes q' m).1 hle).mem_open
    (U.isOpen.preimage a.2.left.continuous) hm

/-- A monomorphism to a scheme has finite rational fibres. -/
theorem hasFiniteRationalFibres_of_mono {X : Over (Spec (CommRingCat.of k))}
    (a : (schemePrestack X).obj) [Mono a.2] :
    LanglandsStatement.HasFiniteRationalFibres (schemePrestack X) a := fun c _ => by
  have : Subsingleton {f : (schemePrestack X).p.obj a ⟶ (schemePrestack X).p.obj c //
      ∃ ψ : a ⟶ c, (schemePrestack X).p.map ψ = f} := ⟨fun ⟨f, ψ, hψ⟩ ⟨f', ψ', hψ'⟩ => by
    subst hψ hψ'
    have h : (algSpec (CommRingCat.of k)).map ψ.1.op ≫ a.2 =
        (algSpec (CommRingCat.of k)).map ψ'.1.op ≫ a.2 := ψ.2.trans ψ'.2.symm
    exact Subtype.ext (Quiver.Hom.op_inj
      ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective ((cancel_mono a.2).1 h)))⟩
  infer_instance

/-- An open part of a smooth scheme is covered by charts with smooth domains. -/
theorem exists_domain_chart_le {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    {U : X.left.Opens} {x : X.left} (hx : x ∈ U) :
    ∃ c : ReductionPoint X, Algebra.Smooth k c.1.obj ∧ IsDomain c.1.obj ∧
      IsOpenImmersion c.2.left ∧ Set.range c.2.left ⊆ U ∧ x ∈ Set.range c.2.left := by
  let V : Over (Spec (CommRingCat.of k)) := Over.mk (U.ι ≫ X.hom)
  let j : V ⟶ X := Over.homMk U.ι
  have : Smooth V.hom := inferInstanceAs (Smooth (U.ι ≫ X.hom))
  obtain ⟨c, hs, hd, ho, q, hq⟩ := exists_domain_chart (X := V) (⟨x, hx⟩ : U)
  refine ⟨(ReductionPoint.map j).obj c, hs, hd, inferInstanceAs (IsOpenImmersion (c.2.left ≫ U.ι)),
    ?_, q, congrArg U.ι hq⟩
  rintro _ ⟨q, rfl⟩
  exact (c.2.left q).2

variable [CharZero k] (X : (smoothSeparatedFiniteType k).FullSubcategory)
  {L : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶
    (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
  (hL : ∀ (K : (isKFlatDModuleComplex X.obj).FullSubcategory) (z : ReductionPoint X.obj) (n : ℤ),
    (∀ a, ((valueTuple (schemePrestack X.obj).deRham (L.app _ (nerveEquiv.symm K))
        (dgPoint ((ofReductionPoint X.obj).obj z))).obj a).toDGModule.HomologyVanishes n) ↔
      ∀ a, ((tupleOf ((crystalFamily X).app (op ⦋0⦌)
        (nerveEquiv.symm (z, K)))).obj a).toDGModule.HomologyVanishes n)

include hL

/-- **At a smooth chart the crystal of a complex vanishes where the cohomology of the complex
vanishes on its image.** -/
theorem homologyVanishes_chart_iff_isZeroOn {c : ReductionPoint X.obj}
    (hs : Algebra.Smooth k c.1.obj) (hc : IsOpenImmersion c.2.left)
    (K : (isKFlatDModuleComplex X.obj).FullSubcategory) (n : ℤ) :
    (∀ a, ((valueTuple (schemePrestack X.obj).deRham (L.app _ (nerveEquiv.symm K))
      (dgPoint ((ofReductionPoint X.obj).obj c))).obj a).toDGModule.HomologyVanishes n) ↔
    IsZeroOn (((fromKFlat X.obj).obj K).homology (-n)).obj c.2.left.opensRange := by
  have : IsReduced c.1.obj := Algebra.Smooth.isReduced_of_field k
  obtain ⟨W, hW, x, hx, hxc⟩ := SmoothCrystals.exists_toLandsIn_eq_of_chart c hc
  have := SmoothCrystals.smooth_functions (k := k) hW
  have hr : c.2.left.opensRange = W := by
    subst hxc
    have : IsReduced x.obj.alg := ‹IsReduced ((toLandsIn hW).obj x).obj.1.obj›
    exact TopologicalSpace.Opens.ext (range_toLandsIn hW x hx)
  have h₁ : (∀ a, ((tupleOf ((crystalFamily X).app (op ⦋0⦌)
      (nerveEquiv.symm ((landsInPairs hW).obj (x, K))))).obj a).toDGModule.HomologyVanishes n) ↔
        ((openSectionsComplex hW).obj K).ExactAt (-n) :=
    ⟨exactAt_openSections_of_homologyVanishes hW (x, K) hx, fun h =>
      SmoothCrystals.homologyVanishes_crystalFamily_landsInPairs hW (x, K)
        (RingHom.Flat.of_bijective hx) h⟩
  have he : (landsInPairs hW).obj (x, K) = (c, K) := Prod.ext hxc rfl
  rw [he] at h₁
  rw [hr]
  refine (hL K c n).trans (h₁.trans ?_)
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  refine ((((fromKFlat X.obj).obj K).sc (-n)).mapHomologyIso (openSections hW)).isZero_iff.trans
    ⟨fun h V hV => ?_, fun h => ?_⟩
  · exact subsingleton_of_forall_eq 0 fun s => SmoothCrystals.sections_eq_zero_of_le hW h hV s
  · have : Subsingleton ((openSections hW).obj (((fromKFlat X.obj).obj K).sc (-n)).homology) :=
      h W le_rfl
    exact ModuleCat.isZero_of_subsingleton _

/-- **The support of a crystal is the support of the cohomology of its complex.** -/
theorem isSupportedIn_iff_isZeroOn [IsAlgClosed k]
    (K : (isKFlatDModuleComplex X.obj).FullSubcategory) (U : X.obj.left.Opens) :
    IsSupportedIn (schemePrestack X.obj) (L.app _ (nerveEquiv.symm K))
        {b | ¬ Set.range b.2.left ⊆ U} ↔
      ∀ j, IsZeroOn (((fromKFlat X.obj).obj K).homology j).obj U := by
  refine ⟨fun h j => LanglandsSatake.isZeroOn_of_subsingleton_stalk _ fun x hx => ?_, fun h =>
    (isSupportedIn_iff _ _).2 fun z hs hd hfin hav n => ?_⟩
  · obtain ⟨c, hs, hd, ho, hcU, hxc⟩ := exists_domain_chart_le hx
    have hr : Set.range ((ofReductionPoint X.obj).obj c).pt.2.left ⊆ U :=
      (range_ofReductionPoint c).trans_subset hcU
    have : Mono c.2 := Over.mono_of_mono_left c.2
    have : Mono ((ofReductionPoint X.obj).obj c).pt.2 := inferInstanceAs (Mono
      ((algSpec (CommRingCat.of k)).map ((resolvedReductionIso k).inv.app c.1.obj).op ≫ c.2))
    have hv := (homologyVanishes_chart_iff_isZeroOn X hL hs ho K (-j)).1
      ((isSupportedIn_iff _ _).1 h ((ofReductionPoint X.obj).obj c) hs hd
        (hasFiniteRationalFibres_of_mono _) (avoidsPoints_of_range_subset hr) (-j))
    rw [neg_neg] at hv
    exact LanglandsSatake.subsingleton_stalk_of_isZeroOn _ hv hxc
  · have : Algebra.FiniteType k ((schemePrestack X.obj).p.obj z.pt) :=
      Algebra.FiniteType.equiv inferInstance (CommAlgCat.algEquivOfIso
        (eqToIso z.p_pt ≪≫ resolvedReductionOfReduced (k := k) z.alg)).symm
    exact homologyVanishes_of_openCharts_vanish (range_subset_of_avoidsPoints hav)
      (fun c hs' _ ho hcU m => (homologyVanishes_chart_iff_isZeroOn X hL hs' ho K m).2
        fun V hV => h _ V (hV.trans hcU)) n

end SatakeTheory

end
