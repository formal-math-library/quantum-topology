import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ZeroOver
import Canon.Lemmas.MainEquivalence.Truncation.Proofs.VanishingOn
import Canon.Lemmas.MainEquivalence.TwoCharts.Proofs.AffineDegrees

/-!
# Crystals with supports on affine schemes

A crystal on a smooth affine scheme lies on the zeros of an ideal if its values at the points off
these zeros vanish. So it is for the crystals on a smooth chart of a prestack that vanish on an open
part, with the ideal of this part. By Kashiwara's theorem, such crystals are those on the closed
subscheme, and on smooth schemes the degrees differ by the codimension.

## Main definitions and results

* `SatakeTheory.MainEquivalence.supportedOn`: the crystals on the zeros of an ideal.
* `SatakeTheory.MainEquivalence.supportedOn_of_vanishingOn`: crystals on charts.
* `SatakeTheory.MainEquivalence.bijective_algHomPullback_map_of_supportedOn`,
  `SatakeTheory.MainEquivalence.exists_supportedOn_iso`: Kashiwara's theorem.
* `SatakeTheory.MainEquivalence.isLE_pullback_iff_of_supportedOn`: degrees.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedCategory DerivedGeometry
open DerivedGeometry.Prestack DerivedGeometry.SmoothCrystals LanglandsTheory
open LanglandsTheory.CrystalPoint SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open DerivedGeometry.ClassicalPrestack (smoothPointMaps)
open LanglandsTheory.Kashiwara (CutOut)
open SatakeTheory.OneLabel (ZeroOver mem_zeroCrystals_iff)

/-- A map of spectra avoids the zeros of an ideal if the ideal generates the unit ideal. -/
theorem PrimeSpectrum.range_comap_subset_compl_zeroLocus_iff {A B : Type*} [CommRing A]
    [CommRing B] (f : A →+* B) (I : Ideal A) :
    Set.range (comap f) ⊆ (zeroLocus I)ᶜ ↔ I.map f = ⊤ := by
  rw [Set.subset_compl_iff_disjoint_left, ← Set.preimage_eq_empty_iff, preimage_comap_zeroLocus,
    ← zeroLocus_span]
  exact zeroLocus_empty_iff_eq_top

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- The map of spectra of a map of algebras. -/
abbrev specMap (f : A →ₐ[k] B) : specOver (CommAlgCat.of k B) ⟶ specOver (CommAlgCat.of k A) :=
  (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom f).op

/-- The points of an affine scheme off the zeros of an ideal. -/
abbrev pointsOff (I : Ideal A) : Set (schemePrestack (specOver (CommAlgCat.of k A))).obj :=
  {a | Set.range a.2.left ⊆ (PrimeSpectrum.zeroLocus I : Set (PrimeSpectrum A))ᶜ}

variable [CharZero k]

/-- **The crystals on the zeros of an ideal**: their values off these zeros vanish. -/
def supportedOn (I : Ideal A) : ObjectProperty (AffineCrystals k A) := fun M =>
  ZeroOver (pointsOff (k := k) I) M

/-- Pullbacks of zero crystals are zero. -/
theorem isZero_algHomPullback (f : A →ₐ[k] B) {M : AffineCrystals k A} (hM : IsZero M) :
    IsZero ((algHomPullback (deRhamSpec k) f).obj M) :=
  isZero_iff_zeroOver_univ.2 ((zeroOver_pullback_iff (G := schemeMap (specMap f))
    (O := Set.univ)).2 fun y _ => isZero_iff_zeroOver_univ.1 hM y trivial)

/-- Pullbacks along composites of crystals with pullback zero are zero. -/
theorem isZero_algHomPullback_of_comp {C : Type u} [CommRing C] [Algebra k C] {f : A →ₐ[k] B}
    {g : B →ₐ[k] C} {h : A →ₐ[k] C} (e : g.comp f = h) {M : AffineCrystals k A}
    (hM : IsZero ((algHomPullback (deRhamSpec k) f).obj M)) :
    IsZero ((algHomPullback (deRhamSpec k) h).obj M) := by
  subst e
  have e := Functor.congr_obj (algHomPullback_comp (deRhamSpec k) f g) M
  exact (congrArg IsZero e).mpr (isZero_algHomPullback g hM)

/-- Pullbacks of crystals on the zeros of an ideal lie on those of its image. -/
theorem supportedOn_algHomPullback {I : Ideal A} {M : AffineCrystals k A} (hM : supportedOn I M)
    (f : A →ₐ[k] B) : supportedOn (I.map f) ((algHomPullback (deRhamSpec k) f).obj M) := by
  refine fun y hy n => (zeroOver_pullback_iff (G := schemeMap (specMap f)) (O := pointsOff I)).2
    (fun y hy n => hM y hy.1 n) y ?_ n
  rintro _ ⟨x, rfl⟩ hx
  exact hy ⟨x, rfl⟩ (Ideal.map_le_iff_le_comap.2 hx)

variable [Algebra.Smooth k A]

/-- A crystal lies on the zeros of an ideal if its pullbacks to smooth algebras without zeros of the
ideal are zero. -/
theorem supportedOn_of_smooth {I : Ideal A} {M : AffineCrystals k A}
    (h : ∀ (B : CommAlgCat.{u} k) (φ : A →ₐ[k] B), φ.toRingHom.Smooth → I.map φ = ⊤ →
      IsZero ((algHomPullback (deRhamSpec k) φ).obj M)) : supportedOn I M := by
  let X : (smoothSeparatedFiniteType k).FullSubcategory := ⟨_, smoothSeparatedFiniteType_spec A⟩
  let U : X.obj.left.Opens := ⟨(PrimeSpectrum.zeroLocus I : Set (PrimeSpectrum A))ᶜ,
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩
  refine mem_zeroCrystals_iff.1 ((mem_zeroCrystals_iff_vanishesOn (W := X) U).2
    fun c hc hc' hcU n => ?_)
  let z := (ofReductionPoint X.obj).obj c
  let b : specOver z.pt.1 ⟶ specOver (CommAlgCat.of k A) := z.pt.2
  let S := algSpec.fullyFaithful (R := CommRingCat.of k)
  let φ := (S.preimage b).unop.hom
  have hb : b = specMap φ := (S.map_preimage b).symm
  have h₁ : φ.toRingHom.Smooth := by
    let i := ((algSpec (CommRingCat.of k)).map ((resolvedReductionIso k).inv.app c.1.obj).op).left
    have : IsIso i := inferInstanceAs (IsIso ((Over.forget _).map
      ((algSpec (CommRingCat.of k)).map ((resolvedReductionIso k).inv.app c.1.obj).op)))
    have h : IsOpenImmersion b.left := inferInstanceAs (IsOpenImmersion (i ≫ c.2.left))
    rw [hb] at h
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ.toRingHom)) := h
    exact HasRingHomProperty.Spec_iff.1
      (inferInstance : Smooth (Spec.map (CommRingCat.ofHom φ.toRingHom)))
  have h₂ : I.map φ.toRingHom = ⊤ :=
    (PrimeSpectrum.range_comap_subset_compl_zeroLocus_iff φ.toRingHom I).1 (by
      have h := (range_ofReductionPoint c).le.trans hcU
      change Set.range b.left ⊆ _ at h
      rw [hb] at h
      exact h)
  have h₃ := (zeroOver_pullback_iff (G := schemeMap (specMap φ)) (O := Set.univ)).1
    (isZero_iff_zeroOver_univ.1 (h z.pt.1 φ h₁ h₂))
  let e : (schemePrestack (specOver z.pt.1)).obj :=
    ((Scheme.schemePoints (CommRingCat.of k)).obj (specOver z.pt.1)).elementsMk z.pt.1 (𝟙 _)
  have he : (schemeMap (specMap φ)).obj e = z.pt :=
    Sigma.ext rfl (heq_of_eq ((Category.id_comp _).trans hb.symm))
  exact h₃ (dgPoint z) ⟨trivial, e, he.trans (classicalPointAt_dgPoint z).symm⟩ n

/-- **Crystals on a smooth chart that vanish on an open part** lie on the zeros of its ideal. -/
theorem supportedOn_of_vanishingOn {X : ClassicalPrestack k} {w : X.obj}
    [Algebra.Smooth k (X.p.obj w)] {U : ObjectProperty X.obj} {I : Ideal (X.p.obj w)}
    (hU : ∀ (y : X.obj) (f : w ⟶ y), U y ↔ I.map (X.p.map f).hom = ⊤)
    {M : AffineCrystals k (X.p.obj w)} (hM : vanishingOn U w M) : supportedOn I M := by
  refine supportedOn_of_smooth fun B φ hφ hI => ?_
  obtain ⟨y, f, e, hf⟩ := X.exists_lift_iso w (CommAlgCat.ofHom φ : X.p.obj w ⟶ B)
  have h : e.inv.hom.comp (X.p.map f).hom = φ :=
    congrArg CommAlgCat.Hom.hom ((Iso.comp_inv_eq e).2 hf)
  have h₁ : smoothPointMaps X f := by
    change (X.p.map f).hom.toRingHom.Smooth
    rw [hf]
    exact hφ.comp (.of_bijective (CommAlgCat.algEquivOfIso e).bijective)
  have h₂ : I.map (X.p.map f).hom = ⊤ := by
    rw [hf]
    exact (Ideal.map_map φ.toRingHom e.hom.hom.toRingHom).symm.trans
      ((congrArg (Ideal.map e.hom.hom.toRingHom) hI).trans (Ideal.map_top _))
  exact isZero_algHomPullback_of_comp h (hM y f h₁ ((hU y f).2 h₂))

section Closed

variable {R : Type u} [CommRing R] [Algebra k R]

omit [CharZero k] in
/-- The points on the zeros of an ideal of a smooth algebra and those off them. -/
theorem cutOut_pointsOff (I : Ideal A) : CutOut (schemePrestack (specOver (CommAlgCat.of k A)))
    {a | Set.range a.2.left ⊆ (PrimeSpectrum.zeroLocus I : Set (PrimeSpectrum A))}
    (pointsOff I) := by
  let X : (smoothSeparatedFiniteType k).FullSubcategory := ⟨_, smoothSeparatedFiniteType_spec A⟩
  let U : X.obj.left.Opens := ⟨(PrimeSpectrum.zeroLocus I : Set (PrimeSpectrum A))ᶜ,
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩
  have h := cutOut_range X U
  have hU : (U : Set X.obj.left)ᶜ = (PrimeSpectrum.zeroLocus I : Set (PrimeSpectrum A)) :=
    compl_compl _
  rwa [hU] at h

variable {z : A →ₐ[k] R} (hz : Function.Surjective z) {I : Ideal A}
  (hI : (RingHom.ker z).radical = I.radical)

include hz hI

omit [CharZero k] [Algebra.Smooth k A] in
/-- A quotient covers the zeros of its ideal. -/
theorem coversLocus_specMap : CoversLocus (schemeMap (specMap z))
    {a | Set.range a.2.left ⊆ (PrimeSpectrum.zeroLocus I : Set (PrimeSpectrum A))} := by
  have : IsClosedImmersion (specMap z).left :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom z.toRingHom) hz
  have h := coversLocus_schemeMap (specMap z)
  have h' : Set.range (specMap z).left = (PrimeSpectrum.zeroLocus I : Set (PrimeSpectrum A)) :=
    (range_comap_of_surjective _ z.toRingHom hz).trans
      ((PrimeSpectrum.zeroLocus_radical _).symm.trans ((congrArg (fun J : Ideal A =>
        PrimeSpectrum.zeroLocus (J : Set A)) hI).trans (PrimeSpectrum.zeroLocus_radical _)))
  rwa [h'] at h

/-- **Maps out of a crystal on the zeros of an ideal** are seen on the quotient. -/
theorem bijective_algHomPullback_map_of_supportedOn {M : AffineCrystals k A}
    (hM : supportedOn I M) (N : AffineCrystals k A) :
    Function.Bijective ((algHomPullback (deRhamSpec k) z).map : (M ⟶ N) → _) :=
  have : IsClosedImmersion (specMap z).left :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom z.toRingHom) hz
  (coversLocus_specMap hz hI).bijective_hoPullback_map
    (fun a b _ => bijective_map_schemeMap (specMap z) a b) (cutOut_pointsOff I)
    (mem_zeroCrystals_iff.2 hM)

/-- **Crystals on the quotient** come from crystals on the zeros of the ideal. -/
theorem exists_supportedOn_iso (K : AffineCrystals k R) :
    ∃ M, supportedOn I M ∧ Nonempty ((algHomPullback (deRhamSpec k) z).obj M ≅ K) := by
  have : IsClosedImmersion (specMap z).left :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom z.toRingHom) hz
  obtain ⟨M, hM, i⟩ := (coversLocus_specMap hz hI).exists_hoPullback_iso
    (fun a b _ => bijective_map_schemeMap (specMap z) a b) (cutOut_pointsOff I) K
  exact ⟨M, mem_zeroCrystals_iff.1 hM, i⟩

/-- A crystal on the zeros of an ideal has no maps to those with a bound at smooth charts if its
pullback to the quotient has none. -/
theorem forall_subsingleton_hom_iff [IsAlgClosed k] {N : AlgSheaves (deRhamSpec k) A}
    (hN : supportedOn I N) (s : ℤ) :
    (∀ M : AlgSheaves (deRhamSpec k) A, HasChartBound (schemePrestack (specOver
        (CommAlgCat.of k A))) s M.as.as → Subsingleton (N ⟶ M)) ↔
      ∀ K : AlgSheaves (deRhamSpec k) R, HasChartBound (schemePrestack (specOver
        (CommAlgCat.of k R))) s K.as.as →
          Subsingleton ((algHomPullback (deRhamSpec k) z).obj N ⟶ K) := by
  have : IsClosedImmersion (specMap z).left :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom z.toRingHom) hz
  have hb := bijective_algHomPullback_map_of_supportedOn hz hI hN
  refine ⟨fun h K hK => ?_, fun h M hM => ?_⟩
  · obtain ⟨M, hM, ⟨i⟩⟩ := exists_supportedOn_iso hz hI K
    have := h M (hasChartBound_of_pullback (schemeMap (specMap z)) (cutOut_pointsOff I)
      (coversLocus_specMap hz hI) (mem_zeroCrystals_iff.2 hM) (hK.of_retract (Retract.ofIso i)))
    exact ((Equiv.ofBijective _ (hb M)).trans ((Iso.refl _).homCongr i)).symm.subsingleton
  · have := h ((algHomPullback (deRhamSpec k) z).obj M) (hM.pullback (schemeMap (specMap z))
      fun _ _ hb h => nonempty_iso_of_obj hb h fun a b _ => bijective_map_schemeMap (specMap z) a b)
    exact (Equiv.ofBijective _ (hb M)).subsingleton

end Closed

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] [IsAlgClosed k]

/-- **Upper bounds of complexes** are seen on the maps to crystals with a bound at smooth charts. -/
theorem isLE_iff_forall_subsingleton_hom {d : ℕ} (c : CoordinateSystem k A (Fin d))
    (M : AffineCrystals k A) (s : ℤ) : ((complexCrystal k A).inv.obj M).IsLE s ↔
      ∀ N : AffineCrystals k A, HasChartBound (schemePrestack (specOver (CommAlgCat.of k A)))
        (d - s - 1) N.as.as → Subsingleton (M ⟶ N) := by
  let E := complexCrystal k A
  refine (TStructure.t.isLE_iff_orthogonal s (s + 1) rfl (E.inv.obj M)).trans
    ⟨fun h N hN => ⟨fun f g => E.inv.map_injective ?_⟩, fun h K f hK => ?_⟩
  · have hN' : (E.inv.obj N).IsGE (s + 1) := (isGE_iff_hasChartBound c N (s + 1)).2 (by
      rwa [← sub_sub])
    exact (h _ (E.inv.map f) hN').trans (h _ (E.inv.map g) hN').symm
  · let i : E.inv.obj (E.obj K) ≅ K := (E.asEquivalence.unitIso.app K).symm
    have hK' : (E.inv.obj (E.obj K)).IsGE (s + 1) := TStructure.t.isGE_of_iso i.symm (s + 1)
    have := h (E.obj K) (by
      rw [sub_sub]
      exact (isGE_iff_hasChartBound c _ (s + 1)).1 hK')
    have h₀ : f ≫ i.inv = 0 :=
      (Functor.FullyFaithful.ofFullyFaithful E.inv).map_surjective.subsingleton.elim _ _
    exact (cancel_mono i.inv).1 (h₀.trans zero_comp.symm)

/-- **Pullback to a smooth quotient** of a crystal on the zeros of its ideal lowers the degrees by
the codimension. -/
theorem isLE_pullback_iff_of_supportedOn {R : Type u} [CommRing R] [Algebra k R]
    [Algebra.Smooth k R] {z : A →ₐ[k] R} (hz : Function.Surjective z) {I : Ideal A}
    (hI : (RingHom.ker z).radical = I.radical) {d e : ℕ} (x : CoordinateSystem k R (Fin d))
    (y : CoordinateSystem k A (Fin e)) {N : AffineCrystals k A} (hN : supportedOn I N) (a : ℤ) :
    ((complexCrystal k A).inv.obj N).IsLE a ↔ ((complexCrystal k R).inv.obj
      ((algHomPullback (deRhamSpec k) z).obj N)).IsLE (a - e + d) := by
  refine (isLE_iff_forall_subsingleton_hom y N a).trans
    ((forall_subsingleton_hom_iff hz hI hN _).trans ?_)
  have h : (e : ℤ) - a - 1 = d - (a - e + d) - 1 := by ring
  rw [h]
  exact (isLE_iff_forall_subsingleton_hom x _ _).symm

end SatakeTheory.MainEquivalence

end
