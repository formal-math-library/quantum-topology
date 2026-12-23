import Canon.Lemmas.InfinityCat.AltSliceArrows
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.Existence
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.FramedBounds
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FunctionValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.ColourClasses
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.PointParts

/-!
# Products of functions on quotients of integral affine schemes

Let a connected reductive group `Γ` act on an integral affine scheme `C`.  A map from a connective
sheaf on the quotient `C/Γ` to the structure sheaf is zero if its inverse image on `C` is, and there
it is determined on sections.  So the tensor product of two such maps is zero only if one of them
is.

## Main results

* `MainEquivalence.IsAffineQuotient.tensorHom_ne_zero`: products on `C/Γ`.
-/

universe u

open CategoryTheory Limits MonoidalCategory Simplicial Opposite SSet InfinityCat DerivedGeometry
open DerivedGeometry.Prestack InfinityCat.Operators InfinityCat.LeftLocalization CommDGAlgCat
open InfinityCat.SymmetricMonoidalInfinityCategory SatakeTheory.DerivedFoundations
open SatakeTheory.CoarseFunctor SatakeTheory.Tori LanglandsSpectral LanglandsSpectral.RankOne

noncomputable section

namespace MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap

section Affine

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {S Z : Prestack k} {A : CommAlgCat.{u} k}
  {v : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hv : IsStronglyInitial v)
  (hA : (dgPoints.algebra S).app _ v = algebraVertex (resolvedObj k A))

include hv hA

/-- On an affine scheme, maps from a connective sheaf to the structure sheaf are determined on
sections. -/
theorem hom_ext_of_forall_section {K : ColoursQCoh hm S} (hK : toSkeleton K ∈ connectiveClasses S)
    {a b : K ⟶ 𝟙_ _} (h : ∀ s : 𝟙_ _ ⟶ K, s ≫ a = s ≫ b) : a = b := by
  let L := hoToColours hm S
  have : L.IsEquivalence := isEquivalence_underlyingToColours _
  obtain ⟨x, ⟨i⟩⟩ := exists_iso_colourAt (C := qcohMonoidal hm S) K
  obtain ⟨e⟩ := nonempty_objColour_iso_unit (C := qcohMonoidal hm S)
    (IsUnitVertex.isUnitObject _ (isUnitVertex_structureSheaf S))
  rw [show toSkeleton K = sheafClass x from
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨i.symm⟩] at hK
  obtain ⟨N, hN, hNx⟩ := hK
  obtain ⟨j⟩ := sheafClass_eq_iff.1 hNx
  obtain ⟨a', ha⟩ := L.map_surjective (i.hom ≫ a ≫ e.inv)
  obtain ⟨b', hb⟩ := L.map_surjective (i.hom ≫ b ≫ e.inv)
  have hσ (σ : hoObj (structureSheaf S) ⟶ hoObj x) : σ ≫ a' = σ ≫ b' := by
    refine L.map_injective (((L.map_comp σ a').trans ?_).trans (L.map_comp σ b').symm)
    rw [ha, hb]
    simpa using congrArg (· ≫ e.inv) (h (e.inv ≫ L.map σ ≫ i.hom))
  have key : a' = b' := hom_ext_of_forall_unitSheaf (M := hoObj x)
    (N := SatakeTheory.Tori.unitSheaf S) hA hv ((connectiveHo S).prop_of_iso (X := hoObj N) j hN)
      (fun c n hn => homologyVanishes_structureSheaf hA c hn) hσ
  rw [key] at ha
  exact (cancel_mono e.inv).1 ((cancel_epi i.hom).1 (ha.symm.trans hb))

/-- The functions on an integral affine scheme have no zero divisors. -/
theorem comp_ne_zero_of_isDomain [IsDomain A] {a b : 𝟙_ (ColoursQCoh hm S) ⟶ 𝟙_ _} (ha : a ≠ 0)
    (hb : b ≠ 0) : a ≫ b ≠ 0 := by
  let L := toColours hm S
  obtain ⟨e⟩ := nonempty_toColours_unitObject_iso hm S
  obtain ⟨a', ha'⟩ := L.map_surjective (e.hom ≫ a ≫ e.inv)
  obtain ⟨b', hb'⟩ := L.map_surjective (e.hom ≫ b ≫ e.inv)
  have hR : IsOverResolution v A :=
    hA.trans (algebraVertex_algebraOf ((resolvedPoints k).app (op ⦋0⦌) (nerveEquiv.symm A)))
  have key (c : End (unitObject S)) (hc : functionAt hR c = 0) : c = 0 :=
    (bijective_functionAt hv hR).1 (hc.trans (map_zero _).symm)
  intro h
  have h₀ : (a' ≫ b' : End (unitObject S)) = 0 := L.map_injective (by
    rw [Functor.map_comp, ha', hb', Functor.map_zero]
    simp [reassoc_of% h])
  have h₁ : functionAt hR b' * functionAt hR a' = 0 := by
    rw [← map_mul]
    exact (congrArg (functionAt hR) h₀).trans (map_zero _)
  rcases mul_eq_zero.1 h₁ with h₁ | h₁
  · exact hb (by simpa [key b' h₁] using hb'.symm)
  · exact ha (by simpa [key a' h₁] using ha'.symm)

/-- **Products of maps to the structure sheaf are not zero** if the inverse image on an integral
affine scheme is faithful. -/
theorem tensorHom_ne_zero_of_faithful [IsDomain A] {q : S ⟶ Z} [(pullbackColourMap hm q).Faithful]
    {K K' : ColoursQCoh hm Z} (hK : toSkeleton K ∈ connectiveClasses Z)
    (hK' : toSkeleton K' ∈ connectiveClasses Z) {a : K ⟶ 𝟙_ _} {b : K' ⟶ 𝟙_ _} (ha : a ≠ 0)
    (hb : b ≠ 0) : a ⊗ₘ b ≠ 0 := by
  let F := pullbackColourMap hm q
  have hF {K : ColoursQCoh hm Z} (hK : toSkeleton K ∈ connectiveClasses Z) {a : K ⟶ 𝟙_ _}
      (ha : a ≠ 0) : ∃ s : 𝟙_ _ ⟶ F.obj K, s ≫ F.map a ≫ Functor.OplaxMonoidal.η F ≠ 0 := by
    by_contra! h
    refine ha (F.map_injective ((cancel_mono (Functor.OplaxMonoidal.η F)).1 ?_))
    rw [Functor.map_zero, zero_comp]
    refine hom_ext_of_forall_section hv hA ?_ fun s => (h s).trans comp_zero.symm
    rw [toSkeleton_pullbackColourMap]
    exact pullbackClass_mem_connectiveClasses q hK
  obtain ⟨s, hs⟩ := hF hK ha
  obtain ⟨t, ht⟩ := hF hK' hb
  intro h
  have h₁ : F.map a ⊗ₘ F.map b = 0 := by
    rw [← cancel_mono (Functor.LaxMonoidal.μ F _ _), Functor.LaxMonoidal.μ_natural, h]
    simp
  have h₂ (r r' : 𝟙_ (ColoursQCoh hm S) ⟶ 𝟙_ _) :
      r ≫ r' = (λ_ _).inv ≫ (r ⊗ₘ r') ≫ (λ_ _).hom := by
    simp [MonoidalCategory.tensorHom_def, unitors_equal, unitors_inv_equal]
  refine comp_ne_zero_of_isDomain hv hA hs ht ?_
  rw [h₂, ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, h₁]
  simp

end Affine

variable {k H R : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing R] [Algebra k R] {BG Z : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} {c : AffineCoaction k H R}
  {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj} {f : Z ⟶ BG}
  (hη : IsClassifyingStack k H η) (h : IsAffineQuotient η c ζ f)

include hη h

/-- The torsor over the quotient stack of `Spec R` is `Spec R`. -/
theorem IsAffineQuotient.exists_dgPoint_torsor :
    ∃ v : (dgPoints (torsor η f) : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial v ∧
      (dgPoints.algebra (torsor η f)).app _ v = algebraVertex (resolvedObj k (.of k R)) := by
  obtain ⟨x, hx, hxR⟩ := h.exists_isStronglyInitial_over hη
  let t := torsorVertex H η
  let p := Hom.points (pointSlice.toBase BG t)
  let j : InfinityCat.LeftLocalization.slice t ⟶ (pointSlice BG t).points := altSliceOfSlice t
  have hj : IsIso j := isIso_altSliceOfSlice t
  have hp : j ≫ p = sliceEnd t := altSlice.lift_forget' _ _ _ _
  let i : pullback f.hom.left (sliceEnd t) ⟶ pullback (Hom.points f) p :=
    pullback.map _ _ _ _ (𝟙 _) j (𝟙 _) (by simp [Hom.points]) (by simp [hp])
  have : IsIso i := pullback.map_isIso _ _ _ _ _ _ _ _ _
  have hi : i ≫ (torsor η f).proj = pullback.fst f.hom.left (sliceEnd t) ≫ Z.proj :=
    (pullback.lift_fst_assoc _ _ _ _).trans (by rw [Category.comp_id])
  refine exists_dgPoint_of_isStronglyInitial ((isStronglyInitial_app_iff_of_isIso i x).2 hx) ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hi (op ⦋0⦌)) x).trans hxR

/-- **Products of maps to the structure sheaf are not zero** on the quotient of an integral affine
scheme by a connected reductive group. -/
theorem IsAffineQuotient.tensorHom_ne_zero [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) [IsDomain R] [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} {K K' : ColoursQCoh hm Z}
    (hK : toSkeleton K ∈ connectiveClasses Z) (hK' : toSkeleton K' ∈ connectiveClasses Z)
    {a : K ⟶ 𝟙_ _} {b : K' ⟶ 𝟙_ _} (ha : a ≠ 0) (hb : b ≠ 0) : a ⊗ₘ b ≠ 0 := by
  obtain ⟨v, hv, hvR⟩ := h.exists_dgPoint_torsor hη
  obtain ⟨Γ, adj, -⟩ := exists_torsor_adjunction f hη
  obtain ⟨r⟩ := nonempty_retract_torsor f hη hH adj
  have : (pullbackColourMap hm (torsor.proj η f)).Faithful := faithful_of_retract r
  exact tensorHom_ne_zero_of_faithful (q := torsor.proj η f) hv hvR hK hK' ha hb

end MainEquivalence

end
