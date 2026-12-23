import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FamilyParts
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.MovedPairings
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.ProductArrows

/-!
# Pairings with averages

Let loops `u` over `A` move a crystal `W` on the affine Grassmannian, and let `R` be the integral of
these translates over `A`.  The pairing with `R` is zero where the pairings with `W` of all inverse
translates are.

## Main results

* `SatakeTheory.MainEquivalence.HasKernel.isZero_average`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory DerivedGeometry LanglandsSpectral SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (deRhamMap prodLift pointsMap)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)
open LanglandsTheory.Kashiwara (CutOut)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H] {n : ℕ}
  (hB : ∀ Z : ClassicalPrestack k,
    IsUniversallyLeftAdjointable (deRhamMap (prodSnd (framedChains k H n) Z)))
  {T A Z : ClassicalPrestack k}
  (hT : ∀ Z : ClassicalPrestack k, IsUniversallyLeftAdjointable (deRhamMap (prodSnd T Z)))
  {K : sheafColours (T.prod (framedChains k H n)).deRham}
  {W R : sheafColours (framedChains k H n).deRham}

/-- The points of a product with more parameters. -/
abbrev lastFactor (B A Z : ClassicalPrestack k) :
    (B.prod (A.prod Z)).toBasedCategory ⥤ᵇ (B.prod Z).toBasedCategory :=
  prodLift (prodFst B _) ((prodSnd B _).comp (prodSnd A Z))

include hB hT

/-- **Pairings with averages** are zero if those with all translates are. -/
theorem HasKernel.isZero_average {S O S' O' : Set T.obj} (h : CutOut T S O) (h' : CutOut T S' O')
    (hO : zeroColours ((prodFst T (framedChains k H n)).obj ⁻¹' O) K)
    (hS' : zeroColours ((prodFst T (framedChains k H n)).obj ⁻¹' S') K)
    {v : A.toBasedCategory ⥤ᵇ T.toBasedCategory} (hv : CoversLocus v (S ∩ O')) (u : LoopFamily H A)
    (e : (colourPullback (deRhamMap (timesMap v _))).obj K ≅
      (colourPullback (deRhamMap (u.translate n))).obj W)
    {κ : K ⟶ (colourPullback (deRhamMap (prodSnd T _))).obj R}
    (hκ : (colourPullback (deRhamMap (prodSnd T _))).IsUniversalArrowTo κ)
    {Ψ : sheafColours ((framedChains k H n).prod (A.prod Z)).deRham ⥤
      sheafColours (A.prod Z).deRham}
    (hΨ : HasKernel (𝟙 _) (deRhamMap (prodSnd _ (A.prod Z)))
      ((colourPullback (deRhamMap (prodFst _ _))).obj W) Ψ)
    {Φ : sheafColours ((framedChains k H n).prod Z).deRham ⥤ sheafColours Z.deRham}
    (hΦ : HasKernel (𝟙 _) (deRhamMap (prodSnd _ Z))
      ((colourPullback (deRhamMap (prodFst _ _))).obj R) Φ)
    {G : sheafColours ((framedChains k H n).prod Z).deRham}
    (hG : IsZero (Ψ.obj ((colourPullback (deRhamMap ((u.times Z).inv.act n))).obj
      ((colourPullback (deRhamMap (lastFactor _ A Z))).obj G)))) : IsZero (Φ.obj G) := by
  let Y := A.prod Z
  let B := framedChains k H n
  let t := (prodFst A Z).comp v
  obtain ⟨Ψ₁, hΨ₁⟩ := exists_hasKernel (deRhamMap (timesMap (prodSnd T B) Z))
    (isUniversallyLeftAdjointable_timesMap_prodFst T Z hB)
    ((colourPullback (deRhamMap (prodFst (T.prod B) Z))).obj K)
  obtain ⟨Ψ₂, hΨ₂⟩ := exists_hasKernel (𝟙 _) (hT Z) (𝟙_ _)
  obtain ⟨Ψ₃, hΨ₃⟩ := exists_hasKernel (𝟙 _) (hB Y)
    ((colourPullback (deRhamMap ((u.times Z).moved n))).obj W)
  obtain ⟨Ψ₄, hΨ₄⟩ := exists_hasKernel (𝟙 _) (hB Y)
    ((colourPullback (deRhamMap (prodLift ((prodSnd B Y).comp t) (prodFst B Y)))).obj K)
  let r : (B.prod Y).toBasedCategory ⥤ᵇ (A.prod B).toBasedCategory :=
    prodLift ((prodSnd B Y).comp (prodFst A Z)) (prodFst B Y)
  have e₁ := colourPullback_obj_comp (LanglandsTheory.deRhamMap_comp_eq r (timesMap v B)) K
  have e₂ := colourPullback_obj_comp (LanglandsTheory.deRhamMap_comp_eq r (u.translate n)) W
  obtain ⟨l⟩ := hΨ₄.nonempty_iso
    (eqToIso e₁.symm ≪≫ (colourPullback (deRhamMap r)).mapIso e ≪≫ eqToIso e₂) hΨ₃
  obtain ⟨i⟩ := hΨ₁.nonempty_iso_family hB t (prodSnd A Z) hΨ₄
  obtain ⟨j⟩ := (u.times Z).nonempty_iso_moved n (hB _) hΨ hΨ₃
    ((colourPullback (deRhamMap (lastFactor _ A Z))).obj G)
  have hG' : IsZero ((colourPullback (deRhamMap (timesMap v Z))).obj (Ψ₁.obj G)) :=
    (hG.of_iso (l.app _ ≪≫ j)).of_iso (i.app G)
  obtain ⟨a⟩ := (hΨ₁.comp_family hB (hT _) hκ hΨ₂).nonempty_iso (Iso.refl _) hΦ
  exact (hΨ₂.map_isZero (hΨ₁.isZero_family hB h h' hO hS' hv hG')).of_iso (a.symm.app G)

end SatakeTheory.MainEquivalence
