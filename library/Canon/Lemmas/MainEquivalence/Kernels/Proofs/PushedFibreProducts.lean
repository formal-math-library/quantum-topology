import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FibreProductColours
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PushedClasses

/-!
# Homology of classes on fibre products

Homology of classes of crystals along a functor of prestacks in groupoids goes to homology on the
2-fibre products, and on prestacks that are equivalent to them.

## Main result

* `SatakeTheory.MainEquivalence.IsPushedClass.of_fiberProduct`
-/

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (IsPointwiseEquivalence IsUniversallyLeftAdjointable SheafClasses
  pullbackClass)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {E U V W : ClassicalPrestack k}
  {F : W.toBasedCategory ⥤ᵇ V.toBasedCategory} {G : U.toBasedCategory ⥤ᵇ V.toBasedCategory}
  (Φ : E.toBasedCategory ⥤ᵇ (fiberProduct F G).toBasedCategory)

/-- **Homology and base change** on prestacks that are 2-fibre products. -/
theorem IsPushedClass.of_fiberProduct (hF : IsUniversallyLeftAdjointable (deRhamMap F))
    (hΦ : IsPointwiseEquivalence (deRhamMap Φ)) {f : SheafClasses W.deRham}
    {e : SheafClasses V.deRham} (h : IsPushedClass (deRhamMap F) f e) :
    IsPushedClass (deRhamMap (Φ.comp (fiberProductSnd F G)))
      (pullbackClass (deRhamMap (Φ.comp (fiberProductFst F G))) f)
      (pullbackClass (deRhamMap G) e) := by
  obtain ⟨M, N, η, hη, rfl, rfl⟩ := h
  obtain ⟨i, hi⟩ := exists_fibreProductColours G hF
  have := Tori.isEquivalence_colourPullback hΦ
  have h := (Functor.IsUniversalArrowTo.map_equivalence_iff (U := 𝟭 _)
    (eqToIso (colourPullback_deRhamMap_comp Φ (fiberProductSnd F G)).symm ≪≫
      (Functor.leftUnitor _).symm) _).2 (hi hη)
  refine ⟨_, _, _, h, ?_, Tori.toSkeleton_colourPullback _ _⟩
  rw [Tori.toSkeleton_colourPullback, Tori.toSkeleton_colourPullback]
  exact Prestack.pullbackClass_pullbackClass _ _ _

end SatakeTheory.MainEquivalence
