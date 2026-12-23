import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.Isomorphisms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ProductBounds
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SmoothHits

/-!
# Bounds for covectors of direct images along a point

The direct image along the product with a point is an equivalence, so it has the same
characteristic covectors.

## Main results

* `SatakeTheory.Transforms.hasUpperBound_point`, `SatakeTheory.Transforms.hasLowerBound_point`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack MonoidalCategory
  SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open AlgebraicGeometry (Spec IsSeparated Smooth)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {E X : ClassicalPrestack k} {s : E.toBasedCategory ⥤ᵇ X.toBasedCategory}
  {t : E.toBasedCategory ⥤ᵇ (schemePoints (Over.mk (𝟙 (Spec (.of k))))).toBasedCategory}
  (hE : IsProduct s t) (hX : X.HasFibreProducts) {A : Type u} [CommRing A] [Algebra k A]
  [IsNoetherianRing A] {G : Crystals E} {α : A →ₐ[k] End G} {V : Crystals X} {β : A →ₐ[k] End V}
  (h : IsPushed s α β) {x : X.obj} [IsDomain (X.p.obj x)] (hx : IsField (X.p.obj x))
  (hx' : Crystals.HasChartAt x) {χ : A →ₐ[k] X.p.obj x} {ξ : Covector x}

include hE hX h hx hx'

/-- **Direct images along the product with a point** have the same covectors. -/
theorem exists_isHit_iff : (∃ e, IsHit s α χ ξ e) ↔ Crystals.IsCharacteristic β χ ξ := by
  have := isIso_pointsProjection_base (k := k)
  have : IsIso (pointsMap s) := hE.isIso_fst_of_isIso
  have hs := isFormallySmooth_of_isIso s
  have hQ : IsSeparated (Over.mk (𝟙 (Spec (.of k)))).hom := inferInstanceAs (IsSeparated (𝟙 _))
  have hQ' : Smooth (Over.mk (𝟙 (Spec (.of k)))).hom := inferInstanceAs (Smooth (𝟙 _))
  have hE' := hE.hasFibreProducts hX (hasFibreProducts_schemePoints (Over.mk (𝟙 _)))
  have hα := h.actionIso_pull
  have key {e : E.obj} (m : x ⟶ s.obj e) : (algebraIso s e).symm.toAlgHom.comp
      (pointCharacter s χ m) = (X.p.map m).hom.comp χ :=
    AlgHom.ext fun a => (algebraIso s e).symm_apply_apply _
  constructor
  · rintro ⟨e, m, he, _, ξ', hξ, h'⟩
    have he' := isField_map s he
    have := he'.isDomain
    exact Crystals.isCharacteristic_of_isExtension hX hx hx' he' hξ (key m ▸
      (isCharacteristic_pullback_iff hs hE' hX he h'.hasChartAt).1 (hα.isCharacteristic_iff.1 h'))
  · intro h'
    obtain ⟨g, -, hg⟩ := exists_inverse s
    obtain ⟨e, rfl⟩ : ∃ e, s.obj e = x :=
      ⟨g.obj x, Functor.congr_obj (congrArg BasedFunctor.toFunctor hg) x⟩
    have he : IsField (E.p.obj e) := (algebraIso s e).symm.toMulEquiv.isField hx
    have := he.isDomain
    have hξ := Covector.isExtension_id ξ
    refine ⟨e, 𝟙 _, he, ‹_›, ξ, hξ, hα.isCharacteristic_iff.2 ((isCharacteristic_pullback_iff hs hE'
      hX he (hE.hasChartAt hx' (hasChartAt_schemePoints (isField_map t he)))).2 ?_)⟩
    rw [key]
    exact h'.of_isExtension hx hξ

omit hE hX h hx hx'

/-- **Upper bounds for the point.** -/
theorem hasUpperBound_point : HasUpperBound k (Over.mk (𝟙 (Spec (.of k)))) :=
  fun _ _ _ t hE hX _ _ _ _ _ α _ β h _ _ _ _ hx hξ =>
    ((exists_isHit_iff hE hX (h.of_actionIso (actionIso_tensor_unit α t) (.refl β)) hx
      hξ.hasChartAt).2 hξ).elim fun e he => ⟨𝟙_ _, e, he.isMet⟩

/-- **Lower bounds for the point.** -/
theorem hasLowerBound_point : HasLowerBound k (Over.mk (𝟙 (Spec (.of k)))) :=
  fun _ _ _ _ hE hX _ _ _ _ _ _ _ _ h _ _ _ _ hx hx' _ _ _ => (exists_isHit_iff hE hX h hx hx').1

end SatakeTheory.Transforms

end
