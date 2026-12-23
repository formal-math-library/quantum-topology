import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.EtaleRetract
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ProductBounds
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SmoothHits
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SmoothProducts

/-!
# Covectors of direct images along maps that are étale on an open set

A covector of a crystal at a point over an open set is one of the inverse image on this set.  Let a
proper map of schemes be étale on an open set.  Then a covector of a crystal over this set is one of
the direct image.

## Main results

* `SatakeTheory.Transforms.IsHit.exists_of_isOpenImmersion`: inverse images on open sets.
* `SatakeTheory.Transforms.IsPushed.isHit_of_etale`: direct images.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open AlgebraicGeometry (Spec IsProper IsOpenImmersion IsSeparated LocallyOfFiniteType QuasiCompact
  Etale Smooth)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {S T U : Over (Spec (.of k))} [IsSeparated T.hom] {Z E E' E'' : ClassicalPrestack k}
  {s : E.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {t : E.toBasedCategory ⥤ᵇ (schemePoints T).toBasedCategory} (hE : IsProduct s t)
  {s' : E'.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {t' : E'.toBasedCategory ⥤ᵇ (schemePoints S).toBasedCategory} (hE' : IsProduct s' t')
  (hZ : Z.HasFibreProducts) {f : E'.toBasedCategory ⥤ᵇ E.toBasedCategory} (hf : f.comp s = s')
  {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A] {V : Crystals E}
  {β : A →ₐ[k] End V} {z : Z.obj} {χ : A →ₐ[k] Z.p.obj z} {ξ : Covector z}

include hE hE' hZ hf

/-- **Covectors over an open set** are covectors of the inverse image. -/
theorem IsHit.exists_of_isOpenImmersion (hz : Crystals.HasChartAt z) {e : E.obj}
    (h : IsHit s β χ ξ e) (i : S ⟶ T) [IsOpenImmersion i.left] [Smooth S.hom]
    (he : support (t.obj e) ⊆ Set.range i.left) (hf' : f.comp t = t'.comp (schemeMap i)) :
    ∃ e', IsHit s' (mapAction (Crystals.pull f) β) χ ξ e' := by
  have hc := hE.isCartesian hE' hf hf'
  obtain ⟨m, hk, _, -⟩ := id h
  obtain ⟨e', rfl⟩ := (hc.mem_range_iff e inferInstance).2 he
  subst hf
  have : IsSeparated S.hom := by
    rw [← Over.w i]
    infer_instance
  have hk' : IsField (E'.p.obj e') := (algebraIso f e').symm.toMulEquiv.isField hk
  exact ⟨e', (isHit_pull_iff hc.isFormallySmooth
    (hE'.hasFibreProducts hZ (hasFibreProducts_schemePoints S))
      (hE.hasFibreProducts hZ (hasFibreProducts_schemePoints T)) hk' (hE'.hasChartAt (hz.of_hom m)
        (hasChartAt_schemePoints (isField_map t' hk')))).2 h⟩

/-- **Covectors of direct images** along maps that are étale on an open set. -/
theorem IsPushed.isHit_of_etale {s'' : E''.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    {t'' : E''.toBasedCategory ⥤ᵇ (schemePoints U).toBasedCategory} (hE'' : IsProduct s'' t'')
    (p : S ⟶ T) (j : U ⟶ S) [IsProper p.left] [IsOpenImmersion j.left]
    (hp : Etale (j.left ≫ p.left)) [LocallyOfFiniteType T.hom] [QuasiCompact T.hom]
    [IsSeparated U.hom] (hf' : f.comp t = t'.comp (schemeMap p))
    {i : E''.toBasedCategory ⥤ᵇ E'.toBasedCategory} (hi : i.comp s' = s'')
    (hi' : i.comp t' = t''.comp (schemeMap j)) {M : Crystals E'} {α : A →ₐ[k] End M}
    (h : IsPushed f α β) {e : E''.obj} (he : IsHit s'' (mapAction (Crystals.pull i) α) χ ξ e) :
    IsHit s β χ ξ (f.obj (i.obj e)) := by
  obtain ⟨a, b, hab, -, hb⟩ := h.exists_retract hE hE' hE'' p j hp hf hf' hi hi'
  obtain ⟨m, hk, _, ξ', hξ, h'⟩ := he
  subst hf hi
  have ht : (i.comp f).comp t = t''.comp (schemeMap (j ≫ p)) := by
    rw [← schemeMap_comp]
    exact (congrArg i.comp hf').trans (congrArg (·.comp (schemeMap p)) hi')
  have : Smooth (j ≫ p).left := inferInstanceAs (Smooth (j.left ≫ p.left))
  have : IsSeparated (j ≫ p).left := inferInstanceAs (IsSeparated (j.left ≫ p.left))
  exact (isHit_pull_iff (f := i.comp f) (hE.isCartesian hE'' rfl ht).isFormallySmooth
    (hE''.hasFibreProducts hZ (hasFibreProducts_schemePoints U))
      (hE.hasFibreProducts hZ (hasFibreProducts_schemePoints T)) hk h'.hasChartAt).1
        ⟨m, hk, ‹_›, ξ', hξ, h'.of_retract a b hab hb⟩

end SatakeTheory.Transforms
