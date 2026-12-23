import Canon.InfinityCat.PresentablyMonoidal
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.Fold
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.Supplements.StablyMonoidal.Exact
import Canon.Lemmas.FurtherTheorems.PerfectStacks.SmallTensor.StableTensorProduct

/-!
# Presentably symmetric monoidal stable ∞-categories

If the tensor product of a presentably symmetric monoidal ∞-category is taken on a stable
∞-category, then it is exact in each variable, since it preserves small colimits.

## Main results

* `Supplements.StablyMonoidal.isStablySymmetricMonoidal_of_presentable`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

noncomputable section

namespace Supplements.StablyMonoidal

variable {O : SSet.{u}} {p : O ⟶ finPointedNerve.{u}}

/-- **A presentably symmetric monoidal ∞-category that is stable is stably symmetric monoidal.** -/
theorem isStablySymmetricMonoidal_of_presentable (hp : IsSymmetricMonoidalInfinityCategory p)
    (hs : IsStableCategory (underlyingCategory p))
    (h : SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.{w}
      ⟨O, p ≫ nfinIso.inv, isSymmetricMonoidal hp⟩) : IsStablySymmetricMonoidal p := by
  have := hs.quasicategory
  let C : SymmetricMonoidalInfinityCategory.{u} := ⟨O, p ≫ nfinIso.inv, isSymmetricMonoidal hp⟩
  let φ : underlyingCategory p ≅ (underlying C.proj : SSet.{u}) := underlyingIso p
  have : Quasicategory (underlying C.proj : SSet.{u}) := h.1.choose
  obtain ⟨T, hT⟩ := FoundationalLemmas.exists_isTensorProduct C
  obtain ⟨T₁⟩ := nonempty_tensorFunctor hp
  obtain ⟨r, t, h₁⟩ := exists_isPointwiseTensorOf T₁
  obtain ⟨x', r', t', h₂⟩ := SatakeTheory.exists_isPointwiseTensorOf_pair hT
    (P := fst (underlyingCategory p) (underlyingCategory p) ≫ φ.hom) (Q := snd _ _ ≫ φ.hom)
    (areNaturallyEquivalent_refl _)
  have hq : IsSymmetricMonoidal (p ≫ nfinIso.inv) := C.isSymmetricMonoidal
  have e : AreNaturallyEquivalent
      ((lift (fst _ _ ≫ φ.hom) (snd _ _ ≫ φ.hom) ≫ T) ≫ φ.inv) T₁.tensor := by
    have e' := (h₂.areNaturallyEquivalent h₁ fun _ => areNaturallyEquivalent_refl _).comp_right
      φ.inv
    simpa [φ] using e'
  have key {F : underlyingCategory p ⟶ underlyingCategory p}
      {G : (underlying C.proj : SSet.{u}) ⟶ (underlying C.proj : SSet.{u})}
      (hG : SSet.PreservesSmallColimits.{w} G)
      (hF : AreNaturallyEquivalent (φ.hom ≫ G ≫ φ.inv) F) : IsExactFunctor F := by
    refine isExactFunctor_of_areNaturallyEquivalent hF
      ((FurtherTheorems.PerfectStacks.isExactFunctor_iff_isRightExact hs hs).2 ?_)
    rw [isRightExact_iff_isColimitCocone]
    intro K _ c x hc
    have h' := (isColimitCocone_comp_iso_iff φ.inv _ _).2 ((preservesSmallColimits_iff G).1 hG K
      (fun _ => inferInstance) _ _ ((isColimitCocone_comp_iso_iff φ.hom c x).2 hc))
    rw [Category.assoc, Category.assoc] at h'
    exact h'
  refine ⟨hp, hs, T₁, fun y => ⟨key ((h.2 T hT).1 (φ.hom.app _ y)) ?_,
    key ((h.2 T hT).2 (φ.hom.app _ y)) ?_⟩⟩
  · have e' := e.comp_left (lift (𝟙 _) (SSet.const y))
    simp only [Category.assoc, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.id_comp,
      const_comp, comp_const] at e' ⊢
    rwa [show φ.hom ≫ 𝟙 _ = φ.hom from Category.comp_id _]
  · have e' := e.comp_left (lift (SSet.const y) (𝟙 _))
    simp only [Category.assoc, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.id_comp,
      const_comp, comp_const] at e' ⊢
    rwa [show φ.hom ≫ 𝟙 _ = φ.hom from Category.comp_id _]

end Supplements.StablyMonoidal
