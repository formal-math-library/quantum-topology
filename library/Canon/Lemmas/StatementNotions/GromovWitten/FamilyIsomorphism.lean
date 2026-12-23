/-
Families of stable maps that are isomorphisms onto the line.
-/
import Canon.AlgebraicGeometry.GromovWitten.StableMap
import Canon.Lemmas.ClassicalLanglands.Semistable.ProjectiveLineCurve
import Canon.Lemmas.StatementNotions.GromovWitten.FibrewiseIsomorphism
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Families of isomorphisms onto the line

A family of stable maps whose members are isomorphisms onto the line is the trivial family, the
product of the line with the base.

## Main results

* `StatementNotions.GromovWitten.IsStableFamily.isIso_lift`: the family is trivial.
-/

open CategoryTheory AlgebraicGeometry Limits

namespace StatementNotions.GromovWitten

/-- **A family of stable maps is trivial** if its members are isomorphisms onto the line: the curve
`C` over `Spec A` is `ℙ¹ × Spec A`, and `f` is the projection to `ℙ¹`. -/
theorem IsStableFamily.isIso_lift {A : Type} [CommRing A] [Algebra ℂ A] {C : Scheme.{0}}
    {π : C ⟶ Spec (CommRingCat.of A)} {f : C ⟶ (projectiveLine ℂ).left} {g d : ℕ}
    (h : IsStableFamily π f g d)
    (hf : ∀ p : A →ₐ[ℂ] ℂ,
      IsIso (pullback.fst π (Spec.map (CommRingCat.ofHom (p : A →+* ℂ))) ≫ f)) :
    IsIso (pullback.lift f π h.comp_hom) := by
  have := projectiveLine.isSmoothProjectiveCurve_hom ℂ
  have := h.finiteType
  have := h.isProper
  have := h.flat
  let a := Spec.map (CommRingCat.ofHom (algebraMap ℂ A))
  let q : pullback (projectiveLine ℂ).hom a ⟶ _ := pullback.snd _ _
  have hl : pullback.lift f π h.comp_hom ≫ q = π := pullback.lift_snd _ _ _
  have : IsProper (pullback.lift f π h.comp_hom ≫ q) := by rwa [hl]
  have : Flat (pullback.lift f π h.comp_hom ≫ q) := by rwa [hl]
  refine HasIsoFibres.isIso (k := ℂ) (q := q) (.of_fibre fun p => ?_)
  let b := Spec.map (CommRingCat.ofHom (p : A →+* ℂ))
  have hb : b ≫ a = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext p.commutes))
  have h₀ : (pullback.fst π b ≫ pullback.lift f π h.comp_hom) ≫ q = pullback.snd π b ≫ b := by
    rw [Category.assoc, hl, pullback.condition]
  refine ⟨pullback π b, pullback q b, pullback.fst π b, pullback.lift _ _ h₀, pullback.fst q b,
    pullback.snd q b, ?_, .of_hasPullback q b, ?_⟩
  · refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (.of_hasPullback q b)
    rw [pullback.lift_snd, hl]
    exact .of_hasPullback π b
  have sq := (IsPullback.of_hasPullback q b).paste_horiz
    (.of_hasPullback (projectiveLine ℂ).hom a)
  have : IsIso (pullback.fst q b ≫ pullback.fst (projectiveLine ℂ).hom a) :=
    (MorphismProperty.isomorphisms Scheme).of_isPullback sq.flip (by
      rw [hb]
      exact inferInstanceAs (IsIso (𝟙 _)))
  have : IsIso (pullback.lift _ _ h₀ ≫ pullback.fst q b ≫
      pullback.fst (projectiveLine ℂ).hom a) := by
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst]
    exact hf p
  exact IsIso.of_isIso_comp_right _ (pullback.fst q b ≫ pullback.fst (projectiveLine ℂ).hom a)

end StatementNotions.GromovWitten
