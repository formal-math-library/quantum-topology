import Canon.StatementNotions.WebsterWilliamson.WeilSheaf

/-!
# Sections of inverse images

Let `f : p ⟶ q` be a map of schemes over a quotient stack. If the sheaf on the étale site of `p` is
the inverse image of the sheaf on the étale site of `q`, then this gives a condition on the sections
on `p` and on `q` themselves. For all maps together, the two conditions are equivalent.

## Main definitions

* `WebsterWilliamson.Weil.IsInverseImageOnSections K f`: the condition on the sections.
-/

open CategoryTheory Opposite

namespace WebsterWilliamson.Weil

open QuotientStack QuotientStack.LisseEtale

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {R : Type} [CommRing R]
  (K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)) {p q : LisseEtale S F}

/-- Near every point, a section on `p` is the inverse image of a section on an étale neighbourhood
in `q`, and the inverse image of a section on `q` vanishes only where the section vanishes. This
does not say anything about the sections on étale schemes over `p` and `q`. -/
def IsInverseImageOnSections (f : p ⟶ q) : Prop :=
  ∀ T : PrimeSpectrum p.ring,
    (∀ t : K.obj.obj (op p), ∃ (p' q' : LisseEtale S F) (a : p' ⟶ p) (b : q' ⟶ q) (g : p' ⟶ q')
      (s : K.obj.obj (op q')), IsEtale a ∧ IsEtale b ∧
        T ∈ Set.range (PrimeSpectrum.comap a.algHom.toRingHom) ∧ a ≫ f = g ≫ b ∧
          K.obj.map a.op t = K.obj.map g.op s) ∧
    ∀ s : K.obj.obj (op q), VanishesAt K (K.obj.map f.op s) T →
      VanishesAt K s (T.comap f.algHom.toRingHom)

variable {K}

/-- The condition on the sections on `p` and `q`. -/
theorem IsInverseImage.sections {f : p ⟶ q} (h : IsInverseImage K f) :
    IsInverseImageOnSections K f :=
  h (𝟙 p) (𝟙 q) f .id .id ((Category.id_comp f).trans (Category.comp_id f).symm)

/-- For all maps together, the condition on the sections is enough. -/
theorem isInverseImage_of_sections
    (h : ∀ {p q : LisseEtale S F} (f : p ⟶ q), IsInverseImageOnSections K f) (f : p ⟶ q) :
    IsInverseImage K f :=
  fun _ _ _ _ g _ _ _ ↦ h g

end WebsterWilliamson.Weil
