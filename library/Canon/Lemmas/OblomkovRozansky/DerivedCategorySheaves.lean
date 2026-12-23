import Canon.Lemmas.OblomkovRozansky.QuotientEquivalence
import Canon.Lemmas.OblomkovRozansky.SheafComplexCharts

/-!
# The derived category of equivariant sheaves on the free flag Hilbert scheme

The free flag Hilbert scheme is the quotient by `B` of the open set of the stable triples
`(X, Y, v)`, a scheme with an action of the torus `T_sc`.  We show that the category that is defined
by `B × T_sc`-equivariant modules over the functions of the triples is its two-periodic derived
category of `T_sc`-equivariant quasi-coherent sheaves.

## Main definitions

* `OblomkovRozansky.DerivedCategory.sheafEquivalence`: the equivalence.

## Main results

* `OblomkovRozansky.DerivedCategory.nonempty_equivalence_sheaves`: there is one.
* `OblomkovRozansky.DerivedCategory.exists_equivalence_sheaves`: there is one, and every
  complex of modules has such a value.
* `OblomkovRozansky.DerivedCategory.nonempty_sheafEquivalence_obj_iso`: its values.
* `OblomkovRozansky.DerivedCategory.exists_equivalence_sheaves`: the two kinds of complexes
  correspond, and the equivalence respects this.
-/

noncomputable section

open CategoryTheory

namespace OblomkovRozansky

open FreeHilbertComplex

variable (n : ℕ)

instance : (quotientQuasiIsos n).RespectsIso :=
  have : (quotientQuasiIsos n).IsStableUnderComposition :=
    ⟨fun f g hf hg J => (congrArg Function.Bijective (QuotientComplex.homologyMap_comp J f g)).mpr
      ((hg J).comp (hf J))⟩
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ f (_ : IsIso f) =>
    quotientQuasiIsos_of_isIso f

/-- The sections over the charts, with the quasi-isomorphisms. -/
def chartsLocalizer : LocalizerMorphism
    (PeriodicSheafComplex.quasiIsos scalingTorus (freeHilbertOver n) (degreeCharacter n))
    (quotientQuasiIsos n) where
  functor := chartsFunctor n
  map _ _ f hf := (quasiIsos_iff f).1 hf

instance : (chartsLocalizer n).IsLocalizedEquivalence := by
  have : (chartsLocalizer n).functor.IsEquivalence :=
    inferInstanceAs (chartsFunctor n).IsEquivalence
  have e : PeriodicSheafComplex.quasiIsos scalingTorus (freeHilbertOver n) (degreeCharacter n) =
      (quotientQuasiIsos n).inverseImage (chartsFunctor n) :=
    MorphismProperty.ext _ _ fun _ _ f => quasiIsos_iff f
  exact .of_equivalence _ (((congrArg (·.map (chartsFunctor n)) e).trans
    (MorphismProperty.map_inverseImage_eq_of_isEquivalence _ _)).ge)

/-- The equivalence with the two-periodic derived category of the `T_sc`-equivariant quasi-coherent
sheaves on the free flag Hilbert scheme: a complex of `B × T_sc`-equivariant modules goes to the
complex of sheaves whose sections over a chart are those that `B` fixes
(`DerivedCategory.nonempty_sheafEquivalence_obj_iso`). -/
def DerivedCategory.sheafEquivalence : DerivedCategory n ≌
    (PeriodicSheafComplex.quasiIsos scalingTorus (freeHilbertOver n)
      (degreeCharacter n)).Localization :=
  (quotientEquivalence n).trans ((chartsLocalizer n).localizedFunctor
    (PeriodicSheafComplex.quasiIsos _ _ _).Q (quotientQuasiIsos n).Q).asEquivalence.symm

theorem DerivedCategory.nonempty_sheafEquivalence_obj_iso {n : ℕ} {P : PeriodicComplex n}
    {M : FreeHilbertComplex n} (e : P.quotientComplex ≅ M.charts) :
    Nonempty ((sheafEquivalence n).functor.obj ((stableQuasiIsos n).Q.obj P) ≅
      (PeriodicSheafComplex.quasiIsos _ _ _).Q.obj M) := by
  let W := PeriodicSheafComplex.quasiIsos scalingTorus (freeHilbertOver n) (degreeCharacter n)
  let F := ((chartsLocalizer n).localizedFunctor W.Q (quotientQuasiIsos n).Q).asEquivalence
  let a := ((quotientLocalizer n).catCommSq (stableQuasiIsos n).Q (quotientQuasiIsos n).Q).iso.app P
  let b := ((chartsLocalizer n).catCommSq W.Q (quotientQuasiIsos n).Q).iso.app M
  exact ⟨F.inverse.mapIso (a.symm ≪≫ (quotientQuasiIsos n).Q.mapIso e ≪≫ b) ≪≫
    (F.unitIso.app (W.Q.obj M)).symm⟩

/-- **`DerivedCategory n` is the two-periodic derived category of the `T_sc`-equivariant
quasi-coherent sheaves on the free flag Hilbert scheme**: the two-periodic complexes of such
sheaves, with a differential of degree `t`, localised at the quasi-isomorphisms. -/
theorem DerivedCategory.nonempty_equivalence_sheaves : Nonempty (DerivedCategory n ≌
    (PeriodicSheafComplex.quasiIsos scalingTorus (freeHilbertOver n)
      (degreeCharacter n)).Localization) :=
  ⟨sheafEquivalence n⟩

/-- **The two-periodic complexes of `B × T_sc`-equivariant modules are those of `T_sc`-equivariant
quasi-coherent sheaves on the free flag Hilbert scheme**, up to quasi-isomorphism.  To `P` belong
the complexes of sheaves `M` whose sections over the charts are the sections of `P` that `B` fixes.
Every `P` has such an `M`, every `M` such a `P`, and this is an equivalence of the derived
categories. -/
theorem DerivedCategory.exists_equivalence_sheaves :
    (∀ P : PeriodicComplex n, ∃ M : FreeHilbertComplex n,
      Nonempty (P.quotientComplex ≅ M.charts)) ∧
    (∀ M : FreeHilbertComplex n, ∃ P : PeriodicComplex n,
      Nonempty (P.quotientComplex ≅ M.charts)) ∧
    ∃ e : (stableQuasiIsos n).Localization ≌
        (PeriodicSheafComplex.quasiIsos scalingTorus (freeHilbertOver n)
          (degreeCharacter n)).Localization,
      ∀ (P : PeriodicComplex n) (M : FreeHilbertComplex n),
        Nonempty (P.quotientComplex ≅ M.charts) →
          Nonempty (e.functor.obj ((stableQuasiIsos n).Q.obj P) ≅
            (PeriodicSheafComplex.quasiIsos _ _ _).Q.obj M) :=
  ⟨fun P => exists_iso_charts P.quotientComplex,
    fun M => ⟨M.charts.pullback, ⟨(asIso M.charts.toQuotientPullback).symm⟩⟩,
    sheafEquivalence n,
    fun _ _ ⟨e⟩ => nonempty_sheafEquivalence_obj_iso e⟩

end OblomkovRozansky
