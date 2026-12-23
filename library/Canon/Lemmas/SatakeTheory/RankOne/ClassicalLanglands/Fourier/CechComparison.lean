import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.BaseChange
import Canon.Lemmas.ClassicalLanglands.Fourier.PulledBackPushforward
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.Transform
import Canon.Lemmas.SatakeTheory.RankOne.DiagramComparison

/-!
# Maps of Čech complexes along a square

For a commutative square `ρ ≫ f = q ≫ π` and families of opens with `V' i ≤ ρ⁻¹ (V i)`, a natural
map from a complex of quasi-coherent modules to the direct image along `ρ` of a complex of modules
over the functions pulled back along `q` gives a natural map between the direct images to the base
of their Čech complexes.

## Main definitions

* `ClassicalLanglands.cechComparisonApp`, `ClassicalLanglands.cechComparison`: the natural map.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe w₁ v₁ u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules (qcProp qcPushforward qcCechComplexSystem cechFunctor)

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.ClassicalLanglands

open _root_.ClassicalLanglands

/-- Quasi-coherent modules as modules over the functions pulled back from the base. -/
def restrictQuasicoherent {Z S : Scheme.{u}} (q : Z ⟶ S) :
    (qcProp Z).FullSubcategory ⥤ SheafOfModules.{u} (pulledBackSheaf q) :=
  (qcProp Z).ι ⋙ SheafOfModules.restrictScalars.{u} (pulledBackInclusion q)

instance {Z S : Scheme.{u}} (q : Z ⟶ S) : (restrictQuasicoherent q).Additive where
  map_add := rfl

variable {Z Z₀ Y S : Scheme.{u}} {ρ : Z ⟶ Z₀} {q : Z ⟶ S} {f : Z₀ ⟶ Y} {π : S ⟶ Y}
  (w : ρ ≫ f = q ≫ π) {ι : Type} [LinearOrder ι] {V : ι → Z₀.Opens} {V' : ι → Z.Opens}
  (hV : ∀ i, V' i ≤ ρ ⁻¹ᵁ V i)

omit [LinearOrder ι] in
include hV in
/-- Intersections of the smaller opens lie over the intersections. -/
theorem finsetInf_le_preimage (s : Finset ι) : s.inf V' ≤ ρ ⁻¹ᵁ s.inf V := by
  rw [Scheme.Modules.preimage_finsetInf]
  exact Finset.inf_mono_fun fun i _ => hV i

variable [∀ s : Finset ι, QuasiCompact (s.inf V).ι] [QuasiCompact f] [QuasiSeparated f]

/-- The map between the direct images of the Čech diagrams of two complexes. -/
def cechSystemComparison {K : CochainComplex (qcProp Z₀).FullSubcategory ℤ}
    {L : CochainComplex (SheafOfModules.{u} (pulledBackSheaf q)) ℤ}
    (η : ((restrictQuasicoherent f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶
      ((pulledBackPushforward w).mapHomologicalComplex (ComplexShape.up ℤ)).obj L) :
    (qcCechComplexSystem V).obj K ⋙
        (qcPushforward f ⋙ (qcProp Y).ι).mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      (AlternatingCech.system (extendSystem (R := pulledBackSheaf q) V')).obj L ⋙
        (relativePushforward q ⋙ Scheme.Modules.pushforward π).mapHomologicalComplex
          (ComplexShape.up ℤ) :=
  SatakeTheory.RankOne.diagramComparison
    (fun s n => extendPushforwardMap w (η.f n) (finsetInf_le_preimage hV s))
    (fun s i j => extendPushforwardMap_naturality w (η.f i) (finsetInf_le_preimage hV s)
      (η.f j) (K.d i j).hom (L.d i j) (η.comm i j).symm)
    fun {s t} a n => extendPushforwardMap_shrink w (η.f n) (finsetInf_le_preimage hV s)
      (Finset.inf_mono (f := V) a.le) (Finset.inf_mono (f := V') a.le)
      (finsetInf_le_preimage hV t)

omit [LinearOrder ι] in
/-- The map of diagrams is natural in the complexes. -/
theorem cechSystemComparison_naturality
    {K K' : CochainComplex (qcProp Z₀).FullSubcategory ℤ}
    {L L' : CochainComplex (SheafOfModules.{u} (pulledBackSheaf q)) ℤ}
    (η : ((restrictQuasicoherent f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶
      ((pulledBackPushforward w).mapHomologicalComplex (ComplexShape.up ℤ)).obj L)
    (η' : ((restrictQuasicoherent f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K' ⟶
      ((pulledBackPushforward w).mapHomologicalComplex (ComplexShape.up ℤ)).obj L')
    (a : K ⟶ K') (b : L ⟶ L')
    (hab : ((restrictQuasicoherent f).mapHomologicalComplex (ComplexShape.up ℤ)).map a ≫ η' =
      η ≫ ((pulledBackPushforward w).mapHomologicalComplex (ComplexShape.up ℤ)).map b) :
    Functor.whiskerRight ((qcCechComplexSystem V).map a) _ ≫ cechSystemComparison w hV η' =
      cechSystemComparison w hV η ≫ Functor.whiskerRight
        ((AlternatingCech.system (extendSystem (R := pulledBackSheaf q) V')).map b) _ :=
  NatTrans.ext (funext fun s => HomologicalComplex.hom_ext _ _ fun n =>
    extendPushforwardMap_naturality w (η.f n) (finsetInf_le_preimage hV s) (η'.f n) (a.f n).hom
      (b.f n) congr(($hab).f n))

variable [Fintype ι]

/-- A map to a direct image along `ρ` gives a map between the direct images to the base of the
Čech complexes. -/
def cechComparisonApp {K : CochainComplex (qcProp Z₀).FullSubcategory ℤ}
    {L : CochainComplex (SheafOfModules.{u} (pulledBackSheaf q)) ℤ}
    (η : ((restrictQuasicoherent f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶
      ((pulledBackPushforward w).mapHomologicalComplex (ComplexShape.up ℤ)).obj L) :
    ((qcPushforward f ⋙ (qcProp Y).ι).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((cechFunctor V).obj K) ⟶
      ((relativePushforward q ⋙ Scheme.Modules.pushforward π).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
        ((AlternatingCech.totalOn (extendSystem (R := pulledBackSheaf q) V')
          (AlternatingCech.isUpperFamily_nonemptyFamily ι)).obj L) :=
  SatakeTheory.RankOne.mapTotalComparison (AlternatingCech.isUpperFamily_nonemptyFamily ι)
    (cechSystemComparison w hV η)

/-- The map between the Čech complexes is natural in the complexes. -/
theorem cechComparisonApp_naturality {K K' : CochainComplex (qcProp Z₀).FullSubcategory ℤ}
    {L L' : CochainComplex (SheafOfModules.{u} (pulledBackSheaf q)) ℤ}
    (η : ((restrictQuasicoherent f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶
      ((pulledBackPushforward w).mapHomologicalComplex (ComplexShape.up ℤ)).obj L)
    (η' : ((restrictQuasicoherent f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K' ⟶
      ((pulledBackPushforward w).mapHomologicalComplex (ComplexShape.up ℤ)).obj L')
    (a : K ⟶ K') (b : L ⟶ L')
    (hab : ((restrictQuasicoherent f).mapHomologicalComplex (ComplexShape.up ℤ)).map a ≫ η' =
      η ≫ ((pulledBackPushforward w).mapHomologicalComplex (ComplexShape.up ℤ)).map b) :
    ((qcPushforward f ⋙ (qcProp Y).ι).mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((cechFunctor V).map a) ≫ cechComparisonApp w hV η' =
      cechComparisonApp w hV η ≫
        ((relativePushforward q ⋙ Scheme.Modules.pushforward π).mapHomologicalComplex
            (ComplexShape.up ℤ)).map
          ((AlternatingCech.totalOn (extendSystem (R := pulledBackSheaf q) V')
            (AlternatingCech.isUpperFamily_nonemptyFamily ι)).map b) :=
  SatakeTheory.RankOne.mapTotalComparison_naturality
    (AlternatingCech.isUpperFamily_nonemptyFamily ι) (cechSystemComparison w hV η)
    (cechSystemComparison w hV η') ((qcCechComplexSystem V).map a)
    ((AlternatingCech.system (extendSystem (R := pulledBackSheaf q) V')).map b)
    (cechSystemComparison_naturality w hV η η' a b hab)

variable {C : Type w₁} [Category.{v₁} C]
  {G : C ⥤ CochainComplex (qcProp Z₀).FullSubcategory ℤ}
  {H : C ⥤ CochainComplex (SheafOfModules.{u} (pulledBackSheaf q)) ℤ}
  (η : G ⋙ (restrictQuasicoherent f).mapHomologicalComplex (ComplexShape.up ℤ) ⟶
    H ⋙ (pulledBackPushforward w).mapHomologicalComplex (ComplexShape.up ℤ))

/-- A natural map to a direct image along `ρ` gives a natural map between the direct images to
the base of the Čech complexes. -/
def cechComparison :
    G ⋙ cechFunctor V ⋙
        (qcPushforward f ⋙ (qcProp Y).ι).mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      H ⋙ AlternatingCech.totalOn (extendSystem (R := pulledBackSheaf q) V')
          (AlternatingCech.isUpperFamily_nonemptyFamily ι) ⋙
        (relativePushforward q ⋙ Scheme.Modules.pushforward π).mapHomologicalComplex
          (ComplexShape.up ℤ) :=
  (SatakeTheory.RankOne.totalComparison (AlternatingCech.isUpperFamily_nonemptyFamily ι)
    (G₁ := G) (G₂ := H) (fun X => cechSystemComparison w hV (η.app X))
    fun a => cechSystemComparison_naturality w hV _ _ (G.map a) (H.map a) (η.naturality a) :)

end SatakeTheory.RankOne.ClassicalLanglands

end
