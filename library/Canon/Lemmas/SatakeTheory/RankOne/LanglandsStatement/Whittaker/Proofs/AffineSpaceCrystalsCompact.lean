import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.AffineSource
import Canon.Bridge.Proofs.DerivedGeometry.ModuleDualisable
import Canon.DerivedGeometry.AffineLinePrestack
import Canon.DerivedGeometry.NegatedSheaves
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Frame
import Canon.Lemmas.DerivedGeometry.DGHom.FiniteMaps
import Canon.Lemmas.DerivedGeometry.DGModule.FiniteCells
import Canon.Lemmas.DerivedGeometry.EtaleLift.QuotientHomology
import Canon.Lemmas.DerivedGeometry.PerfectStacks.DualisableSheaves
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Amplitude.Existence
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.HomotopyInverse
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.LinearBaseChange
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.Homology
import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentClosure
import Canon.Lemmas.DerivedGeometry.SingularSupport.ResidueExactness
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Proofs.CompactCrystals
import Canon.Lemmas.DerivedGeometry.SmoothDescent.Bridge
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.InfinityCat.CoCartesianSectionsComparison
import Canon.Lemmas.InfinityCat.FamilyTensor.GlobalSections
import Canon.Lemmas.InfinityCat.UnitObjectVertex
import Canon.Lemmas.InfinityCat.UnitVertexUnique
import Canon.Lemmas.LanglandsStatement.Whittaker.CompactFree
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Comparison.Proofs.Corepresentation
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Comparison.Unit.Proofs.Functions
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Points.Proofs.FiniteTypeRestriction
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.Whittaker.Proofs.AffineSpaceCrystalsPoints

/-!
# The unit of crystals on affine space is compact

Over the differential operators of `k[x₁, …, xₙ]` the functions are compact, and their crystal is
the unit.  So the structure sheaf of the de Rham prestack of affine space is compact, and with it
every dualisable sheaf there, in particular every pullback of the exponential crystal.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
open AlgebraicGeometry
open LanglandsStatement (schemeDeRham)
open scoped Cardinal

namespace SatakeTheory.RankOne.InfinityCat.sectionsAt

open _root_.InfinityCat.sectionsAt

variable {K B E T : SSet.{u}} {q : E ⟶ B} {G : K ⊗ T ⟶ B} {t : T _⦋0⦌}

/-- The map of a vertex of the sections is its value. -/
theorem homVertexEquiv_symm_val (a : (sectionsAt q G t : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv K E).symm a.1.1.1 = value q G t a := by
  have h := homVertexEquiv_symm_app_eq_lift_comp_uncurry
    ((coCartesianSections q G).ι ≫ fst _ _) a.1
  refine h.trans ?_
  rw [value, family, lift_whiskerLeft_assoc, const_comp]
  rfl

end SatakeTheory.RankOne.InfinityCat.sectionsAt

namespace SatakeTheory.RankOne.InfinityCat

variable {X B K K' : SSet.{u}} {q : X ⟶ B} {g : K ⊗ NFin.{u} ⟶ B} {g₁ : K' ⊗ NFin.{u} ⟶ B}

/-- Single sections are equal after restriction when their maps are and they have one index. -/
theorem underlyingMap_restrictTo_app_eq {K'' : SSet.{u}} {g' : K'' ⊗ NFin.{u} ⟶ B}
    (a : K' ⟶ K) (h : a ▷ NFin.{u} ≫ g = g₁) (b : K' ⟶ K'') (h' : b ▷ NFin.{u} ≫ g' = g₁)
    {x : (underlying (coCartesianSectionsProj q g) : SSet.{u}) _⦋0⦌}
    {y : (underlying (coCartesianSectionsProj q g') : SSet.{u}) _⦋0⦌}
    (e : a ≫ (homVertexEquiv K X).symm x.1.1.1 = b ≫ (homVertexEquiv K'' X).symm y.1.1.1) :
    (underlyingMap (coCartesianSectionsRestrictTo q a h)
        (coCartesianSectionsRestrictTo_proj a h)).app _ x =
      (underlyingMap (coCartesianSectionsRestrictTo q b h')
        (coCartesianSectionsRestrictTo_proj b h')).app _ y := by
  refine Subtype.ext (Subtype.ext (Prod.ext ((homVertexEquiv K' X).symm.injective e) ?_))
  exact ((vertex_mem_fibre_iff _ _ _).1 x.2).trans ((vertex_mem_fibre_iff _ _ _).1 y.2).symm

/-- A restriction that is an equivalence is one of single sections. -/
theorem isEquivalence_underlyingMap_restrictTo [Quasicategory B]
    (hq : IsCoCartesianFibration q) (a : K' ⟶ K) (h : a ▷ NFin.{u} ≫ g = g₁)
    (he : IsEquivalence (coCartesianSectionsRestrict q g a)) :
    IsEquivalence (underlyingMap (coCartesianSectionsRestrictTo q a h)
      (coCartesianSectionsRestrictTo_proj a h)) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := (hq.isCoCartesianFibration_familiesProj (g := g)).1
  have := (hq.isCoCartesianFibration_familiesProj (g := g₁)).1
  exact (isEquivalenceOver_coCartesianSectionsRestrictTo hq a h he).isEquivalence_underlyingMap

end SatakeTheory.RankOne.InfinityCat

end
