import Canon.Lemmas.LanglandsSatake.Fibre.AmbientFundamentalClass
import Canon.Lemmas.LanglandsSatake.InverseImage.SmoothPullbackSingle
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CupGysin
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.RetractionCompatibility
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.RetractionDeterminant
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SumClass

/-!
# The determinant classes and the classes of the inclusions of the levels

Near the ambient of level `N` in that of level `N + 1` there is a retraction, smooth of relative
dimension the codimension, and on that neighbourhood the two determinant lines have one class. So
for a class `γ` of that degree `c_{N+1} · γ = γ · i_* c_N`; in every other degree the parts of a
class vanish, as no component of one dimension maps to one of another.

## Main results

* `LanglandsStatement.MatrixRealisation.classOfDim_determinantClass_comp`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Abelian DerivedGeometry ClassicalLanglands

namespace SatakePackage.LanglandsStatement.MatrixRealisation

open _root_.LanglandsStatement

open SatakePackage

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt

set_option synthInstance.maxHeartbeats 400000

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) (j : Fin ρ.count) (N : ℕ)
  [PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion N k))]
  [PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion N k))]

/-- In the degree of the codimension, a class from level `N + 1` to level `N` commutes with the
determinant classes. -/
theorem determinantClass_comp_eq
    (γ : Ext (structureModule (ρ.latticeAmbient (N + 1) k))
      ((pushforwardDModule (ρ.ambientInclusion N k)).obj (structureModule (ρ.latticeAmbient N k)))
      (∑ i, ρ.size i * (Fintype.card (ρ.Slots i N) + ρ.size i))) :
    (ρ.determinantClass j (N + 1)).comp γ rfl =
      γ.comp ((ρ.determinantClass j N).mapExactFunctor
        (pushforwardDModule (ρ.ambientInclusion N k))) (add_comm _ 2) := by
  have := ρ.isClosedImmersion_ambientInclusion N k
  have : IsOpenImmersion (ρ.retractionSourceι N k).left :=
    inferInstanceAs (IsOpenImmersion (ρ.retractionOpen N k).ι)
  have : Smooth (ρ.retractionSource N k).hom :=
    inferInstanceAs (Smooth ((ρ.retractionOpen N k).ι ≫ (ρ.latticeAmbient (N + 1) k).hom))
  have : SmoothOfRelativeDimension 0 (ρ.retractionSourceι N k).left := inferInstance
  have hr := ρ.smoothOfRelativeDimension_retraction N k
  have : Smooth (ρ.retraction N k).left := SmoothOfRelativeDimension.smooth
    (∑ i, ρ.size i * (Fintype.card (ρ.Slots i N) + ρ.size i)) _
  have := LanglandsSatake.preservesFiniteLimits_transferPullback (ρ.retractionSourceι N k)
  have := LanglandsSatake.preservesFiniteColimits_transferPullback (ρ.retractionSourceι N k)
  have := LanglandsSatake.preservesFiniteLimits_transferPullback (ρ.retraction N k)
  have := LanglandsSatake.preservesFiniteColimits_transferPullback (ρ.retraction N k)
  obtain ⟨s, hs, hsι, hsr⟩ := ρ.exists_section_retraction N k
  exact LanglandsSatake.comp_eq_comp_pushforward_of_retraction (ρ.ambientInclusion N k)
    (ρ.retractionSourceι N k) (ρ.retraction N k) s hsι hsr even_two
    (LanglandsSatake.mapExactFunctor_determinantClass_comp j (ρ.retractionSourceι N k))
    ((LanglandsSatake.mapExactFunctor_determinantClass_comp j (ρ.retraction N k)).trans
      (by rw [LanglandsSatake.chernClass_pulledDeterminantLine_retraction]))
    (LanglandsSatake.chernClass_comp_end _ _) (add_zero _) rfl γ

/-- The parts of a class from level `N + 1` to level `N` commute with those of the determinant
classes. -/
theorem classOfDim_determinantClass_comp {d : ℕ}
    (γ : Ext (structureModule (ρ.latticeAmbient (N + 1) k))
      ((pushforwardDModule (ρ.ambientInclusion N k)).obj
        (structureModule (ρ.latticeAmbient N k))) d)
    (p : ℕ) (hp : d ≤ p) :
    (classOfDim (ρ.latticeAmbient (N + 1) k) (ρ.determinantClass j (N + 1)) p).comp
        (gysinClassPart γ p (p - d)) (rfl : 2 + d = 2 + d) =
      (gysinClassPart γ p (p - d)).comp
        ((classOfDim (ρ.latticeAmbient N k) (ρ.determinantClass j N) (p - d)).mapExactFunctor
          (pushforwardDModule (ρ.ambientInclusion N k))) (add_comm d 2) := by
  by_cases hd : d = ∑ i, ρ.size i * (Fintype.card (ρ.Slots i N) + ρ.size i)
  · subst hd
    exact LanglandsSatake.classOfDim_comp_gysinClassPart _ γ _ _
      (LanglandsSatake.chernClass_comp_end _ _) (LanglandsSatake.chernClass_comp_end _ _)
      (ρ.determinantClass_comp_eq j N γ) p _
  have := ρ.isClosedImmersion_ambientInclusion N k
  let : ∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z)) :=
    fun Z => HasDerivedCategory.standard _
  have h0 := LanglandsSatake.subsingleton_ext_pushforward_of_isZeroOn (p := p)
    (ρ.ambientInclusion N k) (M := structureModuleOfDim (ρ.latticeAmbient N k) (p - d))
    (LanglandsSatake.isZeroOn_structureModuleOfDim
      (LanglandsSatake.preimage_inf_dimensionLocus_eq_bot _
        (ρ.dimensionLocus_le_preimage_ambientInclusion N) (by omega))) d
  rw [h0.elim (gysinClassPart γ p (p - d)) 0, Ext.comp_zero, Ext.zero_comp]

end SatakePackage.LanglandsStatement.MatrixRealisation

end
