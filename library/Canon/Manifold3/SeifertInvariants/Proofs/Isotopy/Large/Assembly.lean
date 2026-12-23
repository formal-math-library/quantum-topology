/-
The large case of uniqueness of Seifert fibrations up to isotopy, from its inputs.
-/
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Cases
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.Bounded
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.Tori

/-!
# The large case

When one fibration is large and neither base is a triangle both have vertical tori. These give a
regular fibre common to both fibrations after an isotopy; it gets a common tube, and outside a
common tube the fibrations are unique. The triangles with Euler number zero are taken apart.

## Main results

* `Manifold3.SeifertIsotopy.isotopicTo_of_large`
-/

open Set Function Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The base is the sphere with three cone points. -/
def IsTriangle (J : SeifertSymbol) : Prop :=
  J.orientableBase = true ∧ J.genus = 0 ∧ Multiset.card J.pairs = 3

/-- **The large case.** -/
theorem isotopicTo_of_large (o : Manifold.Orientation (𝓡 3) M)
    (hcommon : ∀ (S S' : SeifertFibration M) (J : SeifertSymbol), S.HasInvariants o J →
      ¬J.IsIsotopyExcluded → ∀ (T : S.FibredTube) (T' : S'.FibredTube), IsCommonTube T T' →
      S.IsotopicTo S')
    (htube : ∀ (S S' : SeifertFibration M) (J : SeifertSymbol), J.IsNormalised →
      S.HasInvariants o J → ¬J.IsIsotopyExcluded → ¬IsTriangle J →
      ∀ x : M, S.fibreMk x ∈ S.regularPart → S'.fibreMk x ∈ S'.regularPart →
      (∀ y, S.fibres x y ↔ S'.fibres x y) →
      ∃ (S'' : SeifertFibration M) (T : S.FibredTube) (T'' : S''.FibredTube),
        S''.IsotopicTo S' ∧ IsCommonTube T T'')
    (hfibre : ∀ (S S' : SeifertFibration M) (J J' : SeifertSymbol),
      J.IsNormalised → S.HasInvariants o J → ¬J.IsIsotopyExcluded → ¬IsTriangle J →
      J'.IsNormalised → S'.HasInvariants o J' → ¬J'.IsIsotopyExcluded → ¬IsTriangle J' →
      ∃ (S'' : SeifertFibration M) (x : M), S''.IsotopicTo S' ∧
        S.fibreMk x ∈ S.regularPart ∧ S''.fibreMk x ∈ S''.regularPart ∧
        ∀ y, S.fibres x y ↔ S''.fibres x y)
    (hsmallLarge : ∀ (S S' : SeifertFibration M) (J J' : SeifertSymbol),
      J.IsNormalised → S.HasInvariants o J → ¬J.IsIsotopyExcluded → J.IsSmallBase →
      J'.IsNormalised → S'.HasInvariants o J' → ¬J'.IsIsotopyExcluded → IsTriangle J')
    (hnotExceptional : (∀ (S : SeifertFibration M) (J : SeifertSymbol),
        J.IsNormalised → S.HasInvariants o J → ¬J.IsIsotopyExcluded) →
      ∀ (S : SeifertFibration M) (J : SeifertSymbol), J.IsNormalised → S.HasInvariants o J →
        IsTriangle J → ¬J.IsSmallBase → ¬HasExceptionalSymbol o)
    (htriangle : ¬HasExceptionalSymbol o →
      ∀ (S S' : SeifertFibration M) (J J' : SeifertSymbol),
      J.IsNormalised → S.HasInvariants o J → ¬J.IsIsotopyExcluded → IsTriangle J →
      ¬J.IsSmallBase → J'.IsNormalised → S'.HasInvariants o J' → ¬J'.IsIsotopyExcluded →
        S.IsotopicTo S')
    (hexcl : ∀ (S : SeifertFibration M) (J : SeifertSymbol),
      J.IsNormalised → S.HasInvariants o J → ¬J.IsIsotopyExcluded)
    (S S' : SeifertFibration M) (J J' : SeifertSymbol) (hJ : J.IsNormalised)
    (hS : S.HasInvariants o J) (hJe : ¬J.IsIsotopyExcluded) (hJs : ¬J.IsSmallBase)
    (hJ' : J'.IsNormalised) (hS' : S'.HasInvariants o J') (hJe' : ¬J'.IsIsotopyExcluded) :
    S.IsotopicTo S' := by
  by_cases ht : IsTriangle J
  · exact htriangle (hnotExceptional hexcl S J hJ hS ht hJs) S S' J J' hJ hS hJe ht hJs
      hJ' hS' hJe'
  by_cases ht' : IsTriangle J'
  · by_cases hs' : J'.IsSmallBase
    · exact absurd (hsmallLarge S' S J' J hJ' hS' hJe' hs' hJ hS hJe) ht
    · exact (htriangle (hnotExceptional hexcl S' J' hJ' hS' ht' hs') S' S J' J hJ' hS' hJe' ht'
        hs' hJ hS hJe).symm
  obtain ⟨R, x, hR, hx, hxR, hrel⟩ := hfibre S S' J J' hJ hS hJe ht hJ' hS' hJe' ht'
  obtain ⟨R', T, T', hR', hc⟩ := htube S R J hJ hS hJe ht x hx hxR hrel
  exact (hcommon S R' J hS hJe T T' hc).trans (hR'.trans hR)

end Manifold3.SeifertIsotopy
