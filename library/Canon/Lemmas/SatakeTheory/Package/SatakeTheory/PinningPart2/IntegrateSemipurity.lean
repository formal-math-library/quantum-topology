import Canon.Lemmas.ClassicalLanglands.LocalFrame.CoordinateCount
import Canon.Lemmas.LanglandsStatement.Semipurity.CoverVanishing
import Canon.Lemmas.LanglandsStatement.Semipurity.Stratification
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.DeRhamCount

/-!
# Semipurity of de Rham cohomology with supports

If a locally closed subset of the part of dimension `n` of a smooth scheme has dimension at most
`e`, then `Ext^q(O_Z, O)` vanishes for `q < 2 (n - e)`.

## Main results

* `SatakeTheory.subsingleton_ext_of_topologicalKrullDim_le`
-/

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement Semipurity SatakePackage.Semipurity

noncomputable section

namespace SatakePackage.SatakeTheory

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **Semipurity**: de Rham cohomology with supports in a subset of dimension at most `e` of the
part of dimension `n` vanishes below degree `2 (n - e)`. -/
theorem subsingleton_ext_of_topologicalKrullDim_le [NoetherianSpace X.left] {Z : Set X.left}
    (hZ : IsLocallyClosed Z) {n e : ℕ} (hn : Z ⊆ dimensionLocus X n)
    (hdim : topologicalKrullDim Z ≤ (e : ℕ)) {q : ℕ} (hq : q + 2 * e < 2 * n) :
    Subsingleton (Ext.{u} ((extendByZero hZ).obj (structureModule X)) (structureModule X) q) := by
  refine subsingleton_ext_of_pieces (k := k) (Q := fun V => IsAffineOpen V)
    (fun x _ _ W hxW => ?_) (fun V hV _ g => hV.basicOpen g)
    (structureModule X) (structureModule X) hZ
    (fun V hV n' c m emb Y hY _ hYeq hYZ _ hkrull q' hq' => ?_) (show q < 2 * n - 2 * e by omega)
  · obtain ⟨U, hU, hxU, hUW⟩ := exists_isAffineOpen_mem_and_subset hxW
    exact ⟨U, hU, hxU, hUW, hU⟩
  rcases Y.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · exact vanishBelow_empty hY q' hq'
  have hn' : n' = n := coordinateSystem_card_eq hV c (hYeq ▸ hy).1 (hn (hYZ hy))
  have hle : n' - m ≤ e := by
    have h := hkrull.trans hdim
    exact_mod_cast h
  have : Algebra.Smooth k Γ(X.left, V) := smooth_sections (k := k) hV
  have : IsNoetherianRing Γ(X.left, V) := Algebra.FiniteType.isNoetherianRing k _
  exact subsingleton_ext_coordinateSubspace hV c emb hY hYeq (by omega)

end SatakePackage.SatakeTheory

end
