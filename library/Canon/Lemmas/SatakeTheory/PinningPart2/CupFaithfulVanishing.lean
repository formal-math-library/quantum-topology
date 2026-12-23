import Canon.Lemmas.LanglandsStatement.ExtensionByZero.OpenPiece
import Canon.Lemmas.LanglandsStatement.Semipurity.DeRhamCount
import Canon.Lemmas.LanglandsStatement.Semipurity.OrbitBound
import Canon.Lemmas.LanglandsStatement.Semipurity.PartVanishing

/-!
# Coherent modules on a small subset have no low extensions by the functions

If a coherent D-module lives on a closed subset of dimension at most `e` of the part of dimension
`n` of a smooth scheme, its extensions by `O_n` vanish in degrees `q` with `q + e < n`: local
cohomology of `O` along a subspace of codimension `m` is concentrated in degree `m`.

## Main results

* `SatakeTheory.subsingleton_ext_of_supported`
-/

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement Semipurity SheafOfModules

noncomputable section

namespace SatakeTheory

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

/-- **Extensions by `O_n` out of a coherent module on a small closed subset vanish in low
degrees.** -/
theorem subsingleton_ext_of_supported [NoetherianSpace X.left] {D : Set X.left} (hD : IsClosed D)
    {n e : ℕ} (hDn : D ⊆ dimensionLocus X n) (hdim : topologicalKrullDim D ≤ (e : ℕ))
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsCoherentDModule M)
    (hMD : ∀ x, x ∉ D → IsZero ((stalkAb (differentialOperatorSheaf X) x).obj M)) {q : ℕ}
    (hq : q + e < n) : Subsingleton (Ext.{u} M (structureModuleOfDim X n) q) := by
  have := LanglandsStatement.isIso_restrictToClosed hD hMD
  suffices h : Subsingleton
      (Ext.{u} ((extendByZero hD.isLocallyClosed).obj M) (structureModuleOfDim X n) q) from
    ⟨fun a b => (Ext.mk₀_id_comp a).symm.trans (Eq.trans (by
      rw [← IsIso.hom_inv_id (restrictToClosed M hD), ← Ext.mk₀_comp_mk₀_assoc,
        ← Ext.mk₀_comp_mk₀_assoc, h.elim ((Ext.mk₀ (inv (restrictToClosed M hD))).comp a _)
          ((Ext.mk₀ (inv (restrictToClosed M hD))).comp b (zero_add q))]) (Ext.mk₀_id_comp b))⟩
  obtain ⟨E⟩ := nonempty_linearEquiv_ext_structureModuleOfDim (M := M) hD.isLocallyClosed hDn q
  refine @Equiv.subsingleton _ _ E.toEquiv ?_
  refine subsingleton_ext_of_pieces (k := k) (Q := fun V => IsAffineOpen V)
    (fun x _ _ W hxW => ?_) (fun V hV _ g => hV.basicOpen g) M (structureModule X)
    hD.isLocallyClosed (fun V hV n' c m emb Y hY _ hYeq hYD _ hkrull q' hq' => ?_)
    (show q < n - e by omega)
  · obtain ⟨U, hU, hxU, hUW⟩ := exists_isAffineOpen_mem_and_subset hxW
    exact ⟨U, hU, hxU, hUW, hU⟩
  rcases Y.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · exact vanishBelow_empty hY q' hq'
  have hn' : n' = n := coordinateSystem_card_eq hV c (hYeq ▸ hy).1 (hDn (hYD hy))
  have hle : n' - m ≤ e := by
    have h := hkrull.trans hdim
    exact_mod_cast h
  have : Algebra.Smooth k Γ(X.left, V) := smooth_sections (k := k) hV
  have : IsNoetherianRing Γ(X.left, V) := Algebra.FiniteType.isNoetherianRing k _
  have := isNoetherianRing_differentialOperatorsOn V hV c
  have hgen := (exists_coordinateSocle_structureModule X hV c emb hY hYeq).1.subsingleton
  have hYV : Y ⊆ V := hYeq ▸ Set.sdiff_subset
  exact (chartConcentration V hY (structureModule X) m hV hYV hgen).subsingleton_lt q'
    (by omega) _ (isChartModule_of_isCoherentDModule V hV hM)

end SatakeTheory

end
