import Canon.Lemmas.LanglandsSatake.HolonomicPreservation
import Canon.Lemmas.LanglandsStatement.DeRhamDualityParts
import Canon.Lemmas.SatakeTheory.PinningPart2.CupFaithfulLift
import Canon.Lemmas.SatakeTheory.PinningPart2.CupFaithfulVanishing
import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateHolonomic
import Canon.Lemmas.SatakeTheory.PinningPart2.SupportedDeRhamBound
import Canon.Lemmas.SatakeTheory.PinningPart2.ThetaApex

/-!
# Classes of one codimension factor through holonomic modules

Let `D` be closed of dimension at most `e` in the part of dimension `n` of a smooth proper variety,
`e + m = n`. Then every class in `Ext^{2m}((O_n)_D, O_n)` is the restriction to `D` of a class of degree
`m` of a holonomic module `L` on `D` followed by a class of degree `m` of `L`: the part of `O_n`
supported on `D` lives in degrees `≥ m`, `L` is its cohomology in degree `m`, and the higher
cohomology has no de Rham cohomology in the degrees that occur.

## Main results

* `SatakeTheory.exists_restrictedClass_comp_eq`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
  DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
  LanglandsStatement.Strata LanglandsSatake DerivedCategory

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [IsProper X.hom]

set_option maxHeartbeats 800000 in
-- two derived categories of sheaves of modules are compared
/-- **Classes of degree `2 m` on a subset of codimension `m` factor through a holonomic module.** -/
theorem exists_restrictedClass_comp_eq {D : Set X.left} (hD : IsClosed D) {n e m : ℕ}
    (hDn : D ⊆ dimensionLocus X n) (hdim : topologicalKrullDim D ≤ (e : ℕ)) (hem : e + m = n)
    (g : Ext.{u} ((extendByZero hD.isLocallyClosed).obj (structureModuleOfDim X n))
      (structureModuleOfDim X n) (2 * m)) :
    ∃ L : SheafOfModules.{u} (differentialOperatorSheaf X), IsHolonomicDModule L ∧
      (∀ x, x ∉ D → IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).obj L)) ∧
      ∃ (α : Ext.{u} (structureModuleOfDim X n) L m)
        (β : Ext.{u} ((extendByZero hD.isLocallyClosed).obj L) (structureModuleOfDim X n) m),
        (restrictedClass hD.isLocallyClosed α).comp β (two_mul m).symm = g := by
  obtain ⟨X', rfl⟩ : ∃ X' : SmoothVariety k, X'.obj = X :=
    ⟨⟨X, ‹_›, inferInstance, inferInstance⟩, rfl⟩
  let _ := fun Y : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  let R := differentialOperatorSheaf X'.obj
  let O := structureModuleOfDim X'.obj n
  let U : X'.obj.left.Opens := ⟨Dᶜ, hD.isOpen_compl⟩
  have hU : (U : Set X'.obj.left) = Dᶜ := rfl
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u} (restrictSheafRing U R)) :=
    HasDerivedCategory.standard _
  have hO : IsHolonomicDModule O := isHolonomicDModule_structureModuleOfDim n
  have := compactSpace_of_quasiCompact X'.obj
  have := LocallyOfFiniteType.isLocallyNoetherian X'.obj.hom
  have : AlgebraicGeometry.IsNoetherian X'.obj.left := {}
  obtain ⟨G, ε', -, hG, hε, -⟩ := exists_holonomic_supportedPart (holonomicPreservation) X' U
    (⟨(singleFunctor _ 0).obj O, ProperComparison.holonomicComplexes_single _ hO⟩ : Hol X')
  let ε : G.obj ⟶ (singleFunctor _ 0).obj O := ε'.hom
  let S : ObjectProperty (SheafOfModules.{u} R) := fun Y =>
    IsHolonomicDModule Y ∧ ∀ x, x ∉ D → IsZero ((SheafOfModules.stalkAb R x).obj Y)
  have : S.IsClosedUnderIsomorphisms := ⟨fun {Y Z} i h =>
    ⟨(IsHolonomicDModule (X := X'.obj)).prop_of_iso i h.1,
      fun x hx => (h.2 x hx).of_iso ((SheafOfModules.stalkAb R x).mapIso i).symm⟩⟩
  have hS : ∀ i, S ((homologyFunctor _ i).obj G.obj) := fun i =>
    ⟨G.property.2 i, fun x hx => isZero_stalkAb_homology_of_mem hG i hx⟩
  have hsh : ∀ (K : DerivedCategory (SheafOfModules.{u} R)) (i : ℤ),
      supportOutside U R K → supportOutside U R (K⟦i⟧) := fun K i hK =>
    haveI := isTriangulated_supportOutside U R
    (supportOutside U R).le_shift i K hK
  have hsingle : ∀ (i : ℤ) Y, (∀ x, x ∉ D → IsZero ((SheafOfModules.stalkAb R x).obj Y)) →
      supportOutside U R ((singleFunctor _ i).obj Y) := fun i Y hY =>
    (supportOutside U R).prop_of_iso
      (((singleFunctors _).shiftIso (-i) i 0 (by omega)).app Y)
      (hsh _ _ (supportOutside_single_of_isZero_stalkAb hY))
  obtain ⟨⟨⟨a, ha⟩, b, hb⟩, -⟩ := G.property
  have : G.obj.IsGE (m : ℤ) := isGE_of_subsingleton_ext (a := a) ε S hS
    (fun i Y hY => (hε _ (hsingle i Y hY.2)).1)
    (fun Y hY i hi => subsingleton_ext_of_supported hD hDn hdim hY.1.1 hY.2 (by omega))
  obtain ⟨L, hL, ι, hι⟩ := exists_lowest_factor G.obj O S hS (m := m) (b := b) ((2 * m : ℕ) : ℤ)
    (fun Y hY i j hj hij => subsingleton_ext_structureModuleOfDim_of_supported hD hDn hdim
      hY.1 hY.2 (by omega))
  obtain ⟨β, eL, hβ⟩ := exists_class_of_map_single (two_mul m).symm (ι ≫ ε)
  have hεr := bijective_comp_shift_map (supportOutside U R) hsh hε ((2 * m : ℕ) : ℤ)
  let ED := (extendByZero hD.isLocallyClosed).obj O
  obtain ⟨g', hg'⟩ := (hεr _ (supportOutside_single_of_isZero_stalkAb fun x hx =>
    isZero_stalkAb_extendByZero hD.isLocallyClosed O fun h => hU.le hx h)).2 g.hom
  obtain ⟨f, hf⟩ := hι ((singleFunctor _ 0).map (restrictToClosed O hD) ≫ g')
  have := isIso_restrictToClosed hD hL.2
  let α : Ext.{u} O L m := Ext.homEquiv.symm (f ≫ eL.hom)
  let αD : Ext.{u} ED L m := (restrictedClass hD.isLocallyClosed α).comp
    (Ext.mk₀ (inv (restrictToClosed L hD))) (add_zero m)
  have hαD : (Ext.mk₀ (restrictToClosed O hD)).comp αD (zero_add m) = α := by
    simp only [αD]
    rw [← Ext.comp_assoc_of_third_deg_zero, ← comp_restrictToClosed_eq hD α,
      Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, IsIso.hom_inv_id, Ext.comp_mk₀_id]
  have hres : (singleFunctor _ 0).map (restrictToClosed O hD) ≫ αD.hom = f ≫ eL.hom := by
    have h := congrArg Ext.hom hαD
    rwa [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp,
      show α.hom = f ≫ eL.hom from Ext.homEquiv.apply_symm_apply _] at h
  have hfac : g' = αD.hom ≫ eL.inv ≫ ι⟦((2 * m : ℕ) : ℤ)⟧' := by
    refine (bijective_map_restrictToClosed_comp hD hU O (hsh _ _ hG)).1 ?_
    refine hf.symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    rw [hres, Category.assoc, Iso.hom_inv_id_assoc]
  refine ⟨L, hL.1, hL.2, α, (Ext.mk₀ (inv (restrictToClosed L hD))).comp β (zero_add m), ?_⟩
  rw [← Ext.comp_assoc_of_second_deg_zero]
  refine Ext.ext ((hβ _ αD).trans (Eq.trans ?_ hg'))
  rw [hfac, Functor.map_comp]
  simp only [Category.assoc]
  rfl

end SatakeTheory

end
