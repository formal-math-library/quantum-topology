import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.IntegrateCells
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SupportedDeRhamBound
import Canon.Lemmas.SatakeTheory.PinningPart2.CupFaithfulLift

/-!
# Classes of one codimension factor through holonomic modules

Let `D` be closed of dimension at most `e` in the part of dimension `n` of a smooth proper variety,
`e + m = n`. Then every class in `Ext^{2m}((O_n)_D, O_n)` is the restriction to `D` of a class of
degree `m` of a holonomic module `L` on `D` followed by a class of degree `m` of `L`: the part of
`O_n` supported on `D` lives in degrees `≥ m`, `L` is its cohomology in degree `m`, and the higher
cohomology has no de Rham cohomology in the degrees that occur.

## Main results

* `SatakeTheory.exists_restrictedClass_comp_eq`
-/

noncomputable section

universe w w' u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
  DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
  LanglandsStatement.Strata SatakePackage.LanglandsStatement.Strata LanglandsSatake
  SatakePackage.LanglandsSatake DerivedCategory

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

attribute [local instance] SheafOfModules.hasExt

section General

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)]

/-- Classes of degree `2 m` of the restriction of `O` to a closed `D` factor through a module on `D`
when the part `G` of `O` supported there lives in the degrees `≥ m` and its higher cohomology has no
extensions by `O` in the degrees that occur. -/
private theorem exists_restrictedClass_comp_eq_of_supported {D : Set X} (hD : IsClosed D)
    {U : Opens X} (hU : (U : Set X) = Dᶜ)
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing U R))]
    {O : SheafOfModules.{u} R} (S : ObjectProperty (SheafOfModules.{u} R))
    [S.IsClosedUnderIsomorphisms]
    (hSD : ∀ Y, S Y → ∀ x, x ∉ D → IsZero ((SheafOfModules.stalkAb R x).obj Y))
    {G : DerivedCategory (SheafOfModules.{u} R)} (hb : ∃ a b : ℤ, G.IsGE a ∧ G.IsLE b)
    (hG : supportOutside U R G) (hS : ∀ i, S ((homologyFunctor _ i).obj G))
    {ε : G ⟶ (singleFunctor _ 0).obj O}
    (hε : ∀ K, supportOutside U R K → Function.Bijective fun a : K ⟶ G => a ≫ ε) {m : ℕ}
    (hlow : ∀ Y, S Y → ∀ i : ℕ, i < m → Subsingleton (Ext.{u} Y O i))
    (hhigh : ∀ Y, S Y → ∀ i : ℕ, i < m → Subsingleton (Ext.{u} O Y i))
    (g : Ext.{u} ((extendByZero hD.isLocallyClosed).obj O) O (2 * m)) :
    ∃ L, S L ∧ ∃ (α : Ext.{u} O L m) (β : Ext.{u} ((extendByZero hD.isLocallyClosed).obj L) O m),
      (restrictedClass hD.isLocallyClosed α).comp β (two_mul m).symm = g := by
  have hsh : ∀ (K : DerivedCategory (SheafOfModules.{u} R)) (i : ℤ),
      supportOutside U R K → supportOutside U R (K⟦i⟧) := fun K i hK =>
    haveI := isTriangulated_supportOutside U R
    (supportOutside U R).le_shift i K hK
  have hsingle : ∀ (i : ℤ) Y, (∀ x, x ∉ D → IsZero ((SheafOfModules.stalkAb R x).obj Y)) →
      supportOutside U R ((singleFunctor _ i).obj Y) := fun i Y hY =>
    (supportOutside U R).prop_of_iso
      (((singleFunctors _).shiftIso (-i) i 0 (by omega)).app Y)
      (hsh _ _ (supportOutside_single_of_isZero_stalkAb fun x hx => hY x (hU.le hx)))
  obtain ⟨a, b, ha, hb⟩ := hb
  have : G.IsGE (m : ℤ) := isGE_of_subsingleton_ext (a := a) ε S hS
    (fun i Y hY => (hε _ (hsingle i Y (hSD Y hY))).1) (fun Y hY i hi => hlow Y hY i (by omega))
  obtain ⟨L, hL, ι, hι⟩ := exists_lowest_factor G O S hS (m := m) (b := b) ((2 * m : ℕ) : ℤ)
    (fun Y hY i j hj hij => hhigh Y hY i (by omega))
  obtain ⟨β, eL, hβ⟩ := exists_class_of_map_single (two_mul m).symm (ι ≫ ε)
  have hεr := bijective_comp_shift_map (supportOutside U R) hsh hε ((2 * m : ℕ) : ℤ)
  let ED := (extendByZero hD.isLocallyClosed).obj O
  obtain ⟨g', hg'⟩ := (hεr _ (supportOutside_single_of_isZero_stalkAb fun x hx =>
    isZero_stalkAb_extendByZero hD.isLocallyClosed O fun h => hU.le hx h)).2 g.hom
  obtain ⟨f, hf⟩ := hι ((singleFunctor _ 0).map (restrictToClosed O hD) ≫ g')
  have := isIso_restrictToClosed hD (hSD L hL)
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
  refine ⟨L, hL, α, (Ext.mk₀ (inv (restrictToClosed L hD))).comp β (zero_add m), ?_⟩
  rw [← Ext.comp_assoc_of_second_deg_zero]
  refine Ext.ext ((hβ _ αD).trans (Eq.trans ?_ hg'))
  rw [hfac, Functor.map_comp]
  simp only [Category.assoc]

end General

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [IsProper X.hom]

/-- A holonomic module has a part supported away from an open, with holonomic cohomology. -/
private theorem exists_holonomicPart_outside
    [inst : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    (U : X.left.Opens)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing U (differentialOperatorSheaf X)))]
    {O : SheafOfModules.{u} (differentialOperatorSheaf X)} (hO : IsHolonomicDModule O) :
    ∃ (G : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))
      (ε : G ⟶ (singleFunctor _ 0).obj O), (∃ a b : ℤ, G.IsGE a ∧ G.IsLE b) ∧
      (∀ i, IsHolonomicDModule ((homologyFunctor _ i).obj G)) ∧
      supportOutside U (differentialOperatorSheaf X) G ∧
      ∀ K, supportOutside U (differentialOperatorSheaf X) K →
        Function.Bijective fun a : K ⟶ G => a ≫ ε := by
  obtain ⟨X', rfl⟩ : ∃ X' : SmoothVariety k, X'.obj = X :=
    ⟨⟨X, ‹_›, inferInstance, inferInstance⟩, rfl⟩
  obtain ⟨G, ε, -, hG, hε, -⟩ := exists_holonomic_supportedPart (holonomicPreservation) X' U
    (⟨(singleFunctor _ 0).obj O, ProperComparison.holonomicComplexes_single _ hO⟩ : Hol X')
  obtain ⟨⟨⟨a, ha⟩, b, hb⟩, hhol⟩ := G.property
  exact ⟨G.obj, ε.hom, ⟨a, b, ha, hb⟩, hhol, hG, hε⟩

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
  let _ := fun Y : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  let U : X.left.Opens := ⟨Dᶜ, hD.isOpen_compl⟩
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing U (differentialOperatorSheaf X))) :=
    HasDerivedCategory.standard _
  have := compactSpace_of_quasiCompact X
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : AlgebraicGeometry.IsNoetherian X.left := {}
  obtain ⟨G, ε, hb, hhol, hG, hε⟩ :=
    exists_holonomicPart_outside U (isHolonomicDModule_structureModuleOfDim (X := X) n)
  let S : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf X)) := fun Y =>
    IsHolonomicDModule Y ∧
      ∀ x, x ∉ D → IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).obj Y)
  have : S.IsClosedUnderIsomorphisms := ⟨fun {Y Z} i h =>
    ⟨(IsHolonomicDModule (X := X)).prop_of_iso i h.1,
      fun x hx => (h.2 x hx).of_iso
        ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).mapIso i).symm⟩⟩
  obtain ⟨L, hL, h⟩ := exists_restrictedClass_comp_eq_of_supported hD (U := U) rfl S
    (fun Y hY => hY.2) hb hG
    (fun i => ⟨hhol i, fun x hx => isZero_stalkAb_homology_of_mem hG i hx⟩) hε
    (fun Y hY i hi => subsingleton_ext_of_supported hD hDn hdim hY.1.1 hY.2 (by omega))
    (fun Y hY i hi => subsingleton_ext_structureModuleOfDim_of_supported hD hDn hdim
      hY.1 hY.2 (by omega)) g
  exact ⟨L, hL.1, hL.2, h⟩

end SatakePackage.SatakeTheory

end
