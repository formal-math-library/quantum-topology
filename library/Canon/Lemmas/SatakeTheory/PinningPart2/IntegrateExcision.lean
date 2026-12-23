import Canon.Lemmas.LanglandsSatake.Convolution.ExtAction
import Canon.Lemmas.SatakeTheory.PinningPart2.Fibre.Excision
import Canon.Lemmas.SatakeTheory.PinningPart2.Fibre.SupportComparison
import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateExtension
import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateShifted
import Canon.Lemmas.SatakeTheory.PinningPart2.SurjInduction.OrbitLineRestrict

/-!
# Classes of supported modules on an open piece

Precomposition with restriction to a closed `Z` is bijective on the classes into a module supported
on `Z`. For an open immersion `j` whose image is closed and contains `Z`, restriction along `j` is
bijective on these classes, and composites with the restriction of a class to `Z` give every class
upstairs only if they do on the piece.

## Main results

* `SatakeTheory.bijective_restrictToClosed_comp`
* `SatakeTheory.bijective_mapExtAddHom_restrictDModules_of_isClosed_range`
* `SatakeTheory.exists_addEquiv_restrictDModules_surjective_comp`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TopologicalSpace

namespace SatakeTheory

open LanglandsStatement LanglandsStatement.Strata LanglandsSatake DerivedCategory ClassicalLanglands

attribute [local instance] SheafOfModules.hasExt

section Sheaves

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {Z : Set X}
  (hZ : IsClosed Z) {M : SheafOfModules.{u} R}

/-- **Restriction to a closed subset is bijective on classes into a module supported on it.** -/
theorem bijective_restrictToClosed_comp
    (hM : ∀ x, x ∉ Z → IsZero ((SheafOfModules.stalkAb R x).obj M)) (A : SheafOfModules.{u} R)
    (n : ℕ) :
    Function.Bijective fun a : Ext.{u} ((extendByZero hZ.isLocallyClosed).obj A) M n =>
      (Ext.mk₀ (restrictToClosed A hZ)).comp a (zero_add n) := by
  let U : Opens X := ⟨Zᶜ, hZ.isOpen_compl⟩
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u} R) := HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u} (restrictSheafRing U R)) :=
    HasDerivedCategory.standard _
  have := isTriangulated_supportOutside U R
  have hK : supportOutside U R (((singleFunctor _ 0).obj M)⟦(n : ℤ)⟧) :=
    (supportOutside U R).le_shift (n : ℤ) _
      (supportOutside_single_of_isZero_stalkAb fun x hx => hM x hx)
  have h := (bijective_map_restrictToClosed_comp hZ (U := U) rfl A hK).comp
    (Ext.homEquiv (C := SheafOfModules.{u} R)).bijective
  refine (Function.Bijective.of_comp_iff' (f := Ext.homEquiv) (Ext.homEquiv.bijective) _).1 ?_
  convert h using 1
  funext a
  simp only [Function.comp_apply]
  change ((Ext.mk₀ _).comp a _).hom = _
  rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp]

end Sheaves

open AlgebraicGeometry DerivedGeometry

variable {k : Type u} [Field k] {Y V : Over (Spec (CommRingCat.of k))} (j : V ⟶ Y)
  [IsOpenImmersion j.left]

/-- Restriction to the open piece inverts restriction to its closed image. -/
theorem isIso_restrictDModules_map_restrictToClosed {Z : Set Y.left} (hZ : IsClosed Z)
    (hj : Set.range j.left ⊆ Z) (A : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    IsIso ((restrictDModules j).map (restrictToClosed A hZ)) :=
  SheafOfModules.isIso_of_stalkAb _ fun v => isIso_stalkAb_restrictDModules_map j _ <| by
    have h := restrictToClosed_stalk (M := A) hZ (hj ⟨v, rfl⟩)
    have : IsIso ((SheafOfModules.stalkAb _ (j.left v)).map (restrictToClosed A hZ) ≫
        (stalkExtendByZeroIso hZ.isLocallyClosed A (hj ⟨v, rfl⟩)).hom) := h ▸ IsIso.id _
    exact IsIso.of_isIso_comp_right _ (stalkExtendByZeroIso hZ.isLocallyClosed A (hj ⟨v, rfl⟩)).hom

/-- **Restriction to an open piece with closed image is bijective on the classes into a module
supported on it.** -/
theorem bijective_mapExtAddHom_restrictDModules_of_isClosed_range
    (hj : IsClosed (Set.range j.left)) {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (hM : ∀ y, y ∉ Set.range j.left → IsZero ((SheafOfModules.stalkAb _ y).obj M))
    (A : SheafOfModules.{u} (differentialOperatorSheaf Y)) (p : ℕ) :
    Function.Bijective ((restrictDModules j).mapExtAddHom A M p) := by
  let R := restrictDModules j
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf Y)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf V)
  have := isIso_restrictDModules_map_restrictToClosed j hj subset_rfl A
  have h₁ := bijective_restrictToClosed_comp hj hM A p
  refine (Function.Bijective.of_comp_iff _ h₁).1 ?_
  have h₂ := bijective_mapExtAddHom_restrictDModules j
    ((extendByZero hj.isLocallyClosed).obj A)
    (fun y hy => isZero_stalkAb_extendByZero _ A fun h => hy h) M p
  have h₃ : Function.Bijective fun b : Ext.{u} (R.obj ((extendByZero hj.isLocallyClosed).obj A))
      (R.obj M) p => (Ext.mk₀ (R.map (restrictToClosed A hj))).comp b (zero_add p) :=
    Function.bijective_iff_has_inverse.2
      ⟨fun b => (Ext.mk₀ (inv (R.map (restrictToClosed A hj)))).comp b (zero_add p),
        fun b => by simp, fun b => by simp⟩
  convert h₃.comp h₂ using 1
  funext a
  exact (Ext.mapExactFunctor_comp R (Ext.mk₀ _) a (zero_add p)).trans
    (congrArg (fun z => Ext.comp z _ (zero_add p)) (Ext.mapExactFunctor_mk₀ R _))

/-- **Classes of a supported module on an open piece with closed image.** Restriction is
bijective on them, and if composites with the restriction of a class to `Z` give every class
upstairs, so they do on the piece, whatever isomorphisms identify the restricted ends. -/
theorem exists_addEquiv_restrictDModules_surjective_comp (hj : IsClosed (Set.range j.left))
    {Z : Set Y.left} (hZ : IsClosed Z) (hZj : Z ⊆ Set.range j.left) {Z' : Set V.left}
    (hZ' : IsClosed Z') (hZZ' : Z' = j.left ⁻¹' Z)
    {A B M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (hM : ∀ y, y ∉ Z → IsZero ((SheafOfModules.stalkAb _ y).obj M))
    {A' B' : SheafOfModules.{u} (differentialOperatorSheaf V)}
    (eA : (restrictDModules j).obj A ≅ A') (eB : (restrictDModules j).obj B ≅ B') (p : ℕ) :
    ∃ Ψ : Ext.{u} A M p ≃+ Ext.{u} A' ((restrictDModules j).obj M) p,
      ∀ (v : Ext.{u} A M p) (q r : ℕ) (h : p + q = r),
        (Function.Surjective fun b : Ext.{u} ((extendByZero hZ.isLocallyClosed).obj M) B q =>
          (restrictedClass hZ.isLocallyClosed v).comp b h) →
        Function.Surjective fun b : Ext.{u} ((extendByZero hZ'.isLocallyClosed).obj
            ((restrictDModules j).obj M)) B' q =>
          (restrictedClass hZ'.isLocallyClosed (Ψ v)).comp b h := by
  refine ⟨(AddEquiv.ofBijective _ (bijective_mapExtAddHom_restrictDModules_of_isClosed_range j hj
      (fun y hy => hM y fun h => hy (hZj h)) A p)).trans
      { toFun := fun a => (Ext.mk₀ eA.inv).comp a (zero_add p)
        invFun := fun a => (Ext.mk₀ eA.hom).comp a (zero_add p)
        left_inv := fun a => by simp
        right_inv := fun a => by simp
        map_add' := fun a b => Ext.comp_add _ a b _ },
    fun v q r h => ?_⟩
  subst hZZ'
  exact surjective_restrictedClass_comp_restrict j hZ.isLocallyClosed hZj eA eB v h

end SatakeTheory

end
