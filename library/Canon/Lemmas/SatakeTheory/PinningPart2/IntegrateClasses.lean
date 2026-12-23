import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicOperations
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.OpenPiece
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.Stratification
import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateExtension

/-!
# Supported parts of holonomic complexes and de Rham classes with supports

On holonomic complexes the part supported away from an open is universal among all complexes of
modules, whichever way it is obtained. So its classes are classes with supports in the closed
complement: it receives nothing from `M` in a degree when there are no such classes, and a class
of it dies on an open when the class with supports comes from a closed subset missing the open.

## Main results

* `SatakeTheory.supportedPart_universal`
* `SatakeTheory.subsingleton_hom_of_subsingleton_ext`
* `SatakeTheory.pull_map_eq_zero_of_restriction`
-/

noncomputable section

universe w u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedCategory
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsSatake
  ClassicalLanglands.ProperComparison

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) {X : SmoothVariety k} {U : X.obj.left.Opens}
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u} (restrictSheafRing U (differentialOperatorSheaf X.obj)))]

/-- **A supported part among holonomic complexes is one among all complexes of modules.** -/
theorem supportedPart_universal {M G : Hol.{w} X} {ε : G ⟶ M}
    (hG : (P.holPull (openInclusion X U)).kernel G)
    (hε : ∀ K, (P.holPull (openInclusion X U)).kernel K →
      Function.Bijective fun a : K ⟶ G => a ≫ ε) :
    supportOutside U (differentialOperatorSheaf X.obj) G.obj ∧
      ∀ K, supportOutside U (differentialOperatorSheaf X.obj) K →
        Function.Bijective fun a : K ⟶ G.obj => a ≫ ε.hom := by
  obtain ⟨G₀, ε₀, h₀, hs₀, hbij, hbij'⟩ := exists_holonomic_supportedPart P X U M
  obtain ⟨a, ha⟩ := (hbij' G hG).2 ε
  obtain ⟨b, hb⟩ := (hε G₀ h₀).2 ε₀
  dsimp only at ha hb
  let e : G ≅ G₀ :=
    ⟨a, b, (hε G hG).1 (by simp only [Category.assoc, Category.id_comp, hb, ha]),
      (hbij' G₀ h₀).1 (by simp only [Category.assoc, Category.id_comp, hb, ha])⟩
  let eobj := (holonomicComplexes X.obj).ι.mapIso e
  have := isTriangulated_supportOutside U (differentialOperatorSheaf X.obj)
  refine ⟨hs₀.of_iso (((restrictModules U (differentialOperatorSheaf X.obj)).mapDerivedCategory).mapIso
    eobj), fun K hK => ?_⟩
  have := (hbij K hK).comp (eobj.homToEquiv (Z := K)).bijective
  change Function.Bijective fun c : K ⟶ (holonomicComplexes X.obj).ι.obj G => c ≫ ε.hom
  convert this using 1
  funext c
  exact (congrArg (c ≫ ·) (congrArg (fun t : G ⟶ M => t.hom) ha).symm).trans
    (Category.assoc _ _ _).symm

variable {Z : Set X.obj.left} (hZ : IsClosed Z) (hU : (U : Set X.obj.left) = Zᶜ)

section Classes

variable {M₀ : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} {M G : Hol.{w} X} {ε : G ⟶ M}
  (hG : (P.holPull (openInclusion X U)).kernel G)
  (hε : ∀ K, (P.holPull (openInclusion X U)).kernel K →
    Function.Bijective fun a : K ⟶ G => a ≫ ε)

include P hU hG hε in
/-- A part receives nothing from `M₀` when there are no classes with supports of that degree. -/
theorem subsingleton_hom_of_subsingleton_ext
    [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X.obj))]
    {N : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} {m : ℕ}
    (e : M.obj ≅ ((singleFunctor _ 0).obj N)⟦(m : ℤ)⟧)
    [Subsingleton (Ext.{u} ((extendByZero hZ.isLocallyClosed).obj M₀) N m)] :
    Subsingleton ((singleFunctor _ 0).obj M₀ ⟶ G.obj) := by
  obtain ⟨hs, hb⟩ := supportedPart_universal P hG hε
  obtain ⟨Φ, -⟩ := bijective_restrictToClosed_lift hZ hU hs hb (M := M₀)
  exact ((Φ.trans e.homToEquiv).trans Ext.homEquiv.symm).subsingleton

variable {Ω : X.obj.left.Opens}
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u} (restrictSheafRing Ω (differentialOperatorSheaf X.obj)))]

include P hU hG hε in
/-- **A class of the part dies on an open if the class with supports comes from a closed subset
missing it.** -/
theorem pull_map_eq_zero_of_restriction {Z' : Set X.obj.left} (hZ' : IsClosed Z') (hsub : Z' ⊆ Z)
    (hΩ : (Ω : Set X.obj.left) = Z'ᶜ) {A : Hol.{w} X}
    (eA : A.obj ≅ (singleFunctor _ 0).obj M₀)
    {g : (extendByZero hZ.isLocallyClosed).obj M₀ ⟶ (extendByZero hZ'.isLocallyClosed).obj M₀}
    (hg : IsCanonical g) (d : A ⟶ G)
    (h : ∀ xZ : (singleFunctor _ 0).obj ((extendByZero hZ.isLocallyClosed).obj M₀) ⟶ G.obj,
      (singleFunctor _ 0).map (restrictToClosed M₀ hZ) ≫ xZ = eA.inv ≫ d.hom →
        ∃ c, (singleFunctor _ 0).map g ≫ c = xZ ≫ ε.hom) :
    (P.holPull (openInclusion X Ω)).map d = 0 := by
  obtain ⟨hs, hb⟩ := supportedPart_universal P hG hε
  obtain ⟨G', ε', hk', hs', hb', -⟩ := exists_holonomic_supportedPart P X Ω M
  obtain ⟨xZ, hxZ⟩ := (bijective_map_restrictToClosed_comp hZ hU M₀ hs).2 (eA.inv ≫ d.hom)
  obtain ⟨c, hc⟩ := h xZ hxZ
  have hsZ' : supportOutside Ω (differentialOperatorSheaf X.obj)
      ((singleFunctor _ 0).obj ((extendByZero hZ'.isLocallyClosed).obj M₀)) :=
    supportOutside_single_of_isZero_stalkAb fun x hx =>
      isZero_stalkAb_extendByZero _ M₀ fun h => hΩ.le hx h
  obtain ⟨z, hz⟩ := (hb' _ hsZ').2 c
  have hG' : supportOutside U (differentialOperatorSheaf X.obj) G'.obj :=
    supportOutside_mono (R := differentialOperatorSheaf X.obj)
      (fun x hx => hΩ.ge fun h => hU.le hx (hsub h)) hs'
  obtain ⟨κ, hκ⟩ := (hb _ hG').2 ε'.hom
  have hsZ : supportOutside U (differentialOperatorSheaf X.obj)
      ((singleFunctor _ 0).obj ((extendByZero hZ.isLocallyClosed).obj M₀)) :=
    supportOutside_single_of_isZero_stalkAb fun x hx =>
      isZero_stalkAb_extendByZero _ M₀ fun h => hU.le hx h
  have hx : (singleFunctor _ 0).map g ≫ z ≫ κ = xZ := (hb _ hsZ).1 <| by
    dsimp only at hκ hz ⊢
    simp only [Category.assoc, hκ, hz, hc]
  have hd : d.hom = eA.hom ≫ (singleFunctor _ 0).map (restrictToClosed M₀ hZ') ≫ z ≫ κ := by
    dsimp only at hxZ
    rw [← Iso.inv_comp_eq, ← hxZ, ← hx, ← Functor.map_comp_assoc,
      IsCanonical.restrictToClosed_comp hZ hZ' hsub hg]
  let d₁ : A ⟶ G' := ObjectProperty.homMk
    (eA.hom ≫ (singleFunctor _ 0).map (restrictToClosed M₀ hZ') ≫ z)
  let d₂ : G' ⟶ G := ObjectProperty.homMk κ
  have hdd : d₁ ≫ d₂ = d := ObjectProperty.hom_ext _ <| by
    rw [hd]
    exact (Category.assoc _ _ _).trans (congrArg (eA.hom ≫ ·) (Category.assoc _ _ _))
  rw [← hdd, Functor.map_comp, hk'.eq_of_tgt ((P.holPull (openInclusion X Ω)).map d₁) 0, zero_comp]

end Classes

end SatakeTheory

end
