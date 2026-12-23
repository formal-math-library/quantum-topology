import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CutEndomorphism
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CutInstance

/-!
# Restriction to a fibre through the cut class

Let `π : T ⟶ S` go to a curve, be smooth on each part of a finite disjoint open cover, let `s` cut
out the fibre over a point of `S` and have a vector field
with `v s = 1` near each of its zeros. If `K` is holonomic without `s`-torsion and has constant
direct image to `S`, composing with the cut of `K` carries the classes `Extⁿ(O, K)` bijectively to
`Extⁿ⁺¹(O, K ⊗ (O[1/s]/O))`.

## Main results

* `LanglandsSatake.bijective_comp_cut_of_universal`
* `LanglandsSatake.bijective_comp_cut_of_constant_push`
-/

noncomputable section

universe w w' u t

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison LanglandsStatement SheafOfModules Abelian
  DerivedCategory

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] sectionsAlgebra stalkFunctionModule
  ClassicalLanglands.enoughInjectives_differentialOperatorSheaf

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {s : Γ(X.left, ⊤)} {K : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- With a vector field `v s = 1` at its zeros a function is injective on the functions. -/
theorem mono_localisationUnit_structureModule
    (hv : ∀ x : X.left, IsUnit (cutGerm s x) ∨ ∃ (U : X.left.Opens)
      (v : differentialOperatorsOn X U), x ∈ U ∧ IsVectorField v ∧
        v.1 ⟨U, le_rfl⟩ (restrictSections X (le_top : U ≤ ⊤) s) = 1) :
    Mono ((localisationUnit s).app (structureModule X)) := by
  refine mono_localisationUnit s fun x t ht => ?_
  have := Scheme.isDomain_stalk_of_smooth X.hom x
  obtain ⟨a, rfl⟩ := (stalkStructureEquiv X x).surjective t
  rw [← map_smul, LinearEquiv.map_eq_zero_iff, smul_eq_mul, mul_eq_zero] at ht
  rcases ht with h0 | h0
  · rcases hv x with hu | ⟨U, v, hx, hvf, hvs⟩
    · exact absurd h0 hu.ne_zero
    · have h := operatorGerm_smul_cutGerm_smul s hvf hvs hx (stalkOne X x)
      rw [h0, zero_smul, zero_smul, smul_zero, add_zero] at h
      exact absurd ((stalkStructureEquiv X x).injective (a₁ := 1) (a₂ := 0)
        ((one_smul (X.left.presheaf.stalk x) (stalkOne X x)).trans
          (h.symm.trans (map_zero (stalkStructureEquiv X x)).symm))) one_ne_zero
  · rw [h0, map_zero]

variable [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **Restriction to the cut is bijective**, from its two inputs. -/
theorem bijective_comp_cut_of_universal [Mono ((localisationUnit s).app (structureModule X))]
    [Mono ((localisationUnit s).app K)]
    (hv : ∀ x : X.left, IsUnit (cutGerm s x) ∨ ∃ (U : X.left.Opens)
      (v : differentialOperatorsOn X U), x ∈ U ∧ IsVectorField v ∧
        v.1 ⟨U, le_rfl⟩ (restrictSections X (le_top : U ≤ ⊤) s) = 1)
    (hres : ∀ n, Function.Bijective fun x : Ext.{w} (structureModule X) K n =>
      (shortExact_cutSequence s (K := structureModule X)).extClass.comp x (add_comm 1 n))
    (e : Ext.{w} (structureModule X) ((cutTarget s).obj (structureModule X)) 1)
    (heC : Function.Surjective fun f : Ext.{w} ((cutTarget s).obj (structureModule X))
      ((cutTarget s).obj (structureModule X)) 0 => e.comp f (add_zero 1))
    (he : ∀ n, Function.Bijective fun f : Ext.{w} ((cutTarget s).obj (structureModule X))
      ((cutTarget s).obj K) n => e.comp f (add_comm 1 n))
    (n : ℕ) : Function.Bijective fun x : Ext.{w} (structureModule X) K n =>
      x.comp (cut s K) rfl := by
  have := isIso_localisationUnit_localisation s (K := K)
  rw [cut_eq]
  refine bijective_comp_cutClass (localisationUnit s) (shortExact_localisationSequence s)
    (𝟙 (localisation s)) (cutProjection s) (hz := localisationUnit_comp_cutQuotient s)
    (shortExact_cutSequence s) (shortExact_cutSequence s)
    (isZero_localisation_cutTarget s (structureModule X)) hres (fun m => ?_) n
  have h := bijective_cut_comp_of_universal s hv e heC (he m)
  rw [cut_eq] at h
  exact h

section Curve

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w'} k} (I : HolonomicInputs P) {T S : SmoothVariety k}
  [Smooth T.obj.hom] [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf T.obj))]
  [SmoothOfRelativeDimension 1 S.obj.hom] (π : T ⟶ S) (p : point ⟶ S) {U₀ : S.obj.left.Opens}
  (hp₀ : toSchemeHom p ⁻¹ᵁ U₀ = ⊥) (hpcov : ∀ y : point ⟶ S, pointImage y ∉ U₀ → y = p)
  {s : Γ(T.obj.left, ⊤)} (hs : T.obj.left.basicOpen s = toSchemeHom π ⁻¹ᵁ U₀) {ι : Type t}
  [Finite ι] {V : ι → SmoothVariety k} (j : ∀ n, V n ⟶ T)
  [∀ n, IsOpenImmersion (toSchemeHom (j n))]
  (hdisj : Pairwise fun n n' =>
    (toSchemeHom (j n)).opensRange ⊓ (toSchemeHom (j n')).opensRange = ⊥)
  (hcov : ⨆ n, (toSchemeHom (j n)).opensRange = ⊤) (e : ι → ℕ)
  [∀ n, SmoothOfRelativeDimension (e n) (j n ≫ π).hom.left]

include I hp₀ hpcov hs hdisj hcov e in
/-- **Restriction to the fibre through the cut is bijective** for a module with constant direct
image to the curve, whose dimensions may differ on the parts of a finite disjoint open cover. -/
theorem bijective_comp_cut_of_constant_push [(I.operations.pull (toPoint S)).Full]
    [(I.operations.pull (toPoint S)).Faithful] {V₀ : ι → SmoothVariety k} (i : ∀ n, V₀ n ⟶ V n)
    (h : ∀ n, IsPullback (toSchemeHom (i n)) (toSchemeHom (toPoint (V₀ n)))
      (toSchemeHom (j n ≫ π)) (toSchemeHom p))
    (hv : ∀ x : T.obj.left, IsUnit (cutGerm s x) ∨ ∃ (U : T.obj.left.Opens)
      (v : differentialOperatorsOn T.obj U), x ∈ U ∧ IsVectorField v ∧
        v.1 ⟨U, le_rfl⟩ (restrictSections T.obj (le_top : U ≤ ⊤) s) = 1)
    {K : SheafOfModules.{u} (differentialOperatorSheaf T.obj)} (hK : IsHolonomicDModule K)
    [Mono ((localisationUnit s).app K)]
    (hKc : constantObjects I.operations S ((I.operations.push π).obj
      ⟨(singleFunctor _ 0).obj K, holonomicComplexes_single _ hK⟩))
    (m : ℕ) : Function.Bijective fun x : Ext.{w} (structureModule T.obj) K m =>
      x.comp (cut s K) rfl := by
  have := mono_localisationUnit_structureModule hv
  have hO : IsHolonomicDModule (structureModule T.obj) := isHolonomicDModule_structureModule
  have hCO := (isHolonomicDModule_localisation_cutTarget s hO).2
  have hCK := (isHolonomicDModule_localisation_cutTarget s hK).2
  have hU := isZeroOn_basicOpen_of_isZero_localisation s
    (isZero_localisation_cutTarget s (structureModule T.obj))
  have hUK := isZeroOn_basicOpen_of_isZero_localisation s (isZero_localisation_cutTarget s K)
  obtain ⟨c, hc⟩ := exists_universal_cutSequence.{w', w} I π p hp₀ hpcov s hs j hdisj hcov e
  have hres := bijective_cutSequence_extClass_comp.{w', w} I π p hp₀ hpcov s hs j hdisj hcov e i h
    hK hKc
  exact bijective_comp_cut_of_universal hv hres c (hc _ hCO hU 0).2 (hc _ hCK hUK) m

end Curve

end SatakePackage.LanglandsSatake

end
