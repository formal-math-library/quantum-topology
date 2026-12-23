/-
Injective models of inverse images and of objects under them.
-/
import Canon.Lemmas.MicrolocalSheaf.Derived.StalkGerm
import Canon.Lemmas.MicrolocalSheaf.Estimates.ModelSpace

/-!
# Injective models of inverse images

For a map `c` from the inverse image of a complex `A` along `g` to a bounded below complex `K`
there are a bounded below complex of injectives `B` quasi-isomorphic to `K` and the map from `A`
to the push-forward of `B` adjoint to the composite. It is bijective on germs where `c` is
invertible on stalks.

## Main results

* `MicrolocalSheaf.exists_pullbackModel`.
* `TopCat.Sheaf.Microlocal.germBijective_of_isIso_stalk`.
-/

universe w u

open CategoryTheory Limits TopologicalSpace
open TopCat.SheafComplex TopCat.CohomologicalSystem TopCat.Sheaf.Microlocal

noncomputable section

namespace TopCat.Sheaf.Microlocal

variable {R : Type u} [Ring R] {X Y : TopCat.{u}} {g : X ⟶ Y}
  {A : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) Y) ℤ}
  {K B : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ}
  {u : A ⟶ ((pushforward (ModuleCat.{u} R) g).mapHomologicalComplex _).obj B}

/-- If the adjunct of `u` is a map invertible on the stalks at `x` followed by a quasi-isomorphism,
`u` is bijective on germs at `x`. -/
theorem germBijective_of_isIso_stalk (hflA : ∀ i, (A.X i).IsFlasque) {n₀ : ℤ}
    (hbA : ∀ i < n₀, IsZero (A.X i)) (hflB : ∀ i, (B.X i).IsFlasque) {m₀ : ℤ}
    (hbB : ∀ i < m₀, IsZero (B.X i))
    {c : ((pullback (ModuleCat.{u} R) g).mapHomologicalComplex _).obj A ⟶ K} {ψ : K ⟶ B}
    [QuasiIso ψ]
    (hu : ((pullbackPushforwardAdjunction (ModuleCat.{u} R) g).mapComplexes.homEquiv A B).symm u =
      c ≫ ψ)
    {x : X} (hx : ∀ j, IsIso ((moduleStalk R x).map (c.f j))) (i : ℤ) :
    (sectionsComparison u hflA hbA hflB hbB).GermInjective {x} i {g x} ∧
      (sectionsComparison u hflA hbA hflB hbB).GermSurjective {x} i {g x} := by
  rw [← quasiIsoAt_stalkComparison_iff hflA hbA hflB hbB,
    quasiIsoAt_stalkComparison_adjunct_iff, hu, Functor.map_comp]
  have : ∀ j, IsIso ((((moduleStalk R x).mapHomologicalComplex (ComplexShape.up ℤ)).map c).f j) :=
    hx
  have : IsIso (((moduleStalk R x).mapHomologicalComplex (ComplexShape.up ℤ)).map c) :=
    HomologicalComplex.Hom.isIso_of_components _
  rw [quasiIsoAt_iff_comp_left]
  exact (quasiIsoAt_iff_stalk ψ i).1 inferInstance x

end TopCat.Sheaf.Microlocal

namespace MicrolocalSheaf

variable {k : Type u} [Ring k] {X Y : TopCat.{u}}
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

/-- A map from an inverse image to a bounded below complex, continued to a complex of injectives
and transposed. -/
theorem exists_pullbackModel (g : X ⟶ Y)
    {A : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) Y) ℤ}
    {K : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) X) ℤ} {n₀ : ℤ}
    (hK : ∀ i < n₀, IsZero (K.X i))
    (c : ((TopCat.Sheaf.pullback (ModuleCat.{u} k) g).mapHomologicalComplex _).obj A ⟶ K) :
    ∃ (B : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) X) ℤ) (m : ℤ) (ψ : K ⟶ B)
      (u : A ⟶ ((TopCat.Sheaf.pushforward (ModuleCat.{u} k) g).mapHomologicalComplex _).obj B),
      (∀ i < m, IsZero (B.X i)) ∧ (∀ i, Injective (B.X i)) ∧ B.IsKInjective ∧ QuasiIso ψ ∧
        ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k)
          g).mapComplexes.homEquiv A B).symm u = c ≫ ψ := by
  have : CochainComplex.IsStrictlyGE K n₀ := (CochainComplex.isStrictlyGE_iff K n₀).2 hK
  obtain ⟨B, m, hm, hinj, hKB, ⟨e⟩⟩ := exists_injective_complex (k := k)
    (⟨DerivedCategory.Q.obj K, n₀, (inferInstance : (DerivedCategory.Q.obj K).IsGE n₀)⟩ :
      DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{u} k) X))
  obtain ⟨ψ₀, hψ₀⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient _ _).obj K) B).surjective
      ((DerivedCategory.quotientCompQhIso _).hom.app K ≫ e.inv ≫
        (DerivedCategory.quotientCompQhIso _).inv.app B)
  obtain ⟨ψ, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective ψ₀
  have hψ : QuasiIso ψ := by
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
    have h : IsIso ((HomotopyCategory.quotient _ _ ⋙ DerivedCategory.Qh).map ψ) := by
      rw [Functor.comp_map, hψ₀]
      infer_instance
    exact (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso _) ψ).1 h
  exact ⟨B, m, ψ, ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k)
    g).mapComplexes.homEquiv A B) (c ≫ ψ), hm, hinj, hKB, hψ, Equiv.symm_apply_apply _ _⟩

end MicrolocalSheaf
