import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CutFibre
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.LocalisationExtension
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightDescent

/-!
# Classes where a function is invertible

On an open subscheme whose image is where a function `s` is invertible, the classes of a
quasi-coherent module are restrictions of classes with values in its localisation, and so of
classes of the module when the cut has none in that degree: for the inverse image of a module of
one parity along the projection from a product with the line, every class of that parity off a
fibre is pulled back.

## Main results

* `LanglandsSatake.exists_mapExactFunctor_eq_of_local`: classes of local objects.
* `LanglandsSatake.surjective_mapExactFunctor_restrictDModules`: classes where `s` is invertible.
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  DerivedCategory ClassicalLanglands LanglandsStatement

namespace SatakePackage.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard sectionsAlgebra

section Retraction

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C}

/-- A left adjoint with invertible counit reaches every map into the image of a retract of its
image in the source. -/
theorem exists_map_eq_of_retraction (adj : F ⊣ G) [IsIso adj.counit] {A B : C}
    {r : G.obj (F.obj B) ⟶ B} (hr : adj.unit.app B ≫ r = 𝟙 B) (y : F.obj A ⟶ F.obj B) :
    ∃ f : A ⟶ B, F.map f = y := by
  have hc : IsIso (adj.counit.app (F.obj B)) := NatIso.isIso_app_of_isIso adj.counit (F.obj B)
  have he : F.map (adj.unit.app B) = inv (adj.counit.app (F.obj B)) :=
    (IsIso.eq_inv_of_inv_hom_id (adj.left_triangle_components B))
  have hr' : F.map r = adj.counit.app (F.obj B) := by
    have h := congrArg F.map hr
    simp only [Functor.map_comp, he, IsIso.inv_comp_eq] at h
    rw [h]
    simp
  refine ⟨adj.unit.app A ≫ G.map y ≫ r, ?_⟩
  rw [F.map_comp, F.map_comp, hr', ← Functor.comp_map, adj.counit.naturality, Functor.id_map]
  exact adj.left_triangle_components_assoc A y

end Retraction

section Local

variable {X Y : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}

/-- **Classes of an object receiving nothing from the complexes killed by a restriction are all
restrictions.** -/
theorem exists_mapExactFunctor_eq_of_local (F : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {J : DerivedCategory (SheafOfModules.{u} S) ⥤ DerivedCategory (SheafOfModules.{u} R)}
    (adj : F.mapDerivedCategory ⊣ J) [IsIso adj.counit] {O K : SheafOfModules.{u} R} {n : ℕ}
    (hK : ∀ C, IsZero (F.mapDerivedCategory.obj C) →
      ∀ f : C ⟶ ((singleFunctor _ 0).obj K)⟦(n : ℤ)⟧, f = 0)
    (y : Ext (F.obj O) (F.obj K) n) : ∃ x : Ext O K n, x.mapExactFunctor F = y := by
  obtain ⟨r, hr⟩ := exists_unit_app_comp_eq_id F adj hK
  let e := F.mapDerivedCategorySingleFunctor 0
  let B : DerivedCategory (SheafOfModules.{u} R) := ((singleFunctor _ 0).obj K)⟦(n : ℤ)⟧
  let y₀ : F.mapDerivedCategory.obj ((singleFunctor _ 0).obj O) ⟶ F.mapDerivedCategory.obj B :=
    e.hom.app O ≫ y.hom ≫ (e.inv.app K)⟦(n : ℤ)⟧' ≫
      (F.mapDerivedCategory.commShiftIso (n : ℤ)).inv.app _
  obtain ⟨f, hf⟩ := exists_map_eq_of_retraction adj hr y₀
  refine ⟨Ext.homEquiv.symm f, Ext.ext ?_⟩
  rw [Ext.mapExactFunctor_hom, ShiftedHom.map]
  have hh : (Ext.homEquiv.symm f : Ext O K n).hom = f := Ext.homEquiv.apply_symm_apply f
  rw [hh, hf]
  simp [y₀, e, B, ← Functor.map_comp]

end Local

variable {k : Type u} [Field k] [CharZero k] {V Z : Over (Spec (CommRingCat.of k))} (ι : V ⟶ Z)
  [IsOpenImmersion ι.left] [Smooth V.hom] [Smooth Z.hom] (s : Γ(Z.left, ⊤))
  (hι : ι.left.opensRange = Z.left.basicOpen s)

include hι

/-- **Classes where `s` is invertible are restrictions**, in the degrees where the cut has none. -/
theorem surjective_mapExactFunctor_restrictDModules
    {O K : SheafOfModules.{u} (differentialOperatorSheaf Z)} (hK : isQuasicoherentDModule Z K)
    [Mono ((localisationUnit s).app K)] {n : ℕ}
    (hcut : Subsingleton (Ext O ((cutTarget s).obj K) n)) :
    Function.Surjective fun x : Ext O K n => x.mapExactFunctor (restrictDModules ι) := by
  have := isIso_extendFromOpenUnit_localisation s hK
  intro y
  let F := restrictDModules ι
  let η := (localisationUnit s).app K
  have hS := shortExact_cutSequence (K := K) s
  have hiso : IsIso (F.map η) := by
    have hF := hS.map_of_exact F
    have hz : IsZero (F.obj ((cutTarget s).obj K)) :=
      (isZero_restrictDModules_iff ι _).2 fun W hW t =>
        ((isZeroOn_basicOpen_of_isZero_localisation s (isZero_localisation_cutTarget s K))
          W (hι ▸ hW)).elim t 0
    exact hF.isIso_f_iff.2 hz
  obtain ⟨x', hx'⟩ := exists_mapExactFunctor_eq_of_local F
    (restrictDModulesDirectImageAdjunction ι)
    (fun C hC f => eq_zero_of_supportOutside_of_isIso_unit
      (structureToDifferentialOperatorSheaf Z) _ (fun W hW => isAffineOpen_basicOpen_inf s hW)
      (isQuasicoherentDModule_localisation s hK)
      (supportOutside_of_isZero_restrictDModules ι hι hC) _ f)
    (y.comp (Ext.mk₀ (F.map η)) (add_zero n))
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₂ O hS x' (Subsingleton.elim _ _)
  refine ⟨x, ?_⟩
  have h := congrArg (fun z => z.comp (Ext.mk₀ (inv (F.map η))) (add_zero n)) hx'
  rw [← hx, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀] at h
  simpa [Ext.comp_assoc_of_second_deg_zero, η] using h

end SatakePackage.LanglandsSatake

end
