import Canon.Lemmas.StatementNotions.WebsterWilliamson.FibreCone
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Postnikov
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SplitTriangle

/-!
# Sphere bundles

Let `π : Y ⟶ X` be a closed map whose fibres have the cohomology of a sphere of dimension `d`. If a
cohomology class of `Y` in degree `d` generates that of each fibre, then the derived direct image of
the constant sheaf is the sum of the constant sheaf and of its shift by `-d`.

## Main results

* `StatementNotions.WebsterWilliamson.isIso_biprodDesc_classEquiv`.
-/

universe w u

open CategoryTheory Limits TopologicalSpace Topology Pretriangulated TopCat.Sheaf.Microlocal

noncomputable section

namespace StatementNotions.WebsterWilliamson

section Point

variable {R : Type u} [Ring R] {F : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]

/-- A point of a space splits the unit of the map to the point. -/
theorem isSplitMono_unit_toPoint (x : F) (E : DPlus R (TopCat.of PUnit.{u + 1})) :
    IsSplitMono ((directImageAdjunction R (toPoint F)).unit.app E) := by
  have : IsIso (((directImageAdjunction R (toPoint F)).comp
      (directImageAdjunction R (pointMap x))).unit.app E) :=
    isIso_unit_app_of_leftAdjoint_iso (directImageAdjunction R (𝟙 _)) _
      (inverseImagePlusCompIso (pointMap x) (toPoint F)).symm E
  have : IsIso ((directImageAdjunction R (toPoint F)).unit.app E ≫
      (directImagePlus R (toPoint F)).map ((directImageAdjunction R (pointMap x)).unit.app
        ((inverseImagePlus R (toPoint F)).obj E))) := by
    simpa using this
  exact IsSplitMono.mk' ⟨_ ≫ inv ((directImageAdjunction R (toPoint F)).unit.app E ≫
    (directImagePlus R (toPoint F)).map ((directImageAdjunction R (pointMap x)).unit.app
        ((inverseImagePlus R (toPoint F)).obj E))), by
          rw [← Category.assoc, IsIso.hom_inv_id]⟩

end Point

attribute [local instance] sheafLinear

variable {k : Type u} [CommRing k] {X Y : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

/-- Transposes of multiples. -/
theorem homEquiv_smul (f : X ⟶ Y) {M : DPlus k Y} {N : DPlus k X} (r : k)
    (e : (inverseImagePlus k f).obj M ⟶ N) :
    (directImageAdjunction k f).homEquiv _ _ (r • e) =
      r • (directImageAdjunction k f).homEquiv _ _ e := by
  have h : r • e = (inverseImagePlus k f).map (r • 𝟙 M) ≫ e := by
    rw [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Category.id_comp]
  refine (congrArg _ h).trans (((directImageAdjunction k f).homEquiv_naturality_left _ _).trans ?_)
  exact (Linear.smul_comp _ _ _ _ _ _).trans (congrArg (r • ·) (Category.id_comp _))

/-- A morphism of which all others are multiples splits the triangle of the unit of a fibre. -/
theorem isIso_homEquiv_comp {F : TopCat.{u}} (x : F) {M N C : DPlus k (TopCat.of PUnit.{u + 1})}
    (h : IsUnitCone (toPoint F) M N)
    {a : (directImagePlus k (toPoint F)).obj ((inverseImagePlus k (toPoint F)).obj M) ⟶ C}
    {b : C ⟶ M⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ((directImageAdjunction k (toPoint F)).unit.app M) a b ∈ distTriang _)
    (e : (inverseImagePlus k (toPoint F)).obj N ⟶ (inverseImagePlus k (toPoint F)).obj M)
    (he : ∀ σ, ∃ r : k, σ = r • e) :
    IsIso ((directImageAdjunction k (toPoint F)).homEquiv _ _ e ≫ a) := by
  have := isSplitMono_unit_toPoint x M
  obtain ⟨s, hs⟩ := exists_section_of_isSplitMono hT
  obtain ⟨φ⟩ := IsConeOf.nonempty_iso h ⟨a, b, hT⟩ (Iso.refl _) (Iso.refl _) (by simp)
  obtain ⟨r, hr⟩ := he (((directImageAdjunction k (toPoint F)).homEquiv _ _).symm (φ.hom ≫ s))
  have h₁ : r • (directImageAdjunction k (toPoint F)).homEquiv _ _ e = φ.hom ≫ s := by
    rw [← homEquiv_smul, ← hr, Equiv.apply_symm_apply]
  have h₂ : r • ((directImageAdjunction k (toPoint F)).homEquiv _ _ e ≫ a) = φ.hom := by
    rw [← Linear.smul_comp, h₁, Category.assoc, hs, Category.comp_id]
  refine ⟨r • φ.inv, ?_, ?_⟩
  · rw [Linear.comp_smul, ← Linear.smul_comp, h₂, φ.hom_inv_id]
  · rw [Linear.smul_comp, ← Linear.comp_smul, h₂, φ.inv_hom_id]

/-- **Leray-Hirsch for sphere bundles.** -/
theorem isIso_biprodDesc_of_fibres [T2Space Y] {π : Y ⟶ X} (hπ : IsClosedMap π)
    (hs : Function.Surjective π) (hK : ∀ x, IsCompact (π ⁻¹' {x})) {M N : DPlus k X}
    (hN : ∀ x, IsUnitCone (toPoint (TopCat.of (π ⁻¹' {x})))
      ((inverseImagePlus k (pointMap x)).obj M) ((inverseImagePlus k (pointMap x)).obj N))
    (e : (inverseImagePlus k π).obj N ⟶ (inverseImagePlus k π).obj M)
    (he : ∀ (x : X) (σ : (inverseImagePlus k (fibreIncl π x)).obj ((inverseImagePlus k π).obj N) ⟶
      (inverseImagePlus k (fibreIncl π x)).obj ((inverseImagePlus k π).obj M)),
        ∃ r : k, σ = r • (inverseImagePlus k (fibreIncl π x)).map e) :
    IsIso (biprod.desc ((directImageAdjunction k π).unit.app M)
      ((directImageAdjunction k π).homEquiv N _ e)) := by
  obtain ⟨C, a, b, hT⟩ := distinguished_cocone_triangle ((directImageAdjunction k π).unit.app M)
  suffices IsIso ((directImageAdjunction k π).homEquiv N _ e ≫ a) from
    isIso_biprodDesc_of_isIso_comp hT _
  refine (isIso_iff_pointMap _).2 fun x ↦ ?_
  obtain ⟨y, hy⟩ := hs x
  have := isIso_baseChange_fibre (R := k) hπ x (hK x) ((inverseImagePlus k π).obj M)
  let θ := baseChangeIso k (toPoint_comp_pointMap π x) M
  let e' := (squareIso k (toPoint_comp_pointMap π x) N).hom ≫
    (inverseImagePlus k (fibreIncl π x)).map e ≫ (squareIso k (toPoint_comp_pointMap π x) M).inv
  have h := isIso_homEquiv_comp (F := TopCat.of (π ⁻¹' {x})) ⟨y, hy⟩ (hN x)
    ((congrArg (Triangle.mk · _ _ ∈ distTriang _)
      (map_unit_comp_baseChangeIso k (toPoint_comp_pointMap π x) M)).mp
        (distTriang_of_iso θ.symm ((inverseImagePlus k (pointMap x)).map_distinguished _ hT))) e'
    (exists_eq_smul_of_iso _ _ (he x))
  have h' := map_homEquiv_comp_baseChangeIso k (toPoint_comp_pointMap π x) e
  exact isIso_map_comp _ _ _ θ h' h

attribute [local instance] directImagePlusCommShift

/-- The constant sheaf on a point of a space. -/
def constantPointIso (x : X) :
    (inverseImagePlus k (pointMap x)).obj (constantPlus k X) ≅ pointPlus k :=
  (inverseImagePlusSectionIso (i := pointMap x) (q := toPoint X) rfl).app (pointPlus k)

/-- **Leray-Hirsch for sphere bundles**, in terms of a cohomology class. -/
theorem isIso_biprodDesc_classEquiv [T2Space Y] {π : Y ⟶ X} (hπ : IsClosedMap π)
    (hs : Function.Surjective π) (hK : ∀ x, IsCompact (π ⁻¹' {x})) {d : ℤ}
    (hF : ∀ x, IsUnitCone (toPoint (TopCat.of (π ⁻¹' {x}))) (pointPlus k) ((pointPlus k)⟦-d⟧))
    (h : CohomologyClass k Y d)
    (hh : ∀ (x : X) (σ : CohomologyClass k (TopCat.of (π ⁻¹' {x})) d),
      ∃ r : k, σ = r • pullClass (fibreIncl π x) h) :
    IsIso (biprod.desc ((directImageAdjunction k π).unit.app (constantPlus k X))
      (lower (classEquiv π d h))) := by
  let g : ShiftedHom ((inverseImagePlus k π).obj (constantPlus k X))
    ((inverseImagePlus k π).obj (constantPlus k X)) d :=
      (pullConstantIso π).hom ≫ h ≫ (pullConstantIso π).inv⟦d⟧'
  have := (directImageAdjunction k π).commShift_of_leftAdjoint ℤ
  have key := isIso_biprodDesc_of_fibres hπ hs hK (M := constantPlus k X)
    (N := (constantPlus k X)⟦-d⟧) (fun x ↦ (hF x).of_iso (constantPointIso x).symm
      ((shiftFunctor _ (-d)).mapIso (constantPointIso x).symm ≪≫
        ((inverseImagePlus k (pointMap x)).commShiftIso (-d)).symm.app _))
    (((inverseImagePlus k π).commShiftIso (-d)).hom.app _ ≫ lower g) fun x ↦
      exists_eq_smul_map (inverseImagePlus k π) (inverseImagePlus k (fibreIncl π x))
        (pullConstantIso π) (pullConstantIso (fibreIncl π x)) h (hh x)
  rw [homEquiv_lower] at key
  exact key

end StatementNotions.WebsterWilliamson
