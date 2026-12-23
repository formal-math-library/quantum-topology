import Canon.Lemmas.StatementNotions.EtaleCohomology.Resolution.Existence
import Canon.Lemmas.StatementNotions.EtaleCohomology.ResolutionExt
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.InverseImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.TorsionUnits

/-!
# The cohomology of a chart does not depend on the quotient stack

Charts of the source of a smooth map of quotient stacks are charts of the target. The cohomology of
a chart with values in a constant sheaf is the same on both stacks: it is computed by the torsion
elements of a resolution of the units of the functions on the chart.

## Main definitions

* `WebsterWilliamson.QuotientStack.freeChart`: the map from the free sheaf of a chart to the inverse
  image of the free sheaf of its image.

## Main results

* `WebsterWilliamson.QuotientStack.bijective_restrictExt_constantSheaf`: a criterion.
* `WebsterWilliamson.QuotientStack.bijective_restrictExt_freeChart`
-/

universe w w'

open CategoryTheory Opposite Abelian StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson

theorem PowerTorsion.bijective_map {ℓ m : ℕ} [Fact ℓ.Prime] {A B : Type*} [AddCommGroup A]
    [AddCommGroup B] {φ : A →+ B} (hφ : Function.Bijective φ) :
    Function.Bijective (PowerTorsion.map (ℓ := ℓ) (m := m) le_rfl φ) := by
  refine ⟨fun x y h ↦ ext (hφ.1 ?_), fun y ↦ ?_⟩
  · rw [← val_map_rfl, h, val_map_rfl]
  · obtain ⟨x, hx⟩ := hφ.2 y.val
    exact ⟨mk x (hφ.1 (by rw [map_nsmul, hx, pow_smul_val, map_zero])),
      ext ((val_map_rfl ..).trans hx)⟩

namespace QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {φ : Map S T} (hφ : φ.IsSmooth)

section Free

variable (R : Type) [CommRing R] (p : Chart S F)

/-- The map from the free sheaf of a chart to the inverse image of the free sheaf of its image. -/
def freeChart : Sheaf.freeYoneda (etaleTopology S F) p (ModuleCat.of R R) ⟶
    (inverseImage hφ R).obj
      (Sheaf.freeYoneda (etaleTopology T F) ((chartMap hφ).obj p) (ModuleCat.of R R)) :=
  sectionEquiv.symm (sectionEquiv (𝟙 _) : (Sheaf.freeYoneda (etaleTopology T F)
    ((chartMap hφ).obj p) (ModuleCat.of R R)).obj.obj (op ((chartMap hφ).obj p)))

variable {R p}

theorem sectionEquiv_freeChart_comp {X : Sheaf (etaleTopology T F) (ModuleCat.{0} R)}
    (f : Sheaf.freeYoneda (etaleTopology T F) ((chartMap hφ).obj p) (ModuleCat.of R R) ⟶ X) :
    sectionEquiv (freeChart hφ R p ≫ (inverseImage hφ R).map f) = sectionEquiv f := by
  have h : sectionEquiv (freeChart hφ R p) = sectionEquiv (𝟙 _) := AddEquiv.apply_symm_apply _ _
  rw [sectionEquiv_comp, h]
  exact (sectionEquiv_comp (𝟙 _) f).symm.trans (congrArg sectionEquiv (Category.id_comp f))

theorem bijective_freeChart_comp (X : Sheaf (etaleTopology T F) (ModuleCat.{0} R)) :
    Function.Bijective fun f : Sheaf.freeYoneda (etaleTopology T F) ((chartMap hφ).obj p)
      (ModuleCat.of R R) ⟶ X ↦ freeChart hφ R p ≫ (inverseImage hφ R).map f := by
  rw [← Function.Bijective.of_comp_iff' (sectionEquiv (X := p)).bijective]
  exact (congrArg Function.Bijective (funext (sectionEquiv_freeChart_comp hφ))).mpr
    sectionEquiv.bijective

end Free

variable {Z : Set (SemiInvariant T)} {Z' : Set (SemiInvariant S)} (h : ∀ c ∈ Z, c.pullback φ ∈ Z')
  {ℓ : ℕ} [Fact ℓ.Prime]

/-- The torsion elements on a closed substack of the target are, on the source, those on its
inverse image. -/
theorem isIso_torsionPullback (h' : Z' ⊆ (fun c : SemiInvariant T ↦ c.pullback φ) '' Z)
    (J : FlasqueComplex.{0, 0} k) (n : ℕ) (u : ℤ_[ℓ]ˣ) :
    IsIso (torsionPullback (F := F) hφ h J n u) := by
  have (p : (Chart S F)ᵒᵖ) : IsIso ((torsionPullback (F := F) hφ h J n u).hom.app p) := by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
    let e : ((chartMap hφ).obj p.unop).locusRing Z ≃ₐ[k] p.unop.locusRing Z' :=
      .ofBijective (locusPullback hφ h p.unop)
        ⟨injective_locusPullback h h' _, surjective_locusPullback h _⟩
    have h₁ (x) : J.map n (e.symm : p.unop.locusRing Z' →ₐ[k] _)
        (J.map n (locusPullback hφ h p.unop) x) = x := by
      rw [← J.map_comp]
      exact (congrArg (J.map n · x) e.symm_comp).trans (J.map_id n x)
    have h₂ (x) : J.map n (locusPullback hφ h p.unop)
        (J.map n (e.symm : p.unop.locusRing Z' →ₐ[k] _) x) = x := by
      rw [← J.map_comp]
      exact (congrArg (J.map n · x) e.comp_symm).trans (J.map_id n x)
    exact PowerTorsion.bijective_map (Function.bijective_iff_has_inverse.2 ⟨_, h₁, h₂⟩)
  have : IsIso (torsionPullback (F := F) hφ h J n u).hom := NatIso.isIso_of_isIso_app _
  exact (isIso_iff_of_reflects_iso _ (sheafToPresheaf _ _)).1 this

variable [IsAlgClosed F] [NeZero (ℓ : k)]
  [HasExt.{w} (Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))]
  [HasExt.{w'} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

/-- Let `i : P' ⟶ φ⁻¹ P` be a map such that the maps from `P` are those from `P'`, and let the
torsion sheaves have no higher extensions by `P` and by `P'`. Then the extensions of a constant
sheaf by `P` are those by `P'`. -/
theorem bijective_restrictExt_constantSheaf
    {P : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])}
    {P' : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
    {i : P' ⟶ (inverseImage hφ ℤ_[ℓ]).obj P}
    (hi : ∀ X, Function.Bijective fun f : P ⟶ X ↦ i ≫ (inverseImage hφ ℤ_[ℓ]).map f)
    (hP : ∀ {Z u} {J : FlasqueComplex.{0, 0} k} {m n}
      (x : Ext P (torsionSheaf T F Z J m u) (n + 1)), x = 0)
    (hP' : ∀ {Z u} {J : FlasqueComplex.{0, 0} k} {m n}
      (x : Ext P' (torsionSheaf S F Z J m u) (n + 1)), x = 0)
    (Z : Set (SemiInvariant T)) (b : ℤ) (n : ℕ) :
    Function.Bijective (restrictExt (inverseImage hφ ℤ_[ℓ]) i (constantSheaf F ℓ Z b) n) := by
  obtain ⟨J⟩ := exists_unitsResolution k
  let u := (isUnit_natCard k ℓ).unit ^ (1 - b)
  let Z' := (fun c : SemiInvariant T ↦ c.pullback φ) '' Z
  have hZ : ∀ c ∈ Z, c.pullback φ ∈ Z' := fun c hc ↦ ⟨c, hc, rfl⟩
  have h := (torsionResolution T F Z u J).bijective_restrictExt (i := i) (fun m ↦ hi _)
    (fun m n ↦ hP) (fun m n x ↦ by
      have := isIso_torsionPullback (F := F) hφ hZ subset_rfl J.toFlasqueComplex m u
      exact (bijective_comp_mk₀ _ _ (torsionPullback (F := F) hφ hZ J.toFlasqueComplex m u)).1
        ((hP' _).trans (Ext.zero_comp ..).symm)) n
  exact bijective_restrictExt_of_iso (asIso (cocycleFunction F ℓ Z J b)) h

/-- The cohomology of a chart of the source with values in a constant sheaf is that of the same
chart of the target. -/
theorem bijective_restrictExt_freeChart (p : Chart S F) (Z : Set (SemiInvariant T)) (b : ℤ)
    (n : ℕ) : Function.Bijective (restrictExt (inverseImage hφ ℤ_[ℓ]) (freeChart hφ ℤ_[ℓ] p)
      (constantSheaf F ℓ Z b) n) :=
  bijective_restrictExt_constantSheaf hφ (bijective_freeChart_comp hφ)
    ext_freeYoneda_torsionSheaf_eq_zero ext_freeYoneda_torsionSheaf_eq_zero Z b n

end QuotientStack

end WebsterWilliamson
