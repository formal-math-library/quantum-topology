/-
Extensions are based homotopy classes of based simplicial maps.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Classify.ChartMap
import Canon.Lemmas.TensorCat.GradedExtension.Classify.Cylinder
import Canon.Lemmas.TensorCat.GradedExtension.Classify.CylinderChart
import Canon.Lemmas.TensorCat.GradedExtension.Classify.Uniqueness
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# The classification of extensions by simplicial maps

For a finite group `G`, an extension of `C` has charts over based data, whose maps are based
homotopic; based data are charted by an extension, unique up to equivalence, and a based homotopy
carries charts from one end to the other.  So the extensions up to equivalence are the based
simplicial maps from the nerve of `G` to the nerve of `BrPic(C)` up to based simplicial homotopy.

* `TensorCat.BasedMap C G`, `TensorCat.BasedHomotopic C G`: based maps and based homotopy.
* `TensorCat.GradedExtension.IsChartedBy E φ`: the extension has a chart over the data of `φ`.
* `TensorCat.GradedExtension.exists_quot_equiv_basedMaps`: the bijection.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

open BimodClass

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]

variable (C G) in
/-- Based simplicial maps from the nerve of `G` to the nerve of `BrPic(C)`. -/
abbrev BasedMap : Type (w + 2) :=
  {φ : nerve (Loop G) ⟶ brauerPicardSSet C //
    φ.app (op ⦋0⦌) (ComposableArrows.mk₀ (SingleObj.star (ULift.{w + 2} Gᵐᵒᵖ))) =
      brauerPicardVertex C}

variable (C G) in
/-- Based simplicial homotopy. -/
abbrev BasedHomotopic (φ ψ : BasedMap C G) : Prop :=
  ∃ K : nerve (Loop G) ⊗ Δ[1] ⟶ brauerPicardSSet C, SSet.ι₀ ≫ K = φ.1 ∧ SSet.ι₁ ≫ K = ψ.1 ∧
    (SSet.Subcomplex.ofSimplex (X := nerve (Loop G)) (n := 0)
      (ComposableArrows.mk₀ (SingleObj.star (ULift.{w + 2} Gᵐᵒᵖ)))).ι ▷ Δ[1] ≫ K =
        fst _ _ ≫ (SSet.Subcomplex.ofSimplex (X := nerve (Loop G)) (n := 0)
          (ComposableArrows.mk₀ (SingleObj.star (ULift.{w + 2} Gᵐᵒᵖ)))).ι ≫ φ.1

theorem isBasedAt_ofMap (φ : BasedMap C G) :
    (NerveData.ofMap φ.1).IsBasedAt (SingleObj.star _) := by
  have h := φ.2
  rw [← NerveData.toMap_ofMap φ.1] at h
  exact h

theorem basedHomotopic_of_cylinder {φ ψ : BasedMap C G}
    {D : (brauerPicardClass k C).NerveData (Loop G × Fin 2)}
    (h₀ : D.comap (Prod.sectL _ 0) = NerveData.ofMap φ.1)
    (h₁ : D.comap (Prod.sectL _ 1) = NerveData.ofMap ψ.1)
    (h : (D.comap (Prod.sectR (SingleObj.star _) (Fin 2))).IsConstant) :
    BasedHomotopic C G φ ψ :=
  (NerveData.exists_homotopy_iff_isConstant φ.1 ψ.1 _ φ.2).2
    ⟨D, by rw [h₀]; exact NerveData.toMap_ofMap _, by rw [h₁]; exact NerveData.toMap_ofMap _, h⟩

theorem exists_cylinder_of_basedHomotopic {φ ψ : BasedMap C G} (h : BasedHomotopic C G φ ψ) :
    ∃ D : (brauerPicardClass k C).NerveData (Loop G × Fin 2),
      D.comap (Prod.sectL _ 0) = NerveData.ofMap φ.1 ∧
      D.comap (Prod.sectL _ 1) = NerveData.ofMap ψ.1 ∧
        (D.comap (Prod.sectR (SingleObj.star _) (Fin 2))).IsConstant := by
  obtain ⟨D, h₀, h₁, h₂⟩ := (NerveData.exists_homotopy_iff_isConstant φ.1 ψ.1 _ φ.2).1 h
  exact ⟨D, by rw [← h₀, NerveData.ofMap_toMap], by rw [← h₁, NerveData.ofMap_toMap], h₂⟩

namespace GradedExtension

variable {E E' : GradedExtension C G}

/-- An extension has a chart over the data of a based map. -/
def IsChartedBy (E : GradedExtension C G) (φ : BasedMap C G) : Prop :=
  Nonempty (E.Chart Loop.degree (NerveData.ofMap φ.1))

theorem exists_isChartedBy (E : GradedExtension C G) : ∃ φ, E.IsChartedBy φ := by
  obtain ⟨D, hD, ⟨K⟩⟩ := E.exists_chart (J := Loop G) Loop.degree Loop.degree_comp
  refine ⟨⟨D.toMap, hD _⟩, ?_⟩
  rw [IsChartedBy, NerveData.ofMap_toMap]
  exact ⟨K⟩

theorem IsChartedBy.of_isEquivalent {φ : BasedMap C G} (h : E.IsEquivalent E')
    (hφ : E.IsChartedBy φ) : E'.IsChartedBy φ :=
  hφ.elim fun K => exists_chart_of_isEquivalent h K

theorem IsChartedBy.basedHomotopic {φ ψ : BasedMap C G} (hφ : E.IsChartedBy φ)
    (hψ : E.IsChartedBy ψ) : BasedHomotopic C G φ ψ := by
  obtain ⟨K₀⟩ := hφ
  obtain ⟨K₁⟩ := hψ
  obtain ⟨D, h₀, h₁, hD⟩ := exists_cylinder (isBasedAt_ofMap φ) (isBasedAt_ofMap ψ) K₀ K₁
  exact basedHomotopic_of_cylinder h₀ h₁ hD

theorem IsChartedBy.isEquivalent [Finite G] {φ : BasedMap C G} (hE : E.IsChartedBy φ)
    (hE' : E'.IsChartedBy φ) : E.IsEquivalent E' :=
  hE.elim fun K => hE'.elim fun K' => isEquivalent_of_charts (isBasedAt_ofMap φ) K K'

theorem IsChartedBy.of_basedHomotopic [IsAlgClosed k] [Simple (𝟙_ C.carrier)]
    {φ ψ : BasedMap C G} (h : BasedHomotopic C G φ ψ) (hE : E.IsChartedBy φ) :
    E.IsChartedBy ψ := by
  obtain ⟨D, h₀, h₁, hD⟩ := exists_cylinder_of_basedHomotopic h
  obtain ⟨K⟩ := hE
  rw [← h₀] at K
  obtain ⟨K'⟩ := exists_chart_of_cylinder (fun _ => hD.obj_eq _) K
  exact ⟨h₁ ▸ K'⟩

/-- Extensions up to equivalence are based simplicial maps up to based homotopy: the bijection
sends an extension to each based map over whose data it has a chart. -/
theorem exists_quot_equiv_basedMaps [IsAlgClosed k] [Finite G] (hC : IsFusion k C.carrier) :
    ∃ e : Quot (IsEquivalent (C := C) (G := G)) ≃ Quot (BasedHomotopic C G),
      ∀ E φ, IsChartedBy E φ → e (Quot.mk _ E) = Quot.mk _ φ := by
  have := hC
  have : Simple (𝟙_ C.carrier) := simple_unit_of_isSemisimple k
  choose f hf using fun E : GradedExtension C G => E.exists_isChartedBy
  have hex : ∀ φ : BasedMap C G, ∃ E : GradedExtension C G, E.IsChartedBy φ := fun φ =>
    exists_extension_chart _ (isBasedAt_ofMap φ) hC
  choose g hg using hex
  refine ⟨{
    toFun := Quot.lift (fun E => Quot.mk _ (f E)) fun E E' h =>
      Quot.sound (IsChartedBy.basedHomotopic ((hf E).of_isEquivalent h) (hf E'))
    invFun := Quot.lift (fun φ => Quot.mk _ (g φ)) fun φ ψ h =>
      Quot.sound (((hg φ).of_basedHomotopic h).isEquivalent (hg ψ))
    left_inv := ?_, right_inv := ?_ }, fun E φ h => Quot.sound ((hf E).basedHomotopic h)⟩
  · rintro ⟨E⟩
    exact Quot.sound ((hg (f E)).isEquivalent (hf E))
  · rintro ⟨φ⟩
    exact Quot.sound ((hf (g φ)).basedHomotopic (hg φ))

end GradedExtension

end TensorCat

end
