import Canon.Lemmas.MainEquivalence.Torsors.MovedFrames
import Canon.Lemmas.MainEquivalence.VacuumCharacter.PointCharts

/-!
# The coordinate of a chart as a parameter

A coordinate at a point off the first of two charts of a curve is a function on the second chart
that expands to the variable at the point and has no other zeros.

## Main results

* `SatakeTheory.MainEquivalence.IsChartCoordinate.exists_germ_eq`: the function on the second chart.
* `SatakeTheory.MainEquivalence.IsChartCoordinate.exists_pointParameter`: the parameter.
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet ClassicalLanglands CurveField TopologicalSpace
open ClassicalLanglands.CurveBridge
open ClassicalLanglands.Picard (TwoChartCover)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t) {C : TwoChartCover X.hom}
  {τ : C.toTwoChartCurve.Aˣ}

include ht

/-- **The coordinate is a function on the second chart** whose germ is the uniformiser. It has no
other zeros. -/
theorem IsChartCoordinate.exists_germ_eq (hτ : IsChartCoordinate C t τ) :
    ∃ (hx : ratPointImage x ∈ C.U₁) (a : C.toTwoChartCurve.A₁), C.toTwoChartCurve.i₁ a = τ ∧
      X.left.presheaf.germ C.U₁ _ hx a = t ∧
        ∀ y ∈ C.U₁, y ∈ X.left.basicOpen a ↔ y ≠ ratPointImage x := by
  have := isIntegral X.hom
  have := C.nonempty_inf
  have hx : ratPointImage x ∈ C.U₁ :=
    (Opens.mem_sup.1 (C.sup_eq_top.ge (Opens.mem_top _))).resolve_left hτ.notMem
  have : Nonempty C.U₁ := ⟨⟨_, hx⟩⟩
  obtain ⟨a, ha⟩ := hτ.exists_eq ht
  have hK : (show FunctionField X from X.left.germToFunctionField C.U₁ a) =
      FunctionField.ofGerm t := by
    refine Eq.trans (Eq.symm ?_) hτ.eq_ofGerm
    rw [← ha]
    refine (congrArg (X.left.germToFunctionField (C.U₀ ⊓ C.U₁))
      (one_smul k (_ : C.toTwoChartCurve.A))).trans ?_
    exact X.left.presheaf.germ_res_apply (homOfLE inf_le_right) _ _ a
  have h₀ : X.left.germToFunctionField C.U₁ a ≠ 0 := fun h => by
    have h' : FunctionField.ofGerm t = (0 : FunctionField X) := hK.symm.trans h
    simpa [h'] using FunctionField.ord_ofGerm ht
  refine ⟨hx, a, ha, IsFractionRing.injective _ X.left.functionField
    ((TopCat.Presheaf.germ_stalkSpecializes_apply X.left.presheaf hx
      (genericPoint_specializes (ratPointImage x)) a).trans hK), fun y hy => ⟨?_, fun h => ?_⟩⟩
  · rintro h rfl
    have h' := ((mem_basicOpen_iff_ord X.hom a ⟨_, isClosed_singleton_ratPointImage x⟩ hx).1 h).2
    have := (congrArg (ord (FunctionField.place x)) hK).symm.trans h'
    simp [FunctionField.ord_ofGerm ht] at this
  rcases eq_genericPoint_or_isClosed X.hom y with rfl | hcl
  · exact (Scheme.mem_basicOpen X.left a _ hy).2 (isUnit_iff_ne_zero.2 h₀)
  obtain ⟨z, rfl⟩ : ∃ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X, ratPointImage z = y :=
    ⟨Over.homMk (pointOfClosedPoint X.hom y hcl) (pointOfClosedPoint_comp X.hom y hcl),
      pointOfClosedPoint_apply X.hom y hcl _⟩
  by_cases hz : ratPointImage z ∈ C.U₀
  · have hu : IsUnit (X.left.presheaf.map (homOfLE (inf_le_right : C.U₀ ⊓ C.U₁ ≤ _)).op a) :=
      (congrArg IsUnit ha).mpr τ.isUnit
    have hb := (X.left.basicOpen_res a _).symm.trans (Scheme.basicOpen_of_isUnit X.left hu)
    exact (hb.ge ⟨hz, hy⟩).2
  · refine (mem_basicOpen_iff_ord X.hom a ⟨_, hcl⟩ hy).2 ⟨h₀, ?_⟩
    refine (congrArg (ord (FunctionField.place z)) (hK.trans hτ.eq_ofGerm.symm)).trans ?_
    exact hτ.ord_eq_zero (mt (coord_mem_ring_iff C z).1.1 hz) fun h' =>
      h (congrArg Subtype.val (toPlace_injective X.hom h'))

/-- **The coordinate is the parameter** of the second chart at the point. -/
theorem IsChartCoordinate.exists_pointParameter (hτ : IsChartCoordinate C t τ) :
    ∃ q : BunUnipotent.PointParameter ht (R₀ := .of k C.toTwoChartCurve.A₀)
      (R₁ := .of k C.toTwoChartCurve.A₁) C.ι₀ C.ι₁, C.toTwoChartCurve.i₁ q.parameter = τ := by
  obtain ⟨hx, a, ha, hat, hz⟩ := hτ.exists_germ_eq ht
  have : IsOpenImmersion C.ι₁.left := C.isAffineOpen₁.isOpenImmersion_fromSpec
  have hd : Set.range (discMap ht).left ⊆ Set.range C.ι₁.left := by
    obtain ⟨d, hd⟩ := ht.exists_disc_lift hx
    rintro _ ⟨z, rfl⟩
    rw [← hd]
    exact C.isAffineOpen₁.range_fromSpec.ge (d.left z).2
  obtain ⟨ε, hε⟩ := exists_algHom_comp_eq (T := PowerSeries k) C.ι₁ (discMap ht) hd
  have h := congrArg (·.left) hε
  change Spec.map _ ≫ C.ι₁.left = Spec.map _ ≫ X.left.fromSpecStalk _ at h
  rw [← C.isAffineOpen₁.fromSpecStalk_eq_fromSpecStalk hx, IsAffineOpen.fromSpecStalk,
    ← Category.assoc, ← Spec.map_comp] at h
  exact ⟨{
    parameter := a
    expansion := ε
    expansion_parameter := (congrArg (fun φ => φ.hom a)
      (Spec.map_injective ((cancel_mono C.ι₁.left).1 h))).trans
        ((congrArg ht.expansion hat).trans ht.expansion_self)
    discMap_eq := hε.symm
    ne_point p hp := hτ.notMem (hp ▸ C.isAffineOpen₀.range_fromSpec.le ⟨p, rfl⟩)
    eq_point_iff p := not_iff_not.1 ((hz _ (C.isAffineOpen₁.range_fromSpec.le ⟨p, rfl⟩)).symm.trans
      ((SetLike.ext_iff.1 (C.isAffineOpen₁.fromSpec_preimage_basicOpen a) p).trans
        (PrimeSpectrum.mem_basicOpen _ _))) }, ha⟩

end SatakeTheory.MainEquivalence
