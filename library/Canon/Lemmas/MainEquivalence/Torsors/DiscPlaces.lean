import Canon.Lemmas.MainEquivalence.Higgs.ExpansionPlaces
import Canon.Lemmas.MainEquivalence.Parabolic.RationalReduction
import Canon.Lemmas.MainEquivalence.Regular.ChartFunctions
import Canon.MainEquivalence.NormalisedFrame

/-!
# The place of a disc in a chart of a curve

A map from the functions on a chart of a curve to power series gives an expansion of the rational
functions, if it is injective. If the chart has a coordinate there, then this is the expansion at a
place, and residues at the place are coefficients.

## Main definitions

* `ClassicalLanglands.FunctionField.ofChart`: functions on the second chart as rational functions.
* `ClassicalLanglands.genericValue`: the generic point.

## Main results

* `ClassicalLanglands.exists_discPlace`: the place of a disc.
* `ClassicalLanglands.placeResidue_smul_sum`: residues there.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet CurveField TensorProduct
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory (curveValue map_curveValue)
open LanglandsStatement
open scoped LaurentSeries PowerSeries

/-- The derivative of a power series as a Laurent series. -/
theorem LaurentSeries.derivative_coe {k : Type*} [Field k] (f : k⟦X⟧) :
    LaurentSeries.derivative k (f : k⸨X⸩) = (PowerSeries.derivative k f : k⟦X⟧) := by
  refine HahnSeries.ext (funext fun n => ?_)
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, PowerSeries.coeff_coe,
    PowerSeries.coeff_coe]
  rcases n with n | n
  · have h : (Int.ofNat n + ((1 : ℕ) : ℤ)) = ((n + 1 : ℕ) : ℤ) := by simp
    rw [h, if_neg (by omega), if_neg (by simp), Int.natAbs_natCast, Ring.choose_one_right]
    simp [PowerSeries.coeff_derivative, mul_comm]
  · rw [if_pos (Int.negSucc_lt_zero n)]
    rcases n with _ | n
    · simp
    · rw [if_pos (by omega), smul_zero]

namespace ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)

namespace FunctionField

/-- Functions on the overlap of two charts as rational functions. -/
def fromOverlap : C.toTwoChartCurve.A →ₐ[k] FunctionField X :=
  (ofOverlap C).comp Algebra.TensorProduct.includeRight

/-- Functions on the second chart as rational functions. -/
def ofChart : C.toTwoChartCurve.A₁ →ₐ[k] FunctionField X :=
  (fromOverlap C).comp C.toTwoChartCurve.i₁

theorem ofChart_apply [AlgebraicGeometry.IsIntegral X.left] [Nonempty C.U₁]
    (a : C.toTwoChartCurve.A₁) : ofChart C a = X.left.germToFunctionField C.U₁ a := by
  have := C.nonempty_inf
  refine (congrArg (X.left.germToFunctionField (C.U₀ ⊓ C.U₁))
    (one_smul k (C.toTwoChartCurve.i₁ a))).trans ?_
  exact X.left.presheaf.germ_res_apply (homOfLE inf_le_right) _ _ a

end FunctionField

open ClassicalLanglands.FunctionField (ofOverlap ofChart ofChart_apply)

/-- The generic point as a point over the rational functions. -/
def genericValue : testScheme (.of k (FunctionField X)) ⟶ X :=
  algHomEquivSpec (ofChart C) ≫ C.ι₁

theorem genericValue_left [AlgebraicGeometry.IsIntegral X.left] :
    (genericValue C).left = X.left.fromSpecStalk (genericPoint X.left) := by
  have := C.nonempty_inf
  have : Nonempty C.U₁ := C.nonempty_inf.map fun x => ⟨x.1, x.2.2⟩
  have hη : genericPoint X.left ∈ C.U₁ := ((genericPoint_spec X.left).mem_open_set_iff C.U₁.2).2
    ⟨C.nonempty_inf.some.1, trivial, C.nonempty_inf.some.2.2⟩
  refine Eq.trans ?_ (C.isAffineOpen₁.fromSpecStalk_eq_fromSpecStalk hη)
  refine congrArg (fun f => Spec.map f ≫ C.isAffineOpen₁.fromSpec)
    (CommRingCat.hom_ext (RingHom.ext fun a => ?_))
  exact ofChart_apply C a

/-- The value of a function at the generic point is its germ. -/
theorem curveValue_genericValue [AlgebraicGeometry.IsIntegral X.left] {U : X.left.Opens}
    [Nonempty U] (h : ⊤ ≤ (genericValue C).left ⁻¹ᵁ U) (a : Γ(X.left, U)) :
    curveValue (genericValue C) h a = X.left.germToFunctionField U a := by
  have key {f : Spec X.left.functionField ⟶ X.left} (hf : f = X.left.fromSpecStalk _)
      (h : ⊤ ≤ f ⁻¹ᵁ U) : f.appLE U ⊤ h ≫ (Scheme.ΓSpecIso _).hom =
        X.left.germToFunctionField U := by
    subst hf
    rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app (CurveBridge.genericPoint_mem U),
      Category.assoc, Category.assoc, Category.assoc, ← Functor.map_comp_assoc]
    refine (congrArg (_ ≫ _ ≫ · ≫ _) (CategoryTheory.Functor.map_id _ _)).trans ?_
    rw [Category.id_comp, Iso.inv_hom_id, Category.comp_id]
  exact ConcreteCategory.congr_hom (key (genericValue_left C) h) a

variable {C} {φ : C.toTwoChartCurve.A₁ →ₐ[k] k⟦X⟧}

/-- **The expansion of rational functions** that is given on a chart. -/
theorem exists_chartEmbedding (hφ : Function.Injective φ) :
    ∃ e : FunctionField X →ₐ[k] k⸨X⸩, ∀ a, e (ofChart C a) = (φ a : k⟦X⟧) := by
  have hψ := SatakeTheory.MainEquivalence.isFunctionField_ofOverlap C
  have hj : Function.Injective (ofChart C) := hψ.injective.comp
    ((Algebra.TensorProduct.lid k _).symm.injective.comp C.toTwoChartCurve.injective₁)
  let _ : Algebra C.toTwoChartCurve.A₁ (FunctionField X) := (ofChart C).toRingHom.toAlgebra
  have : IsScalarTower k C.toTwoChartCurve.A₁ (FunctionField X) :=
    .of_algebraMap_eq fun c => ((ofChart C).commutes c).symm
  have : FaithfulSMul C.toTwoChartCurve.A₁ (FunctionField X) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hj
  have : IsFractionRing C.toTwoChartCurve.A₁ (FunctionField X) := .of_field _ _ fun z => by
    obtain ⟨a, b, rfl⟩ := hψ.exists_eq_div₁ z
    have h (a : k ⊗[k] C.toTwoChartCurve.A₁) : ofOverlap C (C.toTwoChartCurve.res₁ k a) =
        ofChart C (TensorProduct.lid k _ a) := by
      induction a with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul r a =>
        rw [TensorProduct.lid_tmul, map_smul]
        refine Eq.trans (congrArg (ofOverlap C) ?_) (map_smul (ofOverlap C) r _)
        exact (congrArg (· ⊗ₜ[k] C.toTwoChartCurve.i₁ a) (mul_one r).symm).trans
          (TensorProduct.smul_tmul' r 1 _).symm
    exact ⟨_, _, congrArg₂ (· / ·) (h a) (h b)⟩
  have hg : Function.Injective ((LaurentSeries.ofPowerSeriesAlgHom k k).comp φ) :=
    HahnSeries.ofPowerSeries_injective.comp hφ
  exact ⟨IsFractionRing.liftAlgHom hg, fun a => IsFractionRing.lift_algebraMap hg a⟩

/-- The expansion of a function on an open set that contains the disc. -/
theorem chartEmbedding_germ [AlgebraicGeometry.IsIntegral X.left] {e : FunctionField X →ₐ[k] k⸨X⸩}
    (he : ∀ a, e (ofChart C a) = (φ a : k⟦X⟧)) {U : X.left.Opens} [Nonempty U]
    {q : testScheme (.of k k⟦X⟧) ⟶ X} (hq : algHomEquivSpec φ ≫ C.ι₁ = q)
    (h : ⊤ ≤ q.left ⁻¹ᵁ U) (a : Γ(X.left, U)) :
    e (X.left.germToFunctionField U a) = (curveValue q h a : k⟦X⟧) := by
  have w : testHom (CommAlgCat.ofHom e) ≫ genericValue C =
      testHom (CommAlgCat.ofHom (LaurentSeries.ofPowerSeriesAlgHom k k)) ≫ q := by
    rw [← hq]
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ C.ι₁) ((algHomEquivSpec_comp e _).symm.trans ((congrArg algHomEquivSpec
      (AlgHom.ext he)).trans (algHomEquivSpec_comp (LaurentSeries.ofPowerSeriesAlgHom k k) φ)))
  have h₁ : ⊤ ≤ (testHom (CommAlgCat.ofHom e) ≫ genericValue C).left ⁻¹ᵁ U := by
    rw [w]
    exact fun y _ => h trivial
  have h₂ : ⊤ ≤ (genericValue C).left ⁻¹ᵁ U := fun y _ => by
    obtain ⟨z⟩ : Nonempty (PrimeSpectrum k⸨X⸩) := inferInstance
    have hz := h₁ (show z ∈ ⊤ from trivial)
    exact Subsingleton.elim (α := PrimeSpectrum (FunctionField X)) _ y ▸ hz
  rw [← curveValue_genericValue C h₂]
  exact (map_curveValue w h₂ (w ▸ h₁) a).trans (map_curveValue rfl h _ a).symm

/-- **The place of a disc in the second chart**, with a coordinate. -/
theorem exists_discPlace (hφ : Function.Injective φ) {q : testScheme (.of k k⟦X⟧) ⟶ X}
    (hq : algHomEquivSpec φ ≫ C.ι₁ = q) {V : X.left.Opens} (h : ⊤ ≤ q.left ⁻¹ᵁ V)
    {s : Γ(X.left, V)} {c : k} (hs : curveValue q h s = PowerSeries.X + PowerSeries.C c) :
    ∃ (e : FunctionField X →ₐ[k] k⸨X⸩) (P : Place k (FunctionField X)) (π : FunctionField X),
      (∀ a, e (ofChart C a) = (φ a : k⟦X⟧)) ∧
        (∀ f, f ∈ P.ring ↔ ∃ g : k⟦X⟧, (g : k⸨X⸩) = e f) ∧
        e π = HahnSeries.single 1 1 ∧ ord P π = 1 ∧
        ∀ x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X,
          (∀ U : X.left.Opens, ratPointImage x ∈ U → ⊤ ≤ q.left ⁻¹ᵁ U) →
            FunctionField.place x = P := by
  have := CurveBridge.isIntegral X.hom
  obtain ⟨e, he⟩ := exists_chartEmbedding hφ
  have : Nonempty V := by
    obtain ⟨z⟩ : Nonempty (PrimeSpectrum k⟦X⟧) := inferInstance
    exact ⟨⟨_, h (show z ∈ ⊤ from trivial)⟩⟩
  let π : FunctionField X :=
    (show FunctionField X from X.left.germToFunctionField V s) - algebraMap k _ c
  have heπ : e π = HahnSeries.single 1 1 := by
    rw [map_sub]
    refine (congrArg₂ (· - ·) (chartEmbedding_germ he hq h s) (e.commutes c)).trans ?_
    rw [hs, PowerSeries.coe_add, PowerSeries.coe_X, PowerSeries.coe_C]
    exact (congrArg (_ - ·) (HahnSeries.ofPowerSeries_C c)).trans (add_sub_cancel_right _ _)
  have hC (c : k) : (e : FunctionField X →+* k⸨X⸩) (algebraMap k _ c) = HahnSeries.C c :=
    (e.commutes c).trans (HahnSeries.ofPowerSeries_C c)
  obtain ⟨P, hπ, hP⟩ := exists_place_of_expansion hC heπ
  refine ⟨e, P, π, he, hP, heπ, hπ, fun x hx => Place.eq_of_ring_le fun f hf => (hP f).2 ?_⟩
  obtain ⟨g, rfl⟩ := hf
  obtain ⟨U, hU, a, rfl⟩ := X.left.presheaf.exists_germ_eq g
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  exact ⟨_, (chartEmbedding_germ he hq (hx U hU) a).symm.trans
    (congrArg e (Scheme.algebraMap_germ_eq_germToFunctionField X.left hU a).symm)⟩

/-- **Residues at the place of a disc** are coefficients. -/
theorem placeResidue_smul_sum [CharZero k] {e : FunctionField X →ₐ[k] k⸨X⸩}
    {P : Place k (FunctionField X)} {π : FunctionField X}
    (he : ∀ a, e (ofChart C a) = (φ a : k⟦X⟧))
    (hP : ∀ f, f ∈ P.ring ↔ ∃ g : k⟦X⟧, (g : k⸨X⸩) = e f) (heπ : e π = HahnSeries.single 1 1)
    (hπ : ord P π = 1) (s : Finset C.toTwoChartCurve.A₁)
    (u : C.toTwoChartCurve.A₁ → C.toTwoChartCurve.A₁) (h : FunctionField X) :
    placeResidue P (h • ∑ v ∈ s, ofChart C (u v) • KaehlerDifferential.D k _ (ofChart C v)) =
      (e h * (PowerSeries.pullbackForm φ (∑ v ∈ s, u v • KaehlerDifferential.D k _ v) :
        k⟦X⟧)).coeff (-1) := by
  have hC (c : k) : (e : FunctionField X →+* k⸨X⸩) (algebraMap k _ c) = HahnSeries.C c :=
    (e.commutes c).trans (HahnSeries.ofPowerSeries_C c)
  have hreg (f) (hf : f ∈ P.ring) (n : ℤ) (hn : n < 0) :
      ((e : FunctionField X →+* k⸨X⸩) f).coeff n = 0 := by
    obtain ⟨g, hg⟩ := (hP f).1 hf
    refine (congrArg (fun f => f.coeff n) hg.symm).trans ?_
    rw [PowerSeries.coeff_coe, if_pos hn]
  rw [Finset.smul_sum, map_sum, map_sum, map_sum, Finset.mul_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, SatakeTheory.CoarseFunctor.placeResidue_smul_D_eq_coeff P hπ _ hC hreg heπ,
    PowerSeries.pullbackForm_smul, PowerSeries.pullbackForm_D, PowerSeries.coe_mul, ← mul_assoc]
  refine congrArg (fun f : k⸨X⸩ => f.coeff (-1)) (congrArg₂ (· * ·) ?_ ?_)
  · exact (map_mul e _ _).trans (congrArg (_ * ·) (he _))
  · exact (congrArg _ (he _)).trans (LaurentSeries.derivative_coe _)

end ClassicalLanglands

end
