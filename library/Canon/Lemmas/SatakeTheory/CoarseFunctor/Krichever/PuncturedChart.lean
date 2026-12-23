/-
The charts of a curve in the coordinate of a common point.
-/
import Canon.Lemmas.AlgebraicGeometry.SpecDerivation
import Canon.Lemmas.ClassicalLanglands.FormalDiscAtPoint.Laurent
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Exists
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Connections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Residue

/-!
# The charts of a curve in the coordinate of a common point

Let `x` be a rational point of a smooth projective connected curve which lies on both charts of a
cover by two affine open subsets. The expansion in powers of a uniformiser at `x` embeds the
functions on the charts and on their overlap in the Laurent series. The vector fields of the charts
become multiples of the derivative of series, and the functions on a chart are those functions on
the chart without `x` that expand to power series.

## Main definitions

* `SatakeTheory.CoarseFunctor.IsPuncturedChart`: a chart in the coordinate of a point.
* `SatakeTheory.CoarseFunctor.regularExpansions`: the expansions of the functions regular on a set.
* `SatakeTheory.CoarseFunctor.overlapExpansion`: the expansions of the functions on the overlap.

## Main results

* `SatakeTheory.CoarseFunctor.laurentExpansion_derivation`: the derivations of the function field in
  the coordinate of a point.
* `SatakeTheory.CoarseFunctor.exists_isPuncturedChart`: the charts in the coordinate of `x`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory LaurentSeries AlgebraicSet KaehlerDifferential CurveField
open ClassicalLanglands
open ClassicalLanglands.Picard (TwoChartCover)

attribute [local instance 2000] HahnSeries.instAlgebra

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k]

/-- A derivation of a domain extends to its field of fractions. -/
theorem exists_derivation_fractionRing {A K : Type u} [CommRing A] [Algebra k A] [Field K]
    [Algebra k K] [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K] (d : Derivation k A A) :
    ∃ δ : Derivation k K K, ∀ a, δ (algebraMap A K a) = algebraMap A K (d a) := by
  have hmul := Derivation.localize_mul (B := K) (nonZeroDivisors A) d
  refine ⟨Derivation.mk'
    { toFun := Derivation.localize (nonZeroDivisors A) d
      map_add' := map_add _
      map_smul' := fun c a => ?_ } fun a b => ?_, Derivation.localize_algebraMap _ d⟩
  · rw [Algebra.smul_def, IsScalarTower.algebraMap_apply k A K, hmul,
      Derivation.localize_algebraMap, d.map_algebraMap, map_zero, zero_mul, add_zero,
      ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def, RingHom.id_apply]
  · exact (hmul a b).trans (congrArg _ (mul_comm _ _))

/-- The rational function of a section over an open subset is regular at the points there. -/
theorem germToFunctionField_mem_range {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    {U : X.Opens} [Nonempty U] {p : X} (hp : p ∈ U) (a : Γ(X, U)) :
    X.germToFunctionField U a ∈ (algebraMap (X.presheaf.stalk p) X.functionField).range :=
  ⟨X.presheaf.germ U p hp a,
    TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf hp (genericPoint_specializes p) a⟩

/-- A derivation of the function field preserves the local rings of an affine open subset if it
preserves the functions on it. -/
theorem derivation_mem_range_stalk {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    [Algebra k X.functionField] (δ : Derivation k X.functionField X.functionField) {W : X.Opens}
    [Nonempty W] (hW : IsAffineOpen W) (d : Γ(X, W) → Γ(X, W))
    (h : ∀ a, δ (X.germToFunctionField W a) = X.germToFunctionField W (d a)) (p : W)
    {f : X.functionField} (hf : f ∈ (algebraMap (X.presheaf.stalk p.1) X.functionField).range) :
    δ f ∈ (algebraMap (X.presheaf.stalk p.1) X.functionField).range := by
  obtain ⟨z, rfl⟩ := hf
  have hι (a : Γ(X, W)) : X.germToFunctionField W a =
      algebraMap _ X.functionField (algebraMap _ (X.presheaf.stalk p.1) a) :=
    (TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf p.2 (genericPoint_specializes _) a).symm
  have := hW.isLocalization_stalk p
  obtain ⟨⟨a, s⟩, hz⟩ := IsLocalization.surj (hW.primeIdealOf p).asIdeal.primeCompl z
  obtain ⟨v, hv⟩ := IsLocalization.map_units (X.presheaf.stalk p.1) s
  have key := congrArg (fun y => δ (algebraMap _ X.functionField y)) hz
  simp only [map_mul, Derivation.leibniz, ← hι, h, smul_eq_mul] at key
  have hs : algebraMap _ X.functionField (↑v⁻¹ : X.presheaf.stalk p.1) *
      X.germToFunctionField W s = 1 := by
    rw [hι, ← hv, ← map_mul, Units.inv_mul, map_one]
  refine ⟨↑v⁻¹ * (algebraMap _ _ (d a) - z * algebraMap _ _ (d s)), ?_⟩
  rw [map_mul, map_sub, map_mul, ← hι, ← hι, ← key]
  linear_combination δ (algebraMap _ _ z) * hs

/-- **A chart of a curve in the coordinate of a point**: `e` expands the functions on a chart that
contains the point, `S` are the expansions of the functions on the chart without the point, and the
field `d` of the chart is `h` times the derivative of series.  `B` are functions on the complement
of the point. -/
structure IsPuncturedChart (B : Set k⸨X⸩) {A : Type u} [CommRing A] [Algebra k A] (e : A →ₐ[k] k⸨X⸩)
    (d : Derivation k A A) (h : k⸨X⸩) (S : Subalgebra k k⸨X⸩) : Prop where
  injective : Function.Injective e
  coeff_eq_zero : ∀ a, ∀ m < 0, (e a).coeff m = 0
  mem : ∀ a, e a ∈ S
  subset : B ⊆ S
  exists_eq : ∀ s ∈ S, (∀ m < 0, s.coeff m = 0) → ∃ a, e a = s
  coeff_field : ∀ m < 0, h.coeff m = 0
  map_field : ∀ a, e (d a) = h * derivative k (e a)
  field_mem : ∀ s ∈ S, h * derivative k s ∈ S

variable {X : Over (Spec (CommRingCat.of k))} [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  [AlgebraicGeometry.IsIntegral X.left] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  [IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage x))]
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)

/-- The expansions of the rational functions regular at the points of a set. -/
def regularExpansions (W : Set X.left) : Subalgebra k k⸨X⸩ where
  __ := (⨅ p ∈ W, (algebraMap (X.left.presheaf.stalk p) X.left.functionField).range).map
    ht.laurentExpansion
  algebraMap_mem' c := by
    let _ := functionFieldAlgebra X.hom
    refine ⟨algebraMap k _ c, ?_, (isExpansion_laurentExpansion ht).2.1 c⟩
    refine Subring.mem_iInf.2 fun p => Subring.mem_iInf.2 fun _ => ⟨constantsToStalk X p c, ?_⟩
    exact TopCat.Presheaf.germ_stalkSpecializes_apply X.left.presheaf (U := ⊤) trivial
      (genericPoint_specializes p) _

theorem mem_regularExpansions {W : Set X.left} {s : k⸨X⸩} :
    s ∈ regularExpansions ht W ↔ ∃ f, (∀ p ∈ W,
      f ∈ (algebraMap (X.left.presheaf.stalk p) X.left.functionField).range) ∧
        ht.laurentExpansion f = s := by
  refine Subring.mem_map.trans ?_
  simp only [Subring.mem_iInf]

/-- A function whose expansion has no negative terms is regular at the point. -/
theorem mem_range_stalk_of_coeff_eq_zero {f : X.left.functionField}
    (hf : ∀ m < 0, (ht.laurentExpansion f).coeff m = 0) :
    f ∈ (algebraMap (X.left.presheaf.stalk (ratPointImage x)) X.left.functionField).range := by
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  rcases eq_or_ne f 0 with rfl | h0
  · exact zero_mem _
  let _ := functionFieldAlgebra X.hom
  let q : closedPoints X.left := ⟨ratPointImage x, isClosed_singleton_ratPointImage x⟩
  refine (CurveBridge.mem_toPlace_ring_iff X.hom q f).1 (mem_ring_of_ord_nonneg _ ?_)
  rw [← CurveBridge.ord_toPlace, ← ht.order_laurentExpansion h0]
  exact le_of_not_gt fun h => HahnSeries.coeff_order_eq_zero.not.2 ((map_ne_zero _).2 h0) (hf _ h)

/-- **Derivations in the coordinate of a point.** -/
theorem laurentExpansion_derivation [CharZero k]
    (δ : letI := functionFieldAlgebra X.hom; Derivation k X.left.functionField X.left.functionField)
    (f : X.left.functionField) :
    ht.laurentExpansion (δ f) =
      ht.laurentExpansion (δ (algebraMap _ _ t)) * derivative k (ht.laurentExpansion f) := by
  let _ := functionFieldAlgebra X.hom
  have := CurveBridge.isCurveField X.hom
  obtain ⟨hπ, he, -, heπ⟩ := isExpansion_laurentExpansion ht
  obtain ⟨L, hL, hD⟩ := exists_formExpansion ht.laurentExpansion he
  obtain ⟨u, hu⟩ := exists_smul_eq_of_ne_zero (D_ne_zero_of_ord_eq_one _ hπ)
    (D k X.left.functionField f)
  have h1 : derivative k (ht.laurentExpansion f) = ht.laurentExpansion u := by
    rw [← hD, ← hu, hL, hD, heπ, derivative_apply, hasseDeriv_single]
    simp
  have h2 := congrArg δ.liftKaehlerDifferential hu
  rw [map_smul, δ.liftKaehlerDifferential_comp_D, δ.liftKaehlerDifferential_comp_D] at h2
  rw [h1, ← h2, smul_eq_mul, map_mul, mul_comm]

/-- **An affine chart in the coordinate of a point.** -/
theorem isPuncturedChart [CharZero k] {W : X.left.Opens} [Nonempty W] (hW : IsAffineOpen W)
    (hx : ratPointImage x ∈ W) {A : Type u} [CommRing A] [Algebra k A] (ψ : A ≃ Γ(X.left, W))
    {e : A →ₐ[k] k⸨X⸩}
    (he : ∀ a, e a = ht.laurentExpansion (X.left.germToFunctionField W (ψ a)))
    {d : Derivation k A A}
    (δ : letI := functionFieldAlgebra X.hom; Derivation k X.left.functionField X.left.functionField)
    (hδ : ∀ a, δ (X.left.germToFunctionField W (ψ a)) = X.left.germToFunctionField W (ψ (d a)))
    {U : X.left.Opens} [Nonempty U] (hU : ∀ y, y ≠ ratPointImage x → y ∈ U) :
    IsPuncturedChart (Set.range fun b => ht.laurentExpansion (X.left.germToFunctionField U b)) e d
      (ht.laurentExpansion (δ (algebraMap _ _ t)))
      (regularExpansions ht (W \ {ratPointImage x})) := by
  let _ := functionFieldAlgebra X.hom
  obtain ⟨-, -, hreg, -⟩ := isExpansion_laurentExpansion ht
  have hδ' (a : Γ(X.left, W)) : δ (X.left.germToFunctionField W a) =
      X.left.germToFunctionField W (ψ (d (ψ.symm a))) := by rw [← hδ, ψ.apply_symm_apply]
  refine ⟨fun a b h => ?_, fun a m hm => ?_, fun a => ?_, ?_, ?_, hreg _ ?_, fun a => ?_, ?_⟩
  · rw [he, he] at h
    exact ψ.injective (X.left.germToFunctionField_injective W (ht.laurentExpansion.injective h))
  · rw [he]
    exact hreg _ (germToFunctionField_mem_range hx _) m hm
  · rw [he]
    exact (mem_regularExpansions ht).2 ⟨_, fun p hp => germToFunctionField_mem_range hp.1 _, rfl⟩
  · rintro _ ⟨b, rfl⟩
    exact (mem_regularExpansions ht).2
      ⟨_, fun p hp => germToFunctionField_mem_range (hU p hp.2) b, rfl⟩
  · intro s hs h0
    obtain ⟨f, hf, rfl⟩ := (mem_regularExpansions ht).1 hs
    obtain ⟨a, rfl⟩ := CurveBridge.exists_germToFunctionField_eq (U := W) f fun p hp => by
      rcases eq_or_ne p (ratPointImage x) with rfl | h
      · exact mem_range_stalk_of_coeff_eq_zero ht h0
      · exact hf p ⟨hp, h⟩
    exact ⟨ψ.symm a, by rw [he, ψ.apply_symm_apply]⟩
  · exact derivation_mem_range_stalk δ hW _ hδ' ⟨_, hx⟩ ⟨t, rfl⟩
  · rw [he, he, ← hδ, laurentExpansion_derivation ht δ]
  · intro s hs
    obtain ⟨f, hf, rfl⟩ := (mem_regularExpansions ht).1 hs
    rw [← laurentExpansion_derivation ht δ]
    exact (mem_regularExpansions ht).2
      ⟨_, fun p hp => derivation_mem_range_stalk δ hW _ hδ' ⟨p, hp.1⟩ (hf p hp), rfl⟩

/-- Functions regular on a set are regular on its subsets. -/
theorem regularExpansions_anti {V V' : Set X.left} (h : V' ⊆ V) :
    regularExpansions ht V ≤ regularExpansions ht V' := fun s hs => by
  obtain ⟨f, hf, rfl⟩ := (mem_regularExpansions ht).1 hs
  exact (mem_regularExpansions ht).2 ⟨f, fun p hp => hf p (h hp), rfl⟩

/-- The expansion of the functions on the overlap of two charts. -/
def overlapExpansion (C : TwoChartCover X.hom) : C.toTwoChartCurve.A →ₐ[k] k⸨X⸩ :=
  haveI := C.nonempty_inf
  { ht.laurentExpansion.comp (X.left.germToFunctionField (C.U₀ ⊓ C.U₁)).hom with
    commutes' := fun c => (congrArg _ (CurveBridge.germToFunctionField_constants X.hom
      (C.U₀ ⊓ C.U₁) c)).trans ((isExpansion_laurentExpansion ht).2.1 c) }

/-- **The charts of a curve in the coordinate of a common point.** -/
theorem exists_isPuncturedChart [CharZero k] (C : TwoChartCover X.hom)
    (hx₀ : ratPointImage x ∈ C.U₀) (hx₁ : ratPointImage x ∈ C.U₁)
    (F : C.toTwoChartCurve.CoordinateFields) {U : X.left.Opens} [Nonempty U]
    (hU : ∀ y, y ≠ ratPointImage x → y ∈ U) :
    ∃ h₀ h : k⸨X⸩, h = overlapExpansion ht C F.g * h₀ ∧
      let B := Set.range fun b => ht.laurentExpansion (X.left.germToFunctionField U b)
      IsPuncturedChart B ((overlapExpansion ht C).comp C.toTwoChartCurve.i₀) F.D₀ h₀
        (regularExpansions ht (C.U₀ \ {ratPointImage x})) ∧
      IsPuncturedChart B ((overlapExpansion ht C).comp C.toTwoChartCurve.i₁) F.D₁ h
        (regularExpansions ht (C.U₁ \ {ratPointImage x})) ∧
      IsPuncturedChart B (overlapExpansion ht C) F.D h
        (regularExpansions ht ((C.U₀ ∩ C.U₁) \ {ratPointImage x})) := by
  let _ := functionFieldAlgebra X.hom
  have := C.nonempty_inf
  have : Nonempty C.U₀ := C.nonempty_inf.map fun y => ⟨y.1, y.2.1⟩
  have : Nonempty C.U₁ := C.nonempty_inf.map fun y => ⟨y.1, y.2.2⟩
  have hW : IsAffineOpen (C.U₀ ⊓ C.U₁) := C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t
  let ι₀ : C.toTwoChartCurve.A₀ →+* X.left.functionField := (X.left.germToFunctionField C.U₀).hom
  let ι₁ : C.toTwoChartCurve.A₁ →+* X.left.functionField := (X.left.germToFunctionField C.U₁).hom
  let ι : C.toTwoChartCurve.A →+* X.left.functionField :=
    (X.left.germToFunctionField (C.U₀ ⊓ C.U₁)).hom
  have hι₀ (a) : ι (C.toTwoChartCurve.i₀ a) = ι₀ a :=
    X.left.presheaf.germ_res_apply (homOfLE inf_le_left) _ _ a
  have hι₁ (a) : ι (C.toTwoChartCurve.i₁ a) = ι₁ a :=
    X.left.presheaf.germ_res_apply (homOfLE inf_le_right) _ _ a
  let _ := ι.toAlgebra
  have : IsFractionRing C.toTwoChartCurve.A X.left.functionField :=
    functionField_isFractionRing_of_isAffineOpen X.left _ hW
  have : IsScalarTower k C.toTwoChartCurve.A X.left.functionField :=
    .of_algebraMap_eq fun c =>
      (CurveBridge.germToFunctionField_constants X.hom (C.U₀ ⊓ C.U₁) c).symm
  obtain ⟨δ, hδ⟩ := exists_derivation_fractionRing (K := X.left.functionField) F.D
  have hg : ι F.g ≠ 0 := (F.g.isUnit.map ι).ne_zero
  have hδ₀ (a) : ((ι F.g)⁻¹ • δ) (ι₀ a) = ι₀ (F.D₀ a) := by
    rw [← hι₀, ← hι₀, Derivation.smul_apply, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hg, ← map_mul,
      ← F.map₀]
    exact hδ _
  have hδ₁ (a) : δ (ι₁ a) = ι₁ (F.D₁ a) := by
    rw [← hι₁, ← hι₁, ← F.map₁]
    exact hδ _
  refine ⟨_, _, ?_, isPuncturedChart ht C.isAffineOpen₀ hx₀ (Equiv.refl C.toTwoChartCurve.A₀)
      (fun a => congrArg ht.laurentExpansion (hι₀ a)) ((ι F.g)⁻¹ • δ) hδ₀ hU,
    isPuncturedChart ht C.isAffineOpen₁ hx₁ (Equiv.refl C.toTwoChartCurve.A₁)
      (fun a => congrArg ht.laurentExpansion (hι₁ a)) δ hδ₁ hU,
    isPuncturedChart ht hW ⟨hx₀, hx₁⟩ (Equiv.refl C.toTwoChartCurve.A) (fun _ => rfl) δ hδ hU⟩
  change _ = ht.laurentExpansion (ι F.g) * _
  rw [← map_mul, Derivation.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hg]

end SatakeTheory.CoarseFunctor
