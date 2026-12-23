import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.SimplePoleSpan
import Canon.Lemmas.MainEquivalence.Higgs.FieldExpansions

/-!
# Places of a curve and the points of its charts

Let `L` be an extension of the ground field `k` of a curve.  A place of the curve over `L` that lies
on a chart gives points of the curve over `k`.  If it is not the place of the point `x` over `k`,
the points are not `x`.

## Main results

* `ClassicalLanglands.comap_ne_ratPointImage₀`, `ClassicalLanglands.comap_ne_ratPointImage₁`
* `ClassicalLanglands.comap_ne_ratPointImage_generic`: the same for the generic point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet
open BeilinsonDrinfeldGrassmannian CurveField LaurentSeries TensorProduct
open IsUniformizerAt (expansionWith)
open scoped PowerSeries

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)

/-- The closed point of the disc. -/
theorem discMap_closedPoint :
    (discMap ht).left (IsLocalRing.closedPoint k⟦X⟧) = ratPointImage x := by
  have : IsLocalHom ht.expansion := ⟨fun b hb ↦ by
    by_contra h
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1
      (ht.span_eq.ge ((IsLocalRing.mem_maximalIdeal b).2 h))
    rw [map_mul, ht.expansion_self, PowerSeries.isUnit_iff_constantCoeff] at hb
    simp at hb⟩
  refine Eq.trans ?_ X.left.fromSpecStalk_closedPoint
  exact congrArg (X.left.fromSpecStalk (ratPointImage x))
    (IsLocalRing.comap_closedPoint ht.expansion)

variable {ht} {A L F : Type u} [CommRing A] [Algebra k A] [Field L] [Algebra k L] [Field F]
  [Algebra L F] {j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X} {ε' : A →ₐ[k] k⟦X⟧}

/-- Functions on a chart over an extension of the ground field are constants up to functions that
vanish at the point. -/
theorem sub_constantCoeff_mem {R : Type*} [CommRing R] (χ : L ⊗[k] A →+* R) {I : Ideal R}
    (hI : ∀ a, PowerSeries.constantCoeff (ε' a) = 0 → χ (1 ⊗ₜ a) ∈ I) (b : L ⊗[k] A) :
    χ (b - PowerSeries.constantCoeff (expansionWith ε' L b) ⊗ₜ 1) ∈ I := by
  induction b with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, add_tmul, add_sub_add_comm, map_add]
    exact I.add_mem ha hb
  | tmul r a =>
    have h : r ⊗ₜ a - PowerSeries.constantCoeff (expansionWith ε' L (r ⊗ₜ a)) ⊗ₜ 1 =
        r ⊗ₜ 1 * (1 : L) ⊗ₜ[k] (a - algebraMap k A (PowerSeries.constantCoeff (ε' a))) := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_expansionWith, smul_tmul,
        ← tmul_sub, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        Algebra.algebraMap_eq_smul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [h, map_mul]
    refine I.mul_mem_left _ (hI _ ?_)
    rw [map_sub, map_sub, AlgHom.commutes]
    exact sub_self _

/-- **The places off a point**: the points of a chart that they give are not the point. -/
theorem comap_ne_ratPointImage [IsDedekindDomain (L ⊗[k] A)] [IsOpenImmersion j.left]
    (hj : discMap ht = algHomEquivSpec ε' ≫ j) {φ : L ⊗[k] A →+* F} (hφ : Function.Injective φ)
    (hfrac : ∀ f, ∃ a b, f = φ a / φ b) {ε : F →ₐ[L] L⸨X⸩}
    (hε : ∀ b, ε (φ b) = (expansionWith ε' L b : L⟦X⟧)) {P z : Place L F}
    (hP : ∀ f, f ∈ P.ring ↔ ∃ g : L⟦X⟧, (g : L⸨X⸩) = ε f) (hz : z ≠ P)
    {χ : L ⊗[k] A →+* z.ring} (hχ : ∀ b, (χ b : F) = φ b) (p : PrimeSpectrum z.ring) :
    j.left (p.comap (χ.comp (Algebra.TensorProduct.includeRight (R := k)).toRingHom)) ≠
      ratPointImage x := by
  intro hp
  have h₁ : p.comap (χ.comp (Algebra.TensorProduct.includeRight (R := k)).toRingHom) =
      (IsLocalRing.closedPoint k⟦X⟧).comap ε'.toRingHom := by
    refine j.left.isOpenEmbedding.injective (hp.trans ((discMap_closedPoint ht).symm.trans ?_))
    exact congrArg (fun f ↦ f.left (IsLocalRing.closedPoint k⟦X⟧)) hj
  have h₂ (a : A) (ha : PowerSeries.constantCoeff (ε' a) = 0) : χ (1 ⊗ₜ a) ∈ p.asIdeal := by
    have h : a ∈ ((IsLocalRing.closedPoint k⟦X⟧).comap ε'.toRingHom).asIdeal :=
      (IsLocalRing.mem_maximalIdeal _).2 fun h ↦
        not_isUnit_zero (ha ▸ PowerSeries.isUnit_iff_constantCoeff.1 h)
    exact (h₁ ▸ h : a ∈ _)
  refine hz (Place.eq_of_ring_le fun f hf ↦ ?_)
  let _ : Algebra (L ⊗[k] A) F := φ.toAlgebra
  have : FaithfulSMul (L ⊗[k] A) F := (faithfulSMul_iff_algebraMap_injective _ F).2 hφ
  have : IsFractionRing (L ⊗[k] A) F := .of_field _ F hfrac
  obtain ⟨a, b, hb, hb', rfl⟩ := ValuationSubring.exists_eq_div z.ring
    (fun b ↦ (hχ b ▸ (χ b).2 : φ b ∈ z.ring)) hf
  have h0 : PowerSeries.constantCoeff (expansionWith ε' L b) ≠ 0 := fun h0 ↦ by
    have h := sub_constantCoeff_mem χ h₂ b
    rw [h0, zero_tmul, sub_zero] at h
    refine p.2.ne_top (Ideal.eq_top_of_isUnit_mem _ h (.of_mul_eq_one ⟨_, hb'⟩ (Subtype.ext ?_)))
    exact (congrArg (· * _) (hχ b)).trans (mul_inv_cancel₀ ((map_ne_zero_iff φ hφ).2 hb))
  refine (hP _).2 ⟨expansionWith ε' L a * (expansionWith ε' L b)⁻¹, ?_⟩
  have h : ε (φ b) ≠ 0 := (map_ne_zero ε).2 ((map_ne_zero_iff φ hφ).2 hb)
  refine Eq.trans ?_ (map_div₀ ε (φ a) (φ b)).symm
  rw [eq_div_iff h, hε, hε, ← PowerSeries.coe_mul, mul_assoc, PowerSeries.inv_mul_cancel _ h0,
    mul_one]

section Charts

open ClassicalLanglands.FunctionField (expansion ofOverlap)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open ClassicalLanglands.BunG.TwoChartTorsor (exists_eq_div_of_pow)

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {ψ : L ⊗[k] C.toTwoChartCurve.A →ₐ[L] F} (hψ : TwoChartCurve.IsFunctionField ψ)
  {ε : F →ₐ[L] L⸨X⸩} (hε : ∀ a, ε (ψ (1 ⊗ₜ a)) =
    mapCoeffAlgHom (Algebra.ofId k L) (expansion ht (ofOverlap C (1 ⊗ₜ a)))) {P : Place L F}
  (hP : ∀ f, f ∈ P.ring ↔ ∃ g : L⟦X⟧, (g : L⸨X⸩) = ε f)

include hψ hε hP

/-- **The places off a point** in the first chart. -/
theorem comap_ne_ratPointImage₀ [IsDedekindDomain (L ⊗[k] C.toTwoChartCurve.A₀)] {z : Place L F}
    (hz : z ≠ P) {χ : L ⊗[k] C.toTwoChartCurve.A₀ →+* z.ring}
    (hχ : ∀ b, (χ b : F) = ψ (C.toTwoChartCurve.res₀ L b)) (p : PrimeSpectrum z.ring) :
    C.ι₀.left (p.comap (χ.comp (Algebra.TensorProduct.includeRight (R := k)).toRingHom)) ≠
      ratPointImage x := by
  by_cases hx : ratPointImage x ∈ C.U₀
  · obtain ⟨ε₀, hε₀, h₀⟩ := exists_chartExpansion₀ ht hx
    have : IsOpenImmersion C.ι₀.left := C.isAffineOpen₀.isOpenImmersion_fromSpec
    refine comap_ne_ratPointImage hε₀ (φ := (ψ.comp (C.toTwoChartCurve.res₀ L)).toRingHom)
      (hψ.injective.comp (C.toTwoChartCurve.res₀_injective L)) (fun f ↦ ?_)
      (fieldExpansion_map hε h₀ (f := (C.toTwoChartCurve.res₀ L).toRingHom) fun _ _ ↦ rfl)
      hP hz hχ p
    obtain ⟨a, b, rfl⟩ := hψ.exists_eq_div f
    exact exists_eq_div_of_pow (C.toTwoChartCurve.res₀ L).toRingHom ψ.toRingHom
      (C.toTwoChartCurve.coord L) ⟨_, C.toTwoChartCurve.res₀_tmul_t L⟩
      (C.toTwoChartCurve.exists_pow_res₀ L) a b
  · exact fun h ↦ hx (h ▸ C.isAffineOpen₀.range_fromSpec.le ⟨_, rfl⟩)

/-- **The places off a point** in the second chart. -/
theorem comap_ne_ratPointImage₁ [IsDedekindDomain (L ⊗[k] C.toTwoChartCurve.A₁)] {z : Place L F}
    (hz : z ≠ P) {χ : L ⊗[k] C.toTwoChartCurve.A₁ →+* z.ring}
    (hχ : ∀ b, (χ b : F) = ψ (C.toTwoChartCurve.res₁ L b)) (p : PrimeSpectrum z.ring) :
    C.ι₁.left (p.comap (χ.comp (Algebra.TensorProduct.includeRight (R := k)).toRingHom)) ≠
      ratPointImage x := by
  by_cases hx : ratPointImage x ∈ C.U₁
  · obtain ⟨ε₁, hε₁, h₁⟩ := exists_chartExpansion₁ ht hx
    have : IsOpenImmersion C.ι₁.left := C.isAffineOpen₁.isOpenImmersion_fromSpec
    refine comap_ne_ratPointImage hε₁ (φ := (ψ.comp (C.toTwoChartCurve.res₁ L)).toRingHom)
      (hψ.injective.comp (C.toTwoChartCurve.res₁_injective L)) (fun f ↦ ?_)
      (fieldExpansion_map hε h₁ (f := (C.toTwoChartCurve.res₁ L).toRingHom) fun _ _ ↦ rfl)
      hP hz hχ p
    obtain ⟨a, b, rfl⟩ := hψ.exists_eq_div f
    exact exists_eq_div_of_pow (C.toTwoChartCurve.res₁ L).toRingHom ψ.toRingHom
      (C.toTwoChartCurve.coord L)⁻¹ ⟨_, C.toTwoChartCurve.res₁_tmul_s L⟩
      (C.toTwoChartCurve.exists_pow_res₁ L) a b
  · exact fun h ↦ hx (h ▸ C.isAffineOpen₁.range_fromSpec.le ⟨_, rfl⟩)

/-- **The generic point** is not a rational point. -/
theorem comap_ne_ratPointImage_generic [IsAlgClosed L] [IsCurveField L F]
    [IsDedekindDomain (L ⊗[k] C.toTwoChartCurve.A₀)]
    [IsDedekindDomain (L ⊗[k] C.toTwoChartCurve.A₁)] (p : PrimeSpectrum F) :
    (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ C.ι₀).left (p.comap
      (ψ.toRingHom.comp (Algebra.TensorProduct.includeRight (R := k)).toRingHom)) ≠
        ratPointImage x := by
  have := infinite_place (k := L) (K := F)
  obtain ⟨z, hz⟩ := ((Set.finite_singleton P).union (finite_setOf_ord_ne_zero
    (ψ (C.toTwoChartCurve.coord L)))).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or,
    not_not] at hz
  have hO (b) : ψ (C.toTwoChartCurve.res₀ L b) ∈ z.ring :=
    (hψ.mem_range_iff₀ _).1 ⟨b, rfl⟩ z (mem_ring_of_ord_nonneg z hz.2.ge)
  exact comap_ne_ratPointImage₀ hψ hε hP hz.1 (χ := RingHom.codRestrict
    (ψ.comp (C.toTwoChartCurve.res₀ L)).toRingHom z.ring hO) (fun _ ↦ rfl) (p.comap z.ring.subtype)

end Charts

end ClassicalLanglands
