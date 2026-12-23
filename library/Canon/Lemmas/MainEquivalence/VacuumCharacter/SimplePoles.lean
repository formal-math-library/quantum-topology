import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.SimplePoleSpan
import Canon.Lemmas.MainEquivalence.Torsors.FormExpansions
import Canon.Lemmas.MainEquivalence.Torsors.RhoPairs
import Canon.Lemmas.MainEquivalence.VacuumCharacter.PointLoops
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.GapSections

/-!
# Sections of a canonical line with a simple pole

The sum of the residues of a differential is zero, so no differential has a single simple pole. Let
a torus bundle have sections on two charts of a curve, of which only the second contains a given
point. If the line of a character is the canonical bundle, then a cocycle of this line with a simple
pole at the point is not a coboundary.

## Main results

* `CurveField.not_forall_mem_regularForms`: no differential has a single simple pole.
* `LanglandsStatement.not_exists_simplePole`: the same for sections of a canonical line.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet TopologicalSpace KaehlerDifferential
open ClassicalLanglands ClassicalLanglands.CurveBridge HopfAlgebra BunUnipotent
open AlgebraicGeometry.SplitTorus CurveField
open Multiplicative (ofAdd)

namespace CurveField

variable {k K : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K]
  [IsCurveField k K]

/-- **No differential has a single simple pole.** -/
theorem not_forall_mem_regularForms {x : Place k K} {π : K} (hπ : ord x π = 1) {ω η : Ω[K⁄k]}
    (hω : ω ≠ 0) (h₀ : formOrder x ω = 0) (h : η - π⁻¹ • ω ∈ regularForms x) :
    ¬ ∀ y ≠ x, η ∈ regularForms y := fun hy ↦ by
  have hπ₀ : π ≠ 0 := fun h ↦ by simp [h] at hπ
  have h₁ : ω ∈ regularForms x := by
    rw [← one_smul K ω, smul_mem_regularForms_iff x hω, h₀, mem_ordGE]
    simp
  refine formOrder_ne_zero_of_placeResidue hπ₀ hπ hω h₁ ?_ h₀
  have h₂ := placeResidue_eq_zero h
  rw [map_sub, sub_eq_zero] at h₂
  rw [← h₂, ← finsum_placeResidue_eq_zero η]
  exact (finsum_eq_single _ x fun y hyx ↦ placeResidue_eq_zero (hy y hyx)).symm

end CurveField

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}

/-- The uniformiser as a function on a chart has order one at the point. -/
private theorem ord_parameter {U₁ : X.left.Opens} (h₁ : IsAffineOpen U₁) {R₀ : CommAlgCat.{u} k}
    {c₀ : Cospan.affineBase R₀ ⟶ X} {c₁ : Cospan.affineBase (chartAlg X.hom U₁) ⟶ X}
    (hc₁ : c₁ = chartι h₁) (q : PointParameter ht c₀ c₁) (hx : ratPointImage x ∈ U₁)
    [AlgebraicGeometry.IsIntegral X.left] [Nonempty U₁] :
    ord (FunctionField.place x) (show FunctionField X from
      X.left.germToFunctionField U₁ q.parameter) = 1 := by
  have := CurveBridge.isDiscreteValuationRing_stalk X.hom (isClosed_singleton_ratPointImage x)
  have h : ht.expansion (X.left.presheaf.germ U₁ _ hx q.parameter) = PowerSeries.X := by
    have h₂ : X.left.presheaf.germ U₁ _ hx ≫ CommRingCat.ofHom ht.expansion =
        CommRingCat.ofHom q.expansion.toRingHom := by
      refine Spec.map_injective ((cancel_mono h₁.fromSpec).1 ?_)
      have h₃ := congrArg (fun f ↦ f.left) (q.discMap_eq.trans (congrArg (_ ≫ ·) hc₁))
      refine Eq.trans ?_ h₃
      exact (congrArg (· ≫ h₁.fromSpec) (Spec.map_comp _ _)).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (h₁.fromSpecStalk_eq_fromSpecStalk hx)))
    exact (congrArg (fun f ↦ f q.parameter) h₂).trans q.expansion_parameter
  have h' : FunctionField.expansion ht (show FunctionField X from
      X.left.germToFunctionField U₁ q.parameter) = HahnSeries.single 1 1 :=
    (SatakeTheory.CoarseFunctor.laurentExpansion_germToFunctionField ht hx _).trans
      ((congrArg _ h).trans HahnSeries.ofPowerSeries_X)
  rw [← FunctionField.order_expansion ht, h', HahnSeries.order_single one_ne_zero]
  intro h0
  rw [h0, map_zero] at h'
  exact HahnSeries.single_ne_zero one_ne_zero h'.symm

variable [CharZero k] {Λ : Type u} [AddCommGroup Λ] {F : SchemeTorsor (scheme k Λ) X}

/-- **A canonical line has no section with a single simple pole.** -/
theorem not_exists_simplePole {U₀ U₁ : X.left.Opens} (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁)
    (hcov : U₀ ⊔ U₁ = ⊤) (h : IsAffineOpen (U₀ ⊓ U₁)) [hne : Nonempty ↑(U₀ ⊓ U₁)]
    {c : TwoCharts Λ X F (chartAlg X.hom U₀) (chartAlg X.hom U₁) (chartAlg X.hom (U₀ ⊓ U₁))
      (chartAlgRes X.hom inf_le_left) (chartAlgRes X.hom inf_le_right)}
    (hc₀ : c.chart₀ = chartι h₀) (hc₁ : c.chart₁ = chartι h₁)
    (q : PointParameter ht c.chart₀ c.chart₁) {χ : Λ}
    (φ : F.associatedBundle (FDComod.character k χ) ≅ Scheme.canonicalBundle X.hom) (o₀ o₁) :
    c.point (ofAdd χ) * (((c.isUnit_parameter q).unit⁻¹ : (chartAlg X.hom (U₀ ⊓ U₁))ˣ) :
        chartAlg X.hom (U₀ ⊓ U₁)) ≠
      chartAlgRes X.hom inf_le_left o₀ - c.point (ofAdd χ) * chartAlgRes X.hom inf_le_right o₁ := by
  intro he
  have := CurveBridge.isIntegral X.hom
  have : Nonempty U₀ := hne.map fun y ↦ ⟨y.1, y.2.1⟩
  have : Nonempty U₁ := hne.map fun y ↦ ⟨y.1, y.2.2⟩
  have hx : ratPointImage x ∈ U₁ := by
    refine (Opens.mem_sup.1 (hcov.ge (Opens.mem_top (ratPointImage x)))).resolve_left fun hx ↦ ?_
    obtain ⟨p, hp⟩ := h₀.range_fromSpec.ge hx
    exact q.ne_point p ((congrArg (fun f ↦ f.left p) hc₀).trans hp)
  let f : chartAlg X.hom (U₀ ⊓ U₁) →+* FunctionField X :=
    (X.left.germToFunctionField (U₀ ⊓ U₁)).hom
  let f₀ : chartAlg X.hom U₀ →+* FunctionField X := (X.left.germToFunctionField U₀).hom
  let f₁ : chartAlg X.hom U₁ →+* FunctionField X := (X.left.germToFunctionField U₁).hom
  have hf₀ (a) : f (chartAlgRes X.hom inf_le_left a) = f₀ a :=
    X.left.presheaf.germ_res_apply (homOfLE inf_le_left) _ _ a
  have hf₁ (a) : f (chartAlgRes X.hom inf_le_right a) = f₁ a :=
    X.left.presheaf.germ_res_apply (homOfLE inf_le_right) _ _ a
  let u : FunctionField X := f (c.point (ofAdd χ))
  have hu : u ≠ 0 := (((Group.isUnit (ofAdd χ)).map c.point).map f).ne_zero
  obtain ⟨η, hη, hdiv⟩ : ∃ η : Ω[FunctionField X⁄k], η ≠ 0 ∧
      ∀ y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X,
        (ratPointImage y ∈ U₀ → formDivisor η (FunctionField.place y) = 0) ∧
        (ratPointImage y ∈ U₁ →
          formDivisor η (FunctionField.place y) = -ord (FunctionField.place y) u) := by
    obtain ⟨e₀, e₁, he₀, he₁, hu⟩ := c.exists_frames h₀ h₁ h hc₀ hc₁ χ
    obtain ⟨η, hη, h⟩ := exists_formDivisor_eq X.hom φ hcov he₀ he₁ hu
    exact ⟨η, hη, fun y ↦ h ⟨_, isClosed_singleton_ratPointImage y⟩⟩
  have hreg {y : Place k (FunctionField X)} {ω : Ω[FunctionField X⁄k]} (hω : ω ≠ 0)
      (h : formDivisor ω y = 0) : ω ∈ regularForms y := by
    rw [← one_smul (FunctionField X) ω, smul_mem_regularForms_iff y hω, ← formDivisor_apply, h,
      mem_ordGE]
    simp
  have hω : u • η ≠ 0 := smul_ne_zero hu hη
  have hω₁ {y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} (hy : ratPointImage y ∈ U₁) :
      formDivisor (u • η) (FunctionField.place y) = 0 := by
    rw [formDivisor_smul hu hη, Finsupp.add_apply, principal_apply, (hdiv y).2 hy, add_neg_cancel]
  have hsum : f₀ o₀ • η - (f₁ q.parameter)⁻¹ • u • η = f₁ o₁ • u • η := by
    have h₂ := congrArg f he
    have h₃ : f (((c.isUnit_parameter q).unit⁻¹ : (chartAlg X.hom (U₀ ⊓ U₁))ˣ) :
        chartAlg X.hom (U₀ ⊓ U₁)) = (f₁ q.parameter)⁻¹ :=
      (map_units_inv f _).trans (congrArg (·⁻¹) (hf₁ q.parameter))
    rw [map_mul, map_sub, map_mul, h₃, hf₀, hf₁] at h₂
    rw [smul_smul, smul_smul, ← sub_smul]
    congr 1
    linear_combination -h₂
  refine not_forall_mem_regularForms (ord_parameter h₁ hc₁ q hx) hω (hω₁ hx)
    (hsum ▸ smul_mem_regularForms (SatakeTheory.MainEquivalence.germToFunctionField_mem_ring o₁ hx)
      (hreg hω (hω₁ hx))) fun z hz ↦ ?_
  obtain ⟨y, rfl⟩ := FunctionField.exists_place_eq z
  rcases Opens.mem_sup.1 (hcov.ge (Opens.mem_top (ratPointImage y))) with hy | hy
  · exact smul_mem_regularForms (SatakeTheory.MainEquivalence.germToFunctionField_mem_ring o₀ hy)
      (hreg hη ((hdiv y).1 hy))
  · rw [sub_eq_iff_eq_add.1 hsum]
    have hr := hreg hω (hω₁ hy)
    refine add_mem (smul_mem_regularForms
      (SatakeTheory.MainEquivalence.germToFunctionField_mem_ring o₁ hy) hr)
      (smul_mem_regularForms ?_ hr)
    have hb : ratPointImage y ∈ X.left.basicOpen q.parameter := by
      obtain ⟨p, hp⟩ := h₁.range_fromSpec.ge hy
      by_contra hb
      have hp' : q.parameter ∈ p.asIdeal := by
        by_contra hn
        exact hb (hp ▸ (h₁.fromSpec_preimage_basicOpen q.parameter).ge hn)
      refine hz (congrArg (toPlace X.hom) (Subtype.ext (hp.symm.trans ?_)))
      exact (congrArg (fun f ↦ f.left p) hc₁).symm.trans ((q.eq_point_iff p).2 hp')
    have h₂ := (mem_basicOpen_iff_ord X.hom q.parameter
      ⟨_, isClosed_singleton_ratPointImage y⟩ hy).1 hb
    refine mem_ring_of_ord_nonneg _ ?_
    rw [ord_inv]
    exact (neg_eq_zero.2 h₂.2).ge

end LanglandsStatement

end
