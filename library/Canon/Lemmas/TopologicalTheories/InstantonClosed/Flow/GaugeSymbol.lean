/-
The fields of isometries of gauge transformations on pairs of forms.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.GaugeFlow
import Canon.Lemmas.InstantonFloer.Closed.HessianSymbol

/-!
# Gauge transformations on the values of pairs

A pair of forms at a point is a vector of `ℍ⁴`.  Every real linear map of the quaternions acts on
it component by component and commutes with the symbol of the extended Hessian.  For a gauge
transformation `g` the conjugation by `g` is the left multiplication by `g` and the same
multiplication read after the quaternion conjugation, so its flow is twice that of the left
multiplication.

## Main definitions

* `FarTopology.InstantonClosed.componentMap`: a linear map applied to each component.
* `FarTopology.InstantonClosed.leftFlow`: the flow of the left multiplication by a gauge
  transformation.

## Main results

* `FarTopology.InstantonClosed.leftFlow_mul`: additivity.
* `FarTopology.InstantonClosed.gaugeFlow_conjugation`: the flow of the conjugation.
-/

open Set Filter MeasureTheory Manifold Module ContinuousLinearMap
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

/-- The values of pairs of forms at a point. -/
abbrev PairSpace : Type := PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])

/-- The symbol of the extended Hessian is a Clifford system. -/
theorem isCliffordSystem_hessianSymbol : IsCliffordSystem hessianSymbol :=
  ⟨inner_hessianSymbol, hessianSymbol_clifford⟩

/-- A linear map of the quaternions applied to each component, linear in the map. -/
def componentMap : (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) →L[ℝ] PairSpace →L[ℝ] PairSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L => ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm :
          (Fin 4 → ℍ[ℝ]) →L[ℝ] PairSpace) ∘L
        ContinuousLinearMap.pi fun k => L ∘L PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) k
      map_add' := fun L L' => by
        ext v k : 2
        simp
      map_smul' := fun c L => by
        ext v k : 2
        simp }

/-- The components of the image. -/
@[simp]
theorem componentMap_apply (L : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (v : PairSpace) (k : Fin 4) :
    componentMap L v k = L (v k) := rfl

/-- An isometric map of the components is an isometry. -/
theorem norm_componentMap {L : ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hL : ∀ q, ‖L q‖ = ‖q‖) (v : PairSpace) :
    ‖componentMap L v‖ = ‖v‖ := by
  simp [PiLp.norm_eq_of_L2, hL]

/-- Maps of the components commute with the symbol. -/
theorem componentMap_hessianSymbol (L : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a : Fin 3) (v : PairSpace) :
    componentMap L (hessianSymbol a v) = hessianSymbol a (componentMap L v) := by
  ext k : 1
  fin_cases a <;> fin_cases k <;> simp [hessianSymbol]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A smooth field of isometries of the quaternions with smooth inverse gives a gauge field. -/
theorem isGaugeField_componentMap {L L' : M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hL : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ L)
    (hL' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ L') (hn : ∀ x q, ‖L x q‖ = ‖q‖)
    (hinv : ∀ x q, L x (L' x q) = q) :
    IsGaugeField (I := 𝓡 3) hessianSymbol (fun x => componentMap (L x))
      (fun x => componentMap (L' x)) :=
  ⟨(componentMap.contMDiff.comp hL :), (componentMap.contMDiff.comp hL' :),
    fun x => norm_componentMap (hn x), fun x v => by ext k : 1; simp [hinv],
    fun x => componentMap_hessianSymbol (L x)⟩

variable [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The left multiplication by a gauge transformation is a gauge field. -/
theorem isGaugeField_leftMul {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) :
    IsGaugeField (I := 𝓡 3) hessianSymbol
      (fun x => componentMap (ContinuousLinearMap.mul ℝ ℍ[ℝ] (g x)))
      (fun x => componentMap (ContinuousLinearMap.mul ℝ ℍ[ℝ] (star (g x)))) := by
  refine isGaugeField_componentMap ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contMDiff.comp hg.1)
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contMDiff.comp (star_mem_gaugeGroup hg).1)
    (fun x q => by simp [hg.2 x]) fun x q => ?_
  simp [← mul_assoc, mul_star_of_mem_gaugeGroup hg x]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The conjugation `q ↦ g q ḡ` by a gauge transformation is a gauge field. -/
theorem isGaugeField_conjugation {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) :
    IsGaugeField (I := 𝓡 3) hessianSymbol
      (fun x => componentMap (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (g x) (star (g x))))
      (fun x => componentMap (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (star (g x)) (g x))) := by
  have hB : ContDiff ℝ ∞ fun r : ℍ[ℝ] × ℍ[ℝ] =>
      ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] r.1 r.2 :=
    (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ]).isBoundedBilinearMap.contDiff
  have hb : ∀ {p q : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ p →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞
        (fun x => ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (p x) (q x)) := fun {p q} hp hq =>
    hB.comp_contMDiff (f := fun x => (p x, q x)) (hp.prodMk_space hq)
  have hs := (star_mem_gaugeGroup hg).1
  refine isGaugeField_componentMap (hb hg.1 hs) (hb hs hg.1)
    (fun x q => by simp [hg.2 x]) fun x q => ?_
  simp [mul_assoc, mul_star_of_mem_gaugeGroup hg x]
  simp [← mul_assoc, mul_star_of_mem_gaugeGroup hg x]

/-- The quaternion conjugation of each component, an isometry. -/
def componentStar : PairSpace ≃ₗᵢ[ℝ] PairSpace :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ : Fin 4 =>
    { toFun := star
      invFun := star
      map_add' := star_add
      map_smul' := fun c q => Quaternion.star_smul c q
      left_inv := star_star
      right_inv := star_star
      norm_map' := fun q => norm_star q }

/-- The components of the conjugate. -/
@[simp]
theorem componentStar_apply (v : PairSpace) (k : Fin 4) : componentStar v k = star (v k) := rfl

/-- The conjugation is its own inverse. -/
@[simp]
theorem componentStar_symm_apply (v : PairSpace) (k : Fin 4) :
    componentStar.symm v k = star (v k) := rfl

/-- The conjugation commutes with the symbol. -/
theorem componentStar_hessianSymbol (a : Fin 3) (v : PairSpace) :
    componentStar (hessianSymbol a v) = hessianSymbol a (componentStar v) := by
  ext k : 1
  fin_cases a <;> fin_cases k <;> simp [hessianSymbol]

/-- The inverse of the conjugation commutes with the symbol. -/
theorem componentStar_symm_hessianSymbol (a : Fin 3) (v : PairSpace) :
    componentStar.symm (hessianSymbol a v) = hessianSymbol a (componentStar.symm v) := by
  ext k : 1
  fin_cases a <;> fin_cases k <;> simp [hessianSymbol]

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  {A : M → Matrix (Fin 3) (Fin 3) ℝ} (hA : IsFrameChange (I := 𝓡 3) A)

/-- The flow of the left multiplication by a gauge transformation, for the operator of Dirac type
of a frame change. -/
def leftFlow {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) : ℤ :=
  gaugeFlow e.isFrame hA (isGaugeField_leftMul hg)

/-- **The flow of left multiplications is additive.** -/
theorem leftFlow_mul {g h : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) (hh : h ∈ gaugeGroup M) :
    leftFlow e hA (mul_mem_gaugeGroup hg hh) = leftFlow e hA hg + leftFlow e hA hh := by
  rw [leftFlow, gaugeFlow_congr isCliffordSystem_hessianSymbol e.isFrame hA
    (isGaugeField_leftMul (mul_mem_gaugeGroup hg hh))
    ((isGaugeField_leftMul hg).comp (isGaugeField_leftMul hh)) fun x v => by
      ext k : 1; simp [mul_assoc]]
  exact gaugeFlow_comp isCliffordSystem_hessianSymbol e.isFrame hA _ _

omit [T2Space M] in
/-- Gauge transformations with one graph have one flow. -/
theorem leftFlow_congr {g h : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) (hh : h ∈ gaugeGroup M)
    (heq : ∀ x, g x = h x) : leftFlow e hA hg = leftFlow e hA hh := by
  obtain rfl : g = h := funext heq
  rfl

/-- A constant gauge transformation has no flow. -/
theorem leftFlow_const {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) (hc : ∀ x y, g x = g y) :
    leftFlow e hA hg = 0 :=
  gaugeFlow_const isCliffordSystem_hessianSymbol e.isFrame hA _ fun x y => by simp [hc x y]

/-- The conjugate gauge transformation has the opposite flow. -/
theorem leftFlow_star {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) :
    leftFlow e hA (star_mem_gaugeGroup hg) = -leftFlow e hA hg := by
  have h1 := leftFlow_mul e hA hg (star_mem_gaugeGroup hg)
  rw [leftFlow_const e hA (mul_mem_gaugeGroup hg (star_mem_gaugeGroup hg)) fun x y => by
    simp [mul_star_of_mem_gaugeGroup hg]] at h1
  omega

/-- **The flow of the conjugation is twice that of the left multiplication.** -/
theorem gaugeFlow_conjugation {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) :
    gaugeFlow e.isFrame hA (isGaugeField_conjugation hg) = 2 * leftFlow e hA hg := by
  have hσ := isCliffordSystem_hessianSymbol
  have hl := isGaugeField_leftMul hg
  have hc := isGaugeField_const (I := 𝓡 3) (M := M) componentStar componentStar_hessianSymbol
  have hc' := isGaugeField_const (I := 𝓡 3) (M := M) componentStar.symm
    componentStar_symm_hessianSymbol
  rw [gaugeFlow_congr hσ e.isFrame hA (isGaugeField_conjugation hg)
    (hl.comp ((hc.comp hl).comp hc')) fun x v => by ext k : 1; simp [mul_assoc],
    gaugeFlow_comp hσ e.isFrame hA hl ((hc.comp hl).comp hc'),
    gaugeFlow_conj hσ e.isFrame hA hl componentStar componentStar_hessianSymbol
      componentStar_symm_hessianSymbol]
  rw [leftFlow]
  ring

end FarTopology.InstantonClosed
