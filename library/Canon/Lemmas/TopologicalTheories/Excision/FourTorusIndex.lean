/-
The index of the product connection on the four-torus.
-/
import Canon.Lemmas.TopologicalTheories.Excision.FourTorusCobordism
import Canon.Lemmas.TopologicalTheories.Excision.FourTorusForms
import Canon.Lemmas.TopologicalTheories.Excision.TorusSobolev

/-!
# The product connection on the four-torus

The linearised operator at the product connection on the four-torus is the divergence with half the
self-dual curl.  Between the Sobolev spaces it is onto up to constants and its kernel consists of
constants, so the product connection has index zero and is not regular, and the torus is not good.

## Main results

* `FarTopology.Excision.FourTorus.hasIndex_product`: the index is zero.
* `FarTopology.Excision.FourTorus.not_isRegular_product`,
  `FarTopology.Excision.FourTorus.not_isGood_torus`: it is not regular, and the torus is not good.
-/

noncomputable section

namespace FarTopology.Excision.FourTorus

open scoped Manifold ContDiff Topology Matrix
open Set Filter
open InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel InstantonWeb.EmptyModel
open EllipticTorus (IsPeriodic partialAlong IsSmoothPeriodic divCurl IsSobolevLimit
  exists_divCurl_eq_sobolev eq_const_of_divCurl_eq_sobolev)
open SingularInstanton (Border IsLinearOn)

attribute [local instance] isEmpty_emptyLink

/-! ### Sobolev spaces -/

/-- The values of a 1-form with given components. -/
def formMap : (Fin 4 → Fin 3 → ℝ) →L[ℝ] (Fin 4 → End3) :=
  ContinuousLinearMap.pi fun μ => ofTriple.comp (ContinuousLinearMap.proj μ)

theorem formOf_eq_fieldOf (F : Components) : formOf F = fieldOf formMap F :=
  funext fun i => funext fun z => funext fun μ => by
    by_cases hz : z ∈ torusAtlas.domain i <;> simp [formOf, fieldOf, formMap, hz]

/-- The components of the values of a 1-form. -/
def formMapInv : (Fin 4 → End3) →L[ℝ] (Fin 4 → Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun μ => toTriple.comp (ContinuousLinearMap.proj μ)

theorem formMapInv_formMap (a : Fin 4 → Fin 3 → ℝ) : formMapInv (formMap a) = a :=
  funext fun μ => by simp [formMap, formMapInv, toTriple_ofTriple]

/-- The values of a section and a self-dual 2-form with given components. -/
def valueMap : (Fin 4 → Fin 3 → ℝ) →L[ℝ] End3 × (Fin 4 → Fin 4 → End3) :=
  LinearMap.toContinuousLinearMap
    { toFun a := (ofTriple (a 0), fun μ ν => ofTriple (sdMatrix (a 1) (a 2) (a 3) μ ν))
      map_add' a b := Prod.ext (by simp) (funext fun μ => funext fun ν => by
        fin_cases μ <;> fin_cases ν <;> simp [sdMatrix] <;> abel)
      map_smul' r a := Prod.ext (by simp) (funext fun μ => funext fun ν => by
        fin_cases μ <;> fin_cases ν <;> simp [sdMatrix, smul_zero_end]) }

theorem valueAt_valueOf (g : Components) : valueAt (valueOf g) = fieldOf valueMap g :=
  funext fun i => funext fun z => by
    by_cases hz : z ∈ torusAtlas.domain i
    · simp [valueAt, valueOf, fieldOf, valueMap, hz]
    · refine Prod.ext ?_ (funext fun μ => funext fun ν => ?_) <;>
        simp [valueAt, valueOf, fieldOf, hz]

/-- The components of the values of a pair. -/
def valueMapInv : End3 × (Fin 4 → Fin 4 → End3) →L[ℝ] (Fin 4 → Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun v := ![toTriple v.1, toTriple (v.2 0 1), toTriple (v.2 0 2), toTriple (v.2 0 3)]
      map_add' a b := funext fun k => by fin_cases k <;> simp
      map_smul' r a := funext fun k => by fin_cases k <;> simp }

theorem valueMapInv_valueMap (a : Fin 4 → Fin 3 → ℝ) : valueMapInv (valueMap a) = a :=
  funext fun k => by
    fin_cases k <;> simp [valueMap, valueMapInv, toTriple_ofTriple, sdMatrix]

section Spaces

variable {M M' : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] {Z : Set M} {Z' : Set M'}
  {A₃ : BifoldAtlas 3 (𝓡 3) M Z} {A₃' : BifoldAtlas 3 (𝓡 3) M' Z'} {g₃ : BifoldMetric A₃}
  {g₃' : BifoldMetric A₃'} {collar : ℝ × M → Torus} {collar' : ℝ × M' → Torus}
  [IsEmpty A₃.Index] [IsEmpty A₃'.Index] (e : CylindricalEnd torusMetric g₃ collar (Iio (-1)))
  (e' : CylindricalEnd torusMetric g₃' collar' (Ioi 1)) (ε : ℝ) {P : BifoldBundle torusAtlas}
  {S : Set Components} (hS : ∀ F ∈ S, ∀ μ, ContDiff ℝ ∞ (F μ))
include hS

/-- The 1-forms in the weighted Sobolev spaces are those with components in `L²₅`, for the smooth
components `S` of the smooth 1-forms. -/
theorem weightedForms_eq (h1 : ∀ F ∈ S, P.IsOneForm (formOf F))
    (h2 : ∀ u, P.IsOneForm u → ∃ F ∈ S, u = formOf F) :
    weightedForms e e' P ε = formOf '' {F | IsSobolevLimit 5 S F} := by
  ext u
  constructor
  · rintro ⟨φ, hφ, h⟩
    choose ψ hψ he using fun n => h2 _ (hφ n).1
    obtain rfl : φ = fun n => fieldOf formMap (ψ n) := funext fun n => by
      rw [he, formOf_eq_fieldOf]
    obtain ⟨G, rfl, hG⟩ := exists_isSobolevLimit formMapInv_formMap (fun n => hS _ (hψ n)) h
    exact ⟨G, ⟨ψ, hψ, hG⟩, formOf_eq_fieldOf G⟩
  · rintro ⟨F, ⟨ψ, hψ, h, hc⟩, rfl⟩
    have ht := tendsToIn_fieldOf (e := e) (e' := e') (ε := ε) formMap (fun n => hS _ (hψ n)) h hc
    simp only [← formOf_eq_fieldOf] at ht
    exact ⟨_, fun n => ⟨h1 _ (hψ n), univ, isCompact_univ, fun _ _ _ h => (h (mem_univ _)).elim⟩,
      ht⟩

/-- The pairs in the weighted Sobolev spaces are those with components in `L²₄`. -/
theorem weightedValues_eq (h1 : ∀ g ∈ S, P.IsZeroForm (valueOf g).1 ∧ P.IsTwoForm (valueOf g).2 ∧
      ∀ i, ∀ z ∈ torusAtlas.domain i, ∀ μ ν,
        selfDual torusMetric (valueOf g).2 i z μ ν = (valueOf g).2 i z μ ν)
    (h2 : ∀ v : FrameZeroForm torusAtlas × FrameTwoForm torusAtlas, P.IsZeroForm v.1 →
      P.IsTwoForm v.2 → (∀ i, ∀ z ∈ torusAtlas.domain i, ∀ μ ν,
        selfDual torusMetric v.2 i z μ ν = v.2 i z μ ν) → ∃ g ∈ S, v = valueOf g) :
    weightedValues e e' P ε = valueOf '' {g | IsSobolevLimit 4 S g} := by
  ext v
  constructor
  · rintro ⟨φ, hφ, h⟩
    choose ψ hψ he using fun n => h2 _ (hφ n).1 (hφ n).2.1 (hφ n).2.2.1
    have hf : (fun n => valueAt (φ n)) = fun n => fieldOf valueMap (ψ n) := funext fun n => by
      rw [he, valueAt_valueOf]
    rw [hf] at h
    obtain ⟨G, hv, hG⟩ := exists_isSobolevLimit valueMapInv_valueMap (fun n => hS _ (hψ n)) h
    exact ⟨G, ⟨ψ, hψ, hG⟩, ext_valueAt fun i z => by rw [valueAt_valueOf, hv]⟩
  · rintro ⟨g, ⟨ψ, hψ, h, hc⟩, rfl⟩
    have ht := tendsToIn_fieldOf (e := e) (e' := e') (ε := ε) valueMap (fun n => hS _ (hψ n)) h hc
    simp only [← valueAt_valueOf] at ht
    exact ⟨fun n => valueOf (ψ n), fun n => ⟨(h1 _ (hψ n)).1, (h1 _ (hψ n)).2.1, (h1 _ (hψ n)).2.2,
      univ, isCompact_univ, fun _ _ _ h => (h (mem_univ _)).elim⟩, ht⟩

end Spaces

/-! ### The operator -/

/-- The components of a 1-form of class `C¹` are differentiable. -/
theorem differentiable_of_isC1 {P : BifoldBundle torusAtlas} {F : Components}
    (h : IsC1 P (formOf F)) (ν : Fin 4) : Differentiable ℝ (F ν) := fun x => by
  let E := (EuclideanSpace.equiv (Fin 4) ℝ).symm
  have hx : E x ∈ torusAtlas.domain (E x) := Metric.mem_ball_self (by norm_num)
  have h1 : DifferentiableAt ℝ (fun y => toTriple (formOf F (E x) (E y) ν)) x :=
    toTriple.differentiableAt.comp x ((differentiableAt_pi.1
      (h.differentiableAt (E x) (E x) hx) ν).comp x E.differentiableAt)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [E.continuous.continuousAt.preimage_mem_nhds
    ((torusAtlas.isOpen_domain (E x)).mem_nhds hx)] with y hy
  simp only [formOf, LinearMap.coe_mk, AddHom.coe_mk, if_pos (mem_preimage.1 hy)]
  exact (toTriple_ofTriple _).symm

/-- The last three components are halved. -/
def halfMap : (Fin 4 → Fin 3 → ℝ) →L[ℝ] (Fin 4 → Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun k => (if k = 0 then (1 : ℝ) else 2⁻¹) • ContinuousLinearMap.proj k

/-- Without a perturbation the linearised operator at the product connection is the divergence with
half the self-dual curl. -/
theorem operator_formOf {F : Components} (hF : ∀ ν, Differentiable ℝ (F ν)) :
    CobordismData.linearised.operator torusMetric 0 (fun _ => 0) (formOf F) =
      valueOf fun k x => halfMap (fun j => divCurl F j x) k := by
  have hp : ∀ (μ ν : Fin 4) (i : torusAtlas.Index) (z : Coord 4), z ∈ torusAtlas.domain i →
      pderiv μ (fun y => formOf F i y ν) z = ofTriple (partialAlong μ (F ν) z.ofLp) := by
    intro μ ν i z hz
    have he : (fun y => formOf F i y ν) =ᶠ[𝓝 z] fun y => ofTriple (F ν y.ofLp) := by
      filter_upwards [(torusAtlas.isOpen_domain i).mem_nhds hz] with y hy
      simp [formOf, hy]
    rw [pderiv, he.fderiv_eq]
    have h := (ofTriple.hasFDerivAt.comp z
      ((hF ν z.ofLp).hasFDerivAt.comp z (EuclideanSpace.equiv (Fin 4) ℝ).hasFDerivAt))
    erw [h.fderiv]
    rfl
  refine Prod.ext (funext fun i => funext fun z => ?_)
    (funext fun i => funext fun z => funext fun μ => funext fun ν => ?_)
  · by_cases hz : z ∈ torusAtlas.domain i
    · simp only [CobordismData.linearised.operator, valueOf, LinearMap.coe_mk, AddHom.coe_mk,
        if_pos hz, FlatChart.covAdjoint_flat (g := torusMetric) (fun _ => rfl)
          (show (0 : FrameOneForm torusAtlas) i z = 0 from rfl)]
      simp [hp _ _ i z hz, Fin.sum_univ_four, divCurl, add_assoc, halfMap]
    · simp [CobordismData.linearised.operator, valueOf, hz]
  · by_cases hz : z ∈ torusAtlas.domain i
    · have hz0 : (0 : FrameOneForm torusAtlas) i z = 0 := rfl
      simp only [CobordismData.linearised.operator, valueOf, LinearMap.coe_mk, AddHom.coe_mk,
        if_pos hz]
      rw [selfDual_matrix _ _ _ fun a b => by simp [FlatChart.covCurl_flat hz0]]
      simp only [FlatChart.covCurl_flat hz0, hp _ _ i z hz, ofTriple_sdMatrix]
      fin_cases μ <;> fin_cases ν <;> simp [sdMatrix, divCurl, halfMap] <;> module
    · simp [CobordismData.linearised.operator, valueOf, hz]

/-! ### The product connection -/

variable (α β : MarkedConnection baseAtlas univ (∅ : Set NoPoints)) (ε : ℝ)

/-- The manifold with no points has no charts. -/
theorem isEmpty_index : IsEmpty
    (emptyData (⊥ : AddSubgroup (signClasses NoPoints))).atlas.Index := ⟨fun i => i.elim⟩

attribute [local instance] isEmpty_index

/-- Smooth periodic components. -/
abbrev periodic : Set Components := {F | IsSmoothPeriodic F}

/-- The variations are the 1-forms with periodic components in `L²₅`. -/
theorem variations_product :
    torusCobordism.variations (waveConnection 1 0) ε =
      formOf '' {F | IsSobolevLimit 5 periodic F} :=
  weightedForms_eq _ _ ε (fun _ hF μ => (hF μ).2) (fun _ => isOneForm_formOf)
    fun _ => exists_formOf

/-- The values are the pairs with periodic components in `L²₄`. -/
theorem values_product :
    torusCobordism.values (waveConnection 1 0) ε =
      valueOf '' {g | IsSobolevLimit 4 periodic g} :=
  weightedValues_eq _ _ ε (fun _ hg μ => (hg μ).2) (fun _ => valueOf_spec)
    fun _ => exists_valueOf

/-- Components in `L²₅` are differentiable. -/
theorem differentiable_product {F : Components} (hF : IsSobolevLimit 5 periodic F) (ν : Fin 4) :
    Differentiable ℝ (F ν) :=
  differentiable_of_isC1 (P := torusBundle) (isC1_of_mem_weightedForms
    ((variations_product 0).superset ⟨F, hF, rfl⟩)) ν

/-- The linearised operator at the product connection on periodic components. -/
theorem linearised_formOf {F : Components} (hF : IsSobolevLimit 5 periodic F) :
    torusCobordism.linearised α β (waveConnection 1 0) (formOf F) =
      valueOf fun k x => halfMap (fun j => divCurl F j x) k := by
  rw [ClosedCobordism.linearised_eq torusCobordism α β (waveConnection 1 0)
    (isC1_of_mem_weightedForms ((variations_product 0).superset ⟨F, hF, rfl⟩)),
    show (waveConnection 1 0).form = 0 from waveForm_zero 1]
  exact operator_formOf (differentiable_product hF)

/-- It maps the variations into the values. -/
theorem mapsTo_product : MapsTo (torusCobordism.linearised α β (waveConnection 1 0))
    (torusCobordism.variations (waveConnection 1 0) ε)
    (torusCobordism.values (waveConnection 1 0) ε) := fun u hu => by
  obtain ⟨F, hF, rfl⟩ := (variations_product ε).subset hu
  rw [linearised_formOf α β hF]
  have hsm : ∀ F ∈ periodic, ∀ μ, ContDiff ℝ ∞ (F μ) := fun F hF μ => (hF μ).2
  exact (values_product ε).superset ⟨_, IsSobolevLimit.map (S' := periodic) hsm halfMap
    (fun F hF μ => ⟨(IsPeriodic.comp (fun x n => funext fun ν => (hF ν).1 x n) fun a => halfMap a μ),
      contDiff_pi.1 (halfMap.contDiff.comp (contDiff_pi.2 fun ν => (hF ν).2)) μ⟩)
    (IsSobolevLimit.divCurl hsm (fun _ => EllipticTorus.isSmoothPeriodic_divCurl)
      (differentiable_product hF) hF), rfl⟩

/-! ### The framing by constants -/

/-- The twelve components of a constant: form degree and coordinate of the triple. -/
def slot : Fin 4 × Fin 3 ≃ Fin 12 := finProdFinEquiv

/-- The constant with one component one. -/
def unit (j : Fin 12) : Fin 4 → Fin 3 → ℝ :=
  fun k l => if slot (k, l) = j then 1 else 0

/-- The border by the constants: they are added on the right and read at the origin on the
left. -/
def constBorder : Border (FrameOneForm torusAtlas)
    (FrameZeroForm torusAtlas × FrameTwoForm torusAtlas) :=
  ⟨12, 12, fun j => valueOf fun k _ => halfMap (unit j) k,
    fun u j => ∑ μ, innerEnd (u (0 : Coord 4) 0 μ) (ofTriple (unit j μ)), 0⟩

/-- The border reads the component of a slot. -/
theorem Q_formOf (F : Components) (k : Fin 4) (l : Fin 3) :
    constBorder.Q (formOf F) (slot (k, l)) = F k 0 l := by
  show ∑ μ, innerEnd (formOf F (0 : Coord 4) 0 μ) (ofTriple (unit (slot (k, l)) μ)) = _
  have e : ∀ μ, formOf F (0 : Coord 4) 0 μ = ofTriple (F μ 0) := fun μ =>
    if_pos (Metric.mem_ball_self (by norm_num))
  simp [e, innerEnd_ofTriple, unit, slot.injective.eq_iff, ite_and, Finset.sum_ite_eq']

/-- Constants are the sums of their components. -/
theorem sum_unit (p : Fin 12 → ℝ) : ∑ j, p j • unit j = fun k l => p (slot (k, l)) := by
  funext k l
  simp [Finset.sum_apply, unit]

/-- The added vectors give constant values. -/
theorem sum_ψ (p : Fin 12 → ℝ) : ∑ j, p j • constBorder.ψ j =
    valueOf fun k _ => halfMap (fun k l => p (slot (k, l))) k := by
  show ∑ j, p j • valueOf (fun k _ => halfMap (unit j) k) = _
  rw [← Finset.sum_congr rfl fun j _ => map_smul valueOf (p j) _, ← map_sum]
  refine congrArg valueOf (funext fun k => funext fun x => ?_)
  rw [← sum_unit, map_sum]
  simp [Finset.sum_apply]

/-- Components with the last three doubled. -/
def doubleMap : (Fin 4 → Fin 3 → ℝ) →L[ℝ] (Fin 4 → Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun k => (if k = 0 then (1 : ℝ) else 2) • ContinuousLinearMap.proj k

theorem doubleMap_apply (a : Fin 4 → Fin 3 → ℝ) (k : Fin 4) :
    doubleMap a k = (if k = 0 then (1 : ℝ) else 2) • a k := rfl

theorem halfMap_doubleMap (a : Fin 4 → Fin 3 → ℝ) : halfMap (doubleMap a) = a := by
  funext k
  by_cases hk : k = 0 <;> simp [halfMap, doubleMap, hk]

theorem doubleMap_halfMap (a : Fin 4 → Fin 3 → ℝ) : doubleMap (halfMap a) = a := by
  funext k
  by_cases hk : k = 0 <;> simp [halfMap, doubleMap, hk]

/-- Constants may be added under the operator. -/
theorem divCurl_add_const (F : Components) (w : Fin 4 → Fin 3 → ℝ) :
    divCurl (fun k x => F k x + w k) = divCurl F := by
  have hp : ∀ i k, partialAlong i (fun x => F k x + w k) = partialAlong i (F k) := fun i k =>
    funext fun x => by simp [partialAlong]
  funext k x
  fin_cases k <;> simp [divCurl, hp]

/-- The border frames the linearised operator. -/
theorem isFraming_constBorder :
    constBorder.IsFraming (torusCobordism.linearised α β (waveConnection 1 0))
      (torusCobordism.variations (waveConnection 1 0) ε)
      (torusCobordism.values (waveConnection 1 0) ε) (oneFormEvals torusAtlas) := by
  have hadd : ∀ F ∈ periodic, ∀ G ∈ periodic, F + G ∈ periodic := fun F hF G hG k =>
    ⟨fun x n => by simp [(hF k).1 x n, (hG k).1 x n], (hF k).2.add (hG k).2⟩
  have hconst : ∀ w : Fin 4 → Fin 3 → ℝ, (fun k (_ : Fin 4 → ℝ) => w k) ∈ periodic := fun w k =>
    ⟨fun _ _ => rfl, contDiff_const⟩
  have hsm : ∀ F ∈ periodic, ∀ μ, ContDiff ℝ ∞ (F μ) := fun F hF μ => (hF μ).2
  refine ⟨fun j => (values_product ε).superset ⟨_, .of_mem (hconst _), rfl⟩,
    fun j => ⟨(0 : Coord 4), 0, fun μ => ofTriple (unit j μ),
      Metric.mem_ball_self (by norm_num), rfl⟩,
    fun u _ v _ => funext fun j => ?_, fun r u _ => funext fun j => ?_, fun f hf y => ?_⟩
  · show ∑ μ, innerEnd (u (0 : Coord 4) 0 μ + v (0 : Coord 4) 0 μ) (ofTriple (unit j μ)) =
      (∑ μ, innerEnd (u (0 : Coord 4) 0 μ) (ofTriple (unit j μ))) +
        ∑ μ, innerEnd (v (0 : Coord 4) 0 μ) (ofTriple (unit j μ))
    simp [innerEnd, inner_add_left, Finset.sum_add_distrib, add_div]
  · show ∑ μ, innerEnd (r • u (0 : Coord 4) 0 μ) (ofTriple (unit j μ)) =
      r * ∑ μ, innerEnd (u (0 : Coord 4) 0 μ) (ofTriple (unit j μ))
    simp [innerEnd, inner_smul_left, ← Finset.mul_sum, mul_div_assoc]
  obtain ⟨g, hg, rfl⟩ := (values_product ε).subset hf
  have hscale : ∀ F ∈ periodic, (fun μ x => doubleMap (fun ν => F ν x) μ) ∈ periodic :=
    fun F hF μ => ⟨fun x n => by simp only [doubleMap_apply, (hF μ).1 x n],
      show ContDiff ℝ ∞ fun x => (if μ = 0 then (1 : ℝ) else 2) • F μ x from
        (hF μ).2.const_smul _⟩
  obtain ⟨m, F, hF, he⟩ := exists_divCurl_eq_sobolev (IsSobolevLimit.map hsm doubleMap hscale hg)
  let w : Fin 4 → Fin 3 → ℝ := fun k l => y (slot (k, l)) - F k 0 l
  let G : Components := F + fun k _ => w k
  have hFw : IsSobolevLimit 5 periodic G := hF.add hsm hadd (.of_mem (hconst w))
  have hdw : divCurl G = divCurl F := divCurl_add_const F w
  have hG : ∀ k l, G k 0 l = y (slot (k, l)) := fun k l => by simp [G, w]
  let p : Fin 12 → ℝ := fun j => m (slot.symm j).1 (slot.symm j).2
  have hp : (fun k l => p (slot (k, l))) = m := by simp [p]
  refine ⟨(formOf G, p), ⟨(variations_product ε).superset ⟨_, hFw, rfl⟩,
    Prod.ext ?_ (funext fun j => ?_)⟩, ?_⟩
  · show torusCobordism.linearised α β _ (formOf G) +
      ∑ j, p j • constBorder.ψ j = valueOf g
    rw [linearised_formOf α β hFw, sum_ψ, ← map_add, hdw, hp]
    refine congrArg valueOf (funext fun k => funext fun x => ?_)
    have e : (fun j => divCurl F j x) + m = doubleMap fun ν => g ν x := funext fun j => by
      rw [Pi.add_apply, he, sub_add_cancel]
    show halfMap (fun j => divCurl F j x) k + halfMap m k = _
    rw [← Pi.add_apply, ← map_add, e, halfMap_doubleMap]
  · obtain ⟨⟨k, l⟩, rfl⟩ := slot.surjective j
    show constBorder.Q (formOf G) (slot (k, l)) + ((0 : Matrix _ _ ℝ) *ᵥ p) _ = _
    rw [Q_formOf, hG]
    simp
    rfl
  · rintro ⟨u, q⟩ ⟨hu, hx⟩
    obtain ⟨F', hF', rfl⟩ := (variations_product ε).subset hu
    have h1 : torusCobordism.linearised α β _ (formOf F') + ∑ j, q j • constBorder.ψ j =
        valueOf g := congrArg Prod.fst hx
    rw [linearised_formOf α β hF', show ∑ j, q j • constBorder.ψ j = _ from sum_ψ q,
      ← map_add] at h1
    have h2 := valueOf_injective h1
    have h3 : ∀ k x, divCurl F' k x + (fun l => q (slot (k, l))) = divCurl F k x + m k :=
      fun k x => by
        have e : halfMap ((fun j => divCurl F' j x) + fun k l => q (slot (k, l))) =
            fun ν => g ν x := by
          rw [map_add]
          exact funext fun k => congrFun (congrFun h2 k) x
        have e' := congrFun (congrArg doubleMap e) k
        rw [doubleMap_halfMap] at e'
        rw [he, sub_add_cancel]
        exact e'
    have hsub : IsSobolevLimit 5 periodic fun k x => F' k x - G k x := by
      have hn : IsSobolevLimit 5 periodic fun μ x =>
          (-ContinuousLinearMap.id ℝ (Fin 4 → Fin 3 → ℝ)) (fun ν => G ν x) μ :=
        IsSobolevLimit.map hsm _ (fun H hH μ => ⟨fun x n => by simp [(hH μ).1 x n], (hH μ).2.neg⟩)
          hFw
      have e : (fun k x => F' k x - G k x) = F' + fun μ x =>
          (-ContinuousLinearMap.id ℝ (Fin 4 → Fin 3 → ℝ)) (fun ν => G ν x) μ :=
        funext fun k => funext fun x => sub_eq_add_neg _ _
      rw [e]
      exact IsSobolevLimit.add hsm hadd hF' hn
    obtain ⟨hc, hm⟩ := eq_const_of_divCurl_eq_sobolev hsub
        (m := fun k => m k - fun l => q (slot (k, l))) fun k x => by
      rw [EllipticTorus.divCurl_sub_of_differentiable (differentiable_product hF')
        (differentiable_product hFw), hdw]
      have := h3 k x
      rw [sub_eq_sub_iff_add_eq_add, this, add_comm]
    have hq : q = p := funext fun j => by
      obtain ⟨⟨k, l⟩, rfl⟩ := slot.surjective j
      have := congrFun (congrFun hm k) l
      simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
      simp [p, this]
    refine Prod.ext (congrArg formOf (funext fun k => funext fun x => sub_eq_zero.1 ?_)) hq
    refine (hc k x).trans (sub_eq_zero.2 (funext fun l => ?_))
    have h3 := congrFun (congrArg Prod.snd hx) (slot (k, l))
    change constBorder.Q (formOf F') (slot (k, l)) + ((0 : Matrix _ _ ℝ) *ᵥ q) _ = _ at h3
    simp [Q_formOf] at h3
    rw [hG]
    exact (add_zero _).symm.trans h3

/-- The product connection on the torus has the index zero. -/
theorem hasIndex_product : torusCobordism.HasIndex α β (waveConnection 1 0) 0 :=
  .of_forall fun ε => ⟨ClosedCobordism.isLinearOn torusCobordism α β (waveConnection 1 0) ε,
    constBorder, sub_self _, isFraming_constBorder α β ε⟩

/-- It is not regular: the constants are no values of the operator. -/
theorem not_isRegular_product : ¬ torusCobordism.IsRegular α β (waveConnection 1 0) := fun h => by
  obtain ⟨ε, -, b, hm, hf⟩ := h.exists
  have : IsEmpty (Fin b.m) := ⟨fun j => absurd j.2 (by omega)⟩
  have hg : (fun _ _ => 1 : Components) ∈ periodic := fun _ => ⟨fun _ _ => rfl, contDiff_const⟩
  obtain ⟨⟨u, p⟩, ⟨hu, hx⟩, -⟩ :=
    hf.2.2.2.2 _ ((values_product ε).superset ⟨_, .of_mem hg, rfl⟩) 0
  obtain ⟨F, hF, rfl⟩ := (variations_product ε).subset hu
  have h1 : torusCobordism.linearised α β _ (formOf F) + ∑ j, p j • b.ψ j =
      valueOf fun _ _ => 1 := congrArg Prod.fst hx
  rw [linearised_formOf α β hF, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h1
  have h2 := valueOf_injective h1
  have h3 := (eq_const_of_divCurl_eq_sobolev hF (m := doubleMap fun _ => 1) fun k x => by
    have e : halfMap (fun j => divCurl F j x) = fun _ => 1 := funext fun k =>
      congrFun (congrFun h2 k) x
    have e' := congrFun (congrArg doubleMap e) k
    rwa [doubleMap_halfMap] at e').2
  simpa [doubleMap_apply] using congrFun (congrFun h3 0) 0

/-- The four-torus as a cobordism is not good. -/
theorem not_isGood_torus : ¬ torusCobordism.IsGood 1 := fun h => by
  let q : MarkedConnection baseAtlas univ (∅ : Set NoPoints) :=
    marked 3 baseModel NoPoints no_point
  exact not_isRegular_product q q (h q q (waveConnection 1 0)
    ⟨q.isConnection, nofun⟩ ⟨q.isConnection, nofun⟩ (isInstanton_product q q) 0 zero_le_one
    (hasIndex_product q q))

end FarTopology.Excision.FourTorus

end
