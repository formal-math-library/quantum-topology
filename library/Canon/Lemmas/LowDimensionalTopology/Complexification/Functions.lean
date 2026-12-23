/-
The functions on the closure of a compact group of matrices are its representative functions.
-/
import Canon.Lemmas.LowDimensionalTopology.Complexification.Algebra
import Canon.Lie.Complexification
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# The complexification of a compact group of unitary matrices

For an injective continuous unitary representation `ρ` of a compact group the functions on the
Zariski closure of the image restrict exactly to the representative functions of the group: their
restrictions form an algebra closed under conjugation that separates points, so it is dense, and
convolution with its members maps the translates of a representative function into it.

## Main results

* `LowDimensionalTopology.Complexification.isComplexification_toPoints`: the closure is the complexification.
-/

noncomputable section

open MeasureTheory TensorProduct WithConv
open scoped Matrix

namespace LowDimensionalTopology.Complexification

variable {G : Type*} [Group G] [TopologicalSpace G] {N : ℕ} {ρ : G →* Matrix (Fin N) (Fin N) ℂ}
  (hρ : Continuous ρ)

include hρ in
/-- The functions on the closure are continuous on the group. -/
theorem continuous_toPoints [IsTopologicalGroup G] (f : ClosureRing ρ) :
    Continuous fun g => (toPoints ρ g).ofConv f := by
  induction f using closureRing_induction ρ with
  | const a => simpa using continuous_const
  | coord c i j =>
    simp only [toPoints_coord]
    cases c
    · simpa using hρ.matrix_elem i j
    · simpa using (hρ.comp continuous_inv).matrix_elem i j
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy
  | mul x y hx hy =>
    simp only [map_mul]
    exact hx.mul hy

omit [TopologicalSpace G] in
/-- A function on the closure at a product of elements. -/
theorem toPoints_mul_apply (g g' : G) (f : ClosureRing ρ) :
    (toPoints ρ (g * g')).ofConv f = Algebra.TensorProduct.lift (toPoints ρ g).ofConv
      (toPoints ρ g').ofConv (fun _ _ => Commute.all _ _) (Coalgebra.comul f) := by
  rw [map_mul, AlgHom.convMul_apply]

omit [TopologicalSpace G] in
/-- The values of a function at the inverse of an element. -/
theorem toPoints_antipode (g : G) (f : ClosureRing ρ) :
    (toPoints ρ g).ofConv (HopfAlgebra.antipode ℂ f) = (toPoints ρ g⁻¹).ofConv f := by
  rw [map_inv]
  rfl

omit [TopologicalSpace G] in
/-- The translates of a function on the closure lie in a finite dimensional space. -/
theorem exists_finiteDimensional_translates (t : ClosureRing ρ ⊗[ℂ] ClosureRing ρ) :
    ∃ V : Submodule ℂ (G → ℂ), FiniteDimensional ℂ V ∧ ∀ g',
      (fun g => Algebra.TensorProduct.lift (toPoints ρ g).ofConv (toPoints ρ g').ofConv
        (fun _ _ => Commute.all _ _) t) ∈ V := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨⊥, inferInstance, fun g' => by simp only [map_zero]; exact zero_mem _⟩
  | tmul a b =>
    refine ⟨Submodule.span ℂ {fun g => (toPoints ρ g).ofConv a},
      FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _), fun g' => ?_⟩
    refine Submodule.mem_span_singleton.2 ⟨(toPoints ρ g').ofConv b, funext fun g => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, Algebra.TensorProduct.lift_tmul, mul_comm]
  | add a b ha hb =>
    obtain ⟨V, hV, hVa⟩ := ha
    obtain ⟨W, hW, hWb⟩ := hb
    refine ⟨V ⊔ W, inferInstance, fun g' => ?_⟩
    simp only [map_add]
    exact Submodule.add_mem_sup (hVa g') (hWb g')

include hρ in
/-- The functions on the closure are representative. -/
theorem isRepresentativeFunction_toPoints [IsTopologicalGroup G] (f : ClosureRing ρ) :
    IsRepresentativeFunction fun g => (toPoints ρ g).ofConv f := by
  refine ⟨continuous_toPoints hρ f, ?_⟩
  obtain ⟨V, hV, hVf⟩ := exists_finiteDimensional_translates (ρ := ρ) (Coalgebra.comul f)
  refine Submodule.finiteDimensional_of_le (S₂ := V) (Submodule.span_le.2 ?_)
  rintro _ ⟨g', rfl⟩
  simpa only [SetLike.mem_coe, toPoints_mul_apply] using hVf g'

omit [TopologicalSpace G] in
/-- Entries of the inverse of a unitary matrix of the group. -/
theorem map_inv_apply_eq_star (hu : ∀ g, ρ g ∈ Matrix.unitaryGroup (Fin N) ℂ) (g : G)
    (i j : Fin N) : ρ g⁻¹ i j = star (ρ g j i) := by
  have h : (ρ g)ᴴ = ρ g⁻¹ :=
    left_inv_eq_right_inv (Matrix.mem_unitaryGroup_iff'.1 (hu g))
      (by rw [← map_mul, mul_inv_cancel, map_one])
  rw [← h, Matrix.conjTranspose_apply]

omit [TopologicalSpace G] in
/-- The restrictions to a group of unitary matrices of the functions on the closure are closed
under conjugation. -/
theorem exists_star_toPoints (hu : ∀ g, ρ g ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (f : ClosureRing ρ) :
    ∃ f', ∀ g, (toPoints ρ g).ofConv f' = star ((toPoints ρ g).ofConv f) := by
  induction f using closureRing_induction ρ with
  | const a => exact ⟨star a • 1, fun g => by simp⟩
  | coord c i j =>
    refine ⟨coord ρ (!c) j i, fun g => ?_⟩
    cases c <;> simp [toPoints_coord, map_inv_apply_eq_star hu]
  | add x y hx hy =>
    obtain ⟨x', hx⟩ := hx
    obtain ⟨y', hy⟩ := hy
    exact ⟨x' + y', fun g => by simp [hx, hy]⟩
  | mul x y hx hy =>
    obtain ⟨x', hx⟩ := hx
    obtain ⟨y', hy⟩ := hy
    exact ⟨x' * y', fun g => by simp [hx, hy]⟩

section Compact

variable [IsTopologicalGroup G] [CompactSpace G]
  (hinj : Function.Injective ρ) (hu : ∀ g, ρ g ∈ Matrix.unitaryGroup (Fin N) ℂ)

/-- The functions on the closure as continuous functions on the group. -/
def restriction : ClosureRing ρ →ₐ[ℂ] C(G, ℂ) where
  toFun f := ⟨fun g => (toPoints ρ g).ofConv f, continuous_toPoints hρ f⟩
  map_one' := ContinuousMap.ext fun g => map_one (toPoints ρ g).ofConv
  map_mul' x y := ContinuousMap.ext fun g => map_mul (toPoints ρ g).ofConv x y
  map_zero' := ContinuousMap.ext fun g => map_zero (toPoints ρ g).ofConv
  map_add' x y := ContinuousMap.ext fun g => map_add (toPoints ρ g).ofConv x y
  commutes' a := ContinuousMap.ext fun _ => AlgHom.commutes _ a

include hρ hinj hu in
/-- A continuous functional vanishing on the functions on the closure is zero. -/
theorem functional_eq_zero (L : C(G, ℂ) →L[ℂ] ℂ) (hL : ∀ f, L (restriction hρ f) = 0) :
    L = 0 := by
  let B : StarSubalgebra ℂ C(G, ℂ) :=
    { (restriction hρ).range with
      star_mem' := by
        rintro _ ⟨f, rfl⟩
        obtain ⟨f', hf'⟩ := exists_star_toPoints hu f
        exact ⟨f', ContinuousMap.ext hf'⟩ }
  have hsep : B.toSubalgebra.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, j, hij⟩ : ∃ i j, ρ x i j ≠ ρ y i j := by
      by_contra! h
      exact hxy (hinj (Matrix.ext h))
    exact ⟨fun g => (toPoints ρ g).ofConv (coord ρ false i j),
      ⟨restriction hρ (coord ρ false i j), ⟨_, rfl⟩, rfl⟩, by simpa [toPoints_coord] using hij⟩
  have hd := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints B hsep
  refine ContinuousLinearMap.ext fun a => ?_
  have ha : a ∈ closure (B : Set C(G, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, hd]
    exact Set.mem_univ _
  refine closure_minimal (s := (B : Set C(G, ℂ))) ?_ (isClosed_eq L.continuous continuous_const) ha
  rintro _ ⟨f, rfl⟩
  exact hL f

variable [MeasurableSpace G] [BorelSpace G]

include hρ in
/-- The integral over the group of a function against a two-variable function on the closure is
a function on the closure. -/
theorem exists_integral_eq (μ : Measure G) [IsFiniteMeasure μ] {u : G → ℂ} (hu : Continuous u)
    (t : ClosureRing ρ ⊗[ℂ] ClosureRing ρ) :
    ∃ f, ∀ y, (toPoints ρ y).ofConv f = ∫ h, u h * Algebra.TensorProduct.lift
      (toPoints ρ y⁻¹).ofConv (toPoints ρ h).ofConv (fun _ _ => Commute.all _ _) t ∂μ := by
  suffices H : ∃ f, ∀ y, Integrable (fun h => u h * Algebra.TensorProduct.lift
      (toPoints ρ y⁻¹).ofConv (toPoints ρ h).ofConv (fun _ _ => Commute.all _ _) t) μ ∧
      (toPoints ρ y).ofConv f = ∫ h, u h * Algebra.TensorProduct.lift
        (toPoints ρ y⁻¹).ofConv (toPoints ρ h).ofConv (fun _ _ => Commute.all _ _) t ∂μ by
    obtain ⟨f, hf⟩ := H
    exact ⟨f, fun y => (hf y).2⟩
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, fun y => by simp⟩
  | tmul a b =>
    refine ⟨(∫ h, u h * (toPoints ρ h).ofConv b ∂μ) • HopfAlgebra.antipode ℂ a, fun y => ?_⟩
    have hc : Continuous fun h => u h * (toPoints ρ h).ofConv b :=
      hu.mul (continuous_toPoints hρ b)
    simp only [Algebra.TensorProduct.lift_tmul, mul_left_comm (u _), map_smul, smul_eq_mul,
      toPoints_antipode, integral_const_mul]
    exact ⟨(hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _,
      mul_comm _ _⟩
  | add a b ha hb =>
    obtain ⟨fa, ha⟩ := ha
    obtain ⟨fb, hb⟩ := hb
    refine ⟨fa + fb, fun y => ?_⟩
    simp only [map_add, mul_add]
    exact ⟨(ha y).1.add (hb y).1,
      by rw [integral_add (ha y).1 (hb y).1, (ha y).2, (hb y).2]⟩

omit [MeasurableSpace G] [BorelSpace G] in
include hρ hinj hu in
/-- Every representative function is a function on the closure. -/
theorem exists_toPoints_eq {u : G → ℂ} (hu' : IsRepresentativeFunction u) :
    ∃ f : ClosureRing ρ, (fun g => (toPoints ρ g).ofConv f) = u := by
  borelize G
  let μ : Measure G := Measure.haarMeasure ⊤
  let W := Submodule.span ℂ (Set.range fun g : G => fun x : G => u (x * g))
  have : FiniteDimensional ℂ W := hu'.2
  let e := Module.finBasis ℂ W
  let T : G → W := fun h => ⟨fun y => u (y * h), Submodule.subset_span ⟨h, rfl⟩⟩
  have hT : Continuous T :=
    (continuous_pi fun y => hu'.1.comp (continuous_const.mul continuous_id)).subtype_mk _
  let S : Submodule ℂ W :=
    (LinearMap.range (LinearMap.pi fun g : G => (toPoints ρ g).ofConv.toLinearMap)).comap W.subtype
  suffices hS : S = ⊤ by
    obtain ⟨f, hf⟩ : (⟨u, Submodule.subset_span ⟨1, by simp⟩⟩ : W) ∈ S := hS ▸ Submodule.mem_top
    exact ⟨f, hf⟩
  by_contra hS
  obtain ⟨φ, hφ, hφS⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hS)
    inferInstance
  have hψ : Continuous fun h => φ (T h) := φ.continuous_of_finiteDimensional.comp hT
  have hint : ∀ {v : G → ℂ}, Continuous v → Integrable v μ := fun hv =>
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L : C(G, ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun a => ∫ h, φ (T h) * a h ∂μ
      map_add' := fun a b => by
        simp only [ContinuousMap.add_apply, mul_add]
        exact integral_add (hint (hψ.mul a.continuous)) (hint (hψ.mul b.continuous))
      map_smul' := fun r a => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, ← integral_const_mul,
          mul_left_comm] }
    (∫ h, ‖φ (T h)‖ ∂μ) fun a => by
      rw [← integral_mul_const]
      refine norm_integral_le_of_norm_le
        ((hψ.norm.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) ?_
      exact .of_forall fun h => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (a.norm_coe_le_norm h) (norm_nonneg _)
  have hL : L = 0 := functional_eq_zero hρ hinj hu L fun f => by
    let c : Fin (Module.finrank ℂ W) → G → ℂ := fun i h => e.repr (T h) i
    have hc : ∀ i, Continuous (c i) := fun i =>
      ((e.coord i).continuous_of_finiteDimensional).comp hT
    have hce : ∀ i, Integrable (fun h => c i h * (toPoints ρ h).ofConv f) μ := fun i =>
      hint ((hc i).mul (continuous_toPoints hρ f))
    let F : W := ∑ i, (∫ h, c i h * (toPoints ρ h).ofConv f ∂μ) • e i
    have hFS : F ∈ S := by
      obtain ⟨f', hf'⟩ := exists_integral_eq hρ μ hu'.1 (Coalgebra.comul f)
      refine ⟨f', funext fun y => ?_⟩
      show (toPoints ρ y).ofConv f' = (F : G → ℂ) y
      rw [hf']
      have h1 : (F : G → ℂ) y = ∫ h, u (y * h) * (toPoints ρ h).ofConv f ∂μ := by
        have h2 : ∀ h, u (y * h) = ∑ i, c i h * (e i : G → ℂ) y := fun h => by
          have := congrArg (fun w : W => (w : G → ℂ) y) (e.sum_repr (T h))
          simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul] at this
          exact this.symm
        simp only [F, h2, Finset.sum_mul, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        rw [integral_finsetSum _ fun i _ => ?_]
        · exact Finset.sum_congr rfl fun i _ => by
            rw [← integral_mul_const]
            exact integral_congr_ae (.of_forall fun h => mul_right_comm _ _ _)
        · simpa only [mul_right_comm] using (hce i).mul_const ((e i : G → ℂ) y)
      rw [h1, ← integral_mul_left_eq_self
        (fun h => u h * Algebra.TensorProduct.lift _ _ _ (Coalgebra.comul f)) y]
      refine integral_congr_ae (.of_forall fun h => ?_)
      simp only [← toPoints_mul_apply, inv_mul_cancel_left]
    have hzero : φ F = 0 := (Submodule.mem_bot ℂ).1 (hφS ▸ ⟨F, hFS, rfl⟩)
    refine Eq.trans ?_ hzero
    show ∫ h, φ (T h) * (toPoints ρ h).ofConv f ∂μ = φ F
    have h2 : ∀ h, φ (T h) = ∑ i, c i h * φ (e i) := fun h => by
      conv_lhs => rw [← e.sum_repr (T h)]
      simp only [c, map_sum, map_smul, smul_eq_mul]
    simp only [F, h2, map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ => ?_]
    · exact Finset.sum_congr rfl fun i _ => by
        rw [← integral_mul_const]
        exact integral_congr_ae (.of_forall fun h => mul_right_comm _ _ _)
    · simpa only [mul_right_comm] using (hce i).mul_const (φ (e i))
  have hzero : ∀ h, φ (T h) = 0 := by
    intro h₀
    by_contra h₀ne
    have h1 : ∫ h, φ (T h) * star (φ (T h)) ∂μ = 0 :=
      DFunLike.congr_fun hL ⟨fun h => star (φ (T h)), hψ.star⟩
    have h2 : 0 < ∫ h, ‖φ (T h)‖ ^ 2 ∂μ :=
      (hψ.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (fun h => sq_nonneg _) (x := h₀) (by simpa using h₀ne)
    simp only [RCLike.star_def, Complex.mul_conj'] at h1
    norm_cast at h1
    exact h2.ne' h1
  refine hφ (LinearMap.ext fun w => ?_)
  obtain ⟨w, hw⟩ := w
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, rfl⟩ := hx
    exact hzero h
  | zero => exact map_zero φ
  | add x y hx hy ihx ihy =>
    refine (map_add φ (⟨x, hx⟩ : W) ⟨y, hy⟩).trans ?_
    rw [ihx, ihy]
    exact add_zero _
  | smul r x hx ih =>
    refine (map_smul φ r (⟨x, hx⟩ : W)).trans ?_
    rw [ih]
    exact smul_zero _

omit [MeasurableSpace G] [BorelSpace G] in
include hρ hinj hu in
/-- **The complexification.** The Zariski closure of a compact group of unitary matrices is its
complexification. -/
theorem isComplexification_toPoints : HopfAlgebra.IsComplexification (toPoints ρ) :=
  ⟨eval_injective ρ, Set.eq_of_subset_of_subset
    (Set.range_subset_iff.2 (isRepresentativeFunction_toPoints hρ))
    fun _ hu' => exists_toPoints_eq hρ hinj hu hu'⟩

end Compact

end LowDimensionalTopology.Complexification
