/-
Limits of linear maps between finite-dimensional complex vector spaces.
-/
import Canon.Lemmas.RefinedNotions.ColourDegeneration.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Topology.Instances.Matrix

/-!
# Limits of linear maps

Convergence of linear maps, entry by entry, is respected by sums, products, tensor products,
transposes and inverses.

## Main results

* `RefinedNotions.ColourDegeneration.ConvergesTo.comp`: limits of composites.
* `RefinedNotions.ColourDegeneration.ConvergesTo.apply`: limits of linear functions of linear maps.
* `RefinedNotions.ColourDegeneration.ConvergesTo.map`: limits of tensor products.
* `RefinedNotions.ColourDegeneration.ConvergesTo.symm`: limits of inverses.
-/

open Filter
open scoped Topology

noncomputable section

namespace RefinedNotions.ColourDegeneration

variable {V W U V' W' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']

/-- A linear form in terms of the coordinates in a basis. -/
theorem dual_apply_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ V) (φ : Module.Dual ℂ V)
    (v : V) : φ v = ∑ i, b.coord i v * φ (b i) := by
  refine (congrArg φ (b.sum_repr v).symm).trans ?_
  simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]

namespace ConvergesTo

variable {A A' : ℕ → V →ₗ[ℂ] W} {B B' : V →ₗ[ℂ] W}

/-- A constant sequence converges to its value. -/
theorem const (B : V →ₗ[ℂ] W) : ConvergesTo (fun _ => B) B := fun _ _ => tendsto_const_nhds

/-- Limits are unique. -/
theorem unique (h : ConvergesTo A B) (h' : ConvergesTo A B') : B = B' := by
  refine LinearMap.ext fun v => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1
    fun φ => ?_)
  rw [map_sub, sub_eq_zero]
  exact tendsto_nhds_unique (h v φ) (h' v φ)

/-- Limits of sums. -/
theorem add (h : ConvergesTo A B) (h' : ConvergesTo A' B') :
    ConvergesTo (fun n => A n + A' n) (B + B') := fun v φ => by simpa using (h v φ).add (h' v φ)

/-- Limits of products with numbers. -/
theorem smul {a : ℕ → ℂ} {b : ℂ} (ha : Tendsto a atTop (𝓝 b)) (h : ConvergesTo A B) :
    ConvergesTo (fun n => a n • A n) (b • B) := fun v φ => by simpa using ha.mul (h v φ)

/-- Limits of finite sums. -/
theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → V →ₗ[ℂ] W} {G : ι → V →ₗ[ℂ] W}
    (h : ∀ i ∈ s, ConvergesTo (F i) (G i)) :
    ConvergesTo (fun n => ∑ i ∈ s, F i n) (∑ i ∈ s, G i) := fun v φ => by
  simpa using tendsto_finsetSum s fun i hi => h i hi v φ

/-- **Limits of composites.** -/
theorem comp [Module.Finite ℂ W] {K : ℕ → W →ₗ[ℂ] U} {L : W →ₗ[ℂ] U} (hK : ConvergesTo K L)
    (h : ConvergesTo A B) : ConvergesTo (fun n => K n ∘ₗ A n) (L ∘ₗ B) := by
  intro v φ
  let b := Module.finBasis ℂ W
  change Tendsto (fun n => φ (K n (A n v))) _ (𝓝 (φ (L (B v))))
  refine Tendsto.congr (fun n => (dual_apply_eq_sum b (φ ∘ₗ K n) (A n v)).symm) ?_
  refine Eq.mpr (congrArg (fun x => Tendsto _ _ (𝓝 x)) (dual_apply_eq_sum b (φ ∘ₗ L) (B v))) ?_
  exact tendsto_finsetSum _ fun i _ => (h v (b.coord i)).mul (hK (b i) φ)

/-- Limits of powers. -/
theorem pow [Module.Finite ℂ V] {K : ℕ → Module.End ℂ V} {L : Module.End ℂ V} (h : ConvergesTo K L)
    (m : ℕ) : ConvergesTo (fun n => K n ^ m) (L ^ m) := by
  induction m with
  | zero => simpa using const (1 : Module.End ℂ V)
  | succ m ih =>
    simp only [pow_succ]
    exact ih.comp h

/-- A sequence converges to a map when the entries in two bases do. -/
theorem of_basis {ι κ : Type*} [Fintype ι] [Fintype κ] (b : Module.Basis ι ℂ V)
    (c : Module.Basis κ ℂ W)
    (h : ∀ i j, Tendsto (fun n => c.coord j (A n (b i))) atTop (𝓝 (c.coord j (B (b i))))) :
    ConvergesTo A B := by
  intro v φ
  have e (m : V →ₗ[ℂ] W) : φ (m v) = ∑ i, b.coord i v * ∑ j, c.coord j (m (b i)) * φ (c j) :=
    (dual_apply_eq_sum b (φ ∘ₗ m) v).trans (Finset.sum_congr rfl fun i _ =>
      congrArg (b.coord i v * ·) (dual_apply_eq_sum c φ (m (b i))))
  rw [e B]
  exact Tendsto.congr (fun n => (e (A n)).symm) (tendsto_finsetSum _ fun i _ =>
    (tendsto_finsetSum _ fun j _ => (h i j).mul_const _).const_mul _)

/-- **Limits of linear functions of linear maps.** -/
theorem apply [Module.Finite ℂ V] [Module.Finite ℂ W] (L : (V →ₗ[ℂ] W) →ₗ[ℂ] V' →ₗ[ℂ] W')
    (h : ConvergesTo A B) : ConvergesTo (fun n => L (A n)) (L B) := by
  intro v φ
  let b := Module.finBasis ℂ V
  let c := Module.finBasis ℂ W
  have e (m : V →ₗ[ℂ] W) : φ (L m v) =
      ∑ i, ∑ j, c.coord j (m (b i)) * φ (L ((b.coord i).smulRight (c j)) v) := by
    have hm : m = ∑ i, ∑ j, c.coord j (m (b i)) • (b.coord i).smulRight (c j) := by
      refine b.ext fun k => (c.sum_repr (m (b k))).symm.trans ?_
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, ite_smul, one_smul,
        zero_smul, smul_ite, smul_zero]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ k)]
    refine (congrArg (fun m => φ (L m v)) hm).trans ?_
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [e B]
  exact Tendsto.congr (fun n => (e (A n)).symm) (tendsto_finsetSum _ fun i _ =>
    tendsto_finsetSum _ fun j _ => (h (b i) (c.coord j)).mul_const _)

/-- Limits of transposes. -/
theorem dualMap [Module.Finite ℂ V] [Module.Finite ℂ W] (h : ConvergesTo A B) :
    ConvergesTo (fun n => (A n).dualMap) B.dualMap := h.apply Module.Dual.transpose

/-- **Limits of tensor products.** -/
theorem map [Module.Finite ℂ V] [Module.Finite ℂ W] [Module.Finite ℂ V'] [Module.Finite ℂ W']
    {K : ℕ → V' →ₗ[ℂ] W'} {L : V' →ₗ[ℂ] W'} (h : ConvergesTo A B) (hK : ConvergesTo K L) :
    ConvergesTo (fun n => TensorProduct.map (A n) (K n)) (TensorProduct.map B L) := by
  simp only [← LinearMap.lTensor_comp_rTensor]
  exact (hK.apply (LinearMap.lTensorHom W)).comp (h.apply (LinearMap.rTensorHom V'))

/-- **Limits of inverses.** -/
theorem symm [Module.Finite ℂ V] {A : ℕ → V ≃ₗ[ℂ] W} {B : V ≃ₗ[ℂ] W}
    (h : ConvergesTo (fun n => (A n).toLinearMap) B.toLinearMap) :
    ConvergesTo (fun n => (A n).symm.toLinearMap) B.symm.toLinearMap := by
  classical
  let b := Module.finBasis ℂ V
  let c := b.map B
  have hinv (m : V ≃ₗ[ℂ] W) : (LinearMap.toMatrix b c m.toLinearMap)⁻¹ =
      LinearMap.toMatrix c b m.symm.toLinearMap := Matrix.inv_eq_right_inv (by
    rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id])
  have h1 : Tendsto (fun n => LinearMap.toMatrix b c (A n).toLinearMap) atTop
      (𝓝 (LinearMap.toMatrix b c B.toLinearMap)) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
      simpa only [LinearMap.toMatrix_apply, Module.Basis.coord_apply] using h (b j) (c.coord i)
  have h0 : (LinearMap.toMatrix b c B.toLinearMap).det ≠ 0 := by
    have e : LinearMap.toMatrix b c B.toLinearMap = 1 := by
      ext i j
      simp [LinearMap.toMatrix_apply, c, Matrix.one_apply, Finsupp.single_apply, eq_comm]
    rw [e, Matrix.det_one]
    exact one_ne_zero
  have h2 : Tendsto (fun n => (LinearMap.toMatrix b c (A n).toLinearMap)⁻¹) atTop
      (𝓝 (LinearMap.toMatrix b c B.toLinearMap)⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (((continuous_id.matrix_det.tendsto _).comp h1).inv₀ h0).smul
      ((continuous_id.matrix_adjugate.tendsto _).comp h1)
  simp only [hinv] at h2
  refine of_basis c b fun i j => ?_
  simpa only [LinearMap.toMatrix_apply, Module.Basis.coord_apply] using
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h2 j) i

end ConvergesTo

end RefinedNotions.ColourDegeneration
