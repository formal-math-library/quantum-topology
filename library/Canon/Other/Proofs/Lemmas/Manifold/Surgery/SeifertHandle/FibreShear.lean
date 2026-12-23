import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Homeomorph.Defs

/-!
# Shears along the fibres of a product with the line

A jointly continuous family of increasing maps of the line, each within bounded distance of the
identity, is a homeomorphism of the product with the parameter space.

## Main definitions

* `Canon.FibreShear`: such a family.
* `Canon.FibreShear.homeomorph`: its homeomorphism.
-/

noncomputable section

open Set Filter Topology

namespace Canon

/-- A continuous family of increasing maps of the line at bounded distance from the identity. -/
structure FibreShear (X : Type*) [TopologicalSpace X] where
  /-- The maps. -/
  toFun : X → ℝ → ℝ
  continuous : Continuous fun p : X × ℝ => toFun p.1 p.2
  strictMono : ∀ x, StrictMono (toFun x)
  exists_bound : ∀ x, ∃ C, ∀ s, |toFun x s - s| ≤ C

namespace FibreShear

variable {X : Type*} [TopologicalSpace X] (F : FibreShear X)

theorem surjective (x : X) : Function.Surjective (F.toFun x) := fun t => by
  obtain ⟨C, hC⟩ := F.exists_bound x
  have hc : Continuous (F.toFun x) := F.continuous.comp (continuous_const.prodMk continuous_id)
  have h0 : 0 ≤ C := (abs_nonneg _).trans (hC t)
  have h1 := abs_le.1 (hC (t - C))
  have h2 := abs_le.1 (hC (t + C))
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (show t - C ≤ t + C by linarith) hc.continuousOn
    (show t ∈ Icc (F.toFun x (t - C)) (F.toFun x (t + C)) from ⟨by linarith, by linarith⟩)
  exact ⟨s, hs⟩

/-- The inverse maps. -/
def inverse (x : X) : ℝ → ℝ :=
  (StrictMono.orderIsoOfSurjective _ (F.strictMono x) (F.surjective x)).symm

theorem toFun_inverse (x : X) (t : ℝ) : F.toFun x (F.inverse x t) = t :=
  (StrictMono.orderIsoOfSurjective _ (F.strictMono x) (F.surjective x)).apply_symm_apply t

theorem inverse_toFun (x : X) (s : ℝ) : F.inverse x (F.toFun x s) = s :=
  (F.strictMono x).injective (F.toFun_inverse x _)

theorem continuous_inverse : Continuous fun p : X × ℝ => F.inverse p.1 p.2 := by
  have hc : ∀ a, Continuous fun q : X × ℝ => F.toFun q.1 a := fun a =>
    F.continuous.comp (continuous_fst.prodMk (continuous_const (y := a)))
  refine continuous_iff_continuousAt.2 fun p => ?_
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have h : F.toFun p.1 a < p.2 := by
      simpa [F.toFun_inverse] using F.strictMono p.1 ha
    filter_upwards [(isOpen_lt (hc a) continuous_snd).mem_nhds h] with q hq
    exact (F.strictMono q.1).lt_iff_lt.1 (by rw [F.toFun_inverse]; exact hq)
  · have h : p.2 < F.toFun p.1 a := by
      simpa [F.toFun_inverse] using F.strictMono p.1 ha
    filter_upwards [(isOpen_lt continuous_snd (hc a)).mem_nhds h] with q hq
    exact (F.strictMono q.1).lt_iff_lt.1 (by rw [F.toFun_inverse]; exact hq)

/-- The homeomorphism of the product. -/
def homeomorph : X × ℝ ≃ₜ X × ℝ where
  toFun p := (p.1, F.toFun p.1 p.2)
  invFun p := (p.1, F.inverse p.1 p.2)
  left_inv p := by simp [F.inverse_toFun]
  right_inv p := by simp [F.toFun_inverse]
  continuous_toFun := continuous_fst.prodMk F.continuous
  continuous_invFun := continuous_fst.prodMk F.continuous_inverse

@[simp] theorem homeomorph_apply (p : X × ℝ) : F.homeomorph p = (p.1, F.toFun p.1 p.2) := rfl

end FibreShear

end Canon

end
