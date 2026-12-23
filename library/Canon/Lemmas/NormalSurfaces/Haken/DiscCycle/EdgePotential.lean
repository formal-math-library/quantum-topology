/-
Values on the edges of a graph as differences.
-/
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Values on edges with vanishing cycle sums

The edges of a graph are given by their ends, paired by an involution, each end with a vertex.
Values at the ends in a group of exponent two give every edge the product of its two values; they
are differences of a function of the vertices when they cancel over every finite family of whole
edges that has evenly many ends at every vertex, as then a linear function on the edges comes
from one on the vertices.

## Main results

* `NormalSurfaces.Haken.exists_edgePotential`.
-/

namespace NormalSurfaces.Haken

/-- **Values on edges that cancel over even families are differences.** -/
theorem exists_edgePotential {D W H : Type*} [CommGroup H] (hH : ∀ a : H, a * a = 1) {α : D → D}
    (hα : Function.Involutive α) (base : D → W) (u : D → H)
    (hu : ∀ c : D →₀ ZMod 2, c.mapDomain α = c → c.mapDomain base = 0 →
      ∏ d ∈ c.support, u d = 1) :
    ∃ P : W → H, ∀ d, P (base (α d)) = P (base d) * (u d * u (α d)) := by
  classical
  let : Module (ZMod 2) (Additive H) := AddCommGroup.zmodModule fun a => by
    rw [two_nsmul]
    exact hH a
  let v : D → Additive H := fun d => Additive.ofMul (u d)
  let inc : (D →₀ ZMod 2) →ₗ[ZMod 2] W →₀ ZMod 2 :=
    Finsupp.linearCombination _ fun d =>
      Finsupp.single (base d) 1 + Finsupp.single (base (α d)) 1
  let val : (D →₀ ZMod 2) →ₗ[ZMod 2] Additive H :=
    Finsupp.linearCombination _ fun d => v d + v (α d)
  -- both count the family of the ends of the chosen edges
  have hinc : ∀ a, inc a = (a + a.mapDomain α).mapDomain base := fun a => by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, ha, hb]
      simp only [Finsupp.mapDomain_add]
      abel
    | single d r => simp [inc, Finsupp.mapDomain_add, smul_add]
  have hval : ∀ a, val a = Finsupp.linearCombination _ v (a + a.mapDomain α) := fun a => by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, ha, hb]
      simp only [Finsupp.mapDomain_add, map_add]
      abel
    | single d r => simp [val, smul_add]
  have hker : LinearMap.ker inc ≤ LinearMap.ker val := fun a ha => by
    rw [LinearMap.mem_ker, hinc] at ha
    rw [LinearMap.mem_ker, hval]
    have hc : (a + a.mapDomain α).mapDomain α = a + a.mapDomain α := by
      rw [Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp, hα.comp_self, Finsupp.mapDomain_id,
        add_comm]
    generalize a + a.mapDomain α = c at ha hc ⊢
    rw [Finsupp.linearCombination_apply, Finsupp.sum,
      Finset.sum_congr rfl (g := v) fun d hd => by
        rw [(by decide : ∀ r : ZMod 2, r ≠ 0 → r = 1) _ (Finsupp.mem_support_iff.1 hd), one_smul],
      ← ofMul_prod, hu c hc ha]
    rfl
  obtain ⟨f, hf⟩ := LinearMap.exists_extend
    (((LinearMap.ker inc).liftQ val hker).comp inc.quotKerEquivRange.symm.toLinearMap)
  refine ⟨fun w => Additive.toMul (f (Finsupp.single w 1)), fun d => ?_⟩
  have e : f (inc (Finsupp.single d 1)) = val (Finsupp.single d 1) := by
    have h := LinearMap.congr_fun hf ⟨inc (Finsupp.single d 1), LinearMap.mem_range_self _ _⟩
    simpa using h
  simp [inc, val, map_add] at e
  have e' := congrArg Additive.toMul e
  simp only [toMul_add] at e'
  show Additive.toMul (f _) = _
  calc _ = Additive.toMul (f (Finsupp.single (base d) 1)) *
        (Additive.toMul (f (Finsupp.single (base d) 1)) *
          Additive.toMul (f (Finsupp.single (base (α d)) 1))) := by
        rw [← mul_assoc, hH, one_mul]
    _ = _ := by rw [e']; rfl

end NormalSurfaces.Haken
