/-
The classes of the kernel of the Johnson homomorphism in the abelianised word Torelli group.
-/
import Canon.Lemmas.StableMappingClass.Johnson.Tau
import Canon.Lemmas.StableMappingClass.Torelli.SegmentMaps
import Canon.Lemmas.StableMappingClass.TorelliAbelianisation.Additivity
import Canon.Lemmas.StableMappingClass.TorelliAbelianisation.SeparatingTorsion

/-!
# Classes of elements with trivial Johnson value

Given that a word Torelli element with trivial value of `tau` is a product of conjugates of
separating twists, and that `bpMap 0 1` normally generates the word Torelli group, its class in
the abelianised word Torelli group has order at most two.

## Main results

* `StableMappingClass.TorelliAbelianisation.cls_sq_eq_one_of_mem_closure`
* `StableMappingClass.TorelliAbelianisation.cls_sq_eq_one_of_tau`
-/

open scoped commutatorElement
open Surface.Johnson (wordStabilizer)
open StableMappingClass.Johnson (tau wordTorelli)
open StableMappingClass.Torelli (sepTwist bpMap)

noncomputable section

namespace StableMappingClass.TorelliAbelianisation

/-- In genus at least two the class of a product of conjugates of separating twists squares to
one. -/
theorem cls_sq_eq_one_of_mem_closure {g : ℕ} (hg : 2 ≤ g)
    (hgen : (wordTorelli g).subgroupOf (wordStabilizer g) ≤
      Subgroup.normalClosure {bpMap 0 1 (by omega : 1 < g)})
    (α : wordTorelli g) (hα : (⟨α, α.2.1⟩ : wordStabilizer g) ∈ Subgroup.closure
      {y | ∃ (f : wordStabilizer g) (h : ℕ) (hh : h ≤ g), y = f * sepTwist 0 h hh * f⁻¹}) :
    Torelli.cls α.2 ^ 2 = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 2 := ⟨g - 2, by omega⟩
  have e : (wordTorelli (n + 2)).subgroupOf (wordStabilizer (n + 2)) =
      Torelli.kernel (n + 2) :=
    Subgroup.ext fun _ => Subgroup.mem_subgroupOf.trans Torelli.mem_kernel_iff.symm
  have h2 := sq_mem_commutator_of_mem_closure_sepTwist hgen hα
  rw [e, ← Subgroup.map_subtype_commutator] at h2
  obtain ⟨x, hx, hxe⟩ := h2
  rw [Torelli.cls, ← map_pow,
    show Torelli.toKernel α.2 ^ 2 = x from Subtype.ext hxe.symm]
  exact (QuotientGroup.eq_one_iff x).2 hx

/-- In genus at least two the class of an element with trivial value of `tau` squares to one. -/
theorem cls_sq_eq_one_of_tau {g : ℕ} (hg : 2 ≤ g)
    (hgen : (wordTorelli g).subgroupOf (wordStabilizer g) ≤
      Subgroup.normalClosure {bpMap 0 1 (by omega : 1 < g)})
    (hker : ∀ α : wordTorelli g, tau g α = 1 →
      (⟨α, α.2.1⟩ : wordStabilizer g) ∈ Subgroup.closure
        {y | ∃ (f : wordStabilizer g) (h : ℕ) (hh : h ≤ g), y = f * sepTwist 0 h hh * f⁻¹})
    (α : wordTorelli g) (hα : tau g α = 1) : Torelli.cls α.2 ^ 2 = 1 :=
  cls_sq_eq_one_of_mem_closure hg hgen α (hker α hα)

end StableMappingClass.TorelliAbelianisation
