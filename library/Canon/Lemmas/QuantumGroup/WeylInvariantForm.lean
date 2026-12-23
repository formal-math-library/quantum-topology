/-
Forms invariant under the simple reflections and the coroots that they give.
-/
import Canon.QuantumGroup.HadicWeightRep

/-!
# Invariance of the form under the Weyl group

A symmetric form on the dual of `𝔥` gives each simple root a coroot.  These are the coroots of a
group with the given simple roots exactly if its Weyl group preserves the form.

## Main results

* `QuantumGroup.IsCartanForm.reflection_invariant_iff`.
-/

namespace QuantumGroup.IsCartanForm

/-- **A form gives the simple roots the coroots of a group exactly when it is invariant under the
Weyl group.**  Let `h i` be the simple coroots of the group, so that `α i (h i) = 2` and the simple
reflections are `l ↦ l - l (h i) • α i`.  They preserve the form if and only if `h i` is the coroot
that the form gives to `α i`, for every `i`. -/
theorem reflection_invariant_iff {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*}
    {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)} {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α]
    (h : ι → 𝔥) (hh : ∀ i, α i (h i) = 2) :
    (∀ (i : ι) (l m : Module.Dual ℂ 𝔥),
      B (l - l (h i) • α i) (m - m (h i) • α i) = B l m) ↔
      ∀ (i : ι) (l : Module.Dual ℂ 𝔥), B (α i) l = B (α i) (α i) / 2 * l (h i) := by
  refine ⟨fun H i l => ?_, fun H i l m => ?_⟩
  · have h1 := H i (α i) l
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hh] at h1
    linear_combination -h1 / 2
  · have h3 := (IsCartanForm.isSymm (B := B) (α := α)).eq (α i) l
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination (-l (h i)) * H i m - m (h i) * H i l + m (h i) * h3

end QuantumGroup.IsCartanForm
