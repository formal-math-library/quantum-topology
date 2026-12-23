/-
The images of the first generator under the stabiliser of the surface word generate the free group.
-/
import Canon.Lemmas.GroupTheory.SurfaceWordAutomorphisms

/-!
# The orbit of the first generator

Exchanging neighbouring handles moves `a 0` to every `a k`, and a twist in the handle `k` moves
`a k` to `a k · b k`.  So the images of `a 0` under the automorphisms that fix the surface word
generate the free group on the handles.

## Main results

* `StableMappingClass.Closing.closure_wordStabilizer_genA_eq_top`: the generation.
-/

open scoped commutatorElement

noncomputable section

namespace StableMappingClass.Closing

open Surface Surface.Johnson

variable {m : ℕ}

/-- The twist `a k ↦ a k b k`, exactly. -/
theorem exists_twist_exact {g : ℕ} (k : Fin g) :
    ∃ β ∈ wordStabilizer g, β (genA k) = genA k * genB k := by
  let f : Fin g ⊕ Fin g → FreeGroup (Fin g ⊕ Fin g) := fun x =>
    if x = .inl k then genA k * genB k else FreeGroup.of x
  let f' : Fin g ⊕ Fin g → FreeGroup (Fin g ⊕ Fin g) := fun x =>
    if x = .inl k then genA k * (genB k)⁻¹ else FreeGroup.of x
  let β := autOfImages f f' (fun x => by by_cases hx : x = .inl k <;> simp [f, f', hx])
    (fun x => by by_cases hx : x = .inl k <;> simp [f, f', hx])
  refine ⟨β, mem_wordStabilizer ?_, by simp [β, f]⟩
  refine congrArg List.prod (List.ofFn_inj.2 (funext fun j => ?_))
  by_cases hj : j = k <;> simp [β, f, hj, commutatorElement_def, mul_assoc]

/-- Every `a k` is an image of `a 0`. -/
theorem exists_wordStabilizer_genA (k : Fin (m + 1)) :
    ∃ β ∈ wordStabilizer (m + 1), β (genA 0) = genA k := by
  induction k using Fin.induction with
  | zero => exact ⟨1, one_mem _, rfl⟩
  | succ i ih =>
    obtain ⟨γ, hγ, hγa⟩ := ih
    obtain ⟨β, hAp, hBp, hAq, hBq, hne⟩ := exists_exchange (Fin.castSucc_lt_succ (i := i)).ne
    have hβ : β ∈ wordStabilizer (m + 1) := mem_wordStabilizer_of_adjacent i hne (by
      rw [hAp, hBp, hAq, hBq]
      simp only [commutatorElement_def]
      group)
    refine ⟨β⁻¹ * γ, (wordStabilizer (m + 1)).mul_mem ((wordStabilizer (m + 1)).inv_mem hβ) hγ, ?_⟩
    rw [MulAut.mul_apply, hγa]
    apply β.injective
    rw [MulAut.apply_inv_self, hAq]

/-- **The images of `a 0` under the stabiliser of the surface word generate.** -/
theorem closure_wordStabilizer_genA_eq_top :
    Subgroup.closure
      {x | ∃ β ∈ wordStabilizer (m + 1), β (genA 0) = x} = ⊤ := by
  refine top_le_iff.1 ?_
  rw [← FreeGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨k | k, rfl⟩
  · exact Subgroup.subset_closure (exists_wordStabilizer_genA k)
  · obtain ⟨γ, hγ, hγa⟩ := exists_wordStabilizer_genA k
    obtain ⟨β, hβ, hβa⟩ := exists_twist_exact k
    have h : genA k * genB k ∈ Subgroup.closure
        {x | ∃ β ∈ wordStabilizer (m + 1), β (genA 0) = x} :=
      Subgroup.subset_closure ⟨β * γ, (wordStabilizer (m + 1)).mul_mem hβ hγ,
        by rw [MulAut.mul_apply, hγa, hβa]⟩
    have h' : genA k ∈ Subgroup.closure {x | ∃ β ∈ wordStabilizer (m + 1), β (genA 0) = x} :=
      Subgroup.subset_closure (exists_wordStabilizer_genA k)
    simpa [← mul_assoc] using (Subgroup.closure _).mul_mem (Subgroup.inv_mem _ h') h

end StableMappingClass.Closing
