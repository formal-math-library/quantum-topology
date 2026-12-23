/-
A map that misses a set is a bundle over that set, with empty total space and empty fibre.
-/
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The empty bundle over a set that a function misses

For a real function `f` on a space `M` and a set `S` of real numbers that `f` never meets, the
restriction of `f` over `S` has empty total space. If moreover `f` has no zero, the level set of
`f` over `0` is empty as well, and the restriction is a trivial bundle over `S` with this empty
level set as fibre. This is the degenerate case of a collar-gluing whose collar is empty.
-/

namespace Bundle

/-- A continuous real function `f` without zeros that takes no value in the set `S` is, over
`S`, a trivial bundle whose fibre is the (empty) level set of `f` over `0`: every point of `S`
lies in the base set of a trivialisation of the restriction of `f` over `S`. -/
theorem exists_trivialization_of_forall_notMem {M : Type*} [TopologicalSpace M] (f : C(M, ℝ))
    (S : Set ℝ) (h : ∀ x, f x ∉ S) (h0 : ∀ x, f x ≠ 0) (t : S) :
    ∃ e : Bundle.Trivialization (f ⁻¹' {(0 : ℝ)}) (S.restrictPreimage f), t ∈ e.baseSet := by
  have hF : IsEmpty (f ⁻¹' {(0 : ℝ)}) := ⟨fun x => h0 x.1 x.2⟩
  have hZ : IsEmpty (f ⁻¹' S) := ⟨fun x => h x.1 x.2⟩
  let τ : (f ⁻¹' S) ≃ₜ S × (f ⁻¹' {(0 : ℝ)}) := Homeomorph.empty
  exact ⟨{ toOpenPartialHomeomorph := τ.toOpenPartialHomeomorph
           baseSet := Set.univ
           open_baseSet := isOpen_univ
           source_eq := rfl
           target_eq := by simp
           proj_toFun := fun x _ => hZ.elim x }, Set.mem_univ _⟩

end Bundle
