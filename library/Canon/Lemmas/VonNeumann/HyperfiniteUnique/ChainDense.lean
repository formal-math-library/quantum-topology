import Canon.Lemmas.VonNeumann.HyperfiniteUnique.Defs
import Canon.Lemmas.VonNeumann.UltrastrongDensity
import Canon.Lemmas.VonNeumann.WeakClosure
import Canon.VonNeumann.Hyperfinite

/-!
# The chain of a hyperfinite von Neumann algebra is dense in the trace norm

A hyperfinite von Neumann algebra `M` is the weak operator closure of the union of an increasing
sequence of finite-dimensional `*`-subalgebras.  That closure is the bicommutant of the union, so
the subalgebras lie in `M`, and by ultrastrong density every element of `M` is approximated by
elements of the union simultaneously on a square-summable sequence of vectors, that is, in the
norm `a ↦ ‖ampApply Ξ a‖`.

## Main statements

* `VonNeumannAlgebra.IsHyperfiniteB.exists_chain_dense`: the chain lies in `M` and its union is
  dense in `M` for the norm `a ↦ ‖ampApply Ξ a‖`.
-/

namespace VonNeumannAlgebra

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-- A von Neumann algebra that is the weak operator closure of the union of an increasing sequence
of unital `*`-subalgebras is the bicommutant of that union. -/
theorem coe_eq_centralizer_centralizer_iUnion {A : ℕ → StarSubalgebra ℂ (H →L[ℂ] H)}
    (hA : Monotone A)
    (h : ContinuousLinearMapWOT.ofCLM '' (M : Set (H →L[ℂ] H)) =
      closure (ContinuousLinearMapWOT.ofCLM '' ⋃ n, (A n : Set (H →L[ℂ] H)))) :
    (M : Set (H →L[ℂ] H)) = Set.centralizer (Set.centralizer (⋃ n, (A n : Set (H →L[ℂ] H)))) := by
  rw [WeakClosure.closure_image_iUnion A hA] at h
  exact ContinuousLinearMapWOT.ofCLM_injective.image_injective h

/-- The finite-dimensional `*`-subalgebras exhibiting a hyperfinite von Neumann algebra `M` lie
in `M`, and their union is dense in `M` for the norm `a ↦ ‖ampApply Ξ a‖` given by a
square-summable sequence `Ξ` of vectors. -/
theorem IsHyperfiniteB.exists_chain_dense (hM : M.IsHyperfiniteB) (Ξ : lp (fun _ : ℕ => H) 2) :
    ∃ A : ℕ → StarSubalgebra ℂ (H →L[ℂ] H), Monotone A ∧ (∀ n, FiniteDimensional ℂ (A n)) ∧
      (∀ n, ∀ a ∈ A n, a ∈ M) ∧
      ∀ x ∈ M, ∀ ε : ℝ, 0 < ε → ∃ n, ∃ a ∈ A n, ‖ampApply Ξ (x - a)‖ < ε := by
  obtain ⟨A, hA, hfin, hcl⟩ := hM
  have hbi := coe_eq_centralizer_centralizer_iUnion hA hcl
  refine ⟨A, hA, hfin, fun n a ha => ?_, fun x hx ε hε => ?_⟩
  · have h : a ∈ (M : Set (H →L[ℂ] H)) := by
      rw [hbi]
      exact Set.subset_centralizer_centralizer (Set.mem_iUnion.mpr ⟨n, ha⟩)
    exact h
  · have hx' : x ∈ Set.centralizer
        (Set.centralizer (WeakClosure.chainUnion A hA : Set (H →L[ℂ] H))) := by
      rw [WeakClosure.coe_chainUnion, ← hbi]
      exact hx
    obtain ⟨a, ha, hlt⟩ := Bicommutant.exists_norm_ampApply_sub_lt
      (WeakClosure.chainUnion A hA) hx' Ξ hε
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (show a ∈ ⋃ n, (A n : Set (H →L[ℂ] H)) from ha)
    exact ⟨n, a, hn, hlt⟩

end VonNeumannAlgebra
