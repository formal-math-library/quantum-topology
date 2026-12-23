/-
The spectral flow of finite direct sums of families of operators.
-/
import Canon.Lemmas.SpectralFlow.Conjugation
import Canon.Lemmas.SpectralFlow.DirectSum

/-!
# Spectral flow of finite direct sums

The spectral flows of finitely many families of operators, each defined everywhere on its space, add
up to the spectral flow of the direct sum.

## Main results

* `SpectralFlow.IsSpectralFlow.of_comp_eq`: isomorphic families have the same spectral flow.
* `SpectralFlow.IsSpectralFlow.pi`: **finite direct sums**.
-/

open Module

namespace SpectralFlow

/-- Isomorphic families of operators have the same spectral flow. -/
theorem IsSpectralFlow.of_comp_eq {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (U : V ≃ₗ[ℝ] W) {S : ℝ → End ℝ V} {T : ℝ → End ℝ W}
    (h : ∀ t x, T t (U x) = U (S t x)) {α β : ℝ} {n : ℤ}
    (hn : IsSpectralFlow (fun t => (S t).toPMap ⊤) α β n) :
    IsSpectralFlow (fun t => (T t).toPMap ⊤) α β n := by
  refine hn.of_eigenspace_eq_map U fun t μ => ?_
  rw [eigenspace_toPMap, eigenspace_toPMap]
  ext y
  rw [Submodule.mem_map_equiv, End.mem_eigenspace_iff, End.mem_eigenspace_iff,
    ← U.injective.eq_iff, ← h, U.apply_symm_apply, map_smul, U.apply_symm_apply]

/-- **The spectral flow of a finite direct sum.** -/
theorem IsSpectralFlow.pi {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)] {T : ∀ i, ℝ → End ℝ (V i)} {α β : ℝ} {n : ι → ℤ}
    (hαβ : α ≤ β) (h : ∀ i, IsSpectralFlow (fun c => (T i c).toPMap ⊤) α β (n i)) :
    IsSpectralFlow (fun c => (LinearMap.pi fun i => T i c ∘ₗ LinearMap.proj i :
      End ℝ (∀ i, V i)).toPMap ⊤) α β (∑ i, n i) := by
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ (V : ι → Type _)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)] (T : ∀ i, ℝ → End ℝ (V i)) (n : ι → ℤ),
    (∀ i, IsSpectralFlow (fun c => (T i c).toPMap ⊤) α β (n i)) →
    IsSpectralFlow (fun c => (LinearMap.pi fun i => T i c ∘ₗ LinearMap.proj i :
      End ℝ (∀ i, V i)).toPMap ⊤) α β (∑ i, n i)) ?_ ?_ ?_ ι V T n h
  · intro ι ι' _ e ih V _ _ T n h
    have h1 := ih (fun i => V (e i)) (fun i => T (e i)) (fun i => n (e i)) fun i => h (e i)
    have h2 := @Fintype.sum_equiv _ _ _ (.ofEquiv ι' e.symm) _ _ e (fun i => n (e i)) n fun _ => rfl
    rw [h2] at h1
    refine h1.of_comp_eq (LinearEquiv.piCongrLeft ℝ V e) fun t x => funext fun i => ?_
    obtain ⟨i, rfl⟩ := e.surjective i
    have h3 (y : ∀ i, V (e i)) : LinearEquiv.piCongrLeft ℝ V e y (e i) = y i :=
      Equiv.piCongrLeft_apply_apply V e y i
    rw [h3]
    exact congrArg (T (e i) t) (h3 x)
  · intro V _ _ T n _
    have h1 : (fun c => (LinearMap.pi fun i => T i c ∘ₗ LinearMap.proj i :
        End ℝ (∀ i, V i)).toPMap ⊤) = fun _ => (0 : End ℝ (∀ i, V i)).toPMap ⊤ :=
      funext fun c => congrArg (LinearMap.toPMap · ⊤) (Subsingleton.elim _ _)
    rw [h1, Finset.univ_eq_empty, Finset.sum_empty]
    exact isSpectralFlow_constant hαβ one_pos (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      inferInstance
  · intro ι _ ih V _ _ T n h
    have h1 := (h none).directSum (ih (fun i => V (some i)) (fun i => T (some i))
      (fun i => n (some i)) fun i => h (some i))
    simp only [directSum_toPMap] at h1
    rw [Fintype.sum_option]
    refine h1.of_comp_eq (LinearEquiv.piOptionEquivProd ℝ).symm fun t x => funext fun i => ?_
    cases i <;> rfl

end SpectralFlow
