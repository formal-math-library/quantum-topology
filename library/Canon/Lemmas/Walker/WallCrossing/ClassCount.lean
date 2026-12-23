/-
Wall-crossing for families of maps of representation spaces, from the meetings near the reducible
representations.
-/
import Canon.Lemmas.Walker.BaseCase.Count
import Canon.Lemmas.Walker.WallCrossing.CommutatorDefect
import Canon.Lemmas.Walker.WallCrossing.Freeze

/-!
# Wall-crossing from the shell

Let `f t` be a smooth family of maps from `Hom(G₁, SU(2))` to `Hom(Γ, SU(2))`, and `h` such a map
from `Hom(G₂, SU(2))`, all compatible with conjugation and irreducibility.  Let `F t` and `H` be the
maps of irreducible classes that they induce.  If at the times `t₀` and `t₁` no irreducible meetings
are near the reducible ones, the intersection numbers of `F t` with `H` at these times differ by the
number of the meetings of the frozen family in a thin shell around the reducible representations.

## Main result

* `ComparisonTheorems.Walker.compactIntersectionNumber_classes_eq_add`
-/

open Matrix SU2Rep Topology Filter Set Function Module
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

attribute [local instance] homTopology

variable {g : ℕ} {Γ G₁ G₂ : Type*} [Group Γ] [Group G₁] [Group G₂] [HasTraceCharts G₁ (3 * g - 3)]
  [HasTraceCharts G₂ (3 * g - 3)] [HasTraceCharts Γ (6 * g - 6)]
  {f : ℝ → (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
  {h : (G₂ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}

/-- **Wall-crossing from the shell**: if at the times `t₀` and `t₁` no irreducible meetings are near
the reducible ones, and for all small `ε` the frozen family has `s` meetings in the shell, all
transverse, then the intersection number at the time `t₁` is the sum of that at the time `t₀` and
`s`. -/
theorem compactIntersectionNumber_classes_eq_add (x₁ : FreeGroupBasis (Fin g) G₁)
    (x₂ : FreeGroupBasis (Fin g) G₂)
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₁)
      (E : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ E ∧ ∀ t σ, E (t, fun i p q => (σ (δ i)).1 p q) = fun p q => (f t σ γ).1 p q)
    (hh : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₂)
      (E : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ E ∧ ∀ t τ, E (t, fun i p q => (τ (δ i)).1 p q) = fun p q => (h τ γ).1 p q)
    (hfred : ∀ t σ, IsIrreducible (f t σ) → IsIrreducible σ)
    (hhred : ∀ τ, IsIrreducible (h τ) → IsIrreducible τ)
    (hconj : ∀ k τ, h (conj k τ) = conj k (h τ))
    {F : ℝ × irreducibleLocus G₁ → irreducibleLocus Γ}
    {H : irreducibleLocus G₂ → irreducibleLocus Γ}
    (hF : ∀ t σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₁),
      (F (t, ⟨RepSpace.mk σ, hσ⟩)).1 = RepSpace.mk (f t σ))
    (hH : ∀ τ (hτ : RepSpace.mk τ ∈ irreducibleLocus G₂),
      (H ⟨RepSpace.mk τ, hτ⟩).1 = RepSpace.mk (h τ))
    {o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₁)}
    {o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₂)}
    {oS : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus Γ)} {t₀ t₁ : ℝ}
    (hiso : ∀ t ∈ ({t₀, t₁} : Set ℝ), ∀ σ τ, f t σ = h τ → ¬(IsIrreducible σ ∧ IsIrreducible τ) →
      ∀ᶠ z : (G₁ →* specialUnitaryGroup (Fin 2) ℂ) × (G₂ →* specialUnitaryGroup (Fin 2) ℂ) in
        𝓝 (σ, τ), f t z.1 = h z.2 → ¬(IsIrreducible z.1 ∧ IsIrreducible z.2))
    {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζ₁ : ∀ r ≤ 1, ζ r = t₁) (hζ₂ : ∀ r, 2 ≤ r → ζ r = t₀)
    (hζI : ∀ r, ζ r ∈ uIcc t₀ t₁) {s : ℤ}
    (hshell : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ a b, ε ^ 2 < commutatorDefect x₁ a.1 → commutatorDefect x₁ a.1 < 2 * ε ^ 2 →
        F (ζ (commutatorDefect x₁ a.1 / ε ^ 2), a) = H b →
        Surjective (Manifold.sumDeriv (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6))
          (fun a => F (ζ (commutatorDefect x₁ a.1 / ε ^ 2), a)) H a b)) ∧
      ∑ᶠ p ∈ {p : irreducibleLocus G₁ × irreducibleLocus G₂ |
          ε ^ 2 < commutatorDefect x₁ p.1.1 ∧ commutatorDefect x₁ p.1.1 < 2 * ε ^ 2},
        Manifold.intersectionSign o₁ o₂ oS
          (fun a => F (ζ (commutatorDefect x₁ a.1 / ε ^ 2), a)) H p.1 p.2 = s) :
    compactIntersectionNumber o₁ o₂ oS (fun a => F (t₁, a)) H =
      compactIntersectionNumber o₁ o₂ oS (fun a => F (t₀, a)) H + s := by
  have := t2Space_repSpace (Γ := G₁)
  have := t2Space_repSpace (Γ := G₂)
  have := t2Space_repSpace (Γ := Γ)
  have := Manifold.locallyCompact_of_finiteDimensional (M := irreducibleLocus Γ) (𝓡 (6 * g - 6))
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin (3 * g - 3))) +
      finrank ℝ (EuclideanSpace ℝ (Fin (3 * g - 3))) =
      finrank ℝ (EuclideanSpace ℝ (Fin (6 * g - 6))) := by
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    omega
  have hfc := continuous_of_smoothFamily hf
  have hhc := continuous_of_smoothFamily (f := fun _ => h) hh
  have hFs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (3 * g - 3))) (𝓡 (6 * g - 6)) ∞ F :=
    contMDiff_classes (hasTangentCharts_of_freeGroupBasis x₁) hf hF
  have hHs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (3 * g - 3))) (𝓡 (6 * g - 6)) ∞
      fun z : ℝ × irreducibleLocus G₂ => H z.2 :=
    contMDiff_classes (f := fun _ => h) (hasTangentCharts_of_freeGroupBasis x₂) hh fun _ => hH
  have hHp : IsProperMap H := isProperMap_of_isCompact_setOf (F := fun z => H z.2) hHs.continuous
    (fun S hS => isCompact_setOf_mem_of_family (f := fun _ => h) hhc (fun _ => hhred) (fun _ => hH)
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hS) (left_mem_Icc.2 zero_le_one)
  -- at the times `t₀` and `t₁` the irreducible meetings form a compact set
  have hc : ∀ t ∈ ({t₀, t₁} : Set ℝ),
      IsCompact {p : irreducibleLocus G₁ × irreducibleLocus G₂ | F (t, p.1) = H p.2} := by
    intro t ht
    obtain ⟨K, hK, hFK⟩ := exists_isCompact_meetings (f := fun _ => f t) (h := fun _ => h)
      (F := fun z => F (t, z.2)) (H := fun z => H z.2)
      (hfc.comp (continuous_const.prodMk continuous_snd)) hhc (fun _ => hconj) (fun _ => hF t)
      (fun _ => hH) (isCompact_singleton (x := (0 : ℝ))) fun r _ σ τ he hn =>
        (continuous_snd.tendsto (r, σ, τ)).eventually (hiso t ht σ τ he hn)
    exact hK.of_isClosed_subset (isClosed_eq
      (hFs.continuous.comp (continuous_const.prodMk continuous_fst))
      (hHs.continuous.comp (continuous_const (y := (0 : ℝ)).prodMk continuous_snd)))
      fun p hp => hFK 0 rfl p.1 p.2 hp
  refine compactIntersectionNumber_eq_add_of_shell hdim hFs
    (hHs.comp (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id)) hHp
    (fun S hS => isCompact_setOf_mem_of_family hfc hfred hF isCompact_uIcc hS)
    (contMDiff_commutatorDefect x₁)
    (fun a => commutatorDefect_pos (closure_range_freeGroupBasis x₁) a.2)
    (fun r hr => isCompact_setOf_le_commutatorDefect x₁ hr) (hc t₀ (Or.inl rfl))
    (hc t₁ (Or.inr rfl)) hζ hζ₁ hζ₂ hζI hshell

end ComparisonTheorems.Walker
