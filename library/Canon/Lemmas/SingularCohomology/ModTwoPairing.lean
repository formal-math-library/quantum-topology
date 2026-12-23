/-
Cocycles modulo two and integral chains.
-/
import Canon.Lemmas.RelativeCohomology.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Cocycles modulo two and integral chains

A cochain with values in `ZMod 2` that vanishes on every integral chain whose boundary is divisible
by two is a coboundary, as such chains are the cycles modulo two.  Relative to a subset `S` the
boundary need only be divisible by two up to a chain of `S`.

## Main results

* `AlgebraicTopology.mem_relativeCoboundaries_of_forall_linearCombination_eq_zero`.
* `AlgebraicTopology.mem_singularCoboundaries_of_forall_linearCombination_eq_zero`.
-/

universe u

open Simplicial

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- The boundary of chains modulo two. -/
private noncomputable def boundaryModTwo (n : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌ →₀ ZMod 2) →ₗ[ZMod 2]
      ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ ZMod 2) :=
  ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
    Finsupp.lmapDomain (ZMod 2) (ZMod 2) ((TopCat.toSSet.obj (TopCat.of X)).δ i)

/-- Reduction of chains modulo two. -/
private noncomputable def reduceModTwo (n : ℕ) : singularChain X n →+
    ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ ZMod 2) :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2))

/-- Reduction commutes with the boundary. -/
private theorem reduceModTwo_boundary (n : ℕ) (c : singularChain X (n + 1)) :
    reduceModTwo n (singularChainBoundary X (n + 1) c) =
      boundaryModTwo n (reduceModTwo (n + 1) c) := by
  refine DFunLike.congr_fun (f := (reduceModTwo n).comp
    (singularChainBoundary X (n + 1)).toAddMonoidHom)
      (g := (boundaryModTwo n).toAddMonoidHom.comp (reduceModTwo (n + 1)))
        (Finsupp.addHom_ext fun σ a => ?_) c
  simp [reduceModTwo, boundaryModTwo, singularChainBoundary, Finsupp.mapDomain_single]

/-- The simplices of a subset. -/
private def simplicesIn (S : Set X) (n : ℕ) : Set ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :=
  {τ | ∀ t, SingularSimplex.toMap τ t ∈ S}

/-- The boundary of chains modulo two, modulo the chains of a subset. -/
private noncomputable def relBoundaryModTwo (S : Set X) (n : ℕ) :=
  (Finsupp.supported (ZMod 2) (ZMod 2) (simplicesIn S n)).mkQ ∘ₗ boundaryModTwo (X := X) n

open Classical in
/-- A cochain modulo two that vanishes on the integral chains whose boundary is even outside `S`
vanishes on the cycles modulo two and `S`. -/
private theorem mem_dualAnnihilator_ker {S : Set X} {n : ℕ}
    {φ : singularCochain X (ZMod 2) (n + 1)}
    (h : ∀ (c : singularChain X (n + 1)) (e : singularChain X n), ∀ s ∈ singularChainsIn X S n,
      singularChainBoundary X (n + 1) c = (2 : ℤ) • e + s → Finsupp.linearCombination ℤ φ c = 0) :
    Finsupp.linearCombination (ZMod 2) φ ∈
      (LinearMap.ker (relBoundaryModTwo S n)).dualAnnihilator := by
  rw [Submodule.mem_dualAnnihilator]
  intro c hc
  obtain ⟨c', rfl⟩ : ∃ c', reduceModTwo (X := X) (n + 1) c' = c :=
    Finsupp.mapRange_surjective _ Int.cast_zero ZMod.intCast_surjective c
  rw [LinearMap.mem_ker, relBoundaryModTwo, LinearMap.comp_apply, ← reduceModTwo_boundary,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Finsupp.mem_supported'] at hc
  set b : singularChain X n := singularChainBoundary X (n + 1) c' with hb
  have h1 := h c' ((b.mapRange (· / 2) (Int.zero_ediv 2)).filter (· ∉ simplicesIn S n))
    (b.filter (· ∈ simplicesIn S n)) ?_ ?_
  · rw [← h1, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, reduceModTwo,
      Finsupp.mapRange.addMonoidHom_apply,
      Finsupp.sum_mapRange_index (h := fun σ a => a • φ σ) fun σ => zero_smul _ _]
    exact Finsupp.sum_congr fun σ _ => Int.cast_smul_eq_zsmul _ _ _
  · rw [mem_singularChainsIn_iff]
    intro τ hτ
    rw [Finsupp.support_filter, Finset.mem_filter] at hτ
    exact hτ.2
  · refine Finsupp.ext fun τ => ?_
    change b τ = _
    by_cases hτ : τ ∈ simplicesIn S n
    · simp [hτ]
    · have h2 : (2 : ℤ) ∣ b τ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (hc τ hτ)
      simp [hτ, Int.mul_ediv_cancel' h2]

/-- A cochain modulo two that vanishes on the integral chains whose boundary is even outside `S` is
a relative coboundary. -/
theorem mem_relativeCoboundaries_of_forall_linearCombination_eq_zero {S : Set X} {n : ℕ}
    {φ : singularCochain X (ZMod 2) (n + 1)}
    (h : ∀ (c : singularChain X (n + 1)) (e : singularChain X n), ∀ s ∈ singularChainsIn X S n,
      singularChainBoundary X (n + 1) c = (2 : ℤ) • e + s → Finsupp.linearCombination ℤ φ c = 0) :
    φ ∈ relativeCoboundaries (ZMod 2) X (ZMod 2) S (n + 1) := by
  obtain ⟨ψ, hψ⟩ := (LinearMap.range_dualMap_eq_dualAnnihilator_ker (relBoundaryModTwo S n)).ge
    (mem_dualAnnihilator_ker h)
  refine mem_relativeCoboundaries_succ_iff.2
    ⟨fun τ => ψ (Submodule.Quotient.mk (Finsupp.single τ 1)),
      mem_relativeCochains_iff_forall.2 fun τ hτ => ?_, funext fun σ => ?_⟩
  · rw [(Submodule.Quotient.mk_eq_zero _).2 (Finsupp.single_mem_supported (ZMod 2) 1
      (show τ ∈ simplicesIn S n from hτ)), map_zero]
  · have h1 := congrArg (fun f => f (Finsupp.single σ 1)) hψ
    simp only [LinearMap.dualMap_apply, Finsupp.linearCombination_single, one_smul] at h1
    rw [← h1, singularCoboundary_apply_eq_sum, relBoundaryModTwo, boundaryModTwo]
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Submodule.mkQ_apply]

/-- A cochain modulo two that vanishes on the integral chains with even boundary is a
coboundary. -/
theorem mem_singularCoboundaries_of_forall_linearCombination_eq_zero {n : ℕ}
    {φ : singularCochain X (ZMod 2) (n + 1)}
    (h : ∀ (c : singularChain X (n + 1)) (e : singularChain X n),
      singularChainBoundary X (n + 1) c = (2 : ℤ) • e → Finsupp.linearCombination ℤ φ c = 0) :
    φ ∈ singularCoboundariesB (ZMod 2) X (ZMod 2) (n + 1) := by
  have hφ : φ ∈ relativeCoboundaries (ZMod 2) X (ZMod 2) ∅ (n + 1) :=
    mem_relativeCoboundaries_of_forall_linearCombination_eq_zero fun c e s hs hc => by
      obtain rfl : s = 0 := by
        rw [mem_singularChainsIn_iff] at hs
        exact Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun σ hσ =>
          hs σ hσ (Classical.arbitrary _))
      exact h c e (by rw [hc, add_zero])
  obtain ⟨η, -, hη⟩ := mem_relativeCoboundaries_succ_iff.1 hφ
  exact ⟨η, hη⟩

end AlgebraicTopology
