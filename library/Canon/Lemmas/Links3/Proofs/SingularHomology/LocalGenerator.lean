import Canon.Lemmas.Links3.SingularHomology.LocalOrientationSimplex
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.ChartSign
import Canon.Published3.SingularHomology.LocalOrientationSimplex

/-!
# Singular simplices that generate the local homology

`FurtherProofs.RationalSurgery.AlgebraicTopology.IsLocalGenerator` says on finite chains that a
singular simplex freely generates the local homology at a point, without asking that its boundary
miss the point. At the points of a manifold this is the official notion.

## Main results

* `Published3.Links.LocalGenerator.isLocalGenerator_iff`
-/

open AlgebraicTopology CategoryTheory Set Module Published3.LocalOrientationSimplex
open FurtherProofs.RationalSurgery.AlgebraicTopology (IsLocalGenerator)

namespace Published3.Links.LocalGenerator

variable {X : Type} [TopologicalSpace X]

/-- An element of which different scalars give different multiples is not zero and has no
torsion. -/
theorem ne_zero_and_of_injective_smul {R M : Type*} [Ring R] [Nontrivial R] [AddCommGroup M]
    [Module R M] {μ : M} (h : Function.Injective fun r : R => r • μ) :
    μ ≠ 0 ∧ ∀ r : R, r • μ = 0 → r = 0 := by
  have h' : ∀ r : R, r • μ = 0 → r = 0 := fun r hr => h (by simpa using hr)
  exact ⟨fun h0 => one_ne_zero (h' 1 (by simp [h0])), h'⟩

/-- A chain that is homologous to zero modulo `S` has class zero. -/
theorem cycleClass_eq_zero {S : Set X} {n : ℕ} {c : singularChain X n} (h : HomologousRel S c 0) :
    cycleClass ℤ (relativeChainComplex ℤ univ S (subset_univ S)) n (toRelativeChain S n c) = 0 := by
  obtain ⟨w, u, hu, hw⟩ := h
  have e := congrArg (toRelativeChain S n) hw
  rw [toRelativeChain_singularChainBoundary, map_sub, map_sub, map_zero, zero_sub,
    toRelativeChain_eq_zero_of_mem _ _ hu, sub_zero] at e
  rw [← neg_neg (toRelativeChain S n c), ← e, ← map_neg]
  exact cycleClass_d ℤ n _

/-- **Generators of the local homology agree.** At a point of a manifold of dimension `n`, a
singular `n`-simplex generates the local homology on finite chains exactly if it represents a local
orientation; in particular its boundary then misses the point. -/
theorem isLocalGenerator_iff [T1Space X] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (e : OpenPartialHomeomorph X E) {x : X} (hx : x ∈ e.source) {n : ℕ}
    (hn : finrank ℝ E = n) (s : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    IsLocalGenerator x (SingularSimplex.ofMap s) ↔ RepresentsLocalOrientation s x := by
  obtain ⟨μ, hμ⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ e hx hn
  constructor
  · rintro ⟨-, h₂⟩
    have hb : singularChainBoundary X n (Finsupp.single (SingularSimplex.ofMap s) 1) ∈
        singularChainsIn X {x}ᶜ (n - 1) := by
      obtain ⟨y, hy, hyμ⟩ := exists_cycleClass ℤ n μ
      obtain ⟨z, rfl⟩ := toRelativeChain_surjective {x}ᶜ n y
      have hz := (isCycle_toRelativeChain_iff _ n z).1 hy
      obtain ⟨m, w, u, hu, hw⟩ := h₂ z hz
      have hm : m ≠ 0 := by
        rintro rfl
        rw [Finsupp.single_zero] at hw
        rw [cycleClass_eq_zero ⟨w, u, hu, hw⟩] at hyμ
        exact (ne_zero_and_of_injective_smul hμ.1).1 hyμ.symm
      have hmb : m • singularChainBoundary X n (Finsupp.single (SingularSimplex.ofMap s) 1) ∈
          singularChainsIn X {x}ᶜ (n - 1) := by
        have e := congrArg (toRelativeChain {x}ᶜ n) hw
        rw [toRelativeChain_singularChainBoundary, map_sub, map_sub,
          toRelativeChain_eq_zero_of_mem _ _ hu, sub_zero, eq_sub_iff_add_eq] at e
        rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one, ← isCycle_toRelativeChain_iff,
          ← e]
        exact (isCycle_d ℤ n _).add ℤ n hy
      rw [mem_singularChainsIn_iff] at hmb ⊢
      rwa [Finsupp.support_smul_eq hm] at hmb
    exact ⟨hb, ⟨_, (span_ofSimplex_eq_top_iff _ n s hb).2 h₂⟩, rfl⟩
  · rintro ⟨hb, μ', hμ'⟩
    have hspan := hμ' ▸ μ'.span_eq_top
    refine ⟨fun k hk => ?_, (span_ofSimplex_eq_top_iff _ n s hb).1 hspan⟩
    have hinj := ((span_singleton_eq_top_iff_bijective_smul hμ _).1 hspan).1
    have h0 := cycleClass_eq_zero hk
    rw [toRelativeChain_single] at h0
    rw [relativeHomology.ofSimplex_of_mem ℤ univ _ (subset_univ _) n s fun _ => mem_univ _] at hinj
    exact (ne_zero_and_of_injective_smul hinj).2 k ((int_smul_eq_zsmul inferInstance k _).trans
      ((cycleClass_zsmul _ n k _ ((isCycle_ofSimplex_iff _ n s).2 hb)).2.symm.trans h0))

end Published3.Links.LocalGenerator
