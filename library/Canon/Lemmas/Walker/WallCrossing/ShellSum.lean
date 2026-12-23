/-
Wall-crossing for families of maps of representation spaces, from the meetings near each reducible
representation.
-/
import Canon.Lemmas.Walker.WallCrossing.ClassCount

/-!
# The meetings in a thin shell

If the meetings in a shell around the reducible representations can only accumulate at finitely many
places as the shell becomes thin, and there they lie on one curve of meetings each, then for a thin
shell they are the points of these curves.  So the wall-crossing number is the sum of the signs of
the curves.

## Main result

* `ComparisonTheorems.Walker.compactIntersectionNumber_classes_eq_add_sum`
-/

open Matrix SU2Rep Topology Filter Set Function Module
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

/-- Sets `M ε` whose points accumulate for `ε` tending to `0` only on the curves `p i`, which tend
to different places, consist of the points of these curves for small `ε`. -/
theorem eventually_eq_range_of_seq {X P ι : Type*} [TopologicalSpace X] [SeqCompactSpace X]
    [T2Space X] [Finite ι] {e : P → X} {M : ℝ → Set P} {c : ι → X} (hc : Injective c)
    {p : ι → ℝ → P} (hp : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), p i ε ∈ M ε)
    (hpc : ∀ i, Tendsto (fun ε => e (p i ε)) (𝓝[>] 0) (𝓝 (c i)))
    (hM : ∀ (ε : ℕ → ℝ) (q : ℕ → P) (x : X), Tendsto ε atTop (𝓝[>] 0) → (∀ n, q n ∈ M (ε n)) →
      Tendsto (fun n => e (q n)) atTop (𝓝 x) → ∃ n i, q n = p i (ε n)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), M ε = range (fun i => p i ε) ∧ Injective fun i => p i ε := by
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ M ε, q ∈ range fun i => p i ε := by
    by_contra hcon
    obtain ⟨ε, hε, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
    simp only [not_forall] at hbad
    choose q hq hne using hbad
    obtain ⟨x, φ, hφ, hx⟩ := SeqCompactSpace.tendsto_subseq fun n => e (q n)
    obtain ⟨n, i, h⟩ := hM (ε ∘ φ) (q ∘ φ) x (hε.comp hφ.tendsto_atTop) (fun n => hq _) hx
    exact hne (φ n) ⟨i, h.symm⟩
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, p i ε = p j ε → i = j := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    · obtain ⟨U, V, hU, hV, hiU, hjV, hUV⟩ := t2_separation (hc.ne hij)
      filter_upwards [(hpc i).eventually (hU.mem_nhds hiU), (hpc j).eventually (hV.mem_nhds hjV)]
        with ε hi hj h
      exact (disjoint_left.1 hUV hi (h ▸ hj)).elim
  filter_upwards [h1, h2, eventually_all.2 hp] with ε h1 h2 h3
  exact ⟨Subset.antisymm h1 (range_subset_iff.2 h3), fun i j h => h2 i j h⟩

attribute [local instance] homTopology

variable {g : ℕ} {Γ G₁ G₂ : Type*} [Group Γ] [Group G₁] [Group G₂] [HasTraceCharts G₁ (3 * g - 3)]
  [HasTraceCharts G₂ (3 * g - 3)] [HasTraceCharts Γ (6 * g - 6)]
  {f : ℝ → (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
  {h : (G₂ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}

/-- **Wall-crossing as a sum over reducible representations**: let the meetings of the frozen family
in the shell accumulate only at the places `c i`, where they lie on the curve `p i` of transverse
meetings with the sign `s i`.  Then the intersection number at the time `t₁` is the sum of that at
the time `t₀` and the signs `s i`. -/
theorem compactIntersectionNumber_classes_eq_add_sum (x₁ : FreeGroupBasis (Fin g) G₁)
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
    (hζI : ∀ r, ζ r ∈ uIcc t₀ t₁) {ι : Type*} [Fintype ι] {c : ι → RepSpace G₁ × RepSpace G₂}
    (hc : Injective c) {p : ι → ℝ → irreducibleLocus G₁ × irreducibleLocus G₂} {s : ι → ℤ}
    (hs : ∀ i, s i ≠ 0)
    (hp : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ 2 < commutatorDefect x₁ (p i ε).1.1 ∧
      commutatorDefect x₁ (p i ε).1.1 < 2 * ε ^ 2 ∧ Manifold.intersectionSign o₁ o₂ oS
        (fun a => F (ζ (commutatorDefect x₁ a.1 / ε ^ 2), a)) H (p i ε).1 (p i ε).2 = s i)
    (hpc : ∀ i, Tendsto (fun ε => ((p i ε).1.1, (p i ε).2.1)) (𝓝[>] 0) (𝓝 (c i)))
    (huniq : ∀ (ε : ℕ → ℝ) (q : ℕ → irreducibleLocus G₁ × irreducibleLocus G₂) (x),
      Tendsto ε atTop (𝓝[>] 0) → (∀ n, ε n ^ 2 < commutatorDefect x₁ (q n).1.1 ∧
        commutatorDefect x₁ (q n).1.1 < 2 * ε n ^ 2 ∧
          F (ζ (commutatorDefect x₁ (q n).1.1 / ε n ^ 2), (q n).1) = H (q n).2) →
      Tendsto (fun n => ((q n).1.1, (q n).2.1)) atTop (𝓝 x) → ∃ n i, q n = p i (ε n)) :
    compactIntersectionNumber o₁ o₂ oS (fun a => F (t₁, a)) H =
      compactIntersectionNumber o₁ o₂ oS (fun a => F (t₀, a)) H + ∑ i, s i := by
  refine compactIntersectionNumber_classes_eq_add x₁ x₂ hf hh hfred hhred hconj hF hH hiso hζ hζ₁
    hζ₂ hζI ?_
  have h1 : Countable G₁ := x₁.repr.injective.countable
  have h2 : Countable G₂ := x₂.repr.injective.countable
  have := secondCountableTopology_repSpace (Γ := G₁)
  have := secondCountableTopology_repSpace (Γ := G₂)
  have := t2Space_repSpace (Γ := G₁)
  have := t2Space_repSpace (Γ := G₂)
  have : CompactSpace (RepSpace G₁) := compactSpace_quotient isInducing_homTopology (conjSetoid G₁)
  have : CompactSpace (RepSpace G₂) := compactSpace_quotient isInducing_homTopology (conjSetoid G₂)
  have hmeet := fun (i : ι) (ε : ℝ) (h : Manifold.intersectionSign o₁ o₂ oS
    (fun a => F (ζ (commutatorDefect x₁ a.1 / ε ^ 2), a)) H (p i ε).1 (p i ε).2 = s i) =>
      Manifold.intersectionSign_ne_zero_iff.1 (h.trans_ne (hs i))
  filter_upwards [eventually_eq_range_of_seq
    (e := fun q : irreducibleLocus G₁ × irreducibleLocus G₂ => (q.1.1, q.2.1)) (M := fun ε => {q |
      ε ^ 2 < commutatorDefect x₁ q.1.1 ∧ commutatorDefect x₁ q.1.1 < 2 * ε ^ 2 ∧
        F (ζ (commutatorDefect x₁ q.1.1 / ε ^ 2), q.1) = H q.2}) hc
    (fun i => (hp i).mono fun ε h => ⟨h.1, h.2.1, (hmeet i ε h.2.2).1⟩) hpc huniq,
    eventually_all.2 hp] with ε hM hpε
  refine ⟨fun a b h1 h2 he => ?_, ?_⟩
  · obtain ⟨i, hi⟩ : (a, b) ∈ range fun i => p i ε := hM.1 ▸ ⟨h1, h2, he⟩
    have h := (hmeet i ε (hpε i).2.2).2.2
    rwa [show (p i ε).1 = a from congrArg Prod.fst hi,
      show (p i ε).2 = b from congrArg Prod.snd hi] at h
  · refine (finsum_mem_inter_support_eq _ _ (range fun i => p i ε) ?_).trans ?_
    · rw [← hM.1]
      ext q
      refine ⟨fun h => ⟨⟨h.1.1, h.1.2, (Manifold.intersectionSign_ne_zero_iff.1 h.2).1⟩, h.2⟩,
        fun h => ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩⟩
    · rw [finsum_mem_range hM.2, finsum_eq_sum_of_fintype]
      exact Finset.sum_congr rfl fun i _ => (hpε i).2.2

end ComparisonTheorems.Walker
