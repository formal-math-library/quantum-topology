/-
The cohomology of the orbits in a representation space with semisimple reducible representations.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.OrbitDecomposition
import Canon.Lemmas.TopologicalTheories.SkeinFloer.SL2Cohomology
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Orbit.AbelianOrbit
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Orbit.IrreducibleOrbit
import Canon.Lemmas.SingularCohomology.Zero

/-!
# The cohomology of the orbits

When all reducible representations are diagonalisable, the orbit of a representation `ρ` in the
space of representations has, over a ring in which `2` is invertible, the cohomology `R` in the
degree `k` that is the dimension of the coboundaries at `ρ`, and none in the other positive
degrees: it is `SL₂(ℂ)/±1` with `k = 3`, a quadric surface with `k = 2`, or a point with `k = 0`.

## Main results

* `FarTopology.SkeinFloer.nonempty_homeomorph_pointwiseOrbit`: the two models of an orbit.
* `FarTopology.SkeinFloer.singularCohomology_conjOrbit_of_diagonalisable`: the cohomology.
-/

open Matrix CharacterVariety AlgebraicTopology Topology
open scoped MatrixGroups

universe w

noncomputable section

namespace FarTopology.SkeinFloer

variable {G : Type} [Group G]

/-- The orbit among the homomorphisms is the orbit among the functions on the group. -/
theorem nonempty_homeomorph_pointwiseOrbit (ρ : G →* SL(2, ℂ)) :
    letI := repTopology G
    Nonempty (conjOrbit ρ ≃ₜ pointwiseOrbit ρ) := by
  let _ := repTopology G
  have hind : IsInducing (fun (η : G →* SL(2, ℂ)) (g : G) => η g) :=
    (IsInducing.piMap fun _ : G => (IsInducing.subtypeVal :
      IsInducing (Subtype.val : SL(2, ℂ) → Matrix (Fin 2) (Fin 2) ℂ))).of_comp_iff.1 ⟨rfl⟩
  have hemb : IsEmbedding (fun (η : conjOrbit ρ) (g : G) => η.1 g) :=
    IsEmbedding.comp ⟨hind, DFunLike.coe_injective⟩ IsEmbedding.subtypeVal
  have hrange : Set.range (fun (η : conjOrbit ρ) (g : G) => η.1 g) = pointwiseOrbit ρ := by
    ext f
    constructor
    · rintro ⟨⟨_, P, rfl⟩, rfl⟩
      exact ⟨P, funext fun g => (conjRep_apply_eq P ρ g).symm⟩
    · rintro ⟨P, rfl⟩
      exact ⟨⟨_, P, rfl⟩, funext fun g => conjRep_apply_eq P ρ g⟩
  exact ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)⟩

/-- Commuting with a value with two eigenvalues, the coboundaries have dimension two. -/
theorem finrank_range_commutator_abelian {ρ : G →* SL(2, ℂ)} {g₀ : G}
    (h₀ : (ρ g₀).1.trace ^ 2 ≠ 4) (hc : ∀ g, ρ g * ρ g₀ = ρ g₀ * ρ g) :
    Module.finrank ℂ (LinearMap.range (commutatorMap ρ)) = 2 := by
  have hker : LinearMap.ker (commutatorMap ρ) = Submodule.span ℂ {(ρ g₀).1, 1} := by
    refine le_antisymm (fun A hA => ?_) ?_
    · obtain ⟨a, b, hab⟩ := exists_eq_smul_add_smul_one h₀ (mem_ker_commutatorMap.1 hA g₀)
      exact hab ▸ Submodule.mem_span_pair.2 ⟨a, b, rfl⟩
    · rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨mem_ker_commutatorMap.2 fun g => (congrArg Subtype.val (hc g)).symm,
        mem_ker_commutatorMap.2 fun g => by simp⟩
  have hli : LinearIndependent ℂ ![(ρ g₀).1, 1] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    rcases eq_or_ne s 0 with rfl | hs
    · exact ⟨rfl, by simpa using hst⟩
    refine absurd ?_ h₀
    have hA : (ρ g₀).1 = (-t / s) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [← inv_smul_smul₀ hs (ρ g₀).1, eq_neg_of_add_eq_zero_left hst, smul_neg, smul_smul,
        neg_div, div_eq_inv_mul, neg_smul]
    have hdet := (ρ g₀).det_coe
    rw [hA, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet
    rw [hA, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    push_cast
    linear_combination 4 * hdet
  have h := LinearMap.finrank_range_add_finrank_ker (commutatorMap ρ)
  rw [hker, show ({(ρ g₀).1, 1} : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
      Set.range ![(ρ g₀).1, 1] by simp [Matrix.range_cons, Matrix.range_empty, Set.pair_comm],
    finrank_span_eq_card hli, Module.finrank_matrix] at h
  simp at h
  omega

variable (hd : ∀ τ : G →* SL(2, ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
    ∀ g, ∃ k : ℂ, (τ g).1 *ᵥ v = k • v) →
    ∃ P : SL(2, ℂ), ∀ g, (P * τ g * P⁻¹).1 0 1 = 0 ∧ (P * τ g * P⁻¹).1 1 0 = 0)
  (R : Type w) [CommRing R]

include hd in
/-- **The cohomology of an orbit.** -/
theorem singularCohomology_conjOrbit_of_diagonalisable (h2 : IsUnit (2 : R))
    (ρ : G →* SL(2, ℂ)) :
    letI := repTopology G
    Nonempty (singularCohomologyB R (conjOrbit ρ) R
        (Module.finrank ℂ (LinearMap.range (commutatorMap ρ))) ≃ₗ[R] R) ∧
      ∀ n, n ≠ 0 → n ≠ Module.finrank ℂ (LinearMap.range (commutatorMap ρ)) →
        Subsingleton (singularCohomologyB R (conjOrbit ρ) R n) := by
  let _ := repTopology G
  rcases irreducible_or_regular_value_or_central hd ρ with h | ⟨g₀, h₀, hc⟩ | ⟨hz, hsingle⟩
  · rw [finrank_range_commutator_irreducible h]
    have hq := isQuotientMap_orbitMap h
    let p : C(SL(2, ℂ), conjOrbit ρ) := ⟨orbitMap ρ, hq.continuous⟩
    have hfib : ∀ a b, p a = p b ↔ a = b ∨ a = -b := fun a b =>
      Subtype.ext_iff.trans (conjRep_eq_conjRep_iff h a b)
    exact ⟨nonempty_linearEquiv_singularCohomology_signQuotient_three R (p := p) hq hfib h2,
      fun n h0 h3 => subsingleton_singularCohomology_signQuotient R (p := p) hq hfib h2 h0 h3⟩
  · rw [finrank_range_commutator_abelian h₀ hc]
    obtain ⟨e⟩ := nonempty_homeomorph_pointwiseOrbit ρ
    obtain ⟨⟨f⟩, hsub⟩ := singularCohomology_abelianOrbit R ρ g₀ h₀ hc
    have e' := fun n => singularCohomologyB.equivOfHomotopyEquiv R R n e.toHomotopyEquiv
    exact ⟨⟨(e' 2).symm.trans f⟩, fun n h0 hn =>
      have := hsub n h0 hn
      (e' n).symm.toEquiv.subsingleton⟩
  · rw [finrank_range_commutator_central (ρ := ρ) fun g => by
      rcases hz g with h | h <;> simp [h]]
    have : Unique (conjOrbit ρ) := by rw [hsingle]; exact Set.uniqueSingleton ρ
    exact ⟨⟨singularCohomologyZeroEquivOfPathConnected R (conjOrbit ρ) R⟩,
      fun n h0 _ => subsingleton_singularCohomology_of_subsingleton R (conjOrbit ρ) R h0⟩

end FarTopology.SkeinFloer
