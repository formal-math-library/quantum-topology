/-
Volume flows in a quasi-local algebra whose terms respect a set of sites.
-/
import Canon.Lemmas.LatticeDynamics.VolumeLimit
import Canon.Lemmas.Quantum.Lattice.QuasiLocalNet
import Canon.Lemmas.Quantum.Lattice.TwoDim.RegionAut

/-!
# Volume flows and regions

The propagators of terms inside a set of sites lie in the algebra of this set, so the limit flow
is supported in it.  When every term is inside the set or disjoint from it, the flow acts on the
algebra of the set as the flow of the terms inside it.

* `Quantum.Lattice.IsQuasiLocalAlgebra.propagator_mem_regionAlgebra`: the propagators.
* `Quantum.Lattice.IsQuasiLocalAlgebra.flow_mem_supportedAut`: the support of the limit flow.
* `Quantum.Lattice.IsQuasiLocalAlgebra.flow_eq_of_block`: flows respecting a set of sites.
* `Quantum.Lattice.IsQuasiLocalAlgebra.exists_part_of_block`: their parts in the set.
-/

open Set Filter LatticeDynamics
open scoped Topology CStarAlgebra

namespace Quantum.Lattice.IsQuasiLocalAlgebra

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι)
  {F : V → V → ℝ} {b : Finset V → ℝ} {Φ : Finset V → ℝ → A}
include hι

/-- The local algebras have dense union. -/
theorem dense_localRange : Dense (⋃ X, (localRange ι X : Set A)) := by
  refine hι.dense.mono (iUnion_mono fun X => ?_)
  rintro _ ⟨a, rfl⟩
  exact apply_mem_localRange X a

/-- A propagator whose generator lives on a smaller volume lies in its algebra. -/
theorem propagator_mem_localRange (hΦ : IsDominatedPath (localRange ι) F b Φ) {Λ : Finset V}
    {U : ℝ → ℝ → A} (hU : IsVolumePropagator Φ Λ U) {Λ₀ : Finset V}
    (hmem : ∀ r, -∑ X ∈ Λ.powerset, Φ X r ∈ localRange ι Λ₀) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : U 0 t ∈ localRange ι Λ₀ := by
  choose D hD using hmem
  have hc : Continuous D := by
    rw [(AddMonoidHomClass.isometry_of_norm (ι Λ₀) (hι.norm_apply Λ₀)).isEmbedding.continuous_iff]
    exact (hΦ.continuous_generator Λ).congr fun r => (hD r).symm
  have hsa : ∀ r, IsSelfAdjoint (D r) := fun r => hι.injective Λ₀ (by
    rw [map_star]
    exact (hD r).symm ▸ (hΦ.isSelfAdjoint_generator Λ r))
  obtain ⟨C, hC⟩ := hΦ.norm_generator_le Λ
  obtain ⟨W, hW1, -, hW, -, -⟩ := exists_propagator hc hsa (C := C) fun r => by
    rw [← hι.norm_apply Λ₀]
    exact (hD r).symm ▸ hC r
  have h := hΦ.eqOn_propagator hU (V' := fun s => ι Λ₀ (W 0 s))
    (fun s _ => (hasDerivAt_map_propagator (ι Λ₀) (hD s) (hW 0 s)).hasDerivWithinAt)
    (by rw [hW1, map_one]) ht
  exact h ▸ apply_mem_localRange Λ₀ _

variable (hΦ : IsDominatedPath (localRange ι) F b Φ) {Γ : Set V}
include hΦ

/-- The propagators of terms inside a set of sites lie in its algebra. -/
theorem propagator_mem_regionAlgebra (hΓ : ∀ (X : Finset V) t, ¬(X : Set V) ⊆ Γ → Φ X t = 0)
    {Λ : Finset V} {U : ℝ → ℝ → A} (hU : IsVolumePropagator Φ Λ U) {r t : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) : U r t ∈ hι.regionAlgebra Γ := by
  classical
  have h0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, U 0 t ∈ hι.regionAlgebra Γ := fun t ht => by
    obtain ⟨c, hc⟩ := hι.propagator_mem_localRange hΦ hU (Λ₀ := Λ.filter fun x => x ∈ Γ)
      (fun r => neg_mem (sum_mem fun X hX => by
        by_cases h : (X : Set V) ⊆ Γ
        · exact hι.monotone_localRange (fun x hx => Finset.mem_filter.2
            ⟨Finset.mem_powerset.1 hX hx, h hx⟩) (hΦ.mem X r)
        · rw [hΓ X r h]
          exact zero_mem _)) ht
    rw [← hc]
    exact hι.apply_mem_regionAlgebra (fun x hx => (Finset.mem_filter.1 hx).2) c
  rw [← hU.cocycle 0 r t, ← hU.star_eq 0 r]
  exact mul_mem (h0 t ht) (star_mem (h0 r hr))

open scoped Classical in
/-- When every term is inside a set of sites or disjoint from it, the conjugation by a propagator
acts on the algebra of the set as that by the propagator of the terms inside it. -/
theorem conj_propagator_eq_of_block
    (hblock : ∀ (X : Finset V) t, ¬(X : Set V) ⊆ Γ → ¬Disjoint (X : Set V) Γ → Φ X t = 0)
    {Λ : Finset V} {U UΓ : ℝ → ℝ → A} (hU : IsVolumePropagator Φ Λ U)
    (hUΓ : IsVolumePropagator (fun X t => if (X : Set V) ⊆ Γ then Φ X t else 0) Λ UΓ) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) {a : A}
    (ha : a ∈ hι.regionAlgebra Γ) : star (U s t) * a * U s t = star (UΓ s t) * a * UΓ s t := by
  have hΨ := hΦ.restrict fun X : Finset V => (X : Set V) ⊆ Γ
  refine sub_eq_zero.1 (norm_le_zero_iff.1 ((norm_conj_sub_le (hΦ.continuous_generator Λ)
    (hΨ.continuous_generator Λ) (hΦ.isSelfAdjoint_generator Λ) (hΨ.isSelfAdjoint_generator Λ)
    hU.self hU.mem_unitary hU.hasDerivAt hUΓ.self hUΓ.mem_unitary hUΓ.hasDerivAt hUΓ.cocycle a s t
    (fun _ => 0) continuous_const fun r hr => ?_).trans (by simp)))
  have hUm : UΓ r t ∈ hι.regionAlgebra Γ := hι.propagator_mem_regionAlgebra hΨ
    (fun X q h => if_neg h) hUΓ (Set.uIcc_subset_Icc hs ht hr) ht
  refine (norm_eq_zero.2 (sub_eq_zero.2 ?_)).le
  rw [← neg_sub', ← Finset.sum_sub_distrib]
  refine (Commute.neg_left (Commute.sum_left _ _ _ fun X _ => ?_)).eq
  by_cases hX : (X : Set V) ⊆ Γ
  · simp [hX]
  · rw [if_neg hX, sub_zero]
    by_cases hd : Disjoint (X : Set V) Γ
    · obtain ⟨c, hc⟩ := hΦ.mem X r
      exact hι.commute_of_mem_regionAlgebra hd (hc ▸ hι.apply_mem_regionAlgebra subset_rfl c)
        (mul_mem (mul_mem (star_mem hUm) ha) hUm)
    · rw [hblock X r hX hd]
      exact Commute.zero_left _

variable [Countable V] (hF : IsSummableWeight F)
include hF

/-- A dominated path has propagators in every volume and a time-one flow. -/
theorem exists_flow : ∃ (U : Finset V → ℝ → ℝ → A) (τ : A ≃⋆ₐ[ℂ] A),
    (∀ Λ, IsVolumePropagator Φ Λ (U Λ)) ∧
      ∀ a, Tendsto (fun Λ => star (U Λ 0 1) * a * U Λ 0 1) atTop (𝓝 (τ a)) := by
  choose U hU using hΦ.exists_isVolumePropagator
  obtain ⟨α, hα, -⟩ := exists_volumeFlow hι.isLocalNet_localRange hι.dense_localRange hF hΦ hU
  exact ⟨U, α 0 1, hU, hα 0 (Set.left_mem_Icc.2 zero_le_one) 1 (Set.right_mem_Icc.2 zero_le_one)⟩

variable {U : Finset V → ℝ → ℝ → A}
  (hU : ∀ Λ, IsVolumePropagator Φ Λ (U Λ)) {τ : A ≃⋆ₐ[ℂ] A}
  (hτ : ∀ a, Tendsto (fun Λ => star (U Λ 0 1) * a * U Λ 0 1) atTop (𝓝 (τ a)))
include hU hτ

/-- The inverse of the flow is the limit of the conjugations by the inverse propagators. -/
theorem tendsto_flow_symm (a : A) :
    Tendsto (fun Λ => star (U Λ 1 0) * a * U Λ 1 0) atTop (𝓝 (τ.symm a)) := by
  obtain ⟨α, hα, hinv⟩ := exists_volumeFlow hι.isLocalNet_localRange hι.dense_localRange hF hΦ hU
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  have h : τ.symm a = α 1 0 a := EquivLike.injective τ <| by
    rw [StarAlgEquiv.apply_symm_apply, tendsto_nhds_unique (hτ _) (hα 0 h01 1 h11 _), hinv]
  exact h ▸ hα 1 h11 0 h01 a

/-- **The flow of terms inside a set of sites is supported in it.** -/
theorem flow_mem_supportedAut (hΓ : ∀ (X : Finset V) t, ¬(X : Set V) ⊆ Γ → Φ X t = 0) :
    τ ∈ hι.supportedAut Γ := by
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  have hmem : ∀ Λ, ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      U Λ r t ∈ hι.regionAlgebra Γ := fun Λ r hr t ht =>
    hι.propagator_mem_regionAlgebra hΦ hΓ (hU Λ) hr ht
  refine ⟨fun a ha => tendsto_nhds_unique (hτ a) (tendsto_const_nhds.congr fun Λ => ?_),
    fun a ha => ⟨(hι.isClosed_regionAlgebra Γ).mem_of_tendsto (hτ a)
      (Eventually.of_forall fun Λ => ?_), (hι.isClosed_regionAlgebra Γ).mem_of_tendsto
      (hι.tendsto_flow_symm hΦ hF hU hτ a) (Eventually.of_forall fun Λ => ?_)⟩⟩
  · rw [mul_assoc, (hι.commute_of_mem_regionAlgebra disjoint_compl_left ha
      (hmem Λ 0 h01 1 h11)).eq, ← mul_assoc,
      Unitary.star_mul_self_of_mem ((hU Λ).mem_unitary 0 1), one_mul]
  · exact mul_mem (mul_mem (star_mem (hmem Λ 0 h01 1 h11)) ha) (hmem Λ 0 h01 1 h11)
  · exact mul_mem (mul_mem (star_mem (hmem Λ 1 h11 0 h01)) ha) (hmem Λ 1 h11 0 h01)

open scoped Classical in
/-- **Flows respecting a set of sites.**  When every term is inside the set or disjoint from it,
the flow and its inverse act on the algebra of the set as those of the terms inside it, which are
supported in it. -/
theorem flow_eq_of_block
    (hblock : ∀ (X : Finset V) t, ¬(X : Set V) ⊆ Γ → ¬Disjoint (X : Set V) Γ → Φ X t = 0)
    {UΓ : Finset V → ℝ → ℝ → A}
    (hUΓ : ∀ Λ, IsVolumePropagator (fun X t => if (X : Set V) ⊆ Γ then Φ X t else 0) Λ (UΓ Λ))
    {τΓ : A ≃⋆ₐ[ℂ] A}
    (hτΓ : ∀ a, Tendsto (fun Λ => star (UΓ Λ 0 1) * a * UΓ Λ 0 1) atTop (𝓝 (τΓ a))) {a : A}
    (ha : a ∈ hι.regionAlgebra Γ) : τ a = τΓ a ∧ τ.symm a = τΓ.symm a := by
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  refine ⟨tendsto_nhds_unique (hτ a) ((hτΓ a).congr fun Λ => ?_),
    tendsto_nhds_unique (hι.tendsto_flow_symm hΦ hF hU hτ a)
      ((hι.tendsto_flow_symm (hΦ.restrict _) hF hUΓ hτΓ a).congr fun Λ => ?_)⟩
  · exact (hι.conj_propagator_eq_of_block hΦ hblock (hU Λ) (hUΓ Λ) h01 h11 ha).symm
  · exact (hι.conj_propagator_eq_of_block hΦ hblock (hU Λ) (hUΓ Λ) h11 h01 ha).symm

/-- A flow respecting a set of sites agrees on its algebra, as does its inverse, with an
automorphism supported in it. -/
theorem exists_part_of_block
    (hblock : ∀ (X : Finset V) t, ¬(X : Set V) ⊆ Γ → ¬Disjoint (X : Set V) Γ → Φ X t = 0) :
    ∃ h ∈ hι.supportedAut Γ, ∀ a ∈ hι.regionAlgebra Γ, τ a = h a ∧ τ.symm a = h.symm a := by
  classical
  obtain ⟨UΓ, τΓ, hUΓ, hτΓ⟩ := hι.exists_flow (hΦ.restrict fun X : Finset V => (X : Set V) ⊆ Γ) hF
  exact ⟨τΓ, hι.flow_mem_supportedAut (hΦ.restrict _) hF hUΓ hτΓ fun X t h => if_neg h,
    fun a ha => hι.flow_eq_of_block hΦ hF hU hτ hblock hUΓ hτΓ ha⟩

end Quantum.Lattice.IsQuasiLocalAlgebra
