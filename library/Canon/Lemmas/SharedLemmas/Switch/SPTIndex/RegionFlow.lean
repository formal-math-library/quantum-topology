/-
Volume flows in a quasi-local algebra and automorphisms of the algebra of a region.
-/
import Canon.Lemmas.LatticeDynamics.VolumeLimit
import Canon.Lemmas.Quantum.Lattice.OnSiteAction
import Canon.Quantum.Lattice.PlanarPath

/-!
# Volume flows and automorphisms of regions

The propagators of terms inside a set of sites lie in the algebra of this set, so their limit flow
is an automorphism of this algebra, extended by the identity (`IsAutOn`).  When every term is
inside the set or disjoint from it, the flow acts on the algebra of the set as that automorphism.

* `SharedLemmas.propagator_mem_regionAlgebra`: the propagators.
* `SharedLemmas.exists_isAutOn_flow`: the limit flow of terms that respect a set of sites.
* `SharedLemmas.restrictAut`: the automorphism of the algebra of the region.
-/

open Set Filter LatticeDynamics Quantum.Lattice
open scoped Topology CStarAlgebra

namespace SharedLemmas

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι)

section Restrict

variable {hι} {Γ : Set V} {η : A ≃⋆ₐ[ℂ] A} (hη : hι.IsAutOn Γ η)
include hη

/-- An automorphism of the algebra of a region maps this algebra into itself. -/
theorem apply_mem_of_isAutOn {a : A} (ha : a ∈ hι.regionAlgebra Γ) : η a ∈ hι.regionAlgebra Γ :=
  hη.1.subset (mem_image_of_mem η ha)

/-- So does its inverse. -/
theorem symm_apply_mem_of_isAutOn {a : A} (ha : a ∈ hι.regionAlgebra Γ) :
    η.symm a ∈ hι.regionAlgebra Γ := by
  obtain ⟨b, hb, rfl⟩ := hη.1.superset ha
  rwa [StarAlgEquiv.symm_apply_apply]

/-- An automorphism of the algebra of a region, extended by the identity, as an automorphism of
this algebra. -/
def restrictAut : hι.regionAlgebra Γ ≃⋆ₐ[ℂ] hι.regionAlgebra Γ where
  toFun a := ⟨η a, apply_mem_of_isAutOn hη a.2⟩
  invFun a := ⟨η.symm a, symm_apply_mem_of_isAutOn hη a.2⟩
  left_inv a := Subtype.ext (η.symm_apply_apply a)
  right_inv a := Subtype.ext (η.apply_symm_apply a)
  map_mul' a b := Subtype.ext (map_mul η (a : A) b)
  map_add' a b := Subtype.ext (map_add η (a : A) b)
  map_star' a := Subtype.ext (map_star η (a : A))
  map_smul' z a := Subtype.ext (map_smul η z (a : A))

end Restrict

variable {F : V → V → ℝ} {b : Finset V → ℝ} {Φ : Finset V → ℝ → A}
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
    obtain ⟨c, hc⟩ := propagator_mem_localRange hι hΦ hU (Λ₀ := Λ.filter fun x => x ∈ Γ)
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
  have hUm : UΓ r t ∈ hι.regionAlgebra Γ := propagator_mem_regionAlgebra hι hΨ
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

/-- **Flows of terms that respect a set of sites.**  When every term is inside the set or disjoint
from it, the flow acts on the algebra of the set as an automorphism of this algebra.  An
automorphism of the whole algebra that fixes the terms commutes with the latter. -/
theorem exists_isAutOn_flow [Countable V] (hF : IsSummableWeight F)
    (hblock : ∀ (X : Finset V) t, ¬(X : Set V) ⊆ Γ → ¬Disjoint (X : Set V) Γ → Φ X t = 0)
    {U : Finset V → ℝ → ℝ → A} (hU : ∀ Λ, IsVolumePropagator Φ Λ (U Λ)) {τ : A → A}
    (hτ : ∀ a, Tendsto (fun Λ => star (U Λ 0 1) * a * U Λ 0 1) atTop (𝓝 (τ a))) :
    ∃ η : A ≃⋆ₐ[ℂ] A, hι.IsAutOn Γ η ∧ (∀ a ∈ hι.regionAlgebra Γ, τ a = η a) ∧
      ∀ f : A ≃⋆ₐ[ℂ] A, (∀ X t, f (Φ X t) = Φ X t) → ∀ a, η (f a) = f (η a) := by
  classical
  have hΨ := hΦ.restrict fun X : Finset V => (X : Set V) ⊆ Γ
  choose UΓ hUΓ using fun Λ => hΨ.exists_isVolumePropagator Λ
  obtain ⟨α, hα, hinv⟩ := exists_volumeFlow hι.isLocalNet_localRange (dense_localRange hι) hF hΨ hUΓ
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  have hmem : ∀ Λ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      UΓ Λ s t ∈ hι.regionAlgebra Γ := fun Λ s hs t ht =>
    propagator_mem_regionAlgebra hι hΨ (fun X t h => if_neg h) (hUΓ Λ) hs ht
  have hreg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ a ∈ hι.regionAlgebra Γ,
      α s t a ∈ hι.regionAlgebra Γ := fun s hs t ht a ha =>
    (hι.isClosed_regionAlgebra Γ).mem_of_tendsto (hα s hs t ht a) (Eventually.of_forall fun Λ =>
      mul_mem (mul_mem (star_mem (hmem Λ s hs t ht)) ha) (hmem Λ s hs t ht))
  refine ⟨α 0 1, ⟨(image_subset_iff.2 (hreg 0 h01 1 h11)).antisymm fun a ha =>
    ⟨α 1 0 a, hreg 1 h11 0 h01 a ha, hinv a⟩, fun a ha => ?_⟩, fun a ha => ?_, fun f hf => ?_⟩
  · refine tendsto_nhds_unique (hα 0 h01 1 h11 a) (tendsto_const_nhds.congr fun Λ => ?_)
    rw [mul_assoc, (hι.commute_of_mem_regionAlgebra disjoint_compl_left ha
      (hmem Λ 0 h01 1 h11)).eq, ← mul_assoc,
      Unitary.star_mul_self_of_mem ((hUΓ Λ).mem_unitary 0 1), one_mul]
  · exact tendsto_nhds_unique (hτ a) ((hα 0 h01 1 h11 a).congr fun Λ =>
      (conj_propagator_eq_of_block hι hΦ hblock (hU Λ) (hUΓ Λ) h01 h11 ha).symm)
  · refine hΨ.flow_map hUΓ (hα 0 h01 1 h11) f fun X t => ?_
    split_ifs
    · exact hf X t
    · exact map_zero f

end SharedLemmas
