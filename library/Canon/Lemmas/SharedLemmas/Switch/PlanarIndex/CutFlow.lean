/-
The flow of a rapidly decaying path of interactions on the square lattice is cuttable.
-/
import Canon.Lemmas.SharedLemmas.Switch.PlanarIndex.ConeSums
import Canon.Lemmas.SharedLemmas.Switch.PlanarIndex.PreparedState
import Canon.Lemmas.LatticeDynamics.Gluing
import Canon.Lemmas.Quantum.Lattice.TwoDim.BulkFlowTerms
import Canon.Lemmas.Quantum.Lattice.VolumeFlow

/-!
# Flows cut along cones

The time-one flow of a path of interactions dominated by a high inverse power of the distance is,
at every slope, an inner automorphism after the flow of the terms inside the pieces of the two
cuts, followed by a correction inside the strips.  Both commute with the automorphisms fixing all
terms, so the flow is cuttable with them.

* `SharedLemmas.Quantum.Lattice.isBlockDiagonal_flow`: flows of terms inside disjoint sets.
* `SharedLemmas.Quantum.Lattice.isCuttableWith_flow`: the flow is cuttable.
-/

open SharedLemmas Quantum.Lattice
open Set Filter LatticeDynamics
open scoped Topology

universe u

namespace SharedLemmas.Quantum.Lattice

variable {n : ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
  {F : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ} {b : Finset (Fin 2 → ℤ) → ℝ}
  {Φ : Finset (Fin 2 → ℤ) → ℝ → A} (hΦ : IsDominatedPath (localRange ι) F b Φ)
  (hF : IsSummableWeight F) {U : Finset (Fin 2 → ℤ) → ℝ → ℝ → A}
  (hU : ∀ Λ, IsVolumePropagator Φ Λ (U Λ)) {τ : A ≃⋆ₐ[ℂ] A}
  (hτ : ∀ a, Tendsto (fun Λ => star (U Λ 0 1) * a * U Λ 0 1) atTop (𝓝 (τ a)))
  {κ : Type*} {P : κ → Set (Fin 2 → ℤ)}
include hΦ hF hU hτ

/-- A flow of terms each inside one of disjoint sets agrees on the algebra of each of them with an
automorphism supported in it, as does its inverse. -/
theorem exists_part_of_disjoint (hP : Pairwise (Function.onFun Disjoint P))
    (hterm : ∀ (X : Finset (Fin 2 → ℤ)) t,
      (¬∃ i, (X : Set (Fin 2 → ℤ)) ⊆ P i) → Φ X t = 0) (i : κ) :
    ∃ h ∈ hι.supportedAut (P i), ∀ a ∈ hι.regionAlgebra (P i),
      τ a = h a ∧ τ.symm a = h.symm a := by
  refine hι.exists_part_of_block hΦ hF hU hτ fun X t hi hd => hterm X t ?_
  rintro ⟨j, hj⟩
  by_cases hij : j = i
  · exact hi (hij ▸ hj)
  · exact hd ((hP hij).mono_left hj)

/-- A flow of terms each inside one of disjoint sets covering the lattice is block diagonal. -/
theorem isBlockDiagonal_flow [Finite κ] (hP : Pairwise (Function.onFun Disjoint P))
    (hterm : ∀ (X : Finset (Fin 2 → ℤ)) t, (¬∃ i, (X : Set (Fin 2 → ℤ)) ⊆ P i) → Φ X t = 0)
    (hcov : ⋃ i, P i = Set.univ) : hι.IsBlockDiagonal P τ :=
  ⟨hcov, fun i => by
    obtain ⟨h, hh, he⟩ := exists_part_of_disjoint hι hΦ hF hU hτ hP hterm i
    exact ⟨h, hh, fun a ha => (he a ha).1⟩⟩

omit hΦ hF hU hτ in
/-- **The flow is cuttable**, compatibly with the automorphisms fixing all terms. -/
theorem isCuttableWith_flow {p : ℕ} (hp : 16 ≤ p)
    (hΦ : IsDominatedPath (localRange ι) (fun x y => ((1 + dist x y) ^ p)⁻¹) b Φ)
    (hU : ∀ Λ, IsVolumePropagator Φ Λ (U Λ))
    (hτ : ∀ a, Tendsto (fun Λ => star (U Λ 0 1) * a * U Λ 0 1) atTop (𝓝 (τ a)))
    {B : Set (A ≃⋆ₐ[ℂ] A)} (hB : ∀ f ∈ B, ∀ X t, f (Φ X t) = Φ X t) :
    IsCuttableWith hι B τ := by
  classical
  have hF := isSummableWeight_inv_one_add_dist_pow (ν := 2) (p := p) (by omega)
  intro s hs
  let q₀ : Finset (Fin 2 → ℤ) → Prop := fun X => ∃ i, (X : Set (Fin 2 → ℤ)) ⊆ conePiece s i
  let qS : Finset (Fin 2 → ℤ) → Prop := fun X => ∃ k, (X : Set (Fin 2 → ℤ)) ⊆ coneStrips s k
  have hΦ₀ := hΦ.restrict q₀
  have hΦS := hΦ.restrict qS
  have hΦS₀ := hΦ.restrict fun X => q₀ X ∧ qS X
  obtain ⟨U₀, τ₀, hU₀, hτ₀⟩ := hι.exists_flow hΦ₀ hF
  obtain ⟨US, τS, hUS, hτS⟩ := hι.exists_flow hΦS hF
  obtain ⟨US₀, τS₀, hUS₀, hτS₀⟩ := hι.exists_flow hΦS₀ hF
  have hdS := pairwise_disjoint_coneStrip hs
  obtain ⟨v, hv, heq, -⟩ := exists_gluing hι.isLocalNet_localRange hι.dense_localRange hF hΦ
    (pairwise_disjoint_conePiece hs) hdS (exists_sum_weight_cuts_le hs hp)
    hU (U₀ := U₀) (US := US) (US₀ := US₀) (fun Λ => by convert hU₀ Λ) (fun Λ => by convert hUS Λ)
    (fun Λ => by convert hUS₀ Λ) hτ hτ₀ hτS hτS₀
  have hout : ∀ k, Disjoint (coneStrips s k) (coneStrip s (.inr (.inr ()))) := fun k =>
    Set.disjoint_left.2 fun x hx hx' => hx' (by
      rcases k with k | k
      · exact Or.inl hx.1
      · exact Or.inr hx.1)
  have hfix : ∀ a ∈ hι.regionAlgebra (coneStrip s (.inr (.inr ()))), τS a = a ∧ τS₀⁻¹ a = a := by
    intro a ha
    have hd : Disjoint (⋃ k, coneStrips s k) (coneStrip s (.inr (.inr ()))) :=
      Set.disjoint_iUnion_left.2 hout
    refine ⟨hι.apply_eq_self_of_disjoint (hι.flow_mem_supportedAut hΦS hF hUS hτS
      fun X t h => if_neg fun hk => h ?_) hd ha,
      hι.apply_eq_self_of_disjoint (inv_mem (hι.flow_mem_supportedAut hΦS₀ hF hUS₀ hτS₀
      fun X t h => if_neg fun hk => h ?_)) hd ha⟩
    · obtain ⟨k, hk⟩ := hk
      exact hk.trans (Set.subset_iUnion (fun k => coneStrips s k) k)
    · obtain ⟨k, hk⟩ := hk.2
      exact hk.trans (Set.subset_iUnion (fun k => coneStrips s k) k)
  have hstrips : ∀ k, ∃ h ∈ hι.supportedAut (coneStrips s k),
      ∀ a ∈ hι.regionAlgebra (coneStrips s k), (τS * τS₀⁻¹) a = h a := fun k => by
    obtain ⟨h, hh, he⟩ := exists_part_of_disjoint hι hΦS hF hUS hτS hdS
      (fun X t hX => if_neg hX) k
    obtain ⟨h₀, hh₀, he₀⟩ := exists_part_of_disjoint hι hΦS₀ hF hUS₀ hτS₀ hdS
      (fun X t hX => if_neg fun hq => hX hq.2) k
    refine ⟨h * h₀⁻¹, mul_mem hh (inv_mem hh₀), fun a ha => ?_⟩
    show τS (τS₀.symm a) = h (h₀.symm a)
    rw [(he₀ a ha).2, (he _ (hh₀.2 a ha).2).1]
  have hpair : IsConePair hι s (τS * τS₀⁻¹) τ₀ := by
    refine ⟨hs, isBlockDiagonal_flow hι hΦ₀ hF hU₀ hτ₀ (pairwise_disjoint_conePiece hs)
      (fun X t hX => if_neg hX) iUnion_conePiece, ⟨iUnion_coneStrip, fun i => ?_⟩, fun a ha => ?_⟩
    · rcases i with i | i | ⟨⟩
      · exact hstrips (.inl i)
      · exact hstrips (.inr i)
      · exact ⟨1, one_mem _, fun a ha => by
          rw [StarAlgEquiv.mul_apply, (hfix a ha).2, (hfix a ha).1]; rfl⟩
    · rw [StarAlgEquiv.mul_apply, (hfix a ha).2, (hfix a ha).1]
  have hfixq : ∀ f ∈ B, ∀ (q : Finset (Fin 2 → ℤ) → Prop) [DecidablePred q] X t,
      f (if q X then Φ X t else 0) = if q X then Φ X t else 0 := fun f hf q _ X t => by
    split_ifs <;> [exact hB f hf X t; exact map_zero f]
  refine ⟨⟨star v, Unitary.star_mem hv⟩, _, _, hpair, fun f hf => ?_, StarAlgEquiv.ext fun a => ?_⟩
  · have h₀ : Commute τ₀ f := StarAlgEquiv.ext fun a =>
      hΦ₀.flow_map hU₀ hτ₀ f (hfixq f hf q₀) a
    have hS : Commute τS f := StarAlgEquiv.ext fun a => hΦS.flow_map hUS hτS f (hfixq f hf qS) a
    have hS₀ : Commute τS₀ f := StarAlgEquiv.ext fun a =>
      hΦS₀.flow_map hUS₀ hτS₀ f (hfixq f hf fun X => q₀ X ∧ qS X) a
    exact ⟨hS.mul_left hS₀.inv_left, h₀⟩
  · rw [heq a, StarAlgEquiv.mul_apply, Unitary.conjStarAlgAut_apply]
    simp only [star_star]
    rfl

end SharedLemmas.Quantum.Lattice
