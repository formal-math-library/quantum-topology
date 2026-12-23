/-
The invariant forms on the lattices of a bundle associated with a torsor.
-/
import Canon.Lemmas.FurtherProofs.SemistableCriterion.RowCohomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.Correction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.FormBundle

/-!
# Invariant forms on the bundles associated with a torsor on a curve

The invariant forms of a representation are regular on the bundle that it associates with a torsor
on a curve, and an endomorphism of this bundle can be corrected to one that kills them.

## Main results

* `SatakeTheory.CoarseFunctor.Lambda.exists_stabiliserForms`
-/

noncomputable section

open AlgebraicSet CurveField HopfAlgebra TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor.Lambda

/-- A multilinear form that is regular on generators of a lattice is regular on it. -/
theorem mem_ring_of_mem_generatedLattice {k K V ι κ : Type*} [Field k] [Field K] [Algebra k K]
    [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V] [Fintype κ] {w : ι → V}
    {x : Place k K} {γ : MultilinearMap K (fun _ : κ ↦ V) K} (h : ∀ i : κ → ι, γ (w ∘ i) ∈ x.ring)
    {v : κ → V} (hv : ∀ s, v s ∈ generatedLattice w x) : γ v ∈ x.ring := by
  classical
  have key (t : Finset κ) : ∀ v : κ → V, (∀ s, v s ∈ generatedLattice w x) →
      (∀ s ∉ t, v s ∈ Set.range w) → γ v ∈ x.ring := by
    induction t using Finset.induction_on with
    | empty =>
      intro v _ hv
      choose i hi using fun s ↦ hv s (Finset.notMem_empty s)
      obtain rfl : w ∘ i = v := funext hi
      exact h i
    | insert a t ha ih =>
      intro v hv hv'
      suffices h' : ∀ u ∈ generatedLattice w x, γ (Function.update v a u) ∈ regular x by
        simpa using h' _ (hv a)
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨f, hf, i, rfl⟩ := hu
        have h1 : γ (Function.update v a (w i)) ∈ x.ring := by
          refine ih _ (fun s ↦ ?_) fun s hs ↦ ?_ <;> by_cases hsa : s = a
          · subst hsa
            simpa using smul_mem_generatedLattice w (one_mem x.ring) i
          · simpa [hsa] using hv s
          · subst hsa
            simp
          · simpa [hsa] using hv' s (by simp [hsa, hs])
        rw [γ.map_update_smul]
        exact (mul_mem hf h1 : _ ∈ x.ring)
      | zero => rw [γ.map_update_zero]; exact zero_mem _
      | add u u' _ _ hu hu' => rw [γ.map_update_add]; exact add_mem hu hu'
      | smul r u _ hu =>
        rw [← algebraMap_smul K r u, γ.map_update_smul, algebraMap_smul]
        exact Submodule.smul_mem _ r hu
  exact key Finset.univ v hv fun s hs ↦ (hs (Finset.mem_univ s)).elim

attribute [local instance] AffineTorsor.constantsModule AffineTorsor.isScalarTower_constants

section Chart

variable {k H B K F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [Field K] [Field F] [Algebra k F] [Algebra K F] {n : ℕ} {c : Fin n → Fin n → H}
  {φ : B →ₐ[k] F} {P : AffineTorsor k H B} {Q : AffineTorsor k H F} (g : AffineTorsor.Hom φ P Q)
  {x : Place K F} (hx : ∀ b, φ b ∈ x.ring)

include hx in
/-- An invariant form is regular on the sections over a chart. -/
theorem rowForm_mem_formLattice {p : ℕ} {β : (Fin p → Fin n) → k} (hβ : IsInvariantForm c β) :
    Q.rowForm hβ ∈ formLattice (generatedLattice (g.mapRows (c := c)) : Place K F → _) (Fin p) x :=
  fun v hv ↦ mem_ring_of_mem_generatedLattice (fun i ↦ by
    exact (g.rowForm_mapRows hβ i).symm ▸ hx _) hv

/-- A map from forms to endomorphisms that is integral over every base is regular over a chart. -/
theorem lift_mem_homLattice {α : Type*} {p : α → ℕ}
    {ψ : (∀ l, MultilinearMap F (fun _ : Fin (p l) ↦ Q.rows c) F) →ₗ[F] Q.rows c →ₗ[F] Q.rows c}
    {γ : ∀ l, MultilinearMap F (fun _ : Fin (p l) ↦ Q.rows c) F}
    (hψ : ∀ S : AddSubgroup (Q.rows c),
      (∀ l (v : Fin (p l) → P.rows c) w, γ l (fun s ↦ g.mapRows (v s)) • g.mapRows w ∈ S) →
        ∀ v, ψ γ (g.mapRows v) ∈ S)
    (hγ : ∀ l, γ l ∈ formLattice (generatedLattice (g.mapRows (c := c)) : Place K F → _)
      (Fin (p l)) x) :
    ψ γ ∈ homLattice (generatedLattice (g.mapRows (c := c)) : Place K F → _)
      (generatedLattice (g.mapRows (c := c))) x := fun v hv ↦ by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨f, hf, v, rfl⟩ := hv
    rw [map_smul]
    refine hψ ((generatedLattice (g.mapRows (c := c)) x).toAddSubgroup.comap
      (DistribSMul.toAddMonoidHom _ f)) (fun l v w ↦ ?_) v
    have h := hγ l _ fun s ↦ one_smul F (g.mapRows (v s)) ▸
      smul_mem_generatedLattice (g.mapRows (c := c)) (one_mem x.ring) (v s)
    show f • γ l _ • g.mapRows w ∈ generatedLattice (g.mapRows (c := c)) x
    rw [smul_smul]
    exact smul_mem_generatedLattice _ (mul_mem hf h) w
  | zero => rw [map_zero]; exact zero_mem _
  | add v w _ _ hv hw => rw [map_add]; exact add_mem hv hw
  | smul r v _ hv =>
    rw [← algebraMap_smul F r v, map_smul, algebraMap_smul]
    exact Submodule.smul_mem _ r hv

end Chart

variable {k H K F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field K] [Algebra k K]
  [Field F] [Algebra k F] [Algebra K F] [IsScalarTower k K F] {C : TwoChartCurve k}
  {ψ : K ⊗[k] C.A →ₐ[K] F} {n : ℕ} {c : Fin n → Fin n → H}
  [IsAlgClosed k] [IsAlgClosed K] [IsDedekindDomain (K ⊗[k] C.A₀)]
  [IsDedekindDomain (K ⊗[k] C.A₁)]

/-- **The invariant forms on the bundle associated with a torsor on a curve**, with a correction of
endomorphisms to endomorphisms that kill them. -/
theorem exists_stabiliserForms (T : TwoChartTorsor H C K) (hψ : TwoChartCurve.IsFunctionField ψ)
    {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
    (hc : FDComod.IsComatrix (k := k) c) {α : Type*} [Fintype α] {p : α → ℕ}
    {β : ∀ l, (Fin (p l) → Fin n) → k} (hβ : ∀ l, IsInvariantForm c (β l)) :
    ∃ S : StabiliserForms (T.lattice ψ c) p, ∀ l, S.form l = (T.generic ψ).rowForm (hβ l) := by
  obtain ⟨lift, h1, h2⟩ := exists_formLift hμ hc (T.generic ψ) hβ
  have hL (x : Place K F) : (∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (φ : B →ₐ[k] F)
      (P : AffineTorsor k H B) (g : AffineTorsor.Hom φ P (T.generic ψ)), (∀ b, φ b ∈ x.ring) ∧
        T.lattice ψ c x = generatedLattice (g.mapRows (c := c)) x) := by
    rcases x.ring.mem_or_inv_mem (ψ (C.coord K)) with hx | hx
    · exact ⟨_, _, _, _, _, T.genericHom₀ ψ, fun b ↦ (hψ.mem_range_iff₀ _).1 ⟨b, rfl⟩ x hx,
        T.lattice_eq₀ hx⟩
    · exact ⟨_, _, _, _, _, T.genericHom₁ ψ, fun b ↦ (hψ.mem_range_iff₁ _).1 ⟨b, rfl⟩ x hx,
        T.lattice_eq₁ hψ hc hx⟩
  refine ⟨⟨fun l ↦ (T.generic ψ).rowForm (hβ l), lift, fun l x v hv ↦ ?_, fun x γ hγ v hv ↦ ?_,
    fun X l ↦ by rw [map_sub, sub_eq_zero]; exact (h1 X l).symm⟩, fun _ ↦ rfl⟩
  · obtain ⟨B, _, _, φ, P, g, hx, h⟩ := hL x
    exact rowForm_mem_formLattice g hx (hβ l) v fun s ↦ h ▸ hv s
  · obtain ⟨B, _, _, φ, P, g, hx, h⟩ := hL x
    rw [h] at hv ⊢
    exact lift_mem_homLattice g (h2 g γ) (fun l v hv ↦ hγ l v fun s ↦ h ▸ hv s) v hv

end SatakeTheory.CoarseFunctor.Lambda
