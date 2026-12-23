/-
Automorphisms acting block by block on a finite partition of the sites.
-/
import Canon.Lemmas.Quantum.Lattice.TwoDim.Blocks

/-!
# Block-diagonal automorphisms

An automorphism is diagonal for finitely many sets covering all sites when on the algebra of each
set it agrees with one supported in it.  It then preserves every union of the sets, commutes with
what it commutes with on each set, and is supported in any union outside which it is the identity.

## Main results

* `Quantum.Lattice.IsQuasiLocalAlgebra.IsBlockDiagonal.mem_blockPreserving`.
* `Quantum.Lattice.IsQuasiLocalAlgebra.IsBlockDiagonal.commute`.
* `Quantum.Lattice.IsQuasiLocalAlgebra.IsBlockDiagonal.mem_supportedAut`.
-/

namespace Quantum.Lattice.IsQuasiLocalAlgebra

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {hι : IsQuasiLocalAlgebra d ι} {κ : Type*} [Finite κ]
  {P : κ → Set V} {f g : A ≃⋆ₐ[ℂ] A}

/-- On the algebra of each of the sets covering the sites `f` agrees with an automorphism
supported in it. -/
structure IsBlockDiagonal (hι : IsQuasiLocalAlgebra d ι) (P : κ → Set V) (f : A ≃⋆ₐ[ℂ] A) :
    Prop where
  /-- The sets cover the sites. -/
  cover : ⋃ i, P i = Set.univ
  /-- The automorphisms of the sets. -/
  exists_part : ∀ i, ∃ h ∈ hι.supportedAut (P i), ∀ a ∈ hι.regionAlgebra (P i), f a = h a

omit [Finite κ] in
/-- It preserves each of the sets. -/
theorem IsBlockDiagonal.mem_blockPreserving_part (hf : hι.IsBlockDiagonal P f) (i : κ) :
    f ∈ hι.blockPreserving (P i) := fun a ha => by
  obtain ⟨h, hh, he⟩ := hf.exists_part i
  refine ⟨(he a ha).symm ▸ (hh.2 a ha).1, ?_⟩
  have : f.symm a = h.symm a := by
    rw [← f.symm_apply_apply (h.symm a), he _ (hh.2 a ha).2, StarAlgEquiv.apply_symm_apply]
  exact this.symm ▸ (hh.2 a ha).2

omit [Finite κ] in
/-- Two homomorphisms equal on each of the covering sets are equal on every union of some of
them. -/
theorem apply_eq_biUnion (hι : IsQuasiLocalAlgebra d ι) {B : Type*} [CStarAlgebra B]
    (φ ψ : A →⋆ₐ[ℂ] B) (s : Finset κ)
    (h : ∀ i ∈ s, ∀ a ∈ hι.regionAlgebra (P i), φ a = ψ a) {a : A}
    (ha : a ∈ hι.regionAlgebra (⋃ i ∈ s, P i)) : φ a = ψ a := by
  classical
  induction s using Finset.induction generalizing a with
  | empty =>
    have hc : ∀ χ : A →⋆ₐ[ℂ] B, Continuous χ := fun χ =>
      AddMonoidHomClass.continuous_of_bound χ 1 fun a => by
        simpa using NonUnitalStarAlgHom.norm_apply_le χ a
    refine hι.regionAlgebra_le (C := StarAlgHom.equalizer φ ψ) (isClosed_eq (hc φ) (hc ψ))
      (fun X hX b => ?_) ha
    obtain rfl : X = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by simpa using hX hx
    show φ (ι ∅ b) = ψ (ι ∅ b)
    rw [eq_sum_opMatrix_smul_matrixUnit b]
    simp only [map_sum, map_smul]
    have h1 : ∀ u v, (matrixUnit (d := d) (∅ : Finset V) u v) = 1 := fun u v => by
      rw [← sum_matrixUnit_self (∅ : Finset V), Fintype.sum_subsingleton _ u,
        Subsingleton.elim v u]
    simp [h1]
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert] at ha
    exact hι.apply_eq_union φ ψ (h i (Finset.mem_insert_self i s))
      (fun b hb => ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) hb) ha

omit [DecidableEq V] in
/-- A union of covering sets is a finite one. -/
theorem exists_finset_biUnion (hcov : ⋃ i, P i = Set.univ) {S : Set V}
    (hS : ∀ i, P i ⊆ S ∨ Disjoint (P i) S) : ∃ s : Finset κ, S = ⋃ i ∈ s, P i := by
  classical
  cases nonempty_fintype κ
  refine ⟨Finset.univ.filter fun i => P i ⊆ S, Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ((hcov ▸ Set.mem_univ x) : x ∈ ⋃ i, P i)
    refine Set.mem_iUnion₂.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩, hi⟩
    exact (hS i).resolve_right fun h => Set.disjoint_left.1 h hi hx
  · obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 hx
    exact (Finset.mem_filter.1 hi).2 hx

/-- **It preserves every union of the sets.** -/
theorem IsBlockDiagonal.mem_blockPreserving (hf : hι.IsBlockDiagonal P f) {S : Set V}
    (hS : ∀ i, P i ⊆ S ∨ Disjoint (P i) S) : f ∈ hι.blockPreserving S := by
  classical
  obtain ⟨s, rfl⟩ := exists_finset_biUnion hf.cover hS
  clear hS
  induction s using Finset.induction with
  | empty =>
    intro a ha
    have h0 : ∀ φ : A →⋆ₐ[ℂ] A, φ a ∈ hι.regionAlgebra (⋃ i ∈ (∅ : Finset κ), P i) := fun φ => by
      refine hι.map_mem_regionAlgebra φ (fun X hX b => ?_) ha
      obtain rfl : X = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by simpa using hX hx
      rw [eq_sum_opMatrix_smul_matrixUnit b]
      simp only [map_sum, map_smul]
      have h1 : ∀ u v, (matrixUnit (d := d) (∅ : Finset V) u v) = 1 := fun u v => by
        rw [← sum_matrixUnit_self (∅ : Finset V), Fintype.sum_subsingleton _ u,
          Subsingleton.elim v u]
      exact sum_mem fun u _ => sum_mem fun v _ => SMulMemClass.smul_mem _ (by simp [h1])
    exact ⟨h0 f, h0 f.symm⟩
  | insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact hι.mem_blockPreserving_union (hf.mem_blockPreserving_part i) ih

/-- Two automorphisms equal on each covering set are equal. -/
theorem eq_of_eqOn_parts (hι : IsQuasiLocalAlgebra d ι) (hcov : ⋃ i, P i = Set.univ)
    (h : ∀ i, ∀ a ∈ hι.regionAlgebra (P i), f a = g a) : f = g := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_biUnion hcov (S := Set.univ)
    fun i => Or.inl (Set.subset_univ _)
  exact StarAlgEquiv.ext fun a => DFunLike.congr_fun (hι.eq_of_eqOn_regionAlgebra (Γ := Set.univ)
    (f := (f : A →⋆ₐ[ℂ] A)) (g := (g : A →⋆ₐ[ℂ] A))
    (fun b hb => hι.apply_eq_biUnion (f : A →⋆ₐ[ℂ] A) (g : A →⋆ₐ[ℂ] A) s
      (fun i _ => h i) (hs ▸ hb))
    fun b hb => hι.apply_eq_biUnion (f : A →⋆ₐ[ℂ] A) (g : A →⋆ₐ[ℂ] A) s (fun i _ => h i)
      (hι.regionAlgebra_mono (hs ▸ Set.subset_univ _) hb)) a

/-- **It commutes with an automorphism preserving the sets that commutes with it on each.** -/
theorem IsBlockDiagonal.commute (hf : hι.IsBlockDiagonal P f)
    (h : ∀ i, ∀ a ∈ hι.regionAlgebra (P i), f (g a) = g (f a)) : Commute f g :=
  hι.eq_of_eqOn_parts hf.cover h

/-- **It is supported in a union of sets when it fixes the others.** -/
theorem IsBlockDiagonal.mem_supportedAut (hf : hι.IsBlockDiagonal P f) {S : Set V}
    (hS : ∀ i, P i ⊆ S ∨ (Disjoint (P i) S ∧ ∀ a ∈ hι.regionAlgebra (P i), f a = a)) :
    f ∈ hι.supportedAut S := by
  classical
  refine ⟨fun a ha => ?_, hf.mem_blockPreserving fun i => (hS i).imp_right And.left⟩
  have hS' : ∀ i, P i ⊆ Sᶜ ∨ Disjoint (P i) Sᶜ := fun i => (hS i).elim
    (fun h => Or.inr (Set.disjoint_compl_right_iff_subset.2 h))
    fun h => Or.inl h.1.subset_compl_right
  obtain ⟨s, hs⟩ := exists_finset_biUnion hf.cover hS'
  refine hι.apply_eq_biUnion (f : A →⋆ₐ[ℂ] A) (StarAlgHom.id ℂ A) s (fun i hi b hb => ?_) (hs ▸ ha)
  rcases hS i with h | h
  · -- a set inside `S` and inside its complement is empty
    have hsub : P i ⊆ Sᶜ := hs ▸ Set.subset_biUnion_of_mem (u := fun j => P j) hi
    have he : P i = ∅ := Set.eq_empty_of_forall_notMem fun x hx => hsub hx (h hx)
    refine hι.apply_eq_biUnion (P := P) (f : A →⋆ₐ[ℂ] A) (StarAlgHom.id ℂ A) (∅ : Finset κ)
      (fun j hj => absurd hj (Finset.notMem_empty j)) ?_
    simpa [he] using hb
  · exact h.2 b hb

end Quantum.Lattice.IsQuasiLocalAlgebra
