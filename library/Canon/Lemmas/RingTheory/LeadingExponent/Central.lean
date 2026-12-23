/-
Central elements with restricted support and freeness over a central lattice.
-/
import Canon.Lemmas.RingTheory.LeadingExponent.Lattice
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Central elements with restricted support

## Main results

* `LeadingExponent.IsLeadingBasis.mem_span_of_mem_center`: a central element supported on a set
  `S` is supported on `T` when the vectors of `T` are central and the indices in `S` at which
  the leading coefficient is symmetric lie in `T`.
* `LeadingExponent.IsCentralLattice.range_latticeHom`: the image of `k[P]` is the span of the
  lattice vectors.
* `LeadingExponent.IsCentralLattice.exists_basis_range`: the algebra is free on the
  representatives over the image of `k[P]`.
-/

namespace LeadingExponent

variable {k A P G Γ : Type*} [Field k] [Ring A] [Algebra k A] [AddCommMonoid P] [AddCommGroup G]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] {b : Module.Basis P k A}
  {ord : P →+ Γ} {c : P → P → k}

/-- **A central element supported on `S` is supported on `T`**, when the vectors of `T` are
central and the indices of `S` at which the leading coefficient is symmetric lie in `T`. -/
theorem IsLeadingBasis.mem_span_of_mem_center (h : IsLeadingBasis b ord c) {S T : Set P}
    (hT : ∀ t ∈ T, b t ∈ Subalgebra.center k A)
    (hST : ∀ p ∈ S, (∀ q, c p q = c q p) → p ∈ T) {x : A}
    (hx : x ∈ Subalgebra.center k A) (hxS : x ∈ Submodule.span k (b '' S)) :
    x ∈ Submodule.span k (b '' T) := by
  classical
  set y : A := b.repr.symm ((b.repr x).filter (· ∈ T)) with hy
  have hyT : y ∈ Submodule.span k (b '' T) :=
    b.mem_span_image.mpr fun p hp => by
      rw [hy, LinearEquiv.apply_symm_apply, Finset.mem_coe, Finsupp.support_filter,
        Finset.mem_filter] at hp
      exact hp.2
  have hyc : y ∈ Subalgebra.center k A := by
    have hle : Submodule.span k (b '' T) ≤ Subalgebra.toSubmodule (Subalgebra.center k A) :=
      Submodule.span_le.mpr (by rintro _ ⟨t, ht, rfl⟩; exact hT t ht)
    exact hle hyT
  suffices x = y by rw [this]; exact hyT
  by_contra hne
  obtain ⟨p, hp⟩ := exists_hasLead (b := b) h.ord_injective (sub_ne_zero.mpr hne)
  have hc : c p = fun q => c q p := funext fun q =>
    hp.coeff_comm h ((Subalgebra.mem_center_iff.mp (sub_mem hx hyc) (b q)).symm)
  have hpx : b.repr x p ≠ 0 ∧ p ∉ T := by
    have := hp.repr_ne_zero
    rw [map_sub, hy, LinearEquiv.apply_symm_apply, Finsupp.sub_apply] at this
    by_cases hpT : p ∈ T
    · rw [Finsupp.filter_apply_pos (· ∈ T) _ hpT, sub_self] at this
      exact absurd rfl this
    · rw [Finsupp.filter_apply_neg (· ∈ T) _ hpT, sub_zero] at this
      exact ⟨this, hpT⟩
  exact hpx.2 (hST p (b.mem_span_image.mp hxS (Finsupp.mem_support_iff.mpr hpx.1))
    fun q => congrFun hc q)

namespace IsCentralLattice

variable {l : ℕ} {cl : P →+ G} {ρ : G → P} {div : P → P} (h : IsCentralLattice b l cl ρ div)
include h

omit [IsOrderedAddMonoid Γ] in
/-- The image of `k[P]` is the span of the lattice vectors. -/
theorem range_latticeHom :
    Subalgebra.toSubmodule h.latticeHom.range =
      Submodule.span k (Set.range fun s => b (l • s)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨f, rfl⟩
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add f g hf hg => rw [map_add]; exact add_mem hf hg
    | single s a =>
      show h.latticeHom (AddMonoidAlgebra.single s a) ∈ _
      rw [h.latticeHom_single]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  · rintro _ ⟨s, rfl⟩
    exact ⟨AddMonoidAlgebra.single s 1, (h.latticeHom_single s 1).trans (one_smul k _)⟩

variable [Fintype G]

omit [IsOrderedAddMonoid Γ] in
/-- **The algebra is free on the representatives** over the image of `k[P]`. -/
theorem exists_basis_range (Z : Subalgebra k A) (hZ : Z = h.latticeHom.range) :
    ∃ e : Module.Basis G Z A, ⇑e = fun g => b (ρ g) := by
  classical
  have hli : LinearIndependent Z fun g => b (ρ g) := by
    rw [Fintype.linearIndependent_iff]
    intro v hv g
    have hmem : ∀ g, ∃ f, h.latticeHom f = (v g : A) := fun g => by
      have h1 : (v g : A) ∈ h.latticeHom.range := hZ ▸ (v g).2
      exact h1
    choose f hf using hmem
    have h0 := congrArg (classCoord b cl div g) hv
    simp only [Subalgebra.smul_def, smul_eq_mul, ← hf, map_sum, h.classCoord_latticeHom_mul,
      h.classCoord_rep, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, map_zero] at h0
    exact Subtype.ext (by rw [← hf, h0, map_zero]; rfl)
  refine ⟨Module.Basis.mk hli fun x _ => ?_, Module.Basis.coe_mk _ _⟩
  rw [← h.sum_latticeHom_classCoord_mul x]
  refine Submodule.sum_mem _ fun g _ => ?_
  exact Submodule.smul_mem _ (⟨_, hZ ▸ ⟨_, rfl⟩⟩ : Z) (Submodule.subset_span ⟨g, rfl⟩)

end IsCentralLattice

end LeadingExponent
