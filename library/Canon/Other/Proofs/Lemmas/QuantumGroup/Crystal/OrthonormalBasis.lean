import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Orthonormal
import Mathlib.LinearAlgebra.Basis.Submodule

/-!
# Lattices and reduction bases of families orthonormal modulo `q`

A spanning family that is orthonormal modulo `q` generates a lattice whose reduction has the
classes of the family as a basis. The same holds for a family that is zero-or-one modulo `q` in
each of finitely sized, mutually orthogonal degrees.
-/

noncomputable section

open Finsupp

namespace Canon.CrystalLattice

variable {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
  {B : LinearMap.BilinForm (RatFunc ℚ) M} {σ : Type*} {e : σ → M}

/-- The span over a subalgebra of a basis is a free module whose base change is the whole
space. -/
lemma free_and_isBaseChange_span_basis (b : Module.Basis σ (RatFunc ℚ) M)
    (A : Subalgebra ℚ (RatFunc ℚ)) :
    Module.Free A (Submodule.span A (Set.range b)) ∧
      IsBaseChange (RatFunc ℚ) (Submodule.span A (Set.range b)).subtype := by
  refine ⟨Module.Free.of_basis (b.restrictScalars A), ?_⟩
  have he : (linearCombination A b).comp (b.restrictScalars A).repr.toLinearMap =
      (Submodule.span A (Set.range b)).subtype :=
    (b.restrictScalars A).ext fun s => by simp
  rw [← he]
  exact (IsBaseChange.of_basis A b).comp_equiv _ _

namespace IsNearlyOrthonormal

variable {L : Submodule regularAtZero M} (h : IsNearlyOrthonormal B e)
  (hL : Submodule.span regularAtZero (Set.range e) = L)
include h hL

/-- A nearly orthonormal spanning family generates a lattice. -/
lemma isLattice (hK : Submodule.span (RatFunc ℚ) (Set.range e) = ⊤) : IsLattice L := by
  subst hL
  have h' := free_and_isBaseChange_span_basis (Module.Basis.mk h.linearIndependent hK.ge)
    regularAtZero
  rwa [Module.Basis.coe_mk] at h'

/-- The class of a combination with rational coefficients vanishes only if they do. -/
lemma coeff_eq_zero_of_mem_qMul {c : σ →₀ ℚ}
    (hc : linearCombination (RatFunc ℚ) e
      (c.mapRange (algebraMap ℚ (RatFunc ℚ)) (map_zero _)) ∈ qMul L) : c = 0 := by
  subst hL
  have hv : linearCombination (RatFunc ℚ) e (c.mapRange (algebraMap ℚ (RatFunc ℚ)) (map_zero _)) ∈
      Submodule.span regularAtZero (Set.range e) :=
    linearCombination_mem fun s => by
      rw [Finsupp.mapRange_apply]; exact C_mem_regularAtZero _
  ext s
  simpa using isSmall_algebraMap_iff.1
    (by simpa using h.isSmall_coeff ((h.valueAtZero_norm hv).2.2 hc) s)

lemma reduce_injective (he : ∀ s, e s ∈ L) :
    Function.Injective fun s => reduce (⟨e s, he s⟩ : L) := by
  intro s t hst
  by_contra hne
  have h0 := h.coeff_eq_zero_of_mem_qMul hL (c := single s 1 - single t 1) (by
    simpa [Finsupp.mapRange_sub, map_sub] using reduce_eq_reduce_iff.1 hst)
  simpa [Finsupp.single_eq_of_ne hne] using DFunLike.congr_fun h0 s

/-- The classes of a nearly orthonormal spanning family are a basis over `ℚ` modulo `q`. -/
lemma isReductionBasis (he : ∀ s, e s ∈ L) :
    IsReductionBasis (Set.range fun s => reduce (⟨e s, he s⟩ : L)) := by
  classical
  intro z
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨c, hc, rfl⟩ := exists_linearCombination (hL.symm ▸ hv)
  let g : σ → Reduction L := fun s => reduce (⟨e s, he s⟩ : L)
  have hg : Function.Injective g := h.reduce_injective hL he
  choose r hr using fun s => exists_sub_algebraMap_isSmall (hc s)
  let c₀ : σ →₀ ℚ := Finsupp.onFinset c.support r fun s hs => by
    by_contra hns
    refine hs ?_
    have := hr s
    rw [Finsupp.notMem_support_iff.1 hns, zero_sub] at this
    exact isSmall_algebraMap_iff.1 (by simpa using this.neg)
  have hsum : ∀ d : σ →₀ ℚ,
      ((d.mapDomain g).sum fun b a => algebraMap ℚ regularAtZero a • b) =
        reduce (⟨linearCombination (RatFunc ℚ) e (d.mapRange (algebraMap ℚ _) (map_zero _)),
          hL.le (linearCombination_mem fun s => by
            rw [Finsupp.mapRange_apply]; exact C_mem_regularAtZero _)⟩ : L) := by
    intro d
    rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
    simp only [g, reduce, ← Submodule.mkQ_apply, ← map_smul]
    rw [Finsupp.sum, ← map_sum]
    refine congrArg _ (Subtype.ext ?_)
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
    exact Finset.sum_congr rfl fun s _ => rfl
  have hdiff : ∀ d : σ →₀ ℚ, (∀ s, IsSmall (c s - algebraMap ℚ _ (d s))) →
      reduce (⟨linearCombination (RatFunc ℚ) e c, hv⟩ : L) =
        reduce (⟨linearCombination (RatFunc ℚ) e (d.mapRange (algebraMap ℚ _) (map_zero _)),
          hL.le (linearCombination_mem fun s => by
            rw [Finsupp.mapRange_apply]; exact C_mem_regularAtZero _)⟩ : L) :=
    fun d hd => reduce_eq_reduce_iff.2 <| by
      rw [← map_sub]
      exact qMul_mono hL.le (linearCombination_mem_qMul fun s => by simpa using hd s)
  refine ⟨c₀.mapDomain g, ⟨?_, ?_⟩, ?_⟩
  · intro b hb
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hb)
    exact ⟨s, rfl⟩
  · exact (hsum c₀).trans (hdiff c₀ hr).symm
  · rintro d ⟨hd, hde⟩
    have hd' : (d.comapDomain g hg.injOn).mapDomain g = d :=
      Finsupp.mapDomain_comapDomain g hg d hd
    rw [← hd'] at hde ⊢
    rw [hsum] at hde
    congr 1
    have h1 := reduce_eq_reduce_iff.1 (hde.trans (hdiff c₀ hr))
    refine sub_eq_zero.1 (h.coeff_eq_zero_of_mem_qMul hL ?_)
    rw [Finsupp.mapRange_sub (map_sub _), map_sub]
    exact h1

end IsNearlyOrthonormal

/-- A family that is zero-or-one modulo `q` in finitely sized, mutually orthogonal degrees
generates a lattice, and the non-zero classes of its members are a basis modulo `q`. -/
lemma isLattice_and_isReductionBasis {ι κ : Type*} {x : ι → M} (deg : ι → κ)
    (hfin : ∀ ν, Finite {a // deg a = ν})
    (horth : ∀ a b, deg a ≠ deg b → B (x a) (x b) = 0)
    (h : ∀ ν, IsOrthonormalModQ B (Submodule.span regularAtZero
      (Set.range fun a : {a // deg a = ν} => x a)) fun a : {a // deg a = ν} => x a)
    {L : Submodule regularAtZero M} (hL : Submodule.span regularAtZero (Set.range x) = L)
    (hK : Submodule.span (RatFunc ℚ) (Set.range x) = ⊤) (hx : ∀ a, x a ∈ L) :
    IsLattice L ∧
      IsReductionBasis {b : Reduction L | b ≠ 0 ∧ ∃ a, reduce (⟨x a, hx a⟩ : L) = b} := by
  have hle : ∀ ν, Submodule.span regularAtZero (Set.range fun a : {a // deg a = ν} => x a) ≤ L :=
    fun ν => Submodule.span_le.2 (Set.range_subset_iff.2 fun a => hx a)
  choose S hS hSL hcov using fun ν => (h ν).exists_subfamily
  let T : Set ι := {a | (⟨a, rfl⟩ : {b // deg b = deg a}) ∈ S (deg a)}
  have hmem : ∀ ν (a : {b // deg b = ν}), a ∈ S ν ↔ (a : ι) ∈ T := by
    rintro _ ⟨a, rfl⟩
    rfl
  have hT : IsNearlyOrthonormal B (fun t : T => x t) := by
    refine ⟨fun t => (hS (deg t)).diag ⟨_, t.2⟩, fun t u htu => ?_⟩
    rcases eq_or_ne (deg (t : ι)) (deg (u : ι)) with e | e
    · exact (hS (deg t)).offDiag ⟨⟨_, rfl⟩, t.2⟩ ⟨⟨_, e.symm⟩, (hmem _ ⟨_, e.symm⟩).2 u.2⟩
        fun e' => htu (Subtype.ext (congrArg (fun a => (a.1.1 : ι)) e'))
    · rw [horth _ _ e]
      exact isSmall_zero
  have hTL : Submodule.span regularAtZero (Set.range fun t : T => x t) = L := by
    refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun t => hx t)) ?_
    rw [← hL]
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun a => ?_)
    refine Submodule.span_mono ?_ ((hSL (deg a)).symm ▸ (h (deg a)).mem ⟨a, rfl⟩)
    rintro _ ⟨⟨b, hb⟩, rfl⟩
    exact ⟨⟨b, (hmem _ b).1 hb⟩, rfl⟩
  refine ⟨hT.isLattice hTL (top_le_iff.1 (hK ▸ Submodule.span_le.2 (Set.range_subset_iff.2
    fun a => Submodule.span_le_restrictScalars regularAtZero (RatFunc ℚ) _
      (hTL.symm ▸ hx a)))), ?_⟩
  convert hT.isReductionBasis hTL (fun t => hx t) using 1
  ext b
  constructor
  · rintro ⟨hb, a, rfl⟩
    rcases hcov (deg a) ⟨a, rfl⟩ with ha | ⟨s, hs, ha⟩
    · exact absurd (reduce_eq_zero_iff.2 (qMul_mono (hle _) ha)) hb
    · exact ⟨⟨s, (hmem _ s).1 hs⟩, (reduce_eq_reduce_iff.2 (qMul_mono (hle _) ha)).symm⟩
  · rintro ⟨t, rfl⟩
    refine ⟨fun h0 => ?_, t, rfl⟩
    have h1 := (hT.valueAtZero_norm (Submodule.subset_span ⟨t, rfl⟩)).2.2
      (hTL.symm ▸ reduce_eq_zero_iff.1 h0)
    exact not_isSmall_of_sub_one (hT.diag t) h1

end Canon.CrystalLattice

end
