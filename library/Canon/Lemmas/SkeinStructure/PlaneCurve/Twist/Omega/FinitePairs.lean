/-
Finitely many pairs with one characteristic polynomial.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.NormalForm
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Pairs with a given characteristic polynomial

By the normal form on each generalised eigenspace a pair of an operator and a covector has a
basis in which all their entries lie in a finite set fixed by the characteristic polynomial.  So
there are only finitely many such pairs up to conjugation.

## Main results

* `SkeinStructure.PlaneCurve.exists_finite_pairs_charpoly`: the finitely many classes.
-/

open Set Module Polynomial

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A nilpotent operator with a covector has a basis in which all their entries are `0` or `1`. -/
theorem exists_basis_entries_zero_one {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {a : End ℂ V} (ha : IsNilpotent a) (η : Dual ℂ V) :
    ∃ (β : Type) (b : Basis β ℂ V), ∀ i,
      (η (b i) = 0 ∨ η (b i) = 1) ∧ (a (b i) = 0 ∨ ∃ i', a (b i) = b i') := by
  let e := (Module.finBasis ℂ V).equivFun
  obtain ⟨ν, p, k, d, b, hl, hr⟩ := exists_normalForm (D := 1)
    (fun _ : Fin (finrank ℂ V) => (0 : ZMod 1)) 0 (e.conj a) (η ∘ₗ e.symm.toLinearMap)
    (by
      obtain ⟨m, hm⟩ := ha
      exact ⟨m, (map_pow e.conjRingEquiv a m).symm.trans (by rw [hm, map_zero])⟩)
    (fun r v _ => by simp [gradePiece, Subsingleton.elim r 0])
    (fun r hr => (hr (Subsingleton.elim r 0)).elim)
  refine ⟨_, b.map e.symm, ?_⟩
  rintro (c | q)
  · obtain ⟨h₁, h₂, -⟩ := hl c
    refine ⟨?_, ?_⟩
    · have : η (e.symm (b (.inl c))) = diagValue c.1 := h₂
      rw [Basis.map_apply, this, diagValue]
      split <;> simp
    · have h : a (e.symm (b (.inl c))) = e.symm (goodNext ν (fun c' => b (.inl c')) c) := by
        rw [← h₁]; simp [LinearEquiv.conj_apply]
      rw [Basis.map_apply, h, goodNext]
      split
      · exact Or.inr ⟨_, (Basis.map_apply b e.symm _).symm⟩
      · exact Or.inl (map_zero _)
  · obtain ⟨h₁, h₂, -⟩ := hr q
    refine ⟨Or.inl h₂, ?_⟩
    have h : a (e.symm (b (.inr q))) = e.symm (e.conj a (b (.inr q))) := by
      simp [LinearEquiv.conj_apply]
    rw [Basis.map_apply, h, h₁]
    split
    · exact Or.inr ⟨_, (Basis.map_apply b e.symm _).symm⟩
    · exact Or.inl (map_zero _)

/-- The entries allowed by a characteristic polynomial: `0`, `1`, its roots and their successors. -/
def entryValues (χ : ℂ[X]) : Finset ℂ :=
  {0, 1} ∪ χ.roots.toFinset ∪ χ.roots.toFinset.image (· + 1)

/-- An operator with a covector has a basis in which all their entries lie in a finite set fixed
by the characteristic polynomial. -/
theorem exists_basis_entries_mem (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ)) :
    ∃ b : Basis ι ℂ (ι → ℂ), ∀ i, η (b i) ∈ entryValues a.charpoly ∧
      ∀ i', LinearMap.toMatrix b b a i' i ∈ entryValues a.charpoly := by
  classical
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    a.independent_maxGenEigenspace (Module.End.iSup_maxGenEigenspace_eq_top a)
  have hmap : ∀ c : ℂ, MapsTo (a - algebraMap ℂ (End ℂ (ι → ℂ)) c) (a.maxGenEigenspace c)
      (a.maxGenEigenspace c) := fun c =>
    End.mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes a c) c
  choose β b hb using fun c : ℂ => exists_basis_entries_zero_one
    (a.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap c (hmap c))
    (η ∘ₗ (a.maxGenEigenspace c).subtype)
  set B := hint.collectedBasis b with hB
  let σ := B.indexEquiv (Pi.basisFun ℂ ι)
  refine ⟨B.reindex σ, fun i => ?_⟩
  obtain ⟨⟨c, j⟩, rfl⟩ := σ.surjective i
  have hc : c ∈ a.charpoly.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots a.charpoly_monic.ne_zero]
    obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace a c _).1 (b c j).2
    have hne : a.genEigenspace c k ≠ ⊥ := fun h => (b c).ne_zero j (Subtype.ext
      ((Submodule.eq_bot_iff _).1 h _ (End.mem_genEigenspace_nat.2 (LinearMap.mem_ker.2 hk))))
    exact (End.hasEigenvalue_iff_isRoot_charpoly a c).1
      (End.hasEigenvalue_of_hasGenEigenvalue (k := k) hne)
  obtain ⟨hη, ha⟩ := hb c j
  refine ⟨?_, fun i' => ?_⟩
  · rw [Basis.reindex_apply, Equiv.symm_apply_apply, hB, DirectSum.IsInternal.collectedBasis_coe]
    rcases hη with h | h <;> simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h <;>
      simp [h, entryValues]
  · obtain ⟨k, rfl⟩ := σ.surjective i'
    rw [LinearMap.toMatrix_apply, Basis.repr_reindex_apply, Equiv.symm_apply_apply,
      Basis.reindex_apply, Equiv.symm_apply_apply]
    have hsplit : a (B ⟨c, j⟩) = c • B ⟨c, j⟩ +
        (((a - algebraMap ℂ _ c).restrict (hmap c) (b c j) : a.maxGenEigenspace c) : ι → ℂ) := by
      simp [hB, LinearMap.restrict_apply, sub_eq_add_neg, Module.algebraMap_end_apply]
    rw [hsplit, map_add, map_smul, B.repr_self]
    have h0 : c ∈ entryValues a.charpoly := by simp [entryValues, hc]
    have h1 : c + 1 ∈ entryValues a.charpoly := Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hc)
    rcases ha with h | ⟨j', h⟩ <;> rw [h]
    · simp only [ZeroMemClass.coe_zero, map_zero, add_zero, Finsupp.smul_single, smul_eq_mul,
        mul_one, Finsupp.single_apply]
      split
      · exact h0
      · simp [entryValues]
    · rw [show ((b c j' : a.maxGenEigenspace c) : ι → ℂ) = B ⟨c, j'⟩ by simp [hB], B.repr_self]
      simp only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.add_apply, Finsupp.single_apply]
      split <;> split <;> first
        | exact h1
        | (rw [add_zero]; exact h0)
        | simp [entryValues]

/-- **Finitely many pairs.** The pairs of an operator and a covector with a given characteristic
polynomial fall into finitely many classes up to conjugation. -/
theorem exists_finite_pairs_charpoly (χ : ℂ[X]) :
    ∃ T : Finset (End ℂ (ι → ℂ) × Dual ℂ (ι → ℂ)), ∀ a η, LinearMap.charpoly a = χ →
      ∃ e : (ι → ℂ) ≃ₗ[ℂ] ι → ℂ, ∃ t ∈ T,
        a = e.toLinearMap ∘ₗ t.1 ∘ₗ e.symm.toLinearMap ∧ η = t.2 ∘ₗ e.symm.toLinearMap := by
  classical
  refine ⟨(Finset.univ : Finset ((ι → ι → entryValues χ) × (ι → entryValues χ))).image fun m =>
    (Matrix.toLin' (Matrix.of fun i i' => (m.1 i i' : ℂ)),
      (Pi.basisFun ℂ ι).constr ℂ fun i => (m.2 i : ℂ)), fun a η h => ?_⟩
  obtain ⟨b, hb⟩ := exists_basis_entries_mem a η
  rw [h] at hb
  refine ⟨b.equivFun.symm, _, Finset.mem_image_of_mem _ (Finset.mem_univ
    (⟨fun i i' => ⟨_, (hb i').2 i⟩, fun i => ⟨_, (hb i).1⟩⟩ :
      (ι → ι → entryValues χ) × (ι → entryValues χ))), b.ext fun i => ?_, b.ext fun i => ?_⟩
  · refine b.equivFun.injective (funext fun i' => ?_)
    simp [LinearMap.toMatrix_apply, Matrix.mulVec, dotProduct, Finsupp.single_apply]
  · simp [Finsupp.single_apply]

end SkeinStructure.PlaneCurve

end
