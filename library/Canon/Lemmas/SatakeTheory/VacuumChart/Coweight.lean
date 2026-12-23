import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure

/-!
# A cocharacter for one simple root

## Main result

* `SatakeTheory.CoarseFunctor.exists_coweight`: a cocharacter that is positive at one simple root and
  vanishes at the others.
-/

universe u

open HopfAlgebra (IsReductive Pinning)
open Module Set Submodule

namespace SatakeTheory.CoarseFunctor

/-- For each simple root there is a cocharacter that is positive at it and vanishes at the other
simple roots. -/
theorem exists_coweight {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hG : IsReductive k H) (P : Pinning k H Λ) {α₀ : Λ}
    (hα₀ : α₀ ∈ P.simpleRoots) :
    ∃ l : Λ →+ ℤ, 0 < l α₀ ∧ ∀ α ∈ P.simpleRoots, α ≠ α₀ → l α = 0 := by
  obtain ⟨ι, _, R, F, b, hb, -⟩ := P.exists_rootDecomposition hG
  rw [F.simpleRoots_eq hb] at hα₀ ⊢
  obtain ⟨i, hi, rfl⟩ := hα₀
  let N := span ℤ (R.root '' b.support \ {R.root i})
  let q := (torsion ℤ (Λ ⧸ N)).mkQ ∘ₗ N.mkQ
  have hq : q (R.root i) ≠ 0 := fun h ↦ by
    obtain ⟨a, ha⟩ := (Quotient.mk_eq_zero _).1 h
    refine nonZeroDivisors.ne_zero a.2 (b.linearIndepOn_root.linearIndependent
      |>.eq_zero_of_smul_mem_span ⟨i, hi⟩ a.1 (span_mono ?_ ((Quotient.mk_eq_zero N).1 ha)))
    rintro _ ⟨⟨j, hj, rfl⟩, hji⟩
    exact ⟨⟨j, hj⟩, ⟨trivial, fun h ↦ hji (Subtype.mk.inj h ▸ rfl)⟩, rfl⟩
  obtain ⟨f, hf⟩ := not_forall.1 fun h ↦ hq ((forall_dual_apply_eq_zero_iff ℤ _).1 h)
  have h0 (α) (hα : α ∈ R.root '' b.support) (h : α ≠ R.root i) : q α = 0 := by
    rw [LinearMap.comp_apply, mkQ_apply N, (Quotient.mk_eq_zero N).2 (subset_span ⟨hα, h⟩),
      map_zero]
  rcases lt_or_gt_of_ne hf with hf | hf
  · exact ⟨-(f ∘ₗ q).toAddMonoidHom, neg_pos.2 hf, fun α hα h ↦ by simp [h0 α hα h]⟩
  · exact ⟨(f ∘ₗ q).toAddMonoidHom, hf, fun α hα h ↦ by simp [h0 α hα h]⟩

end SatakeTheory.CoarseFunctor
