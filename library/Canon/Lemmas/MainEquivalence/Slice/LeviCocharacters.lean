import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.ExistsPinning
import Canon.Lemmas.SatakeTheory.Parabolic.Inner
import Canon.MainEquivalence.LeviBundle

/-!
# Parabolic subgroups that contain a maximal Levi subgroup

The centraliser of a fundamental cocharacter `l` lies in the attractor of a cocharacter `x` only if
`x` is a multiple of `l` up to a central cocharacter.

## Main result

* `MainEquivalence.exists_fixedIdeal_sub_eq_bot`
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {l : Λ →+ ℤ}

/-- **A parabolic subgroup that contains a maximal Levi subgroup** is the group or an attractor of
the same cocharacter or its opposite. -/
theorem exists_fixedIdeal_sub_eq_bot (hH : IsReductive k H) {α : Λ} (hl : P.IsFundamental α l)
    {x : Λ →+ ℤ}
    (hx : attractorIdeal (innerAction P.torus) x ≤ fixedIdeal (innerAction P.torus) l) :
    ∃ r : ℤ, fixedIdeal (innerAction P.torus) (x - r • l) = ⊥ := by
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun ξ hξ ↦
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus hξ
  obtain ⟨b, -, hb⟩ := F.exists_hasBasedRootDatum
  have h₁ i (hi : l (R.root i) = 0) : 0 ≤ x (R.root i) := by
    have h := F.rootVec_mem_torusRootSpan_iff (S := {i | 0 ≤ x (R.root i)}) (i := i)
    rw [← toSubmodule_idealLie_attractor F] at h
    refine h.1 ((mem_idealLie _).2 fun a ha ↦ ?_)
    have h' := F.rootVec_mem_torusRootSpan_iff (S := {i | l (R.root i) = 0}) (i := i)
    rw [← toSubmodule_idealLie_fixed F] at h'
    exact (mem_idealLie _).1 (h'.2 hi) a (hx ha)
  have h₂ i (hi : l (R.root i) = 0) : x (R.root i) = 0 := by
    refine le_antisymm ?_ (h₁ i hi)
    have h := h₁ (R.reflectionPerm i i)
    rw [R.root_reflectionPerm, R.reflection_apply_self, map_neg, map_neg, neg_eq_zero] at h
    exact neg_nonneg.1 (h hi)
  have h₃ i : (x - x α • l) (R.root i) = 0 := by
    refine (Submodule.span_le (p := LinearMap.ker (x - x α • l).toIntLinearMap)).2 ?_
      (b.root_mem_span_int i)
    rintro _ ⟨j, hj, rfl⟩
    have hj' : R.root j ∈ P.simpleRoots := hb.image_support ▸ Set.mem_image_of_mem _ hj
    by_cases h : R.root j = α
    · simp [h, hl.2.1]
    · simp [h₂ j (hl.2.2 _ hj' h), hl.2.2 _ hj' h]
  have h : (idealLie k (fixedIdeal (innerAction P.torus) (x - x α • l))).toSubmodule = ⊤ := by
    rw [toSubmodule_idealLie_fixed F, F.eq_torusRootSpan (W := ⊤) (fun _ _ _ ↦ trivial)
      fun _ ↦ trivial]
    simp [h₃]
  exact ⟨x α, eq_bot_iff.2 ((le_generatedIdeal_idealLie _).trans (by rw [h, generatedIdeal_top]))⟩

end MainEquivalence
