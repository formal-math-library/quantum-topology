/-
Linear automorphisms act trivially on the cohomology relative to the complement of the origin.
-/
import Canon.Lemmas.OpenCochains.QuadClass

/-!
# Linear automorphisms of a complex vector space

The complex linear automorphisms of a finite-dimensional complex vector space `V` form a
path-connected group, so they act trivially on the cohomology of `V` relative to the vectors other
than zero.

## Main results

* `OpenCochains.map_linear_eq`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set

namespace OpenCochains

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The scalars at which the segment from the identity to a map is not injective are finite. -/
theorem finite_setOf_segment_eq_zero [FiniteDimensional ℂ V] (L : V →L[ℂ] V) :
    {s | ∃ v : V, v ≠ 0 ∧ ((1 : ℂ) - s) • v + s • L v = 0}.Finite := by
  refine (((Module.End.finite_hasEigenvalue L.toLinearMap).image
    fun μ : ℂ => (1 - μ)⁻¹).insert 0).subset ?_
  rintro s ⟨v, hv, hsv⟩
  rcases eq_or_ne s 0 with rfl | hs
  · exact mem_insert _ _
  refine mem_insert_of_mem _ ⟨(s - 1) / s, ?_, ?_⟩
  · refine Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 ?_, hv⟩
    have h : s • L v = (s - 1) • v := by
      rw [← sub_eq_zero, ← hsv, sub_smul, sub_smul, one_smul]
      abel
    change L v = ((s - 1) / s) • v
    rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ hs, one_smul]
  · field_simp
    ring

/-- An injective linear map keeps the vectors other than zero. -/
theorem mapsTo_linear_compl_zero {L : V →L[ℂ] V} (hL : Function.Injective L) :
    MapsTo (L : C(V, V)) ({0}ᶜ : Set V) ({0}ᶜ : Set V) :=
  fun _ hv h => hv (hL (h.trans (map_zero L).symm))

/-- **A linear automorphism acts trivially.** -/
theorem map_linear_eq (R : Type) [CommRing R] [FiniteDimensional ℂ V] {L : V →L[ℂ] V}
    (hL : Function.Injective L) (h : MapsTo (L : C(V, V)) ({0}ᶜ : Set V) ({0}ᶜ : Set V)) {n : ℕ}
    (c : relativeCohomology R V R ({0}ᶜ : Set V) n) :
    relativeCohomology.map R R n (L : C(V, V)) h c = c := by
  set bad := {s | ∃ v : V, v ≠ 0 ∧ ((1 : ℂ) - s) • v + s • L v = 0}
  have hpc : IsPathConnected badᶜ :=
    (finite_setOf_segment_eq_zero L).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact_mod_cast Nat.one_lt_two)
  obtain ⟨γ, hγ⟩ := hpc.joinedIn 1 (fun ⟨v, hv, hsv⟩ => hv (hL (by simpa using hsv)))
    0 (fun ⟨v, hv, hsv⟩ => hv (by simpa using hsv))
  refine (LinearMap.congr_fun (relativeCohomology.map_eq_of_homotopy R R n
    (g := ContinuousMap.id V) h (mapsTo_id _)
    ⟨fun q => (1 - γ q.1) • q.2 + γ q.1 • L q.2, by fun_prop⟩
    (fun z => by simp) (fun z => by simp)
    (fun t v hv hq => hγ t ⟨v, hv, hq⟩)) _).trans ?_
  exact LinearMap.congr_fun (relativeCohomology.map_id R R ({0}ᶜ : Set V) n (mapsTo_id _)) _

end OpenCochains
