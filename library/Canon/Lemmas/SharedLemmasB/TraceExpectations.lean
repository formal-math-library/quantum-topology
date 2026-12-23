/-
The conditional expectations of quasi-local algebras and of subfactors.
-/
import Canon.Lemmas.Checks.Quantum.TraceExpectation
import Canon.Subfactor.TraceExpectation

/-!
# Conditional expectations for a tracial state

The conditional expectation onto a subalgebra that keeps a tracial state is written twice: for a
finite volume in a quasi-local algebra as a relation between elements
(`Quantum.Lattice.IsQuasiLocalAlgebra.IsTraceExpectation`), for star-subalgebras of a star-algebra
as a property of a map (`Subfactor.IsTraceExpectation`), which includes that the trace is faithful.
The tracial state of a quasi-local algebra is faithful, so the two agree.

## Main results

* `SharedLemmasB.eq_zero_of_tracial_star_mul_self`: the tracial state is faithful.
* `SharedLemmasB.isTraceExpectation_range_iff`: a map is the conditional expectation of the second
  kind exactly when its values are those of the first kind.
-/

open Quantum.Lattice Quantum.Lattice.IsQuasiLocalAlgebra CStarAlgebra Checks.Quantum

open scoped ComplexOrder

namespace SharedLemmasB

variable {V : Type*} [DecidableEq V] [Countable V] {n : ℕ} [NeZero n] {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A} {τ : A →ₗ[ℂ] ℂ}

/-- **The tracial state of a quasi-local algebra is faithful.** -/
theorem eq_zero_of_tracial_star_mul_self (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (hτ : IsState τ)
    (hc : ∀ x y, τ (x * y) = τ (y * x)) {y : A} (hy : τ (star y * y) = 0) : y = 0 := by
  have h0 : ∀ c, τ (y * c) = 0 := fun c => by
    have h := IsState.mul_eq_zero
      (φ := τ.mkContinuous 1 fun a => by simpa using hτ.norm_apply_le a) hτ hy c
    rw [hc]
    exact h
  by_contra hne
  have hpos : 0 < ‖y‖ / 2 := half_pos (norm_pos_iff.2 hne)
  obtain ⟨b, hb, hyb⟩ := hι.dense.exists_dist_lt y hpos
  obtain ⟨X, b, rfl⟩ := Set.mem_iUnion.1 hb
  obtain ⟨E, hE, -⟩ := existsUnique_conditionalExpectation hι X
  have hu : ∀ τ' : A →ₗ[ℂ] ℂ, IsState τ' → (∀ x y, τ' (x * y) = τ' (y * x)) → τ' = τ :=
    fun τ' h h' => hι.existsUnique_tracial.unique ⟨h, h'⟩ ⟨hτ, hc⟩
  have hEy : 0 = E y := (isTraceExpectation_iff hι hE).1
    ⟨⟨0, map_zero _⟩, fun τ' h h' c => by rw [hu τ' h h', zero_mul, map_zero, h0]⟩
  have hEb : ι X b = E (ι X b) := (isTraceExpectation_iff hι hE).1 ⟨⟨b, rfl⟩, fun _ _ _ _ => rfl⟩
  have h1 : ‖ι X b‖ ≤ ‖y - ι X b‖ := by
    have h := norm_conditionalExpectation_le hι hE (y - ι X b)
    rwa [map_sub, ← hEy, ← hEb, zero_sub, norm_neg] at h
  rw [dist_eq_norm] at hyb
  have h2 := norm_le_norm_add_norm_sub' y (ι X b)
  linarith

/-- **Conditional expectations onto a finite volume.** For the tracial state of a quasi-local
algebra, a map is the conditional expectation of the whole algebra onto the subalgebra of a finite
volume exactly when it sends every element to its trace expectation. -/
theorem isTraceExpectation_range_iff (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (hτ : IsState τ)
    (hc : ∀ x y, τ (x * y) = τ (y * x)) (X : Finset V) (E : A → A) :
    Subfactor.IsTraceExpectation τ (ι X).range ⊤ E ↔ ∀ a, hι.IsTraceExpectation X a (E a) := by
  constructor
  · intro h a
    obtain ⟨h1, h2⟩ := h.apply_mem a trivial
    refine ⟨h1, fun τ' h' hc' c => ?_⟩
    obtain rfl : τ' = τ := hι.existsUnique_tracial.unique ⟨h', hc'⟩ ⟨hτ, hc⟩
    rw [hc, hc a]
    exact h2 _ ⟨c, rfl⟩
  · intro h
    refine ⟨le_top, fun a _ => ⟨(h a).1, ?_⟩, fun a _ b _ => hc a b, fun y _ hy => ?_⟩
    · rintro _ ⟨c, rfl⟩
      have h2 := (h a).2 τ hτ hc c
      rw [hc, hc a] at h2
      exact h2
    · have h0 := hτ.apply_star_mul_self_nonneg y
      obtain ⟨r, hr, h1⟩ := RCLike.nonneg_iff_exists_ofReal.1 h0
      refine ⟨r, lt_of_le_of_ne hr fun h2 => hy ?_, h1.symm⟩
      exact eq_zero_of_tracial_star_mul_self hι hτ hc (by rw [← h1, ← h2]; simp)

end SharedLemmasB
