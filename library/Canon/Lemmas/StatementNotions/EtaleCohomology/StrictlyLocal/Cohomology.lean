import Canon.Lemmas.StatementNotions.EtaleCohomology.Framework
import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Roots

/-!
# Cohomology of rings with étale sections

A ring with étale sections has no cohomology in positive degrees, neither with coefficients in the
units nor in the roots of unity of an invertible order.
-/

universe u v

namespace StatementNotions.EtaleCohomology.UnitsResolution

variable {k : Type u} [CommRing k] (J : UnitsResolution.{u, v} k) {C : Type u} [CommRing C]
  [HasEtaleSections C] [Algebra k C]

/-- A ring with étale sections has no cohomology of units in positive degrees. -/
theorem exists_d_eq_of_hasEtaleSections {n : ℕ} {x : J.obj (n + 1) C} (hx : J.d (n + 1) C x = 0) :
    ∃ y : J.obj n C, J.d n C y = x := by
  obtain ⟨S, _, _, _, _, _, _, y, hy⟩ := J.exists_cover x hx
  obtain ⟨s⟩ := HasEtaleSections.nonempty_algHom (C := C) S
  refine ⟨J.map n (s.restrictScalars k) y, ?_⟩
  rw [J.d_map, hy, ← J.map_comp]
  convert J.map_id (n + 1) x
  ext c
  simp

/-- A ring with étale sections has no cohomology of `N`-th roots of unity in positive degrees, if
`N` is invertible. -/
theorem exists_nsmul_eq_zero_and_d_eq_of_hasEtaleSections {N : ℕ} (hN0 : N ≠ 0)
    (hN : IsUnit (N : C)) {n : ℕ} {x : J.obj (n + 1) C} (hx : J.d (n + 1) C x = 0)
    (hNx : N • x = 0) : ∃ y : J.obj n C, N • y = 0 ∧ J.d n C y = x := by
  obtain ⟨y, hy⟩ := J.exists_d_eq_of_hasEtaleSections hx
  have hNy : J.d n C (N • y) = 0 := by rw [map_nsmul, hy, hNx]
  cases n with
  | zero =>
    obtain ⟨a, ha⟩ := (J.d_eq_zero_iff _).1 hNy
    obtain ⟨b, hb⟩ := HasEtaleSections.exists_pow_eq C hN0 hN a.toMul
    refine ⟨y - J.ε C (.ofMul b), ?_, ?_⟩
    · rw [smul_sub, ← map_nsmul, ← ofMul_pow, hb, ← ha]
      exact sub_self _
    · rw [map_sub, hy, (J.d_eq_zero_iff _).2 ⟨_, rfl⟩, sub_zero]
  | succ n =>
    obtain ⟨w, hw⟩ := J.exists_d_eq_of_hasEtaleSections hNy
    obtain ⟨w', rfl⟩ := J.exists_nsmul_eq hN0 w
    refine ⟨y - J.d n C w', ?_, ?_⟩
    · rw [smul_sub, ← map_nsmul, hw, sub_self]
    · rw [map_sub, hy, J.d_d, sub_zero]

end StatementNotions.EtaleCohomology.UnitsResolution
