import Canon.Lemmas.ClassicalLanglands.LocalFrame.ChartExtension
import Canon.Lemmas.RingTheory.FlatRelations

/-!
# Functions near a point of an étale algebra

Let `E` be étale over `O`, and let `e` be a point of `E` with values in the ground field. A function
on the base vanishes at the point below to the same order as at `e`, and each function that vanishes
at `e` has the differential of a function on the base.

## Main definitions

* `EtalePoint.idealBelow O e`: the ideal of the point below.

## Main results

* `EtalePoint.exists_mul_mem`: relations near the point come from relations near the point below.
* `EtalePoint.mem_pow_of_algebraMap_mem`: the order of vanishing.
* `EtalePoint.exists_sub_algebraMap_mem`: the differentials.
-/

universe u

namespace EtalePoint

variable {k : Type u} [Field k] {O E : Type u} [CommRing O] [CommRing E] [Algebra k O]
  [Algebra k E] [Algebra O E] [IsScalarTower k O E] (e : E →ₐ[k] k)

variable (O) in
/-- The ideal of the point below a point of an algebra. -/
abbrev idealBelow : Ideal O := RingHom.ker (e.comp (IsScalarTower.toAlgHom k O E))

theorem isMaximal_idealBelow : (idealBelow O e).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap k O c, AlgHom.commutes _ c⟩

/-- Near a point of an unramified algebra the powers of its ideal come from below. -/
theorem exists_mul_mem_map_pow [Algebra.FormallyUnramified O E] [Algebra.EssFiniteType O E] :
    ∃ r : E, e r = 1 ∧ ∀ i, ∀ z ∈ RingHom.ker e ^ i,
      r ^ i * z ∈ (idealBelow O e ^ i).map (algebraMap O E) := by
  let _ : Algebra O k := ((e : E →+* k).comp (algebraMap O E)).toAlgebra
  let σ : E →ₐ[O] k := { (e : E →+* k) with commutes' := fun _ => rfl }
  obtain ⟨r, hr, h⟩ := ClassicalLanglands.ChartExtension.exists_mul_mem_map σ
    fun c => ⟨algebraMap k O c, AlgHom.commutes (e.comp (IsScalarTower.toAlgHom k O E)) c⟩
  refine ⟨r, hr, fun i z hz => ?_⟩
  have h1 : Ideal.span {r} * RingHom.ker e ≤ (idealBelow O e).map (algebraMap O E) :=
    Ideal.span_singleton_mul_le_iff.2 h
  have h2 := Ideal.pow_right_mono h1 i
  rw [mul_pow, Ideal.span_singleton_pow, ← Ideal.map_pow] at h2
  exact h2 (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hz)

/-- If a multiple of a function of the base by a function that does not vanish at the point is in an
extended ideal, then so is one below. -/
theorem exists_mul_mem [Module.Flat O E] {I : Ideal O} {d : O} {h : E} (hh : e h ≠ 0)
    (hd : algebraMap O E d * h ∈ I.map (algebraMap O E)) : ∃ a ∉ idealBelow O e, d * a ∈ I := by
  obtain ⟨n, a, y, rfl, ha⟩ := Module.Flat.exists_eq_sum_of_mul_mem_map hd
  by_contra! H
  refine hh ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have : a j ∈ idealBelow O e := not_not.1 fun h => H _ h (ha j)
  rw [Algebra.smul_def, map_mul, show e (algebraMap O E (a j)) = 0 from this, zero_mul]

/-- The order of vanishing at a point of an étale algebra is that at the point below. -/
theorem mem_pow_of_algebraMap_mem [Algebra.Etale O E] {i : ℕ} {d : O}
    (hd : algebraMap O E d ∈ RingHom.ker e ^ i) : d ∈ idealBelow O e ^ i := by
  obtain ⟨r, hr, h⟩ := exists_mul_mem_map_pow (O := O) e
  obtain ⟨a, ha, ha'⟩ := exists_mul_mem e (h := r ^ i) (by simp [hr])
    (by rw [mul_comm]; exact h i _ hd)
  have := isMaximal_idealBelow (O := O) e
  exact (Ideal.IsMaximal.mul_mem_pow _ (by rwa [mul_comm] at ha')).resolve_left ha

/-- Below each function at a point of an étale algebra is one with the same differential. -/
theorem exists_sub_algebraMap_mem [Algebra.Etale O E] {z : E} (hz : z ∈ RingHom.ker e) :
    ∃ z' ∈ idealBelow O e, z - algebraMap O E z' ∈ RingHom.ker e ^ 2 := by
  have hN {a b : E} (ha : a ∈ RingHom.ker e) (hb : b ∈ RingHom.ker e) :
      a * b ∈ RingHom.ker e ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul ha hb
  have hc (c : E) : c - algebraMap k E (e c) ∈ RingHom.ker e := by
    simp [RingHom.mem_ker]
  obtain ⟨r, hr, h⟩ := exists_mul_mem_map_pow (O := O) e
  have key : ∀ y ∈ (idealBelow O e).map (algebraMap O E),
      ∃ z' ∈ idealBelow O e, y - algebraMap O E z' ∈ RingHom.ker e ^ 2 := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, by simp⟩
    · exact ⟨0, zero_mem _, by simp⟩
    · rintro x y - - ⟨x', hx', hx⟩ ⟨y', hy', hy⟩
      refine ⟨x' + y', add_mem hx' hy', ?_⟩
      rw [map_add, add_sub_add_comm]
      exact add_mem hx hy
    · rintro c x - ⟨x', hx', hx⟩
      refine ⟨e c • x', Submodule.smul_of_tower_mem _ _ hx', ?_⟩
      have : c • x - algebraMap O E (e c • x') =
          c * (x - algebraMap O E x') + (c - algebraMap k E (e c)) * algebraMap O E x' := by
        rw [Algebra.smul_def (e c) x', map_mul, ← IsScalarTower.algebraMap_apply, smul_eq_mul]
        ring
      rw [this]
      exact add_mem (Ideal.mul_mem_left _ _ hx) (hN (hc c) hx')
  obtain ⟨z', hz', h'⟩ := key (r * z) (by simpa using h 1 z (by simpa using hz))
  refine ⟨z', hz', ?_⟩
  have : z - algebraMap O E z' = (r * z - algebraMap O E z') - (r - algebraMap k E (e r)) * z := by
    rw [hr, map_one]
    ring
  rw [this]
  exact sub_mem h' (hN (hc r) hz)

end EtalePoint
