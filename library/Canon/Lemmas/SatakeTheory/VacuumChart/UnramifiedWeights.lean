/-
Points where a chart with an action of the multiplicative group is unramified.
-/
import Canon.Lemmas.LanglandsStatement.Whittaker.UnramifiedPoint
import Canon.Lemmas.SatakeTheory.VacuumChart.Scaling

/-!
# Fixed points of the multiplicative group

The multiplicative group acts on a chart of a prestack. If the chart is unramified at a point, then
the group fixes this point: an infinitesimal motion would be a second lifting. So the functions
whose weight is not zero vanish there.

## Main result

* `DerivedGeometry.ClassicalPrestack.Scaling.eq_zero_of_isUnramifiedAt`: the functions.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {w y : X.obj}

/-- **Functions of a weight not zero vanish where a chart is unramified.** -/
theorem Scaling.eq_zero_of_isUnramifiedAt (s : Scaling w) {f : w ⟶ y} (hf : IsUnramifiedAt f)
    {n : ℤ} (hn : n ≠ 0) {r : X.p.obj w} (hr : r ∈ s.functionWeight n) :
    (X.p.map f).hom r = 0 := by
  obtain ⟨t, i, ρ, e, hir, hi, hρ⟩ := X.exists_dualNumber y
  let a : (DualNumber (X.p.obj y))ˣ :=
    ⟨1 + .inr 1, 1 - .inr 1, by ext <;> simp, by ext <;> simp⟩
  have h1 := hf i ρ hir (fun x z hx hz => by
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨z, rfl⟩ := e.surjective z
    rw [hρ] at hx hz
    rw [← map_mul, show x * z = 0 by ext <;> simp [hx, hz], map_zero])
    (s.smul (Units.map e a) (f ≫ i)) (by
      rw [s.smul_comp, Category.assoc, hir, Category.comp_id]
      convert s.one_smul f
      ext
      exact (hρ _).trans (by simp [a]))
  have h2 := hr (Units.map e a) (f ≫ i)
  rw [h1, Functor.map_comp] at h2
  change (X.p.map i).hom ((X.p.map f).hom r) = _ * (X.p.map i).hom ((X.p.map f).hom r) at h2
  rw [hi] at h2
  set x := (X.p.map f).hom r
  have h3 : ((a ^ n : (DualNumber (X.p.obj y))ˣ) : DualNumber (X.p.obj y)) * .inl x = .inl x :=
    e.injective (by
      rw [map_mul]
      exact (congrArg (fun b : (X.p.obj t)ˣ => (b * e (.inl x) : X.p.obj t))
        (map_zpow (Units.map (e : DualNumber (X.p.obj y) →* X.p.obj t)) a n)).trans h2.symm)
  have h4 (N : ℕ) (hN : N ≠ 0) (h : (a ^ N : DualNumber (X.p.obj y)) * .inl x = .inl x) :
      x = 0 := by
    have h5 := congrArg TrivSqZeroExt.snd h
    have h6 : (N : k) • x = 0 := by
      simpa [a, TrivSqZeroExt.snd_pow, Nat.cast_smul_eq_nsmul] using h5
    exact (smul_eq_zero.1 h6).resolve_left (Nat.cast_ne_zero.2 hN)
  obtain ⟨N, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact h4 N (by simpa using hn) (by simpa using h3)
  · refine h4 N (by simpa using hn) ?_
    nth_rw 1 [← h3]
    rw [← mul_assoc]
    simp [← mul_pow]

end DerivedGeometry.ClassicalPrestack
