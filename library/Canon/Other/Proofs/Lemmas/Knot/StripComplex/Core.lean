import Canon.Other.Proofs.Lemmas.Knot.StripComplex.Motion
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.ChordPolygon
import Canon.Other.Proofs.Lemmas.Manifold.PL.Displace

/-!
# The core of two carried strips

A map that carries the triangles of two strips linearly carries their hulls and the chord polygons
of the sampled curves.

## Main results

* `Canon.image_convexHull_of_linear`, `Canon.apply_chordPolygon_of_strips`
-/

noncomputable section

open Set Function

namespace Canon

/-- A map that is linear on a simplex takes its hull to the hull of the images. -/
theorem image_convexHull_of_linear {V E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq V] {G : E → E} {p q : V → E} {σ : Finset V}
    (hG : ∀ w : V → ℝ, (∀ v ∈ σ, 0 ≤ w v) → ∑ v ∈ σ, w v = 1 →
      G (∑ v ∈ σ, w v • p v) = ∑ v ∈ σ, w v • q v) :
    G '' convexHull ℝ (p '' σ) = convexHull ℝ (q '' σ) := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨w, hw, hw1, rfl⟩ := exists_weights_of_mem_convexHull_image hy
    rw [hG w hw hw1]
    exact sum_smul_mem_convexHull_image hw hw1
  · obtain ⟨w, hw, hw1, rfl⟩ := exists_weights_of_mem_convexHull_image hy
    exact ⟨_, sum_smul_mem_convexHull_image hw hw1, hG w hw hw1⟩

/-- **A map that is linear on the triangles of two strips carries the chord polygons of their
cores.** -/
theorem apply_chordPolygon_of_strips {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N] {Z : Finset (ι × Fin N)}
    {γ γ' : ι → ℝ → E} {S S' : Bool → ι → ℤ → E} {G : E → E}
    (hγ : ∀ i, Periodic (γ i) 1) (hγ' : ∀ i, Periodic (γ' i) 1)
    (hG : ∀ σ ∈ stripTriangles Z, ∀ w : StripVertex Z → ℝ, (∀ v ∈ σ, 0 ≤ w v) →
      ∑ v ∈ σ, w v = 1 → G (∑ v ∈ σ, w v • stripVertices Z (sampled N γ) S v) =
        ∑ v ∈ σ, w v • stripVertices Z (sampled N γ') S' v)
    (i : ι) (s : ℝ) : G (chordPolygon N (γ i) s) = chordPolygon N (γ' i) s := by
  set k := ⌊(N : ℝ) * s⌋
  set a := Int.fract ((N : ℝ) * s)
  have key : ∀ (δ : ι → ℝ → E) (T : Bool → ι → ℤ → E), (∀ i, Periodic (δ i) 1) →
      chordPolygon N (δ i) s =
        (1 - a) • stripVertices Z (sampled N δ) T (.inl (i, nodeOfInt N k)) +
          a • stripVertices Z (sampled N δ) T (.inl (i, nodeOfInt N (k + 1))) := by
    intro δ T hδ
    have hp : Periodic (fun k : ℤ => sampled N δ i k) (N : ℤ) := fun l => by
      simp only [sampled]
      push_cast
      rw [add_div, div_self (Nat.cast_ne_zero.2 (NeZero.ne N)), hδ i]
    simp only [stripVertices, Sum.elim_inl]
    rw [apply_nodeOfInt hp, apply_nodeOfInt hp]
    simp [chordPolygon, sampled, k, a]
  let u : StripVertex Z := .inl (i, nodeOfInt N k)
  let u' : StripVertex Z := .inl (i, nodeOfInt N (k + 1))
  set σ := stripTriangle Z false false (i, nodeOfInt N k)
  have hu : u ∈ σ ∧ u' ∈ σ := by
    simp only [σ, u, u', stripTriangle, stripOddEnd, stripEvenEnd, ← nodeOfInt_add_one]
    split_ifs <;> simp
  let w : StripVertex Z → ℝ := fun x =>
    (if x = u then 1 - a else 0) + if x = u' then a else 0
  have := hG σ (Finset.mem_image.2 ⟨(false, false, i, nodeOfInt N k), Finset.mem_univ _, rfl⟩) w
    (fun x _ => add_nonneg
      (by split_ifs <;> simp [a, (Int.fract_lt_one _).le]) (by split_ifs <;> simp [a]))
    (by simp [w, Finset.sum_add_distrib, hu.1, hu.2])
  rw [key γ S hγ, key γ' S' hγ']
  simpa [w, u, u', add_smul, ite_smul, Finset.sum_add_distrib, hu.1, hu.2] using this

end Canon
