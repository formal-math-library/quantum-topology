/-
A bounded generator of the periods over a manifold bounded by a torus.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.ManifoldFrontier
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedronImage
import Canon.Lemmas.LowDimensionalTopology.Tower.SidePeriods.Bound
import Canon.Lemmas.LowDimensionalTopology.Tower.SidePeriods.Slopes

/-!
# A bounded generator

The periods over a compact three-manifold in space whose frontier is a torus are the multiples of
one pair.  As a small period is a multiple of the pair, the pair is small if the torus has
coordinates with boundedly many pieces.

## Main results

* `LowDimensionalTopology.Tower.IsTorusChart.isPolyhedronWith`: a torus with a chart is a polyhedron.
* `LowDimensionalTopology.Tower.exists_sidePeriods_generator`: the bounded generator.
-/

open Set Complex Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

variable {N : ℕ} {T : Set (EuclideanSpace ℝ (Fin 3))} {c : ℂ → EuclideanSpace ℝ (Fin 3)}
  {d : EuclideanSpace ℝ (Fin 3) → ℂ}

/-- A torus with a chart of `N` pieces is a polyhedron of bounded size. -/
theorem IsTorusChart.isPolyhedronWith (hc : IsTorusChart N T c d) :
    IsPolyhedronWith ((6 * N ^ 2 + 128 * 200 ^ 12 + 2) ^ 12) T := by
  let Q : Fin 4 → ℂ := ![0, 1, I, 1 + I]
  have hsq : Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 =
      convexHull ℝ (range Q) ∩ {z | (0 : ℂ →ᵃ[ℝ] ℝ) z = 0} := by
    have hQ : range Q = ({0, 1} : Set ℝ) ×ℂ ({0, 1} : Set ℝ) := by
      ext z
      simp only [Q, Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union,
        mem_reProdIm, mem_insert_iff, mem_singleton_iff, Complex.ext_iff]
      simp
      tauto
    rw [hQ, convexHull_reProdIm, convexHull_pair, segment_eq_Icc zero_le_one]
    simp
  have h := HasPiecesOn.isPolyhedronWith_image_slice Q 0 (hsq ▸ hc.piecesMap)
    (hc.continuous.continuousOn)
  rwa [← hsq, hc.image_square] at h

/-- The bound of the generator lies below a tower. -/
theorem generatorBound_le (N : ℕ) :
    iteratedExp 4 ((6 * N ^ 2 + 128 * 200 ^ 12 + 2) ^ 12 + N + 10) ≤
      iteratedExp 16 (N + 10) := by
  set y := N + 10
  have hy : 0 < y := by omega
  have hconst : 128 * 200 ^ 12 + 2 ≤ iteratedExp 3 y := by
    refine le_trans ?_ (iteratedExp_le_iteratedExp (j := 2) (k := 3) (by norm_num) le_rfl)
    rw [iteratedExp_succ 1, iteratedExp_succ 0, iteratedExp_zero]
    refine le_trans (by norm_num : 128 * 200 ^ 12 + 2 ≤ 2 ^ 128)
      (Nat.pow_le_pow_right two_pos ?_)
    exact le_trans (by norm_num : 128 ≤ 2 ^ 10) (Nat.pow_le_pow_right two_pos (by omega))
  have h2 : N ^ 2 ≤ iteratedExp 3 y :=
    iteratedExp_pow_le hy (by rw [iteratedExp_zero]; omega) (by rw [iteratedExp_zero]; omega)
  have h6 : 6 * N ^ 2 + 128 * 200 ^ 12 + 2 ≤ iteratedExp 6 y := by
    rw [add_assoc]
    exact iteratedExp_linear_le hy ((show 6 ≤ y by omega).trans (self_le_iteratedExp _ _)) h2 hconst
  have h9 := iteratedExp_pow_le hy h6
    ((show 12 ≤ iteratedExp 6 y from le_trans (by
      rw [iteratedExp_succ 0, iteratedExp_zero]
      exact le_trans (by norm_num : 12 ≤ 2 ^ 10) (Nat.pow_le_pow_right two_pos (by omega)))
      (iteratedExp_le_iteratedExp (j := 1) (by norm_num) le_rfl)))
  have h12 : (6 * N ^ 2 + 128 * 200 ^ 12 + 2) ^ 12 * 1 + y ≤ iteratedExp 12 y :=
    iteratedExp_linear_le hy h9 ((show 1 ≤ y by omega).trans (self_le_iteratedExp _ _))
      (self_le_iteratedExp _ _)
  rw [mul_one] at h12
  calc iteratedExp 4 ((6 * N ^ 2 + 128 * 200 ^ 12 + 2) ^ 12 + N + 10)
      ≤ iteratedExp 4 (iteratedExp 12 y) := iteratedExp_mono_right 4 (by rw [add_assoc]; exact h12)
    _ = iteratedExp 16 y := (iteratedExp_add 4 12 _).symm

/-- **The bounded generator.**  The periods over a compact three-manifold of space with a torus
with a chart of `N` pieces as frontier are the multiples of one pair of bounded size. -/
theorem exists_sidePeriods_generator {V : Set (EuclideanSpace ℝ (Fin 3))} (hV : IsCompact V)
    (hne : (interior V).Nonempty) (hc : IsTorusChart N (frontier V) c d) {c' : C(ℂ, frontier V)}
    (hcc : ∀ z, (c' z : EuclideanSpace ℝ (Fin 3)) = c z) :
    ∃ u : ℤ × ℤ, 0 ≤ u.1 ∧ IsCoprime u.1 u.2 ∧
      sidePeriods c' V = range (fun j : ℤ => j • u) ∧
      u.1.natAbs ≤ iteratedExp 16 (N + 10) ∧ u.2.natAbs ≤ iteratedExp 16 (N + 10) := by
  have hcover : IsLatticeCover c' := ⟨fun x => ⟨d x, Subtype.ext (by
    rw [hcc]; exact (hc.section_spec x x.2).1)⟩, fun z z' => by
      rw [← hc.eq_iff, Subtype.ext_iff, hcc, hcc]⟩
  obtain ⟨z, hz⟩ := hne
  obtain ⟨u, w, hdet, hu, -⟩ := hcover.exists_slopes (A := V) (B := closure Vᶜ) hV isClosed_closure
    (eq_univ_of_forall fun x => (em (x ∈ V)).imp_right fun h => subset_closure h)
    (by rw [frontier_eq_closure_inter_closure, hV.isClosed.closure_eq])
    ⟨z, interior_subset hz, fun h => h.2 hz⟩
  have hu0 : u ≠ 0 := fun h => by simp [h] at hdet
  obtain ⟨v, hv, hv0, h1, h2⟩ := exists_small_mem_sidePeriods hc.isPolyhedronWith hc hcc
    hV.isClosed hV.isClosed.frontier_subset Subset.rfl
    (show u ∈ sidePeriods c' V from hu ▸ ⟨1, one_smul _ u⟩) hu0
  rw [hu] at hv
  obtain ⟨j, rfl⟩ := hv
  have hj : j ≠ 0 := fun h => hv0 (by simp [h])
  have hco : IsCoprime u.1 u.2 := by
    rcases (abs_eq (zero_le_one' ℤ)).1 hdet with h | h
    exacts [⟨w.2, -w.1, by linear_combination h⟩, ⟨-w.2, w.1, by linear_combination -h⟩]
  have hbound : ∀ {a : ℤ}, |j * a| ≤
      (iteratedExp 4 ((6 * N ^ 2 + 128 * 200 ^ 12 + 2) ^ 12 + N + 10) : ℕ) →
      a.natAbs ≤ iteratedExp 16 (N + 10) := fun {a} h => by
    refine le_trans ?_ (generatorBound_le N)
    rw [Int.abs_eq_natAbs, Int.natAbs_mul] at h
    exact (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.2 hj)).trans (by exact_mod_cast h)
  rcases le_total 0 u.1 with h | h
  · exact ⟨u, h, hco, hu, hbound h1, hbound h2⟩
  · refine ⟨-u, by simpa using h, ?_, ?_, by simpa using hbound h1, by simpa using hbound h2⟩
    · simpa using hco.neg_neg
    · rw [hu]
      ext x
      simp only [mem_range]
      exact ⟨fun ⟨i, hi⟩ => ⟨-i, by rw [← hi]; simp⟩, fun ⟨i, hi⟩ => ⟨-i, by rw [← hi]; simp⟩⟩

end LowDimensionalTopology.Tower
