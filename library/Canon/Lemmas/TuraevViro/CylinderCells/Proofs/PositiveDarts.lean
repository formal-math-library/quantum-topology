/-
The orientation of the tetrahedra of a triangulation without cycles.
-/
import Canon.Lemmas.SimplicialComplex.SingularManifold
import Canon.Lemmas.TuraevViro.CylinderCells.Proofs.Cycles

/-!
# The positive darts of a triangulation

The darts of a triangulated combinatorial 3-manifold are orderings of its tetrahedra.  Darts of one
tetrahedron, and glued darts, have the same sign for every orientation of the triangulation.  When
the triangulation has no cycles of dimension three, every tetrahedron is joined to the boundary, so
the signs of the free darts determine all others.

## Main results

* `TuraevViro.CombinatorialThreeManifold.IsTriangulation.mem_of_forall_isCycle`: all darts are
  positive when the free ones are.
-/

open Function Equiv Canon.Stellar

namespace TuraevViro.CombinatorialThreeManifold.IsTriangulation

variable {M : CombinatorialThreeManifold} {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
  {v : (Σ p, M.Dart p) → Fin 4 → Fin T.numVertices} (h : M.IsTriangulation T v)
include h

/-- The other dart of an edge, as a permutation of the vertices. -/
theorem flip_eq (d) : v (M.toCellGluing.flip d) = v d ∘ (swap 0 1 * swap 2 3 : Perm (Fin 4)) := by
  rw [h.flip_apply]
  congr 1
  decide

/-- The next side of a triangle, as a permutation of the vertices. -/
theorem step_eq (d) : v (M.toCellGluing.step d) = v d ∘ (swap 0 1 * swap 1 2 : Perm (Fin 4)) := by
  rw [h.step_apply]
  congr 1
  decide

/-- The even permutations act on the darts. -/
theorem exists_perm {π : Perm (Fin 4)} (hπ : π.sign = 1) :
    ∃ g : Perm (Σ p, M.Dart p), ∀ d, v (g d) = v d ∘ π := by
  let H : Submonoid (Perm (Fin 4)) :=
    { carrier := {π | ∃ g : Perm (Σ p, M.Dart p), ∀ d, v (g d) = v d ∘ π}
      one_mem' := ⟨1, fun d => rfl⟩
      mul_mem' := fun ⟨g, hg⟩ ⟨g', hg'⟩ => ⟨g' * g, fun d => by
        rw [Perm.mul_apply, hg', hg]
        rfl⟩ }
  have ha : swap 0 1 * swap 2 3 ∈ H := ⟨_, h.flip_eq⟩
  have hb : swap 0 1 * swap 1 2 ∈ H := ⟨_, h.step_eq⟩
  have key : ∀ π : Perm (Fin 4), π.sign = 1 → ∃ i j k : Fin 3, π = (swap 0 1 * swap 1 2) ^ (i : ℕ) *
      (swap 0 1 * swap 2 3) ^ (j : ℕ) * (swap 0 1 * swap 1 2) ^ (k : ℕ) := by decide
  obtain ⟨i, j, k, rfl⟩ := key π hπ
  exact mul_mem (mul_mem (pow_mem hb _) (pow_mem ha _)) (pow_mem hb _)

/-- The darts of one tetrahedron differ by even permutations. -/
theorem exists_perm_of_fst_eq {d d' : Σ p, M.Dart p} (hd : d.1 = d'.1) :
    ∃ π : Perm (Fin 4), π.sign = 1 ∧ v d' = v d ∘ π := by
  obtain ⟨p, x⟩ := d
  obtain ⟨_, x'⟩ := d'
  obtain rfl : p = _ := hd
  obtain ⟨s, hs, rfl⟩ := (M.hasGenus_sphere p).2.1 x x'
  induction hs using Subgroup.closure_induction generalizing x with
  | mem s hs =>
    rcases hs with rfl | rfl
    · have e : v ⟨p, (M.sphere p).rot⁻¹ ((M.sphere p).flip ((M.sphere p).flip _))⟩ = _ :=
        (h.step_eq ⟨p, (M.sphere p).flip ((M.sphere p).rot x)⟩).trans
          (congrArg (· ∘ _) (h.flip_eq ⟨p, (M.sphere p).rot x⟩))
      rw [(M.sphere p).flip_flip, show (M.sphere p).rot⁻¹ ((M.sphere p).rot x) = x from
        (M.sphere p).rot.symm_apply_apply x] at e
      refine ⟨(swap 0 1 * swap 2 3 * (swap 0 1 * swap 1 2))⁻¹, by decide, ?_⟩
      rw [e]
      ext
      simp
    · exact ⟨_, by decide, h.flip_eq ⟨p, x⟩⟩
  | one => exact ⟨1, map_one _, rfl⟩
  | mul s t _ _ hs ht =>
    obtain ⟨π, hπ, e⟩ := ht x
    obtain ⟨ρ, hρ, e'⟩ := hs (t x)
    exact ⟨π * ρ, by rw [map_mul, hπ, hρ, one_mul], by rw [Perm.mul_apply, e', e]; rfl⟩
  | inv s _ hs =>
    obtain ⟨π, hπ, e⟩ := hs (s⁻¹ x)
    refine ⟨π⁻¹, by rw [map_inv, hπ, inv_one], ?_⟩
    rw [show s (s⁻¹ x) = x from s.apply_symm_apply x] at e
    rw [e]
    ext
    simp

/-- Glued tetrahedra are different. -/
theorem glue_apply_three_ne {d : Σ p, M.Dart p} (hd : M.glue d ≠ d) : v (M.glue d) 3 ≠ v d 3 := by
  intro h3
  obtain ⟨h0, h1, h2⟩ := (h.glue_eq_iff d _ hd.symm).1 rfl
  have e : v (M.glue d) = v d ∘ swap 0 1 := by
    ext i
    fin_cases i
    · simp [h0]
    · simp [h1]
    · simp [h2, swap_apply_of_ne_of_ne]
    · simp [h3, swap_apply_of_ne_of_ne]
  obtain ⟨π, hπ, e'⟩ := h.exists_perm_of_fst_eq (h.fst_eq d (M.glue d) (by
    rw [e, PreAbstractSimplicialComplex.image_comp_perm]))
  have : π = swap 0 1 := Equiv.ext fun i => h.injective_apply d (congrFun (e'.symm.trans e) i)
  rw [this] at hπ
  exact absurd hπ (by decide)

/-- Glued darts are both positive or both negative. -/
theorem glue_mem_iff {P : Set (Fin 4 → Fin T.numVertices)}
    (hP : T.complex.toPreAbstractSimplicialComplex.IsOrientation P) (d : Σ p, M.Dart p) :
    v (M.glue d) ∈ P ↔ v d ∈ P := by
  by_cases hd : M.glue d = d
  · rw [hd]
  obtain ⟨h0, h1, h2⟩ := (h.glue_eq_iff d _ (Ne.symm hd)).1 rfl
  rw [hP.mem_iff_notMem_of_eq_off (h.injective_apply _) (h.mem_faces _)
    ((h.injective_apply d).comp (swap 0 1).injective) (w := v d ∘ swap 0 1) (by
      rw [PreAbstractSimplicialComplex.image_comp_perm]
      exact h.mem_faces d) 3 ?_ ?_, hP.comp_swap_mem_iff (h.injective_apply d) (h.mem_faces d)
    (by decide), not_not]
  · simpa [swap_apply_of_ne_of_ne] using h.glue_apply_three_ne hd
  · intro i hi
    fin_cases i
    · simp [h0]
    · simp [h1]
    · simp [h2, swap_apply_of_ne_of_ne]
    · exact absurd rfl hi

/-- **In a triangulation without cycles all darts are positive when the free ones are.** -/
theorem mem_of_forall_isCycle (hz : ∀ z : (Fin 4 → Fin T.numVertices) →₀ ℤ,
      IsCycle (baseFaces T.complex) z → z = 0)
    {P : Set (Fin 4 → Fin T.numVertices)}
    (hP : T.complex.toPreAbstractSimplicialComplex.IsOrientation P)
    (hfree : ∀ d, M.glue d = d → v d ∈ P) (d : Σ p, M.Dart p) : v d ∈ P := by
  classical
  by_contra hd
  let _ := Fintype.ofFinite (Σ p, M.Dart p)
  -- the negative darts
  let C : Finset (Σ p, M.Dart p) := Finset.univ.filter fun d => v d ∉ P
  have hC : ∀ {d}, d ∈ C ↔ v d ∉ P := by simp [C]
  have hsum : ∀ {A : Type} [AddCommMonoid A] (f : (Σ p, M.Dart p) → A) (g : Perm (Σ p, M.Dart p)),
      (∀ d, v (g d) ∈ P ↔ v d ∈ P) → ∑ d ∈ C, f (g d) = ∑ d ∈ C, f d := fun f g hg =>
    Finset.sum_equiv g (fun d => by rw [hC, hC, hg]) fun _ _ => rfl
  have heven : ∀ {π : Perm (Fin 4)}, π.sign = 1 → ∀ d, v d ∘ π ∈ P ↔ v d ∈ P := fun hπ d => by
    rw [hP.comp_perm_mem_iff (h.injective_apply d) (h.mem_faces d)]
    simp [hπ]
  have hodd : ∀ d, v d ∘ swap 0 1 ∈ P ↔ v d ∉ P := fun d =>
    hP.comp_swap_mem_iff (h.injective_apply d) (h.mem_faces d) (by decide)
  let z : (Fin 4 → Fin T.numVertices) →₀ ℤ :=
    ∑ d ∈ C, (Finsupp.single (v d) 1 - Finsupp.single (v d ∘ swap 0 1) 1)
  have hmap : ∀ {m : ℕ} (f : (Fin 4 → Fin T.numVertices) → Fin m → Fin T.numVertices),
      z.mapDomain f = ∑ d ∈ C, Finsupp.single (f (v d)) 1 -
        ∑ d ∈ C, Finsupp.single (f (v d ∘ swap 0 1)) 1 := fun f => by
    rw [← Finset.sum_sub_distrib]
    refine (map_sum (Finsupp.mapDomain.addMonoidHom f) _ _).trans
      (Finset.sum_congr rfl fun d _ => ?_)
    rw [map_sub]
    simp [Finsupp.mapDomain_single]
  have hcyc : IsCycle (baseFaces T.complex) z := by
    refine ⟨fun i j hij => ?_, ?_, fun t ht => ?_⟩
    · obtain ⟨g, hg⟩ := h.exists_perm (π := swap 0 1 * swap i j) (by
        rw [map_mul, Perm.sign_swap hij]
        rfl)
      obtain ⟨g', hg'⟩ := h.exists_perm (π := swap i j * swap 0 1) (by
        rw [map_mul, Perm.sign_swap hij]
        rfl)
      have e : ∑ d ∈ C, Finsupp.single (v d ∘ swap i j) (1 : ℤ) =
          ∑ d ∈ C, Finsupp.single (v d ∘ swap 0 1) 1 := by
        rw [← hsum (fun d => Finsupp.single (v d ∘ swap 0 1) (1 : ℤ)) g' fun d => by
          rw [hg', heven (by rw [map_mul, Perm.sign_swap hij]; rfl)]]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hg', comp_assoc, ← Perm.coe_mul, mul_assoc, swap_mul_self, mul_one]
      have e' : ∑ d ∈ C, Finsupp.single ((v d ∘ swap 0 1) ∘ swap i j) (1 : ℤ) =
          ∑ d ∈ C, Finsupp.single (v d) 1 := by
        rw [← hsum (fun d => Finsupp.single (v d) (1 : ℤ)) g fun d => by
          rw [hg, heven (by rw [map_mul, Perm.sign_swap hij]; rfl)]]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hg, comp_assoc, ← Perm.coe_mul]
      rw [hmap, e, e', ← neg_sub, ← Finset.sum_sub_distrib]
    · obtain ⟨g, hg⟩ := h.exists_perm (π := swap 0 2 * swap 2 3) (by decide)
      obtain ⟨g', hg'⟩ := h.exists_perm (π := swap 1 3 * swap 2 3) (by decide)
      rw [hmap, sub_eq_zero, ← hsum (fun d => Finsupp.single (Fin.tail (v d ∘ swap 0 1)) (1 : ℤ))
        (g' * M.glue * g) fun d => by
          rw [Perm.mul_apply, Perm.mul_apply, hg', heven (by decide), h.glue_mem_iff hP, hg,
            heven (by decide)]]
      refine Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨h0, h1, h2⟩ := (h.glue_eq_iff (g d) (M.glue (g d)) fun e => hC.1 hd (by
        rw [← heven (π := swap 0 2 * swap 2 3) (by decide), ← hg]
        exact hfree _ e.symm)).1 rfl
      congr 1
      rw [hg] at h0 h1 h2
      refine funext fun i => ?_
      rw [Perm.mul_apply, Perm.mul_apply, hg']
      fin_cases i
      exacts [h0.symm, h1.symm, h2.symm]
    · by_contra hn
      refine Finsupp.mem_support_iff.1 ht ?_
      rw [Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne, Finsupp.single_eq_of_ne, sub_zero]
      · rintro rfl
        exact hn (.inr (by
          rw [PreAbstractSimplicialComplex.image_comp_perm]
          exact h.mem_faces d))
      · rintro rfl
        exact hn (.inr (h.mem_faces d))
  -- its value at a negative dart
  have hpos : 0 < z (v d) := by
    have hne : ∀ d' ∈ C, v d ≠ v d' ∘ swap 0 1 := fun d' hd' e =>
      hd (e ▸ (hodd d').2 (hC.1 hd'))
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_pos' (fun d' hd' => ?_) ⟨d, hC.2 hd, ?_⟩
    · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne (hne d' hd'), sub_zero, Finsupp.single_apply]
      split_ifs <;> simp
    · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne (hne d (hC.2 hd)), sub_zero,
        Finsupp.single_eq_same]
      exact one_pos
  rw [hz z hcyc, Finsupp.zero_apply] at hpos
  exact hpos.false

end TuraevViro.CombinatorialThreeManifold.IsTriangulation
