import Canon.Lemmas.SatakeTheory.VacuumChart.Scaling
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-!
# Functions of weights form a grading

An action of the multiplicative group on a point of a prestack gives a grading of the functions
there.

## Main results

* `exists_sum_eq_of_mem_span`: homogeneous elements of an ideal have homogeneous coefficients.
* `exists_sub_algebraMap_mem`: elements of degrees that are not positive.
* `DerivedGeometry.ClassicalPrestack.Scaling.instGradedAlgebra`: the grading of the functions.
-/

noncomputable section

universe u

open DirectSum

section Graded

variable {k A ι : Type*} [Field k] [CommRing A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [GradedAlgebra 𝒜] {x : ι → A} {w : ι → ℤ}

/-- A homogeneous element of an ideal with homogeneous generators has homogeneous coefficients. -/
theorem exists_sum_eq_of_mem_span [Fintype ι] (hx : ∀ i, x i ∈ 𝒜 (w i)) {s : Set ι} {m : ℤ} {f : A}
    (hf : f ∈ 𝒜 m) (h : f ∈ Ideal.span (x '' s)) :
    ∃ r : ι → A, (∀ j, r j ∈ 𝒜 (m - w j)) ∧ (∀ j ∉ s, r j = 0) ∧ ∑ j, r j * x j = f := by
  obtain ⟨l, hl, h⟩ := (Finsupp.mem_span_image_iff_linearCombination A).1 h
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at h
  refine ⟨fun j ↦ GradedRing.proj 𝒜 (m - w j) (l j), fun j ↦ SetLike.coe_mem _, fun j hj ↦ ?_, ?_⟩
  · exact (congrArg _ ((Finsupp.mem_supported' A l).1 hl j hj)).trans (map_zero _)
  · refine Eq.trans ?_ (decompose_of_mem_same 𝒜 hf)
    rw [← GradedRing.proj_apply, ← h, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 := coe_decompose_mul_add_of_right_mem 𝒜 (i := m - w j) (a := l j) (hx j)
    rw [sub_add_cancel] at h1
    exact h1.symm

/-- If an algebra is generated up to an ideal by elements of positive degrees, then its elements of
degrees that are not positive lie in the ideal, up to constants. -/
theorem exists_sub_algebraMap_mem {I : Ideal A} (hI : I.IsHomogeneous 𝒜) {T : Set A}
    (hT : ∀ y ∈ T, ∃ l > 0, y ∈ 𝒜 l) {f g : A} (hg : g ∈ Algebra.adjoin k T) (h : f - g ∈ I) {m : ℤ}
    (hm : m ≤ 0) (hf : f ∈ 𝒜 m) : ∃ c : k, f - algebraMap k A c ∈ I ∧ (m < 0 → c = 0) := by
  have h1 (y) (hy : y ∈ Submonoid.closure T) : y = 1 ∨ ∃ l > 0, y ∈ 𝒜 l := by
    induction hy using Submonoid.closure_induction with
    | mem y hy => exact .inr (hT y hy)
    | one => exact .inl rfl
    | mul y z _ _ hy hz =>
      obtain rfl | ⟨l, hl, hy⟩ := hy
      · rwa [one_mul]
      obtain rfl | ⟨l', hl', hz⟩ := hz
      · exact .inr ⟨l, hl, by rwa [mul_one]⟩
      · exact .inr ⟨l + l', add_pos hl hl', SetLike.mul_mem_graded hy hz⟩
  have h2 (y) (hy : y ∈ Submodule.span k (Submonoid.closure T : Set A)) :
      ∃ c : k, GradedRing.proj 𝒜 m y = algebraMap k A c ∧ (m < 0 → c = 0) := by
    induction hy using Submodule.span_induction with
    | zero => exact ⟨0, by rw [map_zero, map_zero], fun _ ↦ rfl⟩
    | add y z _ _ hy hz =>
      obtain ⟨c, hc, hc'⟩ := hy
      obtain ⟨d, hd, hd'⟩ := hz
      exact ⟨c + d, by rw [map_add, map_add, hc, hd], fun h ↦ by rw [hc' h, hd' h, add_zero]⟩
    | smul a y _ hy =>
      obtain ⟨c, hc, hc'⟩ := hy
      refine ⟨a * c, ?_, fun h ↦ by rw [hc' h, mul_zero]⟩
      rw [map_mul, ← hc, ← Algebra.smul_def]
      exact (GradedAlgebra.proj 𝒜 m).map_smul a y
    | mem y hy =>
      obtain rfl | ⟨l, hl, hy⟩ := h1 y hy
      · obtain hm | rfl := hm.lt_or_eq
        · exact ⟨0, (decompose_of_mem_ne 𝒜 SetLike.GradedOne.one_mem hm.ne').trans
            (map_zero _).symm, fun _ ↦ rfl⟩
        · exact ⟨1, (decompose_of_mem_same 𝒜 SetLike.GradedOne.one_mem).trans (map_one _).symm,
            fun h ↦ (lt_irrefl _ h).elim⟩
      · exact ⟨0, (decompose_of_mem_ne 𝒜 hy (hm.trans_lt hl).ne').trans (map_zero _).symm,
          fun _ ↦ rfl⟩
  obtain ⟨c, hc, hc'⟩ := h2 g (by rwa [← Algebra.adjoin_eq_span])
  refine ⟨c, ?_, hc'⟩
  rw [← hc, ← decompose_of_mem_same 𝒜 hf]
  exact map_sub (GradedRing.proj 𝒜 m) f g ▸ hI m h

end Graded

namespace DerivedGeometry.ClassicalPrestack.Scaling

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {w : X.obj} (s : Scaling w)

instance : SetLike.GradedMonoid s.functionWeight where
  one_mem _ a g := by rw [map_one, zpow_zero, Units.val_one, map_one, one_mul]
  mul_mem m n x y hx hy z a g := by
    rw [map_mul, hx a g, hy a g, zpow_add, Units.val_mul, map_mul, mul_mul_mul_comm]

theorem isInternal_functionWeight : DirectSum.IsInternal s.functionWeight := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ s.iSup_functionWeight
  refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).2 fun t v hv h n hn ↦ ?_
  let f : ℤ →₀ X.p.obj w := Finsupp.indicator t fun n _ ↦ v n
  have hf (n : ℤ) : f n ∈ s.functionWeight n := by
    by_cases hn : n ∈ t
    · exact (Finsupp.indicator_of_mem hn fun n _ ↦ v n).symm ▸ hv n hn
    · exact (Finsupp.indicator_of_notMem hn fun n _ ↦ v n).symm ▸ zero_mem _
  have h1 := s.eq_of_sum_eq (L := .trivial X) (f := f) (f' := 0) hf (fun n ↦ zero_mem _) ?_
  · exact (Finsupp.indicator_of_mem hn fun n _ ↦ v n).symm.trans (DFunLike.congr_fun h1 n)
  · rw [Finsupp.sum_zero_index]
    refine Eq.trans ?_ h
    exact Finsupp.sum_indicator_index (h := fun _ x ↦ x) v fun _ _ ↦ rfl

instance instGradedAlgebra : GradedAlgebra s.functionWeight :=
  { s.isInternal_functionWeight.chooseDecomposition with }

end DerivedGeometry.ClassicalPrestack.Scaling

end
