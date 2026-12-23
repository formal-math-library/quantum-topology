import Canon.KZ.FormalEquation
import Canon.Lemmas.SharedLemmasB.SingularBraidClosure
import Canon.Lemmas.Published5.PathHolonomy
import Canon.Lemmas.RingTheory.GradedCompletionDeriv

/-!
# The holonomy of a path and the solutions of the Knizhnik–Zamolodchikov equation

The holonomy `Published5.pathHolonomy` of a smooth path on which the points stay distinct multiplies
the value of every solution of the formal Knizhnik–Zamolodchikov equation at the start of the path
to its value at the end.

## Main definitions

* `Published5.horizontalToChords n`: the completed algebra of horizontal chord diagrams on `n`
  strands in the completed algebra of all chord diagrams.

## Main results

* `Published5.pathHolonomy_mul_solution`: the value at the end of a solution.
-/

open Set StrandChord GradedCompletion ChordDiagram

namespace Published5

/-- A family of functions with values in an algebra that solves term by term a linear equation
`dJ = ω J` on `[0, 1]`, with `ω` of degree one, is zero if it starts with zero. -/
theorem eq_zero_of_hasDerivAt_terms {A P : Type*} [Ring A] [Algebra ℂ A] [Fintype P]
    {f : P → ℝ → ℂ} {T : P → A} {J : ℕ → ℝ → A} (h0 : ∀ d, J d 0 = 0)
    (hz : ∀ φ : Module.Dual ℂ A, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => φ (J 0 s)) 0 t)
    (hs : ∀ (d : ℕ) (φ : Module.Dual ℂ A), ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => φ (J (d + 1) s)) (∑ p, f p t * φ (T p * J d t)) t) (d : ℕ) :
    ∀ t ∈ Icc (0 : ℝ) 1, J d t = 0 := by
  have key : ∀ d, (∀ φ : Module.Dual ℂ A, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => φ (J d s)) 0 t) → ∀ t ∈ Icc (0 : ℝ) 1, J d t = 0 := by
    intro d hd t ht
    rw [← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro φ
    rw [constant_of_has_deriv_right_zero
      (fun s hs => (hd φ s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd φ s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ht, h0, map_zero]
  induction d with
  | zero => exact key 0 hz
  | succ d ih =>
    refine key (d + 1) fun φ t ht => ?_
    simpa [ih t ht] using hs d φ t ht

variable {n : ℕ}

/-- A horizontal diagram with `d` chords is a diagram with `d` chords. -/
theorem onStrands_mem_degreePart (n d : ℕ) (a : HorizontalAlgebra ℂ n)
    (ha : a ∈ HorizontalAlgebra.gradedPart ℂ n d) :
    SharedLemmasB.SingularBraidClosure.onStrands ℂ n a ∈ ChordAlgebra.degreePart ℂ (Fin n) d := by
  suffices h : HorizontalAlgebra.gradedPart ℂ n d ≤ (ChordAlgebra.degreePart ℂ (Fin n) d).comap
      (SharedLemmasB.SingularBraidClosure.onStrands ℂ n).toLinearMap from h ha
  refine Submodule.span_le.2 ?_
  rintro _ ⟨w, rfl, rfl⟩
  have h := SetLike.list_prod_map_mem_graded (A := ChordAlgebra.degreePart ℂ (Fin n)) w
    (fun _ => 1) (fun c => SharedLemmasB.SingularBraidClosure.onStrands ℂ n
      (HorizontalAlgebra.ι ℂ c)) fun c _ => by
    obtain ⟨c, hc⟩ := c
    induction c with
    | h i j =>
      have hij : i ≠ j := fun h => hc h
      exact (SharedLemmasB.SingularBraidClosure.onStrands_chord ℂ i j hij) ▸
        ChordAlgebra.of_chord_mem_degreePart ℂ i j
  simpa [HorizontalAlgebra.ofWord, map_list_prod, Function.comp_def] using h

/-- The completed algebra of horizontal chord diagrams on `n` strands in the completed algebra of
all chord diagrams on these strands. -/
noncomputable def horizontalToChords (n : ℕ) :
    GradedCompletion (HorizontalAlgebra.gradedPart ℂ n) →ₐ[ℂ] CompletedChordAlgebra ℂ (Fin n) :=
  GradedCompletion.map (SharedLemmasB.SingularBraidClosure.onStrands ℂ n)
    (onStrands_mem_degreePart n)

/-- A sum over the pairs `j < k` as a double sum. -/
theorem sum_pairs_eq_sum_sum {M : Type*} [AddCommMonoid M]
    (g : {p : Fin n × Fin n // p.1 < p.2} → M) :
    ∑ p, g p = ∑ j, ∑ k, if h : j < k then g ⟨(j, k), h⟩ else 0 := by
  have h := Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2)
    (p := fun p => p.1 < p.2) (F := inferInstance) (by simp)
    fun p => if h : p.1 < p.2 then g ⟨p, h⟩ else 0
  rw [Finset.sum_filter_of_ne fun p _ hp => by_contra fun h => hp (dif_neg h),
    Fintype.sum_prod_type] at h
  rw [h]
  exact Finset.sum_congr rfl fun p _ => by rw [dif_pos p.2]

/-- The terms of a product with the form of the formal Knizhnik–Zamolodchikov equation. -/
theorem component_succ_form_mul (z v : Fin n → ℂ)
    (x : GradedCompletion (HorizontalAlgebra.gradedPart ℂ n)) (d : ℕ) :
    component (HorizontalAlgebra.gradedPart ℂ n) (d + 1) (KZ.IsFormalSolutionOn.form n z v * x) =
      ∑ p : {p : Fin n × Fin n // p.1 < p.2}, ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((v p.1.1 - v p.1.2) / (z p.1.1 - z p.1.2))) •
          (HorizontalAlgebra.chord ℂ p.1.1 p.1.2 p.2.ne *
            component (HorizontalAlgebra.gradedPart ℂ n) d x) := by
  rw [sum_pairs_eq_sum_sum]
  unfold KZ.IsFormalSolutionOn.form
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_mul_assoc, map_smul, Finset.sum_mul,
    map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rw [LinearMap.smulRight_apply, smul_mul_assoc, map_smul, KZ.IsFormalSolutionOn.chord,
      component_succ_ofHomogeneous_one_mul, smul_smul, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.proj_apply, LinearMap.proj_apply, smul_eq_mul, div_eq_inv_mul]
  · simp

/-- The form of the formal Knizhnik–Zamolodchikov equation has no term of degree zero. -/
theorem component_zero_form (z v : Fin n → ℂ) :
    component (HorizontalAlgebra.gradedPart ℂ n) 0 (KZ.IsFormalSolutionOn.form n z v) = 0 := by
  unfold KZ.IsFormalSolutionOn.form
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_)
  split_ifs with h
  · rw [LinearMap.smulRight_apply, map_smul, KZ.IsFormalSolutionOn.chord, component_ofHomogeneous,
      if_neg zero_ne_one, smul_zero]
  · simp

/-- **The holonomy carries solutions.** The holonomy of a smooth path multiplies the value at its
start of a solution of the formal Knizhnik–Zamolodchikov equation to the value at its end. -/
theorem pathHolonomy_mul_solution {U : Set (Fin n → ℂ)}
    {I : (Fin n → ℂ) → GradedCompletion (HorizontalAlgebra.gradedPart ℂ n)}
    (hI : KZ.IsFormalSolutionOn n U I) {c : ℝ → Fin n → ℂ} (hc : ContDiff ℝ 1 c)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ U) :
    pathHolonomy n c * horizontalToChords n (I (c 0)) = horizontalToChords n (I (c 1)) := by
  obtain ⟨-, hinj, hder⟩ := hI
  set f := KZ.pullbackCoeff n c
  let T : {p : Fin n × Fin n // p.1 < p.2} → ChordAlgebra ℂ (Fin n) := fun p =>
    ChordAlgebra.of ℂ (Fin n) (Diagram.chord p.1.1 p.1.2)
  let J : ℕ → ℝ → ChordAlgebra ℂ (Fin n) := fun d t =>
    component (ChordAlgebra.degreePart ℂ (Fin n)) d
      ((pathHolonomy n fun s => c (t * s)) * horizontalToChords n (I (c 0)) -
        horizontalToChords n (I (c t)))
  have hI' : ∀ (d : ℕ) (φ : Module.Dual ℂ (ChordAlgebra ℂ (Fin n))), ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => φ (component (ChordAlgebra.degreePart ℂ (Fin n)) d
          (horizontalToChords n (I (c s)))))
        (φ (SharedLemmasB.SingularBraidClosure.onStrands ℂ n
          (component (HorizontalAlgebra.gradedPart ℂ n) d
            (KZ.IsFormalSolutionOn.form n (c t) (deriv c t) * I (c t))))) t := by
    intro d φ t ht
    have h1 := ((hder _ (hU t ht) d (φ ∘ₗ (SharedLemmasB.SingularBraidClosure.onStrands ℂ
      n).toLinearMap)).restrictScalars ℝ).comp_hasDerivAt t
      (hc.differentiable one_ne_zero t).hasDerivAt
    simp only [horizontalToChords, component_map]
    exact h1
  have key := eq_zero_of_hasDerivAt_terms (f := f) (T := T) (J := J) (fun d => ?_)
    (fun φ t ht => ?_) fun d φ t ht => ?_
  · refine GradedCompletion.ext fun d => ?_
    have h1 := key d 1 (right_mem_Icc.2 zero_le_one)
    simp only [J, one_mul, map_sub] at h1
    exact sub_eq_zero.1 h1
  · simp only [J, zero_mul]
    rw [pathHolonomy_eq_one fun _ _ _ => rfl, one_mul, sub_self, map_zero]
  · have h1 := (hI' 0 φ t ht).const_sub (φ (component (ChordAlgebra.degreePart ℂ (Fin n)) 0
      (horizontalToChords n (I (c 0)))))
    rw [component_zero_mul, component_zero_form, zero_mul, map_zero, map_zero, neg_zero] at h1
    simpa only [J, map_sub, component_zero_mul, component_zero_pathHolonomy, one_mul] using h1
  · have h1 : ∀ i a, HasDerivAt
        (fun t : ℝ => φ (component (ChordAlgebra.degreePart ℂ (Fin n)) (i + 1)
          (pathHolonomy n fun s => c (t * s)) * a))
        (∑ p, f p t * φ (T p * (component (ChordAlgebra.degreePart ℂ (Fin n)) i
          (pathHolonomy n fun s => c (t * s)) * a))) t := fun i a => by
      have h2 := hasDerivAt_pathHolonomy hc (t := t) (fun s hs => hinj _ (hU s
        (uIcc_subset_Icc (left_mem_Icc.2 zero_le_one) ht hs))) i (φ ∘ₗ LinearMap.mulRight ℂ a)
      simpa only [LinearMap.comp_apply, LinearMap.mulRight_apply, mul_assoc] using h2
    have h2 := (((HasDerivAt.fun_sum fun q (_ : q ∈ Finset.HasAntidiagonal.antidiagonal d) => h1 q.1
      (component (ChordAlgebra.degreePart ℂ (Fin n)) q.2
        (horizontalToChords n (I (c 0))))).const_add (φ (component
        (ChordAlgebra.degreePart ℂ (Fin n)) (d + 1) (horizontalToChords n (I (c 0)))))).sub
      (hI' (d + 1) φ t ht))
    refine (h2.congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
    · simp only [J, map_sub]
      rw [component_mul, Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.sum_map, map_add,
        map_sum, component_zero_pathHolonomy, one_mul]
      rfl
    · have h3 : SharedLemmasB.SingularBraidClosure.onStrands ℂ n
          (component (HorizontalAlgebra.gradedPart ℂ n) (d + 1)
            (KZ.IsFormalSolutionOn.form n (c t) (deriv c t) * I (c t))) =
          ∑ p, f p t • (T p * component (ChordAlgebra.degreePart ℂ (Fin n)) d
            (horizontalToChords n (I (c t)))) := by
        rw [component_succ_form_mul, map_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [map_smul, map_mul, SharedLemmasB.SingularBraidClosure.onStrands_chord,
          horizontalToChords, component_map]
        rfl
      rw [h3, Finset.sum_comm, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_smul, smul_eq_mul, ← Finset.mul_sum, ← map_sum, ← Finset.mul_sum, ← component_mul,
        ← mul_sub, ← map_sub, ← mul_sub, ← map_sub]

end Published5
