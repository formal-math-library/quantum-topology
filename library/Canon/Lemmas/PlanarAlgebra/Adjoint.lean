import Canon.Lemmas.PlanarAlgebra.SliceOperators
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# The adjoint of the tensor contraction

Reflecting a list of slices in a horizontal line exchanges cups and caps, reverses the order of
the slices, and replaces the label of every box by another label.  When the matrix of the new
label is the conjugate transpose of the matrix of the old one, the matrix of the reflected list
is the conjugate transpose of the matrix of the list: cups and caps are transposes of each
other with entries zero and one, and a box between untouched letters acts by its matrix.
-/

namespace PlanarAlgebraB.WordCalc

universe u

variable {K : Type*} [CommRing K] {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ → Type u}

/-- The kind of a slice reflected in a horizontal line: cups and caps are exchanged, and the
label of a box is replaced by its image under `st`. -/
def adjKind (st : ∀ k, L k → L k) : Bool ⊕ Sigma L → Bool ⊕ Sigma L
  | Sum.inl c => Sum.inl (!c)
  | Sum.inr x => Sum.inr ⟨x.1, st x.1 x.2⟩

/-- The list of slices reflected in a horizontal line: every slice is reflected and their order
is reversed. -/
def adjWord (st : ∀ k, L k → L k) (w : List (ℕ × (Bool ⊕ Sigma L))) :
    List (ℕ × (Bool ⊕ Sigma L)) :=
  (w.map fun g => (g.1, adjKind st g.2)).reverse

omit [Fintype I] [DecidableEq I] in
/-- The reflected kind of slice has as many upper end points as the kind has lower end points. -/
theorem kindTop_adjKind (st : ∀ k, L k → L k) (t : Bool ⊕ Sigma L) :
    kindTop (adjKind st t) = kindBot t := by
  rcases t with (_ | _) | x <;> rfl

omit [Fintype I] [DecidableEq I] in
/-- The reflected kind of slice has as many lower end points as the kind has upper end points. -/
theorem kindBot_adjKind (st : ∀ k, L k → L k) (t : Bool ⊕ Sigma L) :
    kindBot (adjKind st t) = kindTop t := by
  rcases t with (_ | _) | x <;> rfl

omit [Fintype I] [DecidableEq I] in
/-- The reflection of a list of slices is the reflection of the remaining slices followed by the
reflection of its first slice. -/
theorem adjWord_cons (st : ∀ k, L k → L k) (g : ℕ × (Bool ⊕ Sigma L))
    (w : List (ℕ × (Bool ⊕ Sigma L))) :
    adjWord st (g :: w) = adjWord st w ++ [(g.1, adjKind st g.2)] := by
  simp [adjWord]

omit [Fintype I] [DecidableEq I] in
/-- Two words with a pair of letters after prefixes of the same length agree exactly when the
prefixes, the pairs and the rests agree. -/
theorem append_pair_eq_iff {u u' : List I} (h : u'.length = u.length) (e e' c d : I)
    (t t' : List I) :
    u' ++ [e, e'] ++ t' = u ++ [c, d] ++ t ↔ u' = u ∧ e = c ∧ e' = d ∧ t' = t := by
  rw [List.append_assoc, List.append_assoc]
  constructor
  · intro hh
    obtain ⟨h1, h2⟩ := List.append_inj hh h
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h2
    exact ⟨h1, h2.1, h2.2.1, h2.2.2⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

omit [Fintype I] [DecidableEq I] in
/-- Two words with `k` letters after prefixes of the same length agree exactly when the
prefixes, the `k` letters and the rests agree. -/
theorem append_ofFn_eq_iff {u u' : List I} (h : u'.length = u.length) {k : ℕ}
    (γ α : Fin k → I) (t t' : List I) :
    u' ++ List.ofFn γ ++ t' = u ++ List.ofFn α ++ t ↔ u' = u ∧ γ = α ∧ t' = t := by
  rw [List.append_assoc, List.append_assoc]
  constructor
  · intro hh
    obtain ⟨h1, h2⟩ := List.append_inj hh h
    obtain ⟨h3, h4⟩ := List.append_inj h2 (by simp)
    exact ⟨h1, List.ofFn_injective h3, h4⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

variable (τ : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K)

/-- The coefficients of a cup applied to a word: one at the words obtained by inserting a pair
of equal letters after the first `i`, zero elsewhere. -/
theorem cf_sliceOp_cup_wd {i : ℕ} {u u' : List I} (hu : u.length = i) (hu' : u'.length = i)
    (c d : I) (t t' : List I) :
    cf (u ++ [c, d] ++ t) (sliceOp τ (i, Sum.inl false) (wd (u' ++ t'))) =
      if c = d ∧ u' = u ∧ t' = t then 1 else 0 := by
  rw [sliceOp_cup_wd τ hu', cf_sum]
  simp only [cf_wd, append_pair_eq_iff (hu'.trans hu.symm)]
  by_cases H : c = d ∧ u' = u ∧ t' = t
  · obtain ⟨rfl, rfl, rfl⟩ := H
    rw [if_pos ⟨rfl, rfl, rfl⟩, Finset.sum_eq_single c]
    · rw [if_pos ⟨rfl, rfl, rfl, rfl⟩]
    · intro e _ he
      rw [if_neg fun hh => he hh.2.1]
    · intro hc
      exact absurd (Finset.mem_univ c) hc
  · rw [if_neg H]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [if_neg]
    rintro ⟨h1, h2, h3, h4⟩
    exact H ⟨h2.symm.trans h3, h1, h4⟩

/-- The coefficients of a cap applied to a word: one at the word obtained by removing a pair of
equal letters after the first `i`, zero elsewhere. -/
theorem cf_sliceOp_cap_wd {i : ℕ} {u u' : List I} (hu : u.length = i) (hu' : u'.length = i)
    (c d : I) (t t' : List I) :
    cf (u' ++ t') (sliceOp τ (i, Sum.inl true) (wd (u ++ [c, d] ++ t))) =
      if c = d ∧ u' = u ∧ t' = t then 1 else 0 := by
  rw [sliceOp_cap_wd τ hu]
  by_cases hcd : c = d
  · rw [if_pos hcd, cf_wd]
    by_cases H : u' = u ∧ t' = t
    · obtain ⟨rfl, rfl⟩ := H
      rw [if_pos rfl, if_pos ⟨hcd, rfl, rfl⟩]
    · rw [if_neg (c := c = d ∧ u' = u ∧ t' = t) fun hh => H hh.2, if_neg]
      intro hh
      obtain ⟨h1, h2⟩ := List.append_inj hh (hu.trans hu'.symm)
      exact H ⟨h1.symm, h2.symm⟩
  · rw [if_neg hcd, cf_zero, if_neg fun hh => hcd hh.1]

/-- The coefficients of a box applied to a word: the entries of the matrix of its label at the
`k` letters that follow the first `i`, when the other letters agree. -/
theorem cf_sliceOp_box_wd {i : ℕ} {u u' : List I} (hu : u.length = i) (hu' : u'.length = i)
    {k : ℕ} (x : L k) (α β : Fin k → I) (t t' : List I) :
    cf (u ++ List.ofFn α ++ t) (sliceOp τ (i, Sum.inr ⟨k, x⟩) (wd (u' ++ List.ofFn β ++ t'))) =
      if u' = u ∧ t' = t then τ k x α β else 0 := by
  rw [sliceOp_box_wd τ hu', cf_sum]
  simp only [cf_smul, cf_wd, append_ofFn_eq_iff (hu'.trans hu.symm)]
  by_cases H : u' = u ∧ t' = t
  · obtain ⟨rfl, rfl⟩ := H
    rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single α]
    · rw [if_pos ⟨rfl, rfl, rfl⟩, mul_one]
    · intro γ _ hγ
      rw [if_neg fun hh => hγ hh.2.1, mul_zero]
    · intro hc
      exact absurd (Finset.mem_univ α) hc
  · rw [if_neg H]
    refine Finset.sum_eq_zero fun γ _ => ?_
    rw [if_neg fun hh => H ⟨hh.1, hh.2.2⟩, mul_zero]

variable [StarRing K]

/-- The matrix of a reflected slice is the conjugate transpose of the matrix of the slice, when
the matrices of the new labels are the conjugate transposes of those of the old ones. -/
theorem toMat_sliceOp_adj (st : ∀ k, L k → L k)
    (hτ : ∀ k x, τ k (st k x) = (τ k x).conjTranspose) (g : ℕ × (Bool ⊕ Sigma L)) {a : ℕ}
    (h : g.1 + kindTop g.2 ≤ a) :
    toMat (a - kindTop g.2 + kindBot g.2) a (sliceOp τ (g.1, adjKind st g.2)) =
      (toMat a (a - kindTop g.2 + kindBot g.2) (sliceOp τ g)).conjTranspose := by
  obtain ⟨i, (_ | _) | ⟨k, x⟩⟩ := g
  · have h' : i + 2 ≤ a := h
    ext β α
    rw [Matrix.conjTranspose_apply, toMat_apply, toMat_apply]
    obtain ⟨u, v, t, hu, hv, hα⟩ := exists_split i 2 (List.ofFn α) (by simp; omega)
    obtain ⟨c, d, rfl⟩ := List.length_eq_two.mp hv
    obtain ⟨u', v', t', hu', hv', hβ⟩ := exists_split i 0 (List.ofFn β) (by
      simp only [List.length_ofFn]
      show i + 0 ≤ a - 2 + 0
      omega)
    obtain rfl : v' = [] := List.length_eq_zero_iff.mp hv'
    rw [List.append_nil] at hβ
    rw [hα, hβ]
    show cf (u' ++ t') (sliceOp τ (i, Sum.inl true) (wd (u ++ [c, d] ++ t))) =
      star (cf (u ++ [c, d] ++ t) (sliceOp τ (i, Sum.inl false) (wd (u' ++ t'))))
    rw [cf_sliceOp_cap_wd τ hu hu', cf_sliceOp_cup_wd τ hu hu']
    split_ifs
    · rw [star_one]
    · rw [star_zero]
  · have h' : i + 0 ≤ a := h
    ext β α
    rw [Matrix.conjTranspose_apply, toMat_apply, toMat_apply]
    obtain ⟨u, v, t, hu, hv, hβ⟩ := exists_split i 2 (List.ofFn β) (by
      simp only [List.length_ofFn]
      show i + 2 ≤ a - 0 + 2
      omega)
    obtain ⟨c, d, rfl⟩ := List.length_eq_two.mp hv
    obtain ⟨u', v', t', hu', hv', hα⟩ := exists_split i 0 (List.ofFn α) (by simp; omega)
    obtain rfl : v' = [] := List.length_eq_zero_iff.mp hv'
    rw [List.append_nil] at hα
    rw [hα, hβ]
    show cf (u ++ [c, d] ++ t) (sliceOp τ (i, Sum.inl false) (wd (u' ++ t'))) =
      star (cf (u' ++ t') (sliceOp τ (i, Sum.inl true) (wd (u ++ [c, d] ++ t))))
    rw [cf_sliceOp_cap_wd τ hu hu', cf_sliceOp_cup_wd τ hu hu']
    split_ifs
    · rw [star_one]
    · rw [star_zero]
  · have h' : i + k ≤ a := h
    ext β α
    rw [Matrix.conjTranspose_apply, toMat_apply, toMat_apply]
    obtain ⟨u, v, t, hu, hv, hα⟩ := exists_split i k (List.ofFn α) (by simp; omega)
    obtain ⟨α', rfl⟩ := exists_ofFn_of_length hv
    obtain ⟨u', v', t', hu', hv', hβ⟩ := exists_split i k (List.ofFn β) (by
      simp only [List.length_ofFn]
      show i + k ≤ a - k + k
      omega)
    obtain ⟨β', rfl⟩ := exists_ofFn_of_length hv'
    rw [hα, hβ]
    show cf (u' ++ List.ofFn β' ++ t')
        (sliceOp τ (i, Sum.inr ⟨k, st k x⟩) (wd (u ++ List.ofFn α' ++ t))) =
      star (cf (u ++ List.ofFn α' ++ t)
        (sliceOp τ (i, Sum.inr ⟨k, x⟩) (wd (u' ++ List.ofFn β' ++ t'))))
    rw [cf_sliceOp_box_wd τ hu' hu, cf_sliceOp_box_wd τ hu hu', hτ, Matrix.conjTranspose_apply]
    by_cases H : u' = u ∧ t' = t
    · rw [if_pos H, if_pos ⟨H.1.symm, H.2.symm⟩]
    · rw [if_neg H, if_neg fun hh => H ⟨hh.1.symm, hh.2.symm⟩, star_zero]

/-- The matrix of a reflected list of slices is the conjugate transpose of the matrix of the
list, when the matrices of the new labels are the conjugate transposes of those of the old
ones. -/
theorem toMat_wordOp_adjWord (st : ∀ k, L k → L k)
    (hτ : ∀ k x, τ k (st k x) = (τ k x).conjTranspose) {a b : ℕ}
    {w : List (ℕ × (Bool ⊕ Sigma L))} (h : Wf a w b) :
    toMat b a (wordOp τ (adjWord st w)) = (toMat a b (wordOp τ w)).conjTranspose := by
  induction w generalizing a with
  | nil =>
    obtain rfl : a = b := h
    show toMat a a (LinearMap.id : W K I →ₗ[K] W K I) = (toMat a a LinearMap.id).conjTranspose
    rw [toMat_id, Matrix.conjTranspose_one]
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := h
    have hadj : Wf (a - kindTop g.2 + kindBot g.2) [(g.1, adjKind st g.2)] a := by
      refine ⟨?_, ?_⟩
      · show g.1 + kindTop (adjKind st g.2) ≤ a - kindTop g.2 + kindBot g.2
        rw [kindTop_adjKind]
        omega
      · show a - kindTop g.2 + kindBot g.2 - kindTop (adjKind st g.2) + kindBot (adjKind st g.2)
          = a
        rw [kindTop_adjKind, kindBot_adjKind]
        omega
    have e : wordOp τ (g :: w) = wordOp τ ([g] ++ w) := rfl
    rw [adjWord_cons, toMat_wordOp_append τ b _ hadj, ih hw, e, toMat_wordOp_append τ a [g] hw,
      Matrix.conjTranspose_mul]
    congr 1
    rw [wordOp_cons, wordOp_nil, LinearMap.comp_id, wordOp_cons, wordOp_nil, LinearMap.comp_id]
    exact toMat_sliceOp_adj τ st hτ g hg

end PlanarAlgebraB.WordCalc
